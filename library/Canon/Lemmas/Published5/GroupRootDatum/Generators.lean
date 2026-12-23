/-
The Lie algebra of a root datum is that of a reductive group with the same characters and roots.
-/
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Lemmas.FurtherNotions.MathlibLinks.KacMoodyEnveloping
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.SerreFaithful
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra

/-!
# The Lie algebra of a reductive group, from its characters and a base of its roots

Let `G` be a reductive group of matrices, `T` a maximal torus and `d` an isomorphism of a lattice
onto the characters of `T`.  Chevalley generators for a base of the roots give a root datum on the
lattice, and the Lie algebra that this datum presents is that of `G`.

* `Published5.GroupRootDatum.exists_coweight`: coweights are elements of the Lie algebra of `T`.
* `Published5.GroupRootDatum.exists_reductiveDatum`: the root datum of Chevalley generators.
* `Published5.GroupRootDatum.exists_lieHom`, `Published5.GroupRootDatum.bijective_lieHom`: the
  isomorphism of Lie algebras.
-/

open LinearAlgebraicGroup QuantumGroup Lie.SplitReductive
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Published5.GroupRootDatum

/-- For a lattice of full rank in the dual of a space, the integral functions on the lattice are
vectors of the space. -/
theorem exists_vector_of_lattice {V Λ : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup Λ] (d : Λ →+ Module.Dual ℂ V)
    (hd : Function.Bijective (d.toIntLinearMap.liftBaseChange ℂ)) :
    ∃ t : (Λ →+ ℤ) →+ V, ∀ μ x, d x (t μ) = μ x := by
  let e := LinearEquiv.ofBijective _ hd
  have he : ∀ x, e.symm (d x) = 1 ⊗ₜ x := fun x => by
    rw [LinearEquiv.symm_apply_eq]
    exact (by simp : d.toIntLinearMap.liftBaseChange ℂ (1 ⊗ₜ x) = d x).symm
  let s : (Λ →+ ℤ) →+ (ℂ ⊗[ℤ] Λ →ₗ[ℂ] ℂ) :=
    AddMonoidHom.mk' (fun μ => ((Int.castAddHom ℂ).comp μ).toIntLinearMap.liftBaseChange ℂ)
      fun μ ν => by
        ext x
        simp
  refine ⟨AddMonoidHom.mk' (fun μ => (Module.evalEquiv ℂ V).symm (s μ ∘ₗ e.symm.toLinearMap))
    fun μ ν => by rw [map_add, LinearMap.add_comp, map_add], fun μ x => ?_⟩
  have h : Module.evalEquiv ℂ V ((Module.evalEquiv ℂ V).symm (s μ ∘ₗ e.symm.toLinearMap)) (d x) =
      μ x := by
    rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    simp [s]
  exact h

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The Lie algebra of a torus has finite dimension. -/
theorem finiteDimensional_lieSubalgebra : FiniteDimensional ℂ (lieSubalgebra G T) :=
  inferInstanceAs (Module.Finite ℂ (lieSubalgebra G T).toSubmodule)

variable {Λ : Type*} [AddCommGroup Λ] {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}

/-- **Coweights are elements of the Lie algebra of the torus.** -/
theorem exists_coweight (hT : IsMaximalTorus G T) (hd : Function.Injective d)
    (hr : d.range = characterLattice G T) :
    ∃ t : (Λ →+ ℤ) →+ lieSubalgebra G T, ∀ μ x, d x (t μ) = μ x := by
  have := finiteDimensional_lieSubalgebra (G := G) (T := T)
  obtain ⟨P, hP⟩ := hT.1.2.2
  have hX : Function.Bijective
      ((characterLattice G T).subtype.toIntLinearMap.liftBaseChange ℂ) := by
    refine ⟨injective_characterLattice_baseChange G hP hT.1.1 hT.2.1, ?_⟩
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_characterLattice G hP hT.1.1,
      Submodule.span_le]
    exact fun x hx => ⟨1 ⊗ₜ ⟨x, hx⟩, by simp⟩
  obtain ⟨t, ht⟩ := exists_vector_of_lattice _ hX
  have hmem : ∀ x, d x ∈ characterLattice G T := fun x => hr ▸ ⟨x, rfl⟩
  let e : Λ ≃+ characterLattice G T := AddEquiv.ofBijective (d.codRestrict _ hmem)
    ⟨fun x y h => hd (congrArg Subtype.val h), fun ⟨l, hl⟩ => by
      rw [← hr] at hl
      obtain ⟨x, rfl⟩ := hl
      exact ⟨x, rfl⟩⟩
  refine ⟨t.comp (AddMonoidHom.compHom.flip e.symm.toAddMonoidHom), fun μ x => ?_⟩
  have h := ht (μ.comp e.symm.toAddMonoidHom) (e x)
  rwa [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at h

/-- The characters separate the points of the Lie algebra of the torus. -/
theorem eq_of_forall_weight (hT : IsMaximalTorus G T) (hr : d.range = characterLattice G T)
    {t t' : lieSubalgebra G T} (h : ∀ x, d x t = d x t') : t = t' := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  have hs : (⊤ : Submodule ℂ (Module.Dual ℂ (lieSubalgebra G T))) ≤
      LinearMap.ker (Module.Dual.eval ℂ _ (t - t')) := by
    rw [← span_characterLattice G hP hT.1.1, Submodule.span_le, ← hr]
    rintro _ ⟨x, rfl⟩
    simp [h]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  exact hs (Submodule.mem_top (x := l))

variable {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type*} [Fintype ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)}

/-- **Coroots are integral on characters.** -/
theorem exists_coroot (hT : IsMaximalTorus G T) (hr : d.range = characterLattice G T)
    (C : Chevalley S α) (i : ι) : ∃ c : Λ →+ ℤ, ∀ x, d x (C.h i) = c x := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  have W := isWeightFamily_torusWeight hP hT.1.1 C
  have hint : ∀ x, ∃ m : ℤ, d x (C.h i) = m := fun x => by
    obtain ⟨k, hk⟩ := exists_eq_sum_torusWeight G hP hT.1.1 (hr ▸ ⟨x, rfl⟩ : d x ∈ _)
    choose v hv using fun a => W.integral a i
    exact ⟨∑ a, k a * v a, by simp [hk, ← hv]⟩
  choose c hc using hint
  exact ⟨AddMonoidHom.mk' c fun x y => Int.cast_injective (α := ℂ) (by
    rw [← hc, map_add, LinearMap.add_apply, hc, hc, Int.cast_add]), hc⟩

/-- **The root datum of the Chevalley generators.** -/
theorem exists_reductiveDatum [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hT : IsMaximalTorus G T)
    (hr : d.range = characterLattice G T) (C : Chevalley S α) :
    ∃ D : ReductiveDatum ι Λ, (∀ i, d (D.root i) = α i) ∧
      (∀ i x, d x (C.h i) = D.coroot i x) ∧ ∀ i j, D.cartan.cartan i j = C.cartan i j := by
  classical
  obtain ⟨P, hP⟩ := hT.1.2.2
  have W := isWeightFamily_torusWeight hP hT.1.1 C
  let A : CartanDatum ι :=
    { cartan := Matrix.of C.cartan
      d := fun i => (Chevalley.symmetriser W i).toNat
      cartan_diag := C.cartan_self
      cartan_nonpos := fun i j h => C.cartan_nonpos h
      d_pos := fun i => by
        have := Chevalley.symmetriser_pos W i
        omega
      symm := fun i j => by
        rw [Int.toNat_of_nonneg (Chevalley.symmetriser_pos W i).le,
          Int.toNat_of_nonneg (Chevalley.symmetriser_pos W j).le]
        exact Chevalley.symmetriser_mul_cartan W i j }
  have hA : A.IsFiniteType := fun y hy => by
    have h := Chevalley.posDef W hy
    refine h.trans_eq ?_
    simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = y i * (((Chevalley.symmetriser W i).toNat : ℤ) * (y j * C.cartan i j))
    rw [Int.toNat_of_nonneg (Chevalley.symmetriser_pos W i).le]
    ring
  obtain ⟨A', hA', hfin, hn⟩ :=
    FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.exists_isNormalized hA
  choose c hc using exists_coroot hT hr C
  have hroot : ∀ i, ∃ x, d x = α i := fun i => by
    have : α i ∈ d.range := hr ▸ root_mem_characterLattice hP hT.1.1 (C.e_mem i) (C.e_ne_zero i)
    exact this
  choose r hr' using hroot
  have hcart : ∀ i j, A'.cartan i j = C.cartan i j := fun i j => congrFun (congrFun hA' i) j
  exact ⟨⟨A', hfin, hn, r, c, fun i j => Int.cast_injective (α := ℂ) (by
    rw [← hc, hr', C.apply_h, hcart])⟩, hr', hc, hcart⟩

/-- **The Lie algebra of the root datum maps to that of the group.** -/
theorem exists_lieHom [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hT : IsMaximalTorus G T)
    (hr : d.range = characterLattice G T) (C : Chevalley S α) {D : ReductiveDatum ι Λ}
    (h1 : ∀ i, d (D.root i) = α i) (h2 : ∀ i x, d x (C.h i) = D.coroot i x)
    (h3 : ∀ i j, D.cartan.cartan i j = C.cartan i j) {t : (Λ →+ ℤ) →+ lieSubalgebra G T}
    (ht : ∀ μ x, d x (t μ) = μ x) :
    ∃ φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G,
      (∀ μ, φ (ReductiveDatum.lieAlgebra.h D ℂ μ) = t μ) ∧
      (∀ i, φ (ReductiveDatum.lieAlgebra.e D ℂ i) = C.e i) ∧
      ∀ i, φ (ReductiveDatum.lieAlgebra.f D ℂ i) = C.f i := by
  have hexp : ∀ i j, i ≠ j → D.cartan.serreExp i j = (1 - C.cartan i j).toNat := fun i j _ => by
    rw [CartanDatum.serreExp, h3]
  refine ⟨ReductiveDatum.lieAlgebra.lift D
    ((lieSubalgebra G T).toSubmodule.subtype.toAddMonoidHom.comp t) C.e C.f
    (fun μ ν => S.abelian _ _) (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_)
    (fun i j hij => C.lie_e_f_ne hij) (fun i j hij => ?_) (fun i j hij => ?_),
    fun μ => ReductiveDatum.lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ _,
    fun i => ReductiveDatum.lieAlgebra.lift_e _ _ _ _ _ _ _ _ _ _ _,
    fun i => ReductiveDatum.lieAlgebra.lift_f _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [← ht, h1]
    exact mem_rootVectors.1 (C.e_mem i) (t μ)
  · rw [← ht, h1, ← neg_smul]
    exact mem_rootVectors.1 (C.f_mem i) (t μ)
  · rw [(C.triple i).lie_e_f]
    exact congrArg Subtype.val (eq_of_forall_weight hT hr fun x => by rw [h2, ht])
  · rw [hexp i j hij]
    exact C.serre_e hij
  · rw [hexp i j hij]
    exact C.serre_f hij

/-- The elements of the coweights span the Lie algebra of the torus. -/
theorem eq_sum_coweight [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hT : IsMaximalTorus G T)
    (hr : d.range = characterLattice G T) {t : (Λ →+ ℤ) →+ lieSubalgebra G T}
    (ht : ∀ μ x, d x (t μ) = μ x) (u : lieSubalgebra G T) :
    u = ∑ j, d (Module.Free.chooseBasis ℤ Λ j) u •
      t ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom := by
  refine eq_of_forall_weight hT hr fun x => ?_
  have hx := (Module.Free.chooseBasis ℤ Λ).sum_repr x
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, ht, LinearMap.sum_apply, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, zsmul_eq_mul]
  rfl

omit [DecidableEq n] in
/-- An element of the Cartan subalgebra that the root vectors generate is a combination of the
coroots: it is orthogonal to the elements on which all roots vanish. -/
theorem mem_span_coroots {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {H : LieSubalgebra ℂ g}
    {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {S : IsDatum H κ ρ}
    {α : ι → Module.Dual ℂ H} (C : Chevalley S α) {u : H}
    (hu : (u : g) ∈ LieSubalgebra.lieSpan ℂ g (Set.range C.e ∪ Set.range C.f)) :
    u ∈ Submodule.span ℂ (Set.range C.h) := by
  have : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
  have horth : ∀ z : H, (∀ i, α i z = 0) →
      ∀ x ∈ LieSubalgebra.lieSpan ℂ g (Set.range C.e ∪ Set.range C.f),
        κ x (z : g) = 0 ∧ ⁅x, (z : g)⁆ = 0 := by
    intro z hz x hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
      · refine ⟨S.apply_eq_zero_of_add_ne_zero (ψ := 0) ?_ (C.e_mem i)
          (S.coe_mem_rootVectors_zero z), ?_⟩
        · rw [add_zero]; exact (C.isBase.2.1 i).1
        · rw [← lie_skew, mem_rootVectors.1 (C.e_mem i), hz, zero_smul, neg_zero]
      · refine ⟨S.apply_eq_zero_of_add_ne_zero (ψ := 0) ?_ (C.f_mem i)
          (S.coe_mem_rootVectors_zero z), ?_⟩
        · rw [add_zero]; exact neg_ne_zero.2 (C.isBase.2.1 i).1
        · rw [← lie_skew, mem_rootVectors.1 (C.f_mem i), LinearMap.neg_apply, hz, neg_zero,
            zero_smul, neg_zero]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
    | lie x y _ _ hx hy =>
      exact ⟨by rw [S.invariant, hy.2, map_zero], by rw [lie_lie, hx.2, hy.2, lie_zero, lie_zero,
        sub_zero]⟩
  have hmem : κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) u ∈
      Submodule.span ℂ (Set.range α) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range α)),
      Submodule.mem_dualAnnihilator]
    exact fun z hz => (horth z (fun i => (Submodule.mem_dualCoannihilator _).1 hz _
      (Submodule.subset_span ⟨i, rfl⟩)) _ hu).1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
    ⟨fun i => c i * (H.dualForm κ (α i) (α i) / 2), S.bijective_restrict.1 ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => LinearMap.ext fun z => ?_
  have h0 := C.length_ne_zero i
  simp only [Chevalley.h, IsDatum.corootVec, smul_smul, map_smul, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply]
  have hz : κ ((H.incl : H →ₗ[ℂ] g) (S.dualVec (α i))) ((H.incl : H →ₗ[ℂ] g) z) = α i z :=
    S.apply_dualVec _ _
  rw [hz]
  simp only [smul_eq_mul]
  field_simp

open ReductiveDatum.lieAlgebra in
/-- A map that keeps the raising generators away from zero is injective on the subalgebra that
the root vectors generate. -/
theorem eq_zero_of_mem_derived [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {D : ReductiveDatum ι Λ}
    {R : Type*} [Ring R] [Algebra ℂ R] (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ R) (he : ∀ i, φ (e D ℂ i) ≠ 0)
    {x : D.lieAlgebra ℂ} (hx : x ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ)
      (Set.range (e D ℂ) ∪ Set.range (f D ℂ))) (h0 : φ x = 0) : x = 0 := by
  classical
  have hs : FurtherNotions.SerreHalf.IsChevalleySystem D.cartan.cartan (e D ℂ) (f D ℂ)
      fun i => h D ℂ (D.coroot i) :=
    { lie_e_f_self := fun i => lie_e_f D ℂ i
      lie_e_f := fun i j hij => lie_e_f_of_ne D ℂ hij
      lie_h_e := fun i j => by rw [lie_h_e, D.coroot_root, Int.cast_smul_eq_zsmul]
      lie_h_f := fun i j => by rw [lie_h_f, D.coroot_root, Int.cast_smul_eq_zsmul] }
  obtain ⟨π, hE, hF, -⟩ := hs.exists_lieHom (fun i j => lie_h_h D ℂ _ _)
    (fun i j hij => by rw [← serreExp_eq _ hij]; exact serre_e D ℂ hij)
    (fun i j hij => by rw [← serreExp_eq _ hij]; exact serre_f D ℂ hij)
  have hinj := CartanDatum.injective_of_serreE_ne_zero D.isFiniteType (φ.comp π) fun i => by
    have h := he i
    rw [← hE i] at h
    exact h
  have hπ : x ∈ π.range := by
    refine (LieSubalgebra.lieSpan_le (K := π.range)).2 ?_ hx
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, hE i⟩, ⟨_, hF i⟩]
  obtain ⟨y, rfl⟩ := hπ
  rw [hinj (h0.trans (map_zero _).symm : (φ.comp π) y = (φ.comp π) 0), map_zero]

open ReductiveDatum.lieAlgebra in
/-- The root vectors and the coweights generate by sums alone. -/
theorem exists_add_eq_derived [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {D : ReductiveDatum ι Λ}
    (x : D.lieAlgebra ℂ) :
    ∃ y ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ) (Set.range (e D ℂ) ∪ Set.range (f D ℂ)),
      ∃ z ∈ Submodule.span ℂ (Set.range (h D ℂ)), y + z = x := by
  set U := LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ) (Set.range (e D ℂ) ∪ Set.range (f D ℂ))
  have hE : ∀ i, e D ℂ i ∈ U := fun i => LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hF : ∀ i, f D ℂ i ∈ U := fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hU : ∀ μ, ∀ y ∈ U, ⁅h D ℂ μ, y⁆ ∈ U := by
    intro μ y hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hy
      · rw [lie_h_e]; exact U.smul_mem _ (hE i)
      · rw [lie_h_f]; exact neg_mem (U.smul_mem _ (hF i))
    | zero => rw [lie_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact U.smul_mem _ ha
    | lie a b ha' hb' ha hb => rw [leibniz_lie]; exact add_mem (U.lie_mem ha hb') (U.lie_mem ha' hb)
  have hU' : ∀ z ∈ Submodule.span ℂ (Set.range (h D ℂ)), ∀ y ∈ U, ⁅z, y⁆ ∈ U := by
    intro z hz y hy
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨μ, rfl⟩ := hz; exact hU μ y hy
    | zero => rw [zero_lie]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_lie]; exact U.smul_mem _ ha
  have hab : ∀ z ∈ Submodule.span ℂ (Set.range (h D ℂ)),
      ∀ z' ∈ Submodule.span ℂ (Set.range (h D ℂ)), ⁅z, z'⁆ = 0 := by
    intro z hz z' hz'
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨μ, rfl⟩ := hz
      induction hz' using Submodule.span_induction with
      | mem z hz => obtain ⟨μ', rfl⟩ := hz; exact lie_h_h D ℂ μ μ'
      | zero => rw [lie_zero]
      | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
      | smul c a _ ha => rw [lie_smul, ha, smul_zero]
    | zero => rw [zero_lie]
    | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_lie, ha, smul_zero]
  let N : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
    { U.toSubmodule ⊔ Submodule.span ℂ (Set.range (h D ℂ)) with
      lie_mem' := by
        intro a b ha hb
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨y', hy', z', hz', rfl⟩ := Submodule.mem_sup.1 hb
        refine Submodule.mem_sup_left ?_
        rw [add_lie, lie_add, lie_add, hab z hz z' hz', add_zero, ← lie_skew y z']
        exact add_mem (add_mem (U.lie_mem hy hy') (neg_mem (hU' z' hz' y hy))) (hU' z hz y' hy') }
  have hN : x ∈ N := mem_of_generators D ℂ N
    (fun μ => Submodule.mem_sup_right (Submodule.subset_span ⟨μ, rfl⟩))
    (fun i => Submodule.mem_sup_left (hE i)) (fun i => Submodule.mem_sup_left (hF i)) x
  exact Submodule.mem_sup.1 hN

open ReductiveDatum.lieAlgebra in
/-- The coweights are independent. -/
theorem eq_zero_of_mem_span_h [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {D : ReductiveDatum ι Λ}
    {t : (Λ →+ ℤ) →+ lieSubalgebra G T} (ht : ∀ μ x, d x (t μ) = μ x)
    {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} (hh : ∀ μ, φ (h D ℂ μ) = t μ) {z : D.lieAlgebra ℂ}
    (hz : z ∈ Submodule.span ℂ (Set.range (h D ℂ))) (h0 : φ z = 0) : z = 0 := by
  classical
  let B := Module.Free.chooseBasis ℤ Λ
  let ν : Module.Free.ChooseBasisIndex ℤ Λ → Λ →+ ℤ := fun j => (B.coord j).toAddMonoidHom
  have hν : ∀ μ : Λ →+ ℤ, μ = ∑ j, μ (B j) • ν j := fun μ => by
    ext x
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hz' : z ∈ Submodule.span ℂ (Set.range fun j => h D ℂ (ν j)) := by
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨μ, rfl⟩
    rw [← hHom_apply, hν μ, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz'
  have h1 : ∑ j, c j • t (ν j) = 0 := Subtype.ext (by
    rw [map_sum] at h0
    simpa [hh] using h0)
  have hc : ∀ k, c k = 0 := fun k => by
    have h2 := congrArg (d (B k)) h1
    rw [map_sum, map_zero, Finset.sum_eq_single k] at h2
    · simpa [ht, ν] using h2
    · intro j _ hj
      simp [ht, ν, hj.symm]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  simp [hc]

open ReductiveDatum.lieAlgebra in
/-- **The map of Lie algebras is bijective.** -/
theorem bijective_lieHom [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hT : IsMaximalTorus G T)
    (hr : d.range = characterLattice G T) (C : Chevalley S α) {D : ReductiveDatum ι Λ}
    {t : (Λ →+ ℤ) →+ lieSubalgebra G T} (ht : ∀ μ x, d x (t μ) = μ x)
    {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} (hh : ∀ μ, φ (h D ℂ μ) = t μ)
    (he : ∀ i, φ (e D ℂ i) = C.e i) (hf : ∀ i, φ (f D ℂ i) = C.f i) : Function.Bijective φ := by
  classical
  have : Module.Finite ℂ (lieAlgebra G) :=
    inferInstanceAs (Module.Finite ℂ (lieAlgebra G).toSubmodule)
  constructor
  · refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_add_eq_derived x
    have hz' : φ z ∈ lieSubalgebra G T := by
      have : Submodule.span ℂ (Set.range (h D ℂ)) ≤
          (lieSubalgebra G T).toSubmodule.comap (φ : D.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G) := by
        rw [Submodule.span_le]
        rintro _ ⟨μ, rfl⟩
        change φ (h D ℂ μ) ∈ lieSubalgebra G T
        rw [hh]
        exact (t μ).2
      exact this hz
    have hy' : φ y ∈ lieSubalgebra G T := by
      rw [map_add] at hx
      rw [eq_neg_of_add_eq_zero_left hx]
      exact neg_mem hz'
    have hspan : φ y ∈ LieSubalgebra.lieSpan ℂ (lieAlgebra G) (Set.range C.e ∪ Set.range C.f) := by
      refine (LieSubalgebra.lieSpan_le (K := (LieSubalgebra.lieSpan ℂ (lieAlgebra G)
        (Set.range C.e ∪ Set.range C.f)).comap φ)).2 ?_ hy
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨i, (he i).symm⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, (hf i).symm⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (mem_span_coroots C (u := ⟨φ y, hy'⟩) hspan)
    have hsum : ∑ i, c i • ⁅e D ℂ i, f D ℂ i⁆ ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ)
        (Set.range (e D ℂ) ∪ Set.range (f D ℂ)) :=
      sum_mem fun i _ => LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _
        (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩))
        (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))
    have hφ : φ y = φ (∑ i, c i • ⁅e D ℂ i, f D ℂ i⁆) := by
      rw [map_sum]
      refine (congrArg Subtype.val hc).symm.trans ?_
      simp [he, hf, (C.triple _).lie_e_f]
    have hyc : y = ∑ i, c i • ⁅e D ℂ i, f D ℂ i⁆ := by
      refine sub_eq_zero.1 (eq_zero_of_mem_derived ((definingHom G).comp φ) (fun i => ?_)
        (sub_mem hy hsum) ?_)
      · rw [LieHom.comp_apply, he]
        exact fun h => C.e_ne_zero i (S.injective (h.trans (map_zero _).symm))
      · rw [LieHom.comp_apply, map_sub, hφ, sub_self, map_zero]
    refine eq_zero_of_mem_span_h ht hh (add_mem ?_ hz) hx
    rw [hyc]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (by
      rw [lie_e_f]
      exact Submodule.subset_span ⟨_, rfl⟩)
  · obtain ⟨P, hP⟩ := hT.1.2.2
    intro y
    obtain ⟨b, hb, u, rfl⟩ := C.exists_add_eq (isWeightFamily_torusWeight hP hT.1.1 C) y
    have h1 : b ∈ φ.range := by
      refine (LieSubalgebra.lieSpan_le (K := φ.range)).2 ?_ hb
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨_, he i⟩, ⟨_, hf i⟩]
    have h2 : (u : lieAlgebra G) ∈ φ.range := by
      rw [eq_sum_coweight hT hr ht u]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hh]
      exact sum_mem fun j _ => φ.range.smul_mem _ ⟨_, rfl⟩
    exact add_mem h1 h2

/-- The form on a lattice of linear forms that a bilinear form on the linear forms induces. -/
def latticeForm {V : Type*} [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V)
    (d : Λ →+ V) : Λ →+ Λ →+ ℂ :=
  AddMonoidHom.mk' (fun x => (B (d x)).toAddMonoidHom.comp d) fun x y => by
    ext z
    simp

end Published5.GroupRootDatum
