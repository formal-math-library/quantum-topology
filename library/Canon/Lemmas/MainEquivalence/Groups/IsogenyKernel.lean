import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.Presentation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.TorusInvariants
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.Lemmas.SatakeTheory.Parabolic.Unipotent

/-!
# The kernel of an isogeny

An isogeny of connected reductive groups is a torsor under its kernel, which is the finite subgroup
of the torus that is dual to the quotient of the character lattices.  The kernel is central, because
conjugation by the torus has sums of roots as weights.

## Main definitions and results

* `MainEquivalence.IsIsogeny.kernelHom`: the kernel, on functions.
* `MainEquivalence.IsIsogeny.mul_comm_kernelHom`: it is central.
* `MainEquivalence.IsIsogeny.injective_hom`: functions are determined along an isogeny.
* `MainEquivalence.IsIsogeny.isTorsor`: an isogeny is a torsor under its kernel.
-/

noncomputable section

open CategoryTheory RootPairing Set HopfAlgebra WithConv TensorProduct PositiveGradedBialgebra
  SatakeTheory.Parabolic SatakeTheory.CoarseFunctor DerivedGeometry RightComodule.IsAlgebraCoaction

universe u

namespace MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Functions on a closed subgroup of a diagonalisable group extend. -/
theorem mapDomainBialgHom_surjective {k X Y : Type*} [CommRing k] [AddCommGroup X]
    [AddCommGroup Y] {g : X →+ Y} (hg : Function.Surjective g) :
    Function.Surjective (AddMonoidAlgebra.mapDomainBialgHom k g) := fun z ↦ by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩
  | single x r =>
    obtain ⟨x, rfl⟩ := hg x
    exact ⟨AddMonoidAlgebra.single x r, AddMonoidAlgebra.mapDomain_single⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- The weights of conjugation by the torus on functions are sums of roots. -/
theorem eq_zero_of_mem_grading (hH : IsReductive k H) (P : Pinning k H X) {L : AddSubgroup X}
    (hL : P.simpleRoots ⊆ L) {x : X} (hx : x ∉ L) {a : H}
    (ha : a ∈ (innerAction P.torus).grading x) : a = 0 := by
  classical
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, b, F, T, -, -, hR, -⟩ := exists_decomposition hH P
  have hroot (i : b.support) : R.root i ∈ L := hL (hR.image_support ▸ ⟨i, i.2, rfl⟩)
  have hmul (p q : H →ₗ[k] k) (hp : ∀ x ∉ L, ∀ a ∈ (innerAction P.torus).grading x, p a = 0)
      (hq : ∀ x ∉ L, ∀ a ∈ (innerAction P.torus).grading x, q a = 0) {x : X} (hx : x ∉ L)
      {t : TensorProduct k H H} (ht : t ∈ tensorSpan (innerAction P.torus).grading x) :
      LinearMap.mul' k k (TensorProduct.map p q t) = 0 := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨y, z, rfl, u, hu, v, hv, rfl⟩ := ht
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
      by_cases hy : y ∈ L
      · rw [hq z (fun hz ↦ hx (L.add_mem hy hz)) v hv, mul_zero]
      · rw [hp y hy u hu, zero_mul]
    | zero => simp
    | add s t _ _ hs ht => rw [map_add, map_add, hs, ht, add_zero]
    | smul r t _ ht => rw [map_smul, map_smul, ht, smul_zero]
  refine eq_zero_of_forall_wordDistribution _ T.lieSpan_generators fun c ↦ ?_
  revert x a
  suffices h : ∀ x ∉ L, ∀ a ∈ (innerAction P.torus).grading x, (wordDistribution (Sum.elim
      (torusLie P.torus) (Sum.elim T.e T.f)) c).ofConv a = 0 from fun {x} hx {a} ha ↦ h x hx a ha
  induction c using FreeAlgebra.induction with
  | grade0 r =>
    intro x hx a ha
    rw [wordDistribution_algebraMap_apply, counit_eq_zero_of_mem _ ha
      (ne_of_mem_of_not_mem L.zero_mem hx).symm, mul_zero]
  | grade1 s =>
    intro x hx a ha
    rw [wordDistribution_ι, ofConv_toConv]
    obtain l | i | i := s
    · exact toForm_torusLie_eq_zero l (ne_of_mem_of_not_mem L.zero_mem hx).symm ha
    · exact toForm_eq_zero_of_weight (fun l ↦ T.lie_torus_e l i)
        (ne_of_mem_of_not_mem (hroot i) hx).symm ha
    · exact toForm_eq_zero_of_weight (α := -R.root i) (fun l ↦ by
        rw [map_neg]; exact T.lie_torus_f l i)
        (ne_of_mem_of_not_mem (L.neg_mem (hroot i)) hx).symm ha
  | mul c d hc hd =>
    intro x hx a ha
    rw [wordDistribution_mul_apply]
    exact hmul _ _ hc hd hx ((innerAction P.torus).comul_mem x ha)
  | add c d hc hd =>
    intro x hx a ha
    rw [map_add, ofConv_add, LinearMap.add_apply, hc x hx a ha, hd x hx a ha, add_zero]

namespace IsIsogeny

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

variable (P₁ f) in
/-- The kernel of an isogeny, on functions. -/
def kernelHom : H₁ →ₐc[k] AddMonoidAlgebra k (X₁ ⧸ f.range) :=
  (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)).comp P₁.torus

variable [ConnectedSpace (PrimeSpectrum H₁)]

/-- **The kernel of an isogeny is central.** -/
theorem mul_comm_kernelHom (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) {R : Type u}
    [CommRing R] [Algebra k R] (s : AddMonoidAlgebra k (X₁ ⧸ f.range) →ₐ[k] R)
    (g : WithConv (H₁ →ₐ[k] R)) :
    toConv (s.comp (kernelHom P₁ f : H₁ →ₐ[k] _)) * g =
      g * toConv (s.comp (kernelHom P₁ f : H₁ →ₐ[k] _)) := by
  let t : Multiplicative X₁ →* R := (s : _ →* R).comp ((AddMonoidAlgebra.of k (X₁ ⧸ f.range)).comp
    (QuotientAddGroup.mk' f.range).toMultiplicative)
  let z := torusPoint (P₁.torus : H₁ →ₐ[k] AddMonoidAlgebra k X₁) t
  let G := Points.ofAlgHom k H₁ g.ofConv
  have hz : z.val = toConv (s.comp (kernelHom P₁ f : H₁ →ₐ[k] _)) := by
    have hs : AddMonoidAlgebra.lift k R X₁ t = s.comp (AddMonoidAlgebra.mapDomainBialgHom k
        (QuotientAddGroup.mk' f.range) : AddMonoidAlgebra k X₁ →ₐ[k] _) :=
      algHom_ext_single fun x ↦ by simp [t]
    refine (Points.val_ofAlgHom _).trans (congrArg toConv ?_)
    rw [hs]
    exact AlgHom.ext fun a ↦ rfl
  have hG : (innerAction P₁.torus).act t G = G := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a ↦ ?_))
    refine ((innerAction P₁.torus).pointHom_act_apply t G a).trans ?_
    refine Eq.trans (Finsupp.sum_congr fun x _ ↦ ?_) ((map_finsuppSum (pointHom G) _ _).symm.trans
      (congrArg (pointHom G) ((innerAction P₁.torus).sum_coaction a)))
    by_cases hx : x ∈ f.range
    · have : t (Multiplicative.ofAdd x) = 1 := by
        change s (AddMonoidAlgebra.single (x : X₁ ⧸ f.range) 1) = 1
        rw [(QuotientAddGroup.eq_zero_iff x).2 hx]
        exact map_one s
      rw [this, mul_one]
    · rw [eq_zero_of_mem_grading h₁ P₁ (L := f.range) h.simpleRoots_subset hx
        ((innerAction P₁.torus).coeff_coaction_mem a x), map_zero, zero_mul]
  have key : z * G = G * z := mul_inv_eq_iff_eq_mul.1 hG
  rw [← hz]
  exact congrArg Units.val key

variable [ConnectedSpace (PrimeSpectrum H₂)]

/-- **A function is determined by its pullback along an isogeny.** -/
theorem injective_hom (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f) :
    Function.Injective φ := by
  have : Algebra.Smooth k H₂ := h₂.1
  refine (injective_iff_map_eq_zero φ).2 fun a ha ↦ ?_
  refine eq_zero_of_forall_wordDistribution (fun ξ : PointDerivation k H₁ ↦
    PointDerivation.map φ ξ) ?_ fun c ↦ ?_
  · rw [(h.bijective_map h₁ h₂).2.range_eq]
    exact eq_top_iff.2 LieSubalgebra.subset_lieSpan
  · rw [← wordDistribution_map id _ φ (fun ξ a ↦ rfl) c a, ha, map_zero]

/-- The coefficients of a representation are functions along an isogeny if its weights are. -/
theorem coeffMap_mem_range (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) (M : FDComod k H₁)
    (hM : ⨆ α : X₂, FDComod.weightSpace P₁.torus M (f α) = ⊤) (η : M →ₗ[k] k) (x : M) :
    ∃ a, φ a = FDComod.coeffMap M η x := by
  classical
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  obtain ⟨ι, _, R, b, F, T, hred, -, -, -⟩ := exists_decomposition h₂ P₂
  let ψ : PointDerivation k H₂ →ₗ⁅k⁆ PointDerivation k H₁ :=
    (LieEquiv.ofBijective (PointDerivation.map φ) (h.bijective_map h₁ h₂)).symm
  have hψ (ξ) : PointDerivation.map φ (ψ ξ) = ξ :=
    (LieEquiv.ofBijective (PointDerivation.map φ) (h.bijective_map h₁ h₂)).apply_symm_apply ξ
  have hψ' (ξ) : ψ (PointDerivation.map φ ξ) = ξ :=
    (LieEquiv.ofBijective (PointDerivation.map φ) (h.bijective_map h₁ h₂)).symm_apply_apply ξ
  have hψt (l : X₁ →+ k) : ψ (torusLie P₂.torus (l.comp f)) = torusLie P₁.torus l := by
    rw [← h.map_torusLie, hψ']
  have he (l : X₁ →+ k) (i : b.support) : ⁅torusLie P₁.torus l, ψ (T.e i)⁆ =
      l (f (R.root i)) • ψ (T.e i) := by
    rw [← hψt, ← LieHom.map_lie, T.lie_torus_e, map_smul, AddMonoidHom.comp_apply]
  have hf (l : X₁ →+ k) (i : b.support) : ⁅torusLie P₁.torus l, ψ (T.f i)⁆ =
      -(l (f (R.root i))) • ψ (T.f i) := by
    rw [← hψt, ← LieHom.map_lie, T.lie_torus_f, map_smul, AddMonoidHom.comp_apply]
  have ht {α : X₂} {x : M} (hx : x ∈ FDComod.weightSpace P₁.torus M (f α)) (l : X₂ →+ k) :
      M.lieAction (ψ (torusLie P₂.torus l)) x = l α • x := by
    obtain ⟨l, rfl⟩ := h.bijective_comp.2 l
    exact (congrArg (fun ξ ↦ M.lieAction ξ x) (hψt l)).trans (M.lieAction_torusLie_of_mem hx l)
  let ρ : Base.WeightRep k b M :=
    { wt := fun α ↦ FDComod.weightSpace P₁.torus M (f α)
      e := fun i ↦ M.lieAction (ψ (T.e i))
      f := fun i ↦ M.lieAction (ψ (T.f i))
      iSupIndep_wt := (FDComod.iSupIndep_weightSpace P₁.torus M).comp h.injective
      iSup_wt := hM
      e_mem := fun i α x hx ↦ M.mem_weightSpace_of_forall_torusLie fun l ↦ by
        rw [TriangularFrame.lieAction_torusLie_apply M l (he l i) hx, map_add, map_add]
      f_mem := fun i α x hx ↦ M.mem_weightSpace_of_forall_torusLie fun l ↦ by
        rw [TriangularFrame.lieAction_torusLie_apply M l (hf l i) hx, map_sub, map_sub,
          sub_eq_add_neg]
      comm := fun i j α x hx ↦ by
        rw [← TriangularFrame.lieAction_lie_apply, ← LieHom.map_lie, T.lie_e_f]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl, ht hx, corootMap_apply]
        · rw [if_neg hij, if_neg hij, map_zero, map_zero, LinearMap.zero_apply] }
  obtain ⟨N, g, hg⟩ := exists_isHom_weightRep h₂ T ρ
  let v₂ := Sum.elim (torusLie P₂.torus) (Sum.elim T.e T.f)
  refine ⟨FDComod.coeffMap N (η ∘ₗ g.symm.toLinearMap) (g x),
    eq_of_forall_wordDistribution (fun s ↦ ψ (v₂ s)) ?_ fun c ↦ ?_⟩
  · have hle : LieSubalgebra.lieSpan k (PointDerivation k H₂) (range v₂) ≤
        (LieSubalgebra.lieSpan k (PointDerivation k H₁) (range fun s ↦ ψ (v₂ s))).comap ψ := by
      refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨s, rfl⟩
      exact LieSubalgebra.subset_lieSpan ⟨s, rfl⟩
    refine eq_top_iff.2 fun ξ _ ↦ ?_
    rw [← hψ' ξ]
    exact hle (T.lieSpan_generators ▸ LieSubalgebra.mem_top _)
  · rw [wordDistribution_map _ v₂ φ (fun s a ↦ by rw [← PointDerivation.toForm_map, hψ]) c]
    refine (wordDistribution_coeffMap _ v₂ g ?_ η x c).symm
    rintro (l | i | i) y
    · refine LinearMap.congr_fun (ρ.hom_ext
        (g := g.toLinearMap ∘ₗ M.lieAction (ψ (torusLie P₂.torus l)))
        (g' := N.lieAction (torusLie P₂.torus l) ∘ₗ g.toLinearMap) fun α z hz ↦ ?_) y
      show g (M.lieAction (ψ (torusLie P₂.torus l)) z) = N.lieAction (torusLie P₂.torus l) (g z)
      rw [ht hz, map_smul]
      exact (N.lieAction_torusLie_of_mem (hg.wt_mem α z hz) l).symm
    · exact hg.map_e i y
    · exact hg.map_f i y

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The functions along an isogeny are constant on the kernel. -/
theorem kernelHom_apply (h : IsIsogeny P₁ P₂ φ f) (a : H₂) :
    kernelHom P₁ f (φ a) = algebraMap k _ (Coalgebra.counit (R := k) a) := by
  change AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range) (P₁.torus (φ a)) = _
  rw [h.torus_apply, ← CoalgHomClass.counit_comp_apply P₂.torus a]
  induction P₂.torus a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x r =>
    have hx : ((f x : X₁) : X₁ ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
    simp [hx, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def]

omit [CharZero k] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The kernel translates the coefficients at a weight vector by its weight. -/
theorem subgroupCoaction_coeffMap (M : FDComod k H₁) (η : M →ₗ[k] k) {μ : X₁} {x : M}
    (hx : x ∈ FDComod.weightSpace P₁.torus M μ) :
    (subgroupCoaction (kernelHom P₁ f)).coact (FDComod.coeffMap M η x) =
      FDComod.coeffMap M η x ⊗ₜ AddMonoidAlgebra.single (μ : X₁ ⧸ f.range) 1 := by
  let p : H₁ →ₗ[k] AddMonoidAlgebra k (X₁ ⧸ f.range) := (kernelHom P₁ f).toCoalgHom.toLinearMap
  have hp : p.lTensor M (M.coact x) = x ⊗ₜ AddMonoidAlgebra.single (μ : X₁ ⧸ f.range) 1 := by
    have h0 : p = (AddMonoidAlgebra.mapDomainBialgHom k
        (QuotientAddGroup.mk' f.range)).toCoalgHom.toLinearMap ∘ₗ P₁.torus.toCoalgHom.toLinearMap :=
      rfl
    rw [h0, LinearMap.lTensor_comp_apply, FDComod.mem_weightSpace.1 hx, LinearMap.lTensor_tmul]
    congr 1
    exact AddMonoidAlgebra.mapDomain_single
  change p.lTensor H₁ (Coalgebra.comul (FDComod.coeffMap M η x)) = _
  rw [FDComod.comul_coeffMap, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hp, LinearMap.rTensor_tmul]

omit [ConnectedSpace (PrimeSpectrum H₂)] in
/-- The characters of the second torus are all weights of an irreducible representation or none. -/
theorem iSup_weightSpace_eq (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) (M : FDComod k H₁)
    (hM : Simple M) : ⨆ α : X₂, FDComod.weightSpace P₁.torus M (f α) = ⊥ ∨
      ⨆ α : X₂, FDComod.weightSpace P₁.torus M (f α) = ⊤ := by
  have : Algebra.Smooth k H₁ := h₁.1
  obtain ⟨ι, _, R, b, F, T, hred, -, hR, -⟩ := exists_decomposition h₁ P₁
  have hroot (i : b.support) : ∃ β, f β = R.root i :=
    h.simpleRoots_subset (hR.image_support ▸ ⟨i, i.2, rfl⟩)
  set S := ⨆ α : X₂, FDComod.weightSpace P₁.torus M (f α)
  have hS (α : X₂) : FDComod.weightSpace P₁.torus M (f α) ≤ S :=
    le_iSup (fun α ↦ FDComod.weightSpace P₁.torus M (f α)) α
  refine ((TriangularFrame.simple_iff_isSimple (F := T)).1 hM).eq_bot_or_eq_top S
    ⟨iSup_le fun α ↦ le_iSup_of_le (f α) (le_inf (hS α) le_rfl), fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hroot i
    have hle : S ≤ S.comap ((T.weightRep M).e i) := iSup_le fun α x hx ↦ hS (α + β) <| by
      rw [map_add, hβ]
      exact (T.weightRep M).e_mem i _ x hx
    exact hle
  · obtain ⟨β, hβ⟩ := hroot i
    have hle : S ≤ S.comap ((T.weightRep M).f i) := iSup_le fun α x hx ↦ hS (α - β) <| by
      rw [map_sub, hβ]
      exact (T.weightRep M).f_mem i _ x hx
    exact hle

/-- **An isogeny is a torsor under its kernel.** -/
theorem isTorsor (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f) :
    (isAlgebraCoaction_subgroupCoaction (kernelHom P₁ f)).IsTorsor (φ : H₂ →ₐ[k] H₁).range := by
  have : Algebra.Smooth k H₁ := h₁.1
  let P := subgroupCoaction (kernelHom P₁ f)
  let μ := zeroCoefficient k (X₁ ⧸ f.range)
  have hμ : RightComodule.IsNormalizedIntegral μ := isNormalizedIntegral_zeroCoefficient k _
  have hinv (a : H₂) : φ a ∈ P.invariants := by
    let p : H₁ →ₗ[k] AddMonoidAlgebra k (X₁ ⧸ f.range) := (kernelHom P₁ f).toCoalgHom.toLinearMap
    change p.lTensor H₁ (Coalgebra.comul (φ a)) = φ a ⊗ₜ 1
    let l : H₂ →ₗ[k] H₁ := φ.toCoalgHom.toLinearMap
    have key (t : H₂ ⊗[k] H₂) : p.lTensor H₁ (TensorProduct.map l l t) =
        φ (TensorProduct.rid k H₂ ((Coalgebra.counit (R := k)).lTensor H₂ t)) ⊗ₜ 1 := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
      | tmul x y =>
        have hy : p (l y) = Coalgebra.counit (R := k) y • 1 :=
          (h.kernelHom_apply y).trans (Algebra.algebraMap_eq_smul_one _)
        rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hy,
          TensorProduct.rid_tmul, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rfl
    have hφ : Coalgebra.comul (R := k) (φ a) = TensorProduct.map l l (Coalgebra.comul a) :=
      (CoalgHomClass.map_comp_comul_apply φ a).symm
    rw [hφ, key, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have key : (isAlgebraCoaction_subgroupCoaction (kernelHom P₁ f)).invariantSubalgebra =
      (φ : H₂ →ₐ[k] H₁).range := by
    refine le_antisymm (fun a ha ↦ ?_) (by rintro _ ⟨a, rfl⟩; exact hinv a)
    obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
    have hM' := FDComod.coeffSpan_le_iSup (fun j : {Z : FDComod k H₁ // Simple Z} ↦ j.1)
      (fun Z hZ ↦ ⟨⟨Z, hZ⟩, ⟨Iso.refl Z⟩⟩) M (h₁.isActSemisimple M) hM
    rw [← P.reynolds_of_mem hμ ha]
    refine (iSup_le fun j ↦ iSup_le fun η ↦ ?_ : _ ≤ (LinearMap.range
      (φ : H₂ →ₐ[k] H₁).toLinearMap).comap (P.reynolds μ)) hM'
    rintro _ ⟨x, rfl⟩
    obtain hS | hS := h.iSup_weightSpace_eq h₁ j.1 j.2
    · suffices hle : ⨆ χ, FDComod.weightSpace P₁.torus j.1 χ ≤
          LinearMap.ker (P.reynolds μ ∘ₗ FDComod.coeffMap j.1 η) from
        ⟨0, (map_zero φ).trans (LinearMap.mem_ker.1 (hle
          (FDComod.iSup_weightSpace P₁.torus j.1 ▸ Submodule.mem_top))).symm⟩
      refine iSup_le fun χ x hx ↦ ?_
      by_cases hχ : χ ∈ f.range
      · obtain ⟨α, rfl⟩ := hχ
        have hx0 : x = 0 := (Submodule.mem_bot k).1 (hS ▸ Submodule.mem_iSup_of_mem α hx)
        rw [hx0]
        exact zero_mem _
      · change TensorProduct.rid k H₁ (μ.lTensor H₁ (P.coact _)) = 0
        rw [subgroupCoaction_coeffMap j.1 η hx, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        have h0 : μ (AddMonoidAlgebra.single (χ : X₁ ⧸ f.range) 1) = 0 :=
          Finsupp.single_eq_of_ne fun h0 ↦ hχ ((QuotientAddGroup.eq_zero_iff χ).1 h0.symm)
        rw [h0, zero_smul]
    · obtain ⟨a', ha'⟩ := h.coeffMap_mem_range h₁ h₂ j.1 hS η x
      exact ⟨a', by rw [← ha', P.reynolds_of_mem hμ (hinv a')]; rfl⟩
  rw [← key]
  exact isTorsor_invariantSubalgebra _ (isNormalizedIntegral_zeroCoefficient k _)
    (surjective_shear_subgroupCoaction _
      ((mapDomainBialgHom_surjective (QuotientAddGroup.mk'_surjective f.range)).comp
        P₁.torus_surjective))

end IsIsogeny

end MainEquivalence
