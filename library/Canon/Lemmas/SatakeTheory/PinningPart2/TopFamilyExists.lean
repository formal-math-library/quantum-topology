import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.SatakeTheory.PinningPart2.LowestAgreement
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.RepresentationStep

/-!
# The lowest vectors of a cofinal family of irreducible representations

For dominant weights `μ q` meeting every class modulo the root lattice and a dominant weight `θ`
of the root lattice that is non-zero on every component of the Dynkin diagram, the lowest vectors
of the irreducible representations of highest weights `μ q + n θ` form a family as in
`SatakeTheory.TopFamily`.

## Main results

* `SatakeTheory.exists_topFamily`.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing
open scoped TensorProduct

universe u v

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type u} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base}
  {P : Pinning k H X}

omit [Fintype ι] [R.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Simple reflections keep the zeros of a weight on the complement of a closed set of simple
roots. -/
theorem coroot'_prod_reflection_eq_zero {J : Set ι} [Finite ι]
    (hclosed : ∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J)
    (g : List b.support) {x : X} (hx : ∀ j ∈ b.support, j ∉ J → R.coroot' j x = 0) :
    ∀ j ∈ b.support, j ∉ J →
      R.coroot' j ((g.map fun c : b.support => R.reflection (c : ι)).prod x) = 0 := by
  induction g with
  | nil => simpa using hx
  | cons c g ih =>
    intro j hj hjJ
    rw [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, R.reflection_apply, map_sub,
      ih j hj hjJ, map_smul, R.root_coroot'_eq_pairing, smul_eq_mul, zero_sub, neg_eq_zero]
    by_cases hc : (c : ι) ∈ J
    · exact mul_eq_zero_of_right _ (not_not.1 fun h => hjJ (hclosed c c.2 j hj hc h))
    · exact mul_eq_zero_of_left (ih c c.2 hc) _

variable (F : TriangularFrame P.torus b)

/-- The lowest vector with the weight `l`: it spans its weight space, and the other weights have
larger degree. -/
def IsLowestLine (φ : H →ₐc[k] AddMonoidAlgebra k X) (b : R.Base) (V : FDComod k H) (l : X)
    (x : V) : Prop :=
  x ≠ 0 ∧ FDComod.weightSpace φ V l = Submodule.span k {x} ∧
    ∀ χ, FDComod.weightSpace φ V χ ≠ ⊥ → χ ≠ l →
      R.toLinearMap l b.flip.twoRho < R.toLinearMap χ b.flip.twoRho

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
include F in
/-- The weight of a lowest line is antidominant. -/
theorem IsLowestLine.coroot'_nonpos {V : FDComod k H} {l : X} {x : V}
    (h : IsLowestLine P.torus b V l x) {j : ι} (hj : j ∈ b.support) : R.coroot' j l ≤ 0 := by
  obtain ⟨hx0, hline, hlow⟩ := h
  have hx : x ∈ (F.weightRep V).wt l :=
    (hline.symm ▸ Submodule.mem_span_singleton_self x : x ∈ FDComod.weightSpace P.torus V l)
  let i : b.support := ⟨j, hj⟩
  have hf : (F.weightRep V).f i x = 0 := by
    by_contra h0
    have hne : (F.weightRep V).wt (l - R.root j) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, (F.weightRep V).f_mem i _ x hx, h0⟩
    have := hlow _ hne fun e => R.ne_zero j (sub_eq_self.1 e)
    rw [map_sub, LinearMap.sub_apply, b.toLinearMap_root_twoRho_flip hj] at this
    omega
  obtain ⟨p, hp⟩ := (F.weightRep V).exists_e_pow_eq_zero i x
  obtain ⟨m, hm, -⟩ := (F.weightRep V).opposite.exists_nat_of_singular i (μ := -l)
    (show x ∈ (F.weightRep V).wt (- -l) by rwa [neg_neg]) hx0 hf hp
  have hj' : R.coroot' j (-l) = (m : ℤ) := hm
  rw [map_neg] at hj'
  omega

/-- The step from the product with a third representation. -/
theorem exists_hom_lowest {U V W : FDComod k H} [Simple U] [Simple V] [Simple W] {θ μ : X}
    {u : U} {v : V} {w : W} (hu : (F.weightRep U).IsSingular (μ + θ) u) (hu0 : u ≠ 0)
    (hv : (F.weightRep V).IsSingular μ v) (hv0 : v ≠ 0) (hw : (F.weightRep W).IsSingular θ w)
    (hw0 : w ≠ 0) {lU lV lW : X} (hl : lU = lV + lW) {z₀ : U} {x₀ : V} {y₀ : W}
    (hU : IsLowestLine P.torus b U lU z₀) (hV : IsLowestLine P.torus b V lV x₀)
    (hW : IsLowestLine P.torus b W lW y₀) :
    ∃ f : U ⟶ V.tensorObj W, FDComod.Hom.toLinearMap f z₀ = x₀ ⊗ₜ[k] y₀ := by
  obtain ⟨χ, ψ, x, y, z, f, -, hx0, hxw, hy0, hyw, hz0, hzw, hfz, hline, hmin⟩ :=
    F.exists_hom_tensor_lowest hu hu0 hv hv0 hw hw0
  obtain ⟨hx₀, hVline, hVlow⟩ := hV
  obtain ⟨hy₀, hWline, hWlow⟩ := hW
  obtain ⟨hz₀, hUline, -⟩ := hU
  have hne : ∀ {M : FDComod k H} {l : X} {a : M}, a ≠ 0 →
      FDComod.weightSpace P.torus M l = Submodule.span k {a} →
        FDComod.weightSpace P.torus M l ≠ ⊥ := fun ha hl => by
    rw [hl, ne_eq, Submodule.span_singleton_eq_bot]
    exact ha
  have hmem : x₀ ⊗ₜ[k] y₀ ∈ FDComod.weightSpace P.torus (V.tensorObj W) (lV + lW) :=
    ((F.weightRep_tensorObj V W).1 (lV + lW)).le (Base.WeightRep.tmul_mem_wt _ _
      (hVline.symm ▸ Submodule.mem_span_singleton_self x₀ : x₀ ∈ FDComod.weightSpace P.torus V lV)
      (hWline.symm ▸ Submodule.mem_span_singleton_self y₀ : y₀ ∈ FDComod.weightSpace P.torus W lW))
  have hxy : x₀ ⊗ₜ[k] y₀ ≠ (0 : V.carrier ⊗[k] W.carrier) := fun h => by
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hx₀
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hy₀
    exact mul_ne_zero hc hd
      (by simpa using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map c d) h)
  obtain ⟨rfl, rfl⟩ : χ = lV ∧ ψ = lW := by
    have h3 : lV + lW = χ + ψ ∨ R.toLinearMap (χ + ψ) b.flip.twoRho <
        R.toLinearMap (lV + lW) b.flip.twoRho :=
      or_iff_not_imp_left.2 (hmin _ ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hxy⟩))
    have h1 := or_iff_not_imp_left.2 (hVlow χ (hne hx0 hxw))
    have h2 := or_iff_not_imp_left.2 (hWlow ψ (hne hy0 hyw))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨h1, h2⟩
    all_goals
      exfalso
      rcases h3 with h3 | h3
      · have h4 := congrArg (fun p => R.toLinearMap p b.flip.twoRho) h3
        subst_vars
        simp only [map_add, LinearMap.add_apply] at h4
        omega
      · subst_vars
        simp only [map_add, LinearMap.add_apply] at h3
        omega
  subst hl
  have hc : FDComod.Hom.toLinearMap f z₀ ∈ Submodule.span k {x₀ ⊗ₜ[k] y₀} := by
    have hz₀' : z₀ ∈ Submodule.span k {z} :=
      hzw ▸ hUline.symm ▸ Submodule.mem_span_singleton_self z₀
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz₀'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hVline ▸ hxw.symm ▸ Submodule.mem_span_singleton_self x : x ∈ Submodule.span k {x₀})
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
      (hWline ▸ hyw.symm ▸ Submodule.mem_span_singleton_self y : y ∈ Submodule.span k {y₀})
    refine Submodule.mem_span_singleton.2 ⟨a * d * c, ?_⟩
    rw [map_smul, show FDComod.Hom.toLinearMap f z = x ⊗ₜ[k] y from hfz, ← hc, ← hd,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, smul_smul]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hc
  have ha0 : a ≠ 0 := by
    intro h
    have hz₀' : z ∈ Submodule.span k {z₀} :=
      hUline ▸ hzw.symm ▸ Submodule.mem_span_singleton_self z
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz₀'
    replace hfz : t • FDComod.Hom.toLinearMap f z₀ = x ⊗ₜ[k] y := (map_smul _ t z₀).symm.trans hfz
    rw [← ha, h, zero_smul, smul_zero] at hfz
    have hxy' : x ⊗ₜ[k] y = (0 : V.carrier ⊗[k] W.carrier) := (hfz.trans rfl).symm
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hx0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hy0
    exact mul_ne_zero hc hd
      (by simpa using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map c d) hxy')
  refine ⟨a⁻¹ • f, ?_⟩
  show a⁻¹ • FDComod.Hom.toLinearMap f z₀ = _
  rw [← ha, inv_smul_smul₀ ha0]

/-- **The lowest vectors of the irreducible representations of highest weights `μ q + n θ`.** -/
theorem exists_topFamily
    {Q : Type v} (μ : Q → X) (hμ : ∀ q, ∀ j ∈ b.support, 0 ≤ R.coroot' j (μ q))
    (hcover : ∀ x : X, ∃ q, μ q - x ∈ AddSubgroup.closure (R.root '' b.support))
    {θ : X} (hθ : ∀ j ∈ b.support, 0 ≤ R.coroot' j θ)
    (hθcl : θ ∈ AddSubgroup.closure (R.root '' b.support))
    (hθJ : ∀ J : Set ι, (∀ j ∈ b.support, R.coroot' j θ ≠ 0 → j ∈ J) →
      (∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J) →
      ∀ j ∈ b.support, j ∈ J) :
    ∃ (A : TopFamily.{u, v} P b) (e : A.Idx ≃ Q), ∀ q n,
      Simple (A.obj q n) ∧
      (∃ u : A.obj q n, (F.weightRep (A.obj q n)).IsSingular (μ (e q) + n • θ) u ∧ u ≠ 0) ∧
      IsLowestLine P.torus b (A.obj q n) (A.base q + n • A.ν) (A.vec q n) := by
  classical
  obtain ⟨g, hg⟩ := b.exists_list_neg_root_mem_closure
  set s := (g.map fun j : b.support => R.reflection (j : ι)).prod with hs
  have hsimp : ∀ l : X, (∀ j ∈ b.support, 0 ≤ R.coroot' j l) →
      ∃ (N : FDComod k H) (x : N), Simple N ∧
        (∃ u : N, (F.weightRep N).IsSingular l u ∧ u ≠ 0) ∧ IsLowestLine P.torus b N (s l) x := by
    intro l hl
    obtain ⟨N, hN, u, hu, hu0⟩ := TriangularFrame.exists_simple_of_dominant (F := F) hl
    obtain ⟨⟨x, -, hx0, hxw⟩, hlow⟩ :=
      ((TriangularFrame.simple_iff_isSimple (F := F)).1 hN).exists_lowest hg hu hu0
    exact ⟨N, x, hN, ⟨u, hu, hu0⟩, hx0, hxw, hlow⟩
  have hpos : ∀ q (n : ℕ), ∀ j ∈ b.support, 0 ≤ R.coroot' j (μ q + n • θ) := fun q n j hj => by
    rw [map_add, map_nsmul]
    exact add_nonneg (hμ q j hj) (nsmul_nonneg (hθ j hj) n)
  choose obj vec hS hsing hvec using fun q n => hsimp _ (hpos q n)
  obtain ⟨W, w, hW, ⟨uW, huW, huW0⟩, hw⟩ := hsimp θ hθ
  have hcl : ∀ (l : List b.support) (x : X),
      (l.map fun j : b.support => R.reflection (j : ι)).prod x - x ∈
        AddSubgroup.closure (R.root '' b.support) := by
    intro l x
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, R.reflection_apply, sub_right_comm]
      exact sub_mem ih (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ c.2)) _)
  have hrev : ∀ (l : List b.support) (x : X),
      (l.reverse.map fun j : b.support => R.reflection (j : ι)).prod
        ((l.map fun j : b.support => R.reflection (j : ι)).prod x) = x := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.prod_append, List.prod_nil, mul_one, LinearEquiv.mul_apply, R.reflection_same, ih]
  have hvec' : ∀ q (n : ℕ), IsLowestLine P.torus b (obj q n) (s (μ q) + n • s θ) (vec q n) :=
    fun q n => by
      rw [← map_nsmul, ← map_add]
      exact hvec q n
  refine ⟨{
    Idx := Q
    W := W
    ν := s θ
    w := w
    w_ne_zero := hw.1
    w_mem := hw.2.1 ▸ Submodule.mem_span_singleton_self w
    le_degree := fun χ hχ => by
      rcases eq_or_ne χ (s θ) with rfl | h
      · exact le_rfl
      · exact (hw.2.2 χ hχ h).le
    antidominant := fun j hj => IsLowestLine.coroot'_nonpos F hw hj
    reach := fun J hJ hclosed => hθJ J (fun j hj hjθ => by_contra fun hjJ => hjθ ?_) hclosed
    mem_closure := by simpa [hs] using add_mem (hcl g θ) hθcl
    base := fun q => s (μ q)
    exists_base := fun x => (hcover x).imp fun q hq => by
      rw [← sub_add_sub_cancel (s (μ q)) (μ q) x]
      exact add_mem (hcl g (μ q)) hq
    obj := obj
    vec := vec
    vec_mem := fun q n => (hvec' q n).2.1 ▸ Submodule.mem_span_singleton_self _
    vec_ne_zero := fun q => (hvec q 0).1
    exists_step := fun q n => ?_ }, Equiv.refl Q, fun q n => ⟨hS q n, hsing q n, hvec' q n⟩⟩
  · have h := coroot'_prod_reflection_eq_zero hclosed g.reverse (x := s θ)
      (fun i hi hiJ => not_not.1 fun h => hiJ (hJ i hi h)) j hj hjJ
    rwa [hs, hrev] at h
  · obtain ⟨u, hu, hu0⟩ := hsing q n
    obtain ⟨u', hu', hu'0⟩ := hsing q (n + 1)
    have := hS q n
    have := hS q (n + 1)
    rw [succ_nsmul, ← add_assoc] at hu'
    exact exists_hom_lowest F hu' hu'0 hu hu0 huW huW0
      (by rw [succ_nsmul, ← add_assoc]) (hvec' q (n + 1)) (hvec' q n) hw

end SatakeTheory

end
