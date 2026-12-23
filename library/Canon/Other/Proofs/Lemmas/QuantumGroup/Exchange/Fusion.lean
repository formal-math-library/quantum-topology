import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.LeadingCoefficient

/-!
# Composing leading coefficients

For `L` of highest weight `l`, a singular vector of weight `l + μ` in `L ⊗ U` gives a morphism
from the simple representation `L'` of highest weight `l + μ`, and with it a singular vector of
`L' ⊗ U'` gives one of `L ⊗ (U ⊗ U')`. The map of the two leading coefficients to the leading
coefficient of the composite is bijective on `U ⊗ U'`, compatible with the associativity of the
tensor product.

## Main definitions

* `Canon.WeightRepresentation.IsFusible`: the weights are big enough to compose.
* `Canon.WeightRepresentation.IsFusion`: the map of the leading coefficients of composites.
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel

/-- The counit kills the elements of nonzero degree. -/
theorem counit_eq_zero_of_mem {η : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q η)
    (hη : η ≠ 0) : Pos.counit D q y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    cases w with
    | nil => simp at hη
    | cons i w => simp
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- Morphisms preserve singular vectors. -/
theorem map_singular {V W : WeightRepresentation D.weightLattice q} (f : V ⟶ W) {ν : I → ℤ}
    {x : V.space} (hx : x ∈ singular V ν) : f.toLinearMap x ∈ singular W ν := by
  rw [mem_singular] at hx ⊢
  exact ⟨f.map_mem ν x hx.1, fun i => by rw [← f.comm_E, hx.2, map_zero]⟩

/-- `l` is big enough to compose singular vectors through `U` and then `U'`. -/
structure IsFusible (U U' : WeightRepresentation D.weightLattice q) (l : I → ℤ) : Prop where
  isBig_fst : IsBig U l
  isDominant : ∀ μ, U.weightSpace μ ≠ ⊥ → D.weightLattice.IsDominant (l + μ)
  isBig_snd : ∀ μ, U.weightSpace μ ≠ ⊥ → IsBig U' (l + μ)

/-- Every weight above some bound is big enough to compose through `U` and then `U'`. -/
theorem exists_isFusible (hD : D.IsFiniteType) (U U' : WeightRepresentation D.weightLattice q) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ l : I → ℤ, (∀ i, N ≤ l i) → IsFusible U U' l := by
  classical
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨N, hN, hU⟩ := exists_isBig hD U
  obtain ⟨N', hN', hU'⟩ := exists_isBig hD U'
  obtain ⟨s, hs⟩ := U.exists_weights
  let b : ℕ := s.sup fun μ => ∑ i, (μ i).natAbs
  have hb : ∀ μ, U.weightSpace μ ≠ ⊥ → ∀ i, -(b : ℤ) ≤ μ i := fun μ hμ i => by
    have h₁ : (μ i).natAbs ≤ ∑ j, (μ j).natAbs :=
      Finset.single_le_sum (f := fun j => (μ j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h₂ : ∑ j, (μ j).natAbs ≤ b :=
      Finset.le_sup (f := fun μ : I → ℤ => ∑ i, (μ i).natAbs)
        (by_contra fun h => hμ (hs _ h))
    omega
  refine ⟨max N (N' + b), by omega, fun l hl => ⟨hU l fun i => by have := hl i; omega,
    fun μ hμ i => ?_, fun μ hμ => hU' _ fun i => ?_⟩⟩ <;>
  · have := hl i; have := hb μ hμ i
    simp only [CartanDatum.weightLattice, Pi.add_apply, LinearMap.proj_apply]
    omega

variable {L U U' : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k}

variable (L U U') in
/-- `J` sends the tensor product of the leading coefficient of a singular vector, given as a
morphism `L' ⟶ L ⊗ U`, and that of one in `L' ⊗ U'` to the leading coefficient of their
composite. -/
def IsFusion (l : I → ℤ) (φ : L.space →ₗ[k] k)
    (J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space) : Prop :=
  ∀ (μ ν : I → ℤ) (L' : WeightRepresentation D.weightLattice q) (v' : L'.space)
    (φ' : L'.space →ₗ[k] k), U.weightSpace μ ≠ ⊥ → IsHighest L' (l + μ) v' φ' →
    ∀ (f : L' ⟶ L.tensor U) (s : L'.space ⊗[k] U'.space),
      s ∈ singular (L'.tensor U') (l + μ + ν) →
      J (slice U φ (f.toLinearMap v') ⊗ₜ slice U' φ' s) =
        (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space s

/-- The composite of two singular vectors, and its leading coefficient. -/
theorem slice_composite {L' : WeightRepresentation D.weightLattice q} (f : L' ⟶ L.tensor U)
    (s : L'.space ⊗[k] U'.space) :
    slice (U.tensor U') φ ((tensorHom f (𝟙 U') ≫ (associator L U U').hom).toLinearMap s) =
      (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space s :=
  LinearMap.congr_fun
    (f := slice (U.tensor U') φ ∘ₗ (tensorHom f (𝟙 U') ≫ (associator L U U').hom).toLinearMap)
    (g := (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space)
    (TensorProduct.ext' fun a b => by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, comp_toLinearMap]
      change slice (U.tensor U') φ
        (TensorProduct.assoc k L.space U.space U'.space (f.toLinearMap a ⊗ₜ b)) = _
      generalize f.toLinearMap a = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [slice, TensorProduct.smul_tmul']
      | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]) s

namespace IsHighest

variable (h : IsHighest L l v φ)

include h

/-- The action of an element of the half on the highest weight vector. -/
theorem raise_top (y : Pos D q) : L.raise y v = Pos.counit D q y • v := by
  induction y using Pos.induction with
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | theta i => simp [raise_theta, h.E_eq_zero]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul,
      mul_comm]
  | add a b ha hb => simp [ha, hb, add_smul]

/-- The highest weight space is the line of `v`. -/
theorem eq_smul_top (hD : D.IsFiniteType) {x : L.space} (hx : x ∈ L.weightSpace l) :
    x = φ x • v := by
  refine sub_eq_zero.1 (h.separating _ fun y => ?_)
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun η _ => ?_
  have hη := Pos.degreeProj_mem η y
  rcases eq_or_ne η 0 with rfl | hne
  · rw [Pos.degreePart_zero, Submodule.mem_span_singleton] at hη
    obtain ⟨c, hc⟩ := hη
    rw [← hc]
    simp [h.apply_self]
  · refine h.apply_raise_of_ne hη (fun e => hne (hD.rootHom_injective ?_))
      (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ h.mem))
    rw [map_zero]
    linear_combination (norm := module) e

/-- A functional which kills every other weight is a multiple of the functional of the highest
weight. -/
theorem eq_smul_apply (hD : D.IsFiniteType) {χ : L.space →ₗ[k] k}
    (hχ : ∀ μ', μ' ≠ l → ∀ x ∈ L.weightSpace μ', χ x = 0) : χ = χ v • φ :=
  L.ext_weight fun μ' x hx => by
    rcases eq_or_ne μ' l with rfl | hne
    · rw [LinearMap.smul_apply]
      conv_lhs => rw [h.eq_smul_top hD hx]
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    · simp [hχ _ hne x hx, h.apply_of_ne _ hne x hx]

omit h in
/-- The contraction of a singular vector along one weight of the second factor. -/
theorem slice_weightProj {s : L.space ⊗[k] U.space} (hs : ∀ i, L.tensorE U i s = 0) (ρ : I → ℤ)
    (y : Pos D q) : slice U (φ ∘ₗ L.raise y) ((U.weightProj ρ).lTensor L.space s) =
      U.weightProj ρ ((descend U y).unop (slice U φ s)) := by
  rw [slice_lTensor, slice_raise_of_singular φ hs]

/-- A singular vector lives on the weights above that of its leading coefficient. -/
theorem lTensor_weightProj_eq_zero {s : L.space ⊗[k] U.space}
    (hs : ∀ i, L.tensorE U i s = 0) {ν ρ : I → ℤ} (hν : slice U φ s ∈ U.weightSpace ν)
    (hρ : ∀ η, 0 ≤ η → ρ ≠ ν + D.weightLattice.rootHom η) :
    (U.weightProj ρ).lTensor L.space s = 0 := by
  refine h.eq_zero_of_slice fun y => ?_
  rw [slice_weightProj hs]
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT, map_sum, Finset.unop_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : 0 ≤ η
  · exact U.weightProj_ne (hρ η hη).symm (descend_mem (Pos.degreeProj_mem η y) hν)
  · have := Pos.degreeProj_mem η y
    rw [Pos.degreePart_eq_bot hη, Submodule.mem_bot] at this
    simp [this]

/-- The part of a singular vector on the weight of its leading coefficient. -/
theorem lTensor_weightProj_self (hD : D.IsFiniteType) {s : L.space ⊗[k] U.space}
    (hs : ∀ i, L.tensorE U i s = 0) {ν : I → ℤ} (hν : slice U φ s ∈ U.weightSpace ν) :
    (U.weightProj ν).lTensor L.space s = v ⊗ₜ slice U φ s := by
  refine sub_eq_zero.1 (h.eq_zero_of_slice fun y => ?_)
  rw [map_sub, slice_weightProj hs, slice_tmul, LinearMap.comp_apply, h.raise_top, map_smul,
    h.apply_self, smul_eq_mul, mul_one, sub_eq_zero]
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT, map_sum, Finset.unop_sum, LinearMap.sum_apply, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hη := Pos.degreeProj_mem η y
  rcases eq_or_ne η 0 with rfl | hne
  · rw [Pos.degreePart_zero, Submodule.mem_span_singleton] at hη
    obtain ⟨c, hc⟩ := hη
    rw [← hc]
    simp [U.weightProj_self hν]
  · have hc : Pos.counit D q (Pos.degreeProj D q η y) = 0 := counit_eq_zero_of_mem hη hne
    rw [hc, zero_smul]
    refine U.weightProj_ne (fun e => hne (hD.rootHom_injective ?_)) (descend_mem hη hν)
    rw [map_zero]
    linear_combination (norm := module) e

/-- Morphisms into `L ⊗ U` from a simple representation and their leading coefficients. -/
theorem bijective_lead (hD : D.IsFiniteType) (hU : IsBig U l) {μ : I → ℤ}
    {L' : WeightRepresentation D.weightLattice q} {v' : L'.space} {φ' : L'.space →ₗ[k] k}
    (h' : IsHighest L' (l + μ) v' φ') :
    Function.Injective (fun f : L' ⟶ L.tensor U => slice U φ (f.toLinearMap v')) ∧
      ∀ u ∈ U.weightSpace μ, ∃ f : L' ⟶ L.tensor U, slice U φ (f.toLinearMap v') = u := by
  refine ⟨fun f g e => h'.hom_ext _ f g ?_, fun u hu => ?_⟩
  · exact h.eq_of_lead (fun i => ((f.comm_E i v').symm).trans (by rw [h'.E_eq_zero, map_zero]))
      (fun i => ((g.comm_E i v').symm).trans (by rw [h'.E_eq_zero, map_zero])) e
  · obtain ⟨x, hx, e⟩ := h.exists_singular hD hU hu
    obtain ⟨f, hf⟩ := h'.desc (L.tensor U) x (mem_singular.1 hx).1 (mem_singular.1 hx).2
    exact ⟨f, by rw [hf, e]⟩

variable (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hl : IsFusible U U' l)

include hD hq hl

/-- Two leading coefficients of given weights are composed linearly. -/
theorem exists_isFusion : ∃ J, IsFusion L U U' l φ J := by
  classical
  choose Ls vs φs hs using fun (μ : I → ℤ) (hμ : U.weightSpace μ ≠ ⊥) =>
    exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
  let P : ∀ μ (hμ : U.weightSpace μ ≠ ⊥), U'.space →ₗ[k] (Ls μ hμ).space ⊗[k] U'.space :=
    fun μ hμ => U'.weightLift fun ν =>
      (singular ((Ls μ hμ).tensor U') (l + μ + ν)).subtype ∘ₗ
        ((hs μ hμ).singularEquiv hD (hl.isBig_snd μ hμ) ν).symm.toLinearMap
  let ev : ∀ μ (hμ : U.weightSpace μ ≠ ⊥), ((Ls μ hμ) ⟶ L.tensor U) →ₗ[k] U.weightSpace μ :=
    fun μ hμ =>
    { toFun f := ⟨slice U φ (f.toLinearMap (vs μ hμ)),
        h.lead_mem (f.map_mem _ _ (hs μ hμ).mem)⟩
      map_add' f g := Subtype.ext (by simp)
      map_smul' r f := Subtype.ext (by simp) }
  have hev : ∀ μ hμ, Function.Bijective (ev μ hμ) := fun μ hμ =>
    ⟨fun f g e => (h.bijective_lead hD hl.isBig_fst (hs μ hμ)).1 (congrArg Subtype.val e),
      fun u => by
        obtain ⟨f, hf⟩ := (h.bijective_lead hD hl.isBig_fst (hs μ hμ)).2 u u.2
        exact ⟨f, Subtype.ext hf⟩⟩
  let Q : ∀ μ (hμ : U.weightSpace μ ≠ ⊥),
      ((Ls μ hμ) ⟶ L.tensor U) →ₗ[k] U'.space →ₗ[k] U.space ⊗[k] U'.space := fun μ hμ =>
    { toFun f := (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space ∘ₗ P μ hμ
      map_add' f g := by simp [LinearMap.comp_add, LinearMap.add_comp]
      map_smul' r f := by simp [LinearMap.comp_smul, LinearMap.smul_comp] }
  let J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space :=
    TensorProduct.lift (U.weightLift fun μ => if hμ : U.weightSpace μ = ⊥ then 0 else
      Q μ hμ ∘ₗ (LinearEquiv.ofBijective _ (hev μ hμ)).symm.toLinearMap)
  refine ⟨J, fun μ ν L' v' φ' hμ h' f s hsing => ?_⟩
  obtain ⟨p, hp⟩ := h'.desc (Ls μ hμ) (vs μ hμ) (hs μ hμ).mem (hs μ hμ).E_eq_zero
  set u := slice U φ (f.toLinearMap v')
  have hu : u ∈ U.weightSpace μ := h.lead_mem (f.map_mem _ _ h'.mem)
  have hu' : slice U' φ' s ∈ U'.weightSpace ν := h'.lead_mem (mem_singular.1 hsing).1
  set g := (LinearEquiv.ofBijective _ (hev μ hμ)).symm ⟨u, hu⟩
  have hg : slice U φ (g.toLinearMap (vs μ hμ)) = u :=
    congrArg Subtype.val ((LinearEquiv.ofBijective _ (hev μ hμ)).apply_symm_apply ⟨u, hu⟩)
  have hfg : f = p ≫ g := (h.bijective_lead hD hl.isBig_fst h').1 (by
    simp only [comp_toLinearMap, LinearMap.comp_apply, hp, hg]; rfl)
  have hφp : (φs μ hμ) ∘ₗ p.toLinearMap = φ' := by
    refine (h'.eq_smul_apply hD fun ρ hρ x hx => ?_).trans ?_
    · exact (hs μ hμ).apply_of_ne ρ hρ _ (p.map_mem ρ x hx)
    · rw [LinearMap.comp_apply, hp, (hs μ hμ).apply_self, one_smul]
  have hPs : P μ hμ (slice U' φ' s) = p.toLinearMap.rTensor U'.space s := by
    rw [U'.weightLift_apply _ hu']
    refine (hs μ hμ).eq_of_lead (fun i => ?_) (fun i => ?_) ?_
    · exact (mem_singular.1
        (((hs μ hμ).singularEquiv hD (hl.isBig_snd μ hμ) ν).symm ⟨_, hu'⟩).2).2 i
    · exact (mem_singular.1 (map_singular (tensorHom p (𝟙 U')) hsing)).2 i
    · refine (congrArg Subtype.val (((hs μ hμ).singularEquiv hD (hl.isBig_snd μ hμ)
        ν).apply_symm_apply
        ⟨slice U' φ' s, hu'⟩)).trans ?_
      change slice U' φ' s = _
      conv_lhs => rw [← hφp]
      simp only [slice, LinearMap.rTensor_comp, LinearMap.comp_apply]
  simp only [J, TensorProduct.lift.tmul, U.weightLift_apply _ hu, dif_neg hμ,
    LinearMap.comp_apply, Q, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe]
  change (slice U φ ∘ₗ g.toLinearMap).rTensor U'.space (P μ hμ (slice U' φ' s)) = _
  rw [hPs, hfg, comp_toLinearMap, ← LinearMap.comp_assoc]
  exact (LinearMap.rTensor_comp_apply ..).symm

omit hD hq hl in
/-- Composites of given leading coefficients have the weight of their sum. -/
theorem IsFusion.slice_mem {L' : WeightRepresentation D.weightLattice q} {v' : L'.space}
    {φ' : L'.space →ₗ[k] k} {μ ν : I → ℤ} (_ : IsHighest L' (l + μ) v' φ')
    (f : L' ⟶ L.tensor U) {s : L'.space ⊗[k] U'.space}
    (hs : s ∈ singular (L'.tensor U') (l + μ + ν)) :
    (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space s ∈ (U.tensor U').weightSpace (μ + ν) := by
  rw [← slice_composite f s]
  refine h.lead_mem ?_
  rw [← add_assoc]
  exact (mem_singular.1 (map_singular (tensorHom f (𝟙 U') ≫ (associator L U U').hom) hs)).1

/-- A fusion map preserves weights. -/
theorem IsFusion.map_mem {J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space}
    (hJ : IsFusion L U U' l φ J) {τ : I → ℤ} :
    ∀ z ∈ U.tensorWeightSpace U' τ, J z ∈ U.tensorWeightSpace U' τ :=
  U.tensorWeightSpace_le U' (N := (U.tensorWeightSpace U' τ).comap J) fun μ ν e a ha b hb => by
    subst e
    rw [Submodule.mem_comap]
    by_cases hμ : U.weightSpace μ = ⊥
    · rw [hμ, Submodule.mem_bot] at ha
      simp [ha]
    obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
    obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 a ha
    obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd μ hμ) hb
    rw [hJ μ ν L' v' φ' hμ h' f s hs]
    exact IsFusion.slice_mem h h' f hs

/-- The components of a fusion map in the second factor are triangular with identities on the
diagonal. -/
theorem IsFusion.lTensor_weightProj {J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space}
    (hJ : IsFusion L U U' l φ J) (ν ρ : I → ℤ) {u : U.space} {u' : U'.space}
    (hu' : u' ∈ U'.weightSpace ν) :
    (ρ = ν → (U'.weightProj ρ).lTensor U.space (J (u ⊗ₜ u')) = u ⊗ₜ u') ∧
      ((∀ η, 0 ≤ η → ρ ≠ ν + D.weightLattice.rootHom η) →
        (U'.weightProj ρ).lTensor U.space (J (u ⊗ₜ u')) = 0) := by
  have key : ∀ μ, ∀ a ∈ U.weightSpace μ,
      (ρ = ν → (U'.weightProj ρ).lTensor U.space (J (a ⊗ₜ u')) = a ⊗ₜ u') ∧
      ((∀ η, 0 ≤ η → ρ ≠ ν + D.weightLattice.rootHom η) →
        (U'.weightProj ρ).lTensor U.space (J (a ⊗ₜ u')) = 0) := fun μ a ha => by
    by_cases hμ : U.weightSpace μ = ⊥
    · rw [hμ, Submodule.mem_bot] at ha
      simp [ha]
    obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
    obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 a ha
    obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd μ hμ) hu'
    rw [hJ μ ν L' v' φ' hμ h' f s hs]
    have hc : (U'.weightProj ρ).lTensor U.space ((slice U φ ∘ₗ f.toLinearMap).rTensor U'.space s) =
        (slice U φ ∘ₗ f.toLinearMap).rTensor U'.space ((U'.weightProj ρ).lTensor L'.space s) := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor]
    rw [hc]
    constructor
    · rintro rfl
      rw [h'.lTensor_weightProj_self hD (mem_singular.1 hs).2 hu', LinearMap.rTensor_tmul]
      rfl
    · intro hρ
      rw [h'.lTensor_weightProj_eq_zero (mem_singular.1 hs).2 hu' hρ, map_zero]
  constructor
  · intro e
    exact LinearMap.congr_fun (f := (U'.weightProj ρ).lTensor U.space ∘ₗ J ∘ₗ
      (TensorProduct.mk k U.space U'.space).flip u')
      (g := (TensorProduct.mk k U.space U'.space).flip u')
      (U.ext_weight fun μ a ha => (key μ a ha).1 e) u
  · intro e
    exact LinearMap.congr_fun (f := (U'.weightProj ρ).lTensor U.space ∘ₗ J ∘ₗ
      (TensorProduct.mk k U.space U'.space).flip u') (g := 0)
      (U.ext_weight fun μ a ha => (key μ a ha).2 e) u

/-- A fusion map is bijective. -/
theorem IsFusion.bijective {J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space}
    (hJ : IsFusion L U U' l φ J) : Function.Bijective J := by
  classical
  have := hD.1
  cases nonempty_fintype I
  suffices hinj : Function.Injective J from ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine (injective_iff_map_eq_zero J).2 fun z hz => by_contra fun hz0 => ?_
  obtain ⟨t, ht⟩ := U'.exists_weights
  let P : (I → ℤ) → U.space ⊗[k] U'.space := fun ν => (U'.weightProj ν).lTensor U.space z
  have hsum : ∑ ν ∈ t, P ν = z := by
    have := LinearMap.congr_fun (congrArg (LinearMap.lTensor U.space) (U'.sum_weightProj ht)) z
    simpa [P, ← LinearMap.coe_lTensorHom, Module.End.one_eq_id] using this
  obtain ⟨ν₀, hν₀t, hν₀⟩ : ∃ ν ∈ t, P ν ≠ 0 := by
    by_contra! h'
    exact hz0 (by rw [← hsum, Finset.sum_eq_zero h'])
  let T : Set (I →₀ ℤ) :=
    {η | ν₀ - D.weightLattice.rootHom η ∈ t ∧ P (ν₀ - D.weightLattice.rootHom η) ≠ 0}
  have hfin : T.Finite :=
    (t.finite_toSet.preimage (f := fun η => ν₀ - D.weightLattice.rootHom η)
      ((sub_right_injective.comp hD.rootHom_injective).injOn)).subset fun η hη => hη.1
  obtain ⟨η₀, hη₀, hmax⟩ := Set.Finite.exists_maximalFor (fun η : I →₀ ℤ => ∑ i, η i) T hfin
    ⟨0, by simpa [T] using And.intro hν₀t hν₀⟩
  set ν := ν₀ - D.weightLattice.rootHom η₀
  refine hη₀.2 ?_
  have hJP : ∀ ν', (U'.weightProj ν).lTensor U.space (J (P ν')) =
      if ν' = ν then P ν' else if ∃ η, 0 ≤ η ∧ ν = ν' + D.weightLattice.rootHom η
        then (U'.weightProj ν).lTensor U.space (J (P ν')) else 0 := fun ν' => by
    split_ifs with h₁ h₂
    · subst h₁
      exact LinearMap.congr_fun
        (f := (U'.weightProj ν).lTensor U.space ∘ₗ J ∘ₗ (U'.weightProj ν).lTensor U.space)
        (g := (U'.weightProj ν).lTensor U.space)
        (TensorProduct.ext' fun a b =>
          (IsFusion.lTensor_weightProj h hD hq hl hJ ν ν (U'.weightProj_mem ν b)).1 rfl) z
    · rfl
    · exact LinearMap.congr_fun
        (f := (U'.weightProj ν).lTensor U.space ∘ₗ J ∘ₗ (U'.weightProj ν').lTensor U.space)
        (g := 0)
        (TensorProduct.ext' fun a b =>
          (IsFusion.lTensor_weightProj h hD hq hl hJ ν' ν (U'.weightProj_mem ν' b)).2
            fun η hη e => h₂ ⟨η, hη, e⟩) z
  have := congrArg ((U'.weightProj ν).lTensor U.space) (congrArg J hsum)
  rw [hz, map_zero, map_sum, map_sum, Finset.sum_eq_single ν] at this
  · rwa [hJP, if_pos rfl] at this
  · intro ν' hν' hne
    rw [hJP, if_neg hne]
    split_ifs with h₂
    · obtain ⟨η, hη, e⟩ := h₂
      by_cases h0 : P ν' = 0
      · simp [h0]
      have e' : ν' = ν₀ - D.weightLattice.rootHom (η₀ + η) := by
        rw [map_add]
        linear_combination (norm := module) -e
      have hle : ∑ i, (η₀ + η) i ≤ ∑ i, η₀ i := hmax (j := η₀ + η) (by
        simp only [T, Set.mem_ofPred_eq]; exact ⟨e' ▸ hν', e' ▸ h0⟩) (by
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hη i
        omega)
      have hzero : η = 0 := Finsupp.ext fun i => by
        simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hle
        have hi : η i ≤ ∑ j, η j :=
          Finset.single_le_sum (f := fun j => η j) (fun j _ => hη j) (Finset.mem_univ i)
        have := hη i
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        omega
      exact absurd (by rw [e, hzero, map_zero, add_zero]) hne
    · rfl
  · intro h'
    exact absurd hη₀.1 h'

end IsHighest

end WeightRepresentation

end Canon
