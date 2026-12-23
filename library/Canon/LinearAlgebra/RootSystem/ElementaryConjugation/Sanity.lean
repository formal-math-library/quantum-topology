import Canon.LinearAlgebra.RootSystem.ElementaryConjugation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

open Set

/-- A chamber is at distance `0` from itself (the gallery of length `0`). -/
theorem HyperplaneArrangement.chamberDist_self_of_isChamber {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] (𝓐 : HyperplaneArrangement V) {C : Set V} (hC : 𝓐.IsChamber C) :
    𝓐.chamberDist C C = 0 := by
  refine le_antisymm ?_ zero_le
  unfold HyperplaneArrangement.chamberDist
  exact (iInf₂_le (⟨0, fun _ => C, fun _ => hC, fun k => k.elim0⟩ : 𝓐.Gallery)
    ⟨rfl, rfl⟩).trans_eq Nat.cast_zero

/-- `x₁ ⋯ xₙ = w₀⁻¹ wₙ` for `xᵢ = w_{i-1}⁻¹ wᵢ`. -/
theorem List.prod_ofFn_inv_mul_succ {G : Type*} [Group G] (n : ℕ) (f : Fin (n + 1) → G) :
    (List.ofFn fun k : Fin n => (f k.castSucc)⁻¹ * f k.succ).prod = (f 0)⁻¹ * f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k => f k.castSucc)
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_castSucc] at ih' ⊢
    rw [ih']
    simp [mul_assoc]

namespace RootPairing

namespace Base

section Conjugation
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

omit [CharZero R] in
/-- `-(-α) = α` on indices. -/
theorem reflectionPerm_neg_self (j : ι) :
    P.reflectionPerm (P.reflectionPerm j j) (P.reflectionPerm j j) = j :=
  P.root.injective (by rw [root_reflectionPerm, reflection_apply_self, root_reflectionPerm,
    reflection_apply_self, neg_neg])

omit [CharZero R] in
/-- `Ω ⊆ Σ_Ω`. -/
theorem mem_rootSubsystem_of_mem {Ω : Set ι} {i : ι} (hi : i ∈ Ω) : i ∈ P.rootSubsystem Ω :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The conjugate of `Θ ⊆ Ω ⊆ Δ` in `Ω` consists of positive roots of `Σ_Ω`.
Catalogue: nt-def-conjugate-of-a-subset-of-simple-roots. -/
theorem conjugateIn_subset {Ω Θ : Set ι} (hΩ : Ω ⊆ b.support) (hΘ : Θ ⊆ Ω) :
    b.conjugateIn Ω Θ ⊆ {j | j ∈ P.rootSubsystem Ω ∧ b.IsPos j} := by
  rintro j ⟨w, hw, i, hi, hwi⟩
  have hmem : P.weylGroupToPerm w i ∈ P.negRootSet {k | k ∈ P.rootSubsystem Ω ∧ b.IsPos k} := by
    rw [← hw.2]
    exact mem_image_of_mem _ ⟨mem_rootSubsystem_of_mem (hΘ hi),
      isPos_of_mem_support (b := b) (hΩ (hΘ hi))⟩
  rw [hwi] at hmem
  simpa [negRootSet, reflectionPerm_neg_self] using hmem

/-- In type `A₁` (`Σ = {α, -α}`, `Δ = {α}`) the positive roots are `{α}`. -/
theorem pos_eq_singleton_of_A1 (i : ι) (hA1 : ∀ j, j = i ∨ j = P.reflectionPerm i i)
    (hb : (b.support : Set ι) = {i}) :
    {k | k ∈ P.rootSubsystem b.support ∧ b.IsPos k} = {i} := by
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; exact mem_singleton i
  ext k
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨-, hk⟩
    rcases hA1 k with rfl | rfl
    · rfl
    · exact absurd (isPos_of_mem_support hi) ((IsPos.neg_iff_not b i).mp hk)
  · rintro rfl
    exact ⟨mem_rootSubsystem_of_mem hi, isPos_of_mem_support hi⟩

/-- In type `A₁`, `s_α` is the longest element of `W = W_Δ`. -/
theorem isParabolicLongestElement_ofIdx_of_A1 (i : ι)
    (hA1 : ∀ j, j = i ∨ j = P.reflectionPerm i i) (hb : (b.support : Set ι) = {i}) :
    b.IsParabolicLongestElement (P.rootSubsystem b.support) (weylGroup.ofIdx P i) := by
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; exact mem_singleton i
  refine ⟨Subgroup.subset_closure ⟨i, mem_rootSubsystem_of_mem hi, rfl⟩, ?_⟩
  have hperm : P.weylGroupToPerm (weylGroup.ofIdx P i) i = P.reflectionPerm i i := rfl
  rw [pos_eq_singleton_of_A1 b i hA1 hb, image_singleton, hperm]
  ext k
  simp only [negRootSet, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro rfl
    exact reflectionPerm_neg_self i
  · intro hk
    rcases hA1 k with rfl | rfl
    · have h1 := isPos_of_mem_support (b := b) hi
      have h2 := (IsPos.neg_iff_not b k).mp
        (show b.IsPos (P.reflectionPerm k k) by rw [hk]; exact h1)
      exact absurd h1 h2
    · rfl

/-- In type `A₁`, `Δ̄ = Δ` (`w₀ = w_ℓ w_{ℓ,Δ} = 1`).
Catalogue: nt-def-conjugate-of-a-subset-of-simple-roots. -/
theorem conjugateIn_support_of_A1 (i : ι) (hA1 : ∀ j, j = i ∨ j = P.reflectionPerm i i)
    (hb : (b.support : Set ι) = {i}) : b.conjugateIn b.support b.support = b.support := by
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; exact mem_singleton i
  ext j
  constructor
  · intro hj
    have hj' := b.conjugateIn_subset subset_rfl subset_rfl hj
    rcases hA1 j with rfl | rfl
    · exact hi
    · exact absurd (isPos_of_mem_support hi) ((IsPos.neg_iff_not b i).mp hj'.2)
  · intro hj
    have hji : j = i := by rw [hb] at hj; exact hj
    rw [hji]
    exact ⟨_, b.isParabolicLongestElement_ofIdx_of_A1 i hA1 hb, i, hi, rfl⟩

/-- `Ω` is not maximal proper in itself: there is no elementary conjugation of `Ω` in `Ω`.
Catalogue: nt-def-elementary-conjugation. -/
theorem not_isElementaryConjugation_self (Ω : Set ι) (x : P.weylGroup) :
    ¬ b.IsElementaryConjugation Ω Ω x := by
  rintro ⟨-, ⟨a, ha, h⟩, -⟩
  have : a ∈ Ω \ {a} := by rw [← h]; exact ha
  exact this.2 (mem_singleton a)

/-- In type `A₁`, `s_α = w_{ℓ,Δ} w_{ℓ,∅}` is the elementary conjugation of `∅ ⊂ Δ`.
Catalogue: nt-def-elementary-conjugation. -/
theorem isElementaryConjugation_of_A1 (i : ι) (hA1 : ∀ j, j = i ∨ j = P.reflectionPerm i i)
    (hb : (b.support : Set ι) = {i}) :
    b.IsElementaryConjugation ∅ b.support (weylGroup.ofIdx P i) := by
  have hi : i ∈ b.support := by rw [← Finset.mem_coe, hb]; exact mem_singleton i
  refine ⟨subset_rfl, ⟨i, hi, by rw [hb, sdiff_self]⟩, weylGroup.ofIdx P i, 1,
    b.isParabolicLongestElement_ofIdx_of_A1 i hA1 hb, ⟨one_mem _, ?_⟩, (mul_one _).symm⟩
  have h0 : {k | k ∈ P.rootSubsystem (∅ : Set ι) ∧ b.IsPos k} = ∅ := by
    ext k
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hk
    exact absurd hk (by simp [rootSubsystem, P.ne_zero k])
  rw [h0, image_empty]
  ext k
  simp [negRootSet]

end Conjugation

section Chamber
variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- A combination of the roots of `Θ` vanishes on `𝔞_Θ`. -/
theorem toLinearMap_eq_zero_of_mem_span {Θ : Set ι} {x : N} (hx : x ∈ P.rootVanishingSubspace Θ)
    {m : M} (hm : m ∈ Submodule.span ℝ (P.root '' Θ)) : P.toLinearMap m x = 0 := by
  have hle : Submodule.span ℝ (P.root '' Θ) ≤ LinearMap.ker (P.toLinearMap.flip x) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    simp only [rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    simpa using hx k hk
  simpa using hle hm

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- Every root is a combination of the simple roots. -/
theorem root_mem_span_support (i : ι) :
    P.root i ∈ Submodule.span ℝ (P.root '' (b.support : Set ι)) := by
  have hle : AddSubmonoid.closure (P.root '' (b.support : Set ι)) ≤
      (Submodule.span ℝ (P.root '' (b.support : Set ι))).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr Submodule.subset_span
  rcases b.root_mem_or_neg_mem i with h | h
  · exact hle h
  · simpa using (Submodule.span ℝ (P.root '' (b.support : Set ι))).neg_mem (hle h)

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- `α(w⁻¹ x) = (w α)(x)`. -/
theorem toLinearMap_root_coweightEquiv (w : P.weylGroup) (i : ι) (x : N) :
    P.toLinearMap (P.root i) (Equiv.coweightEquiv P P w.1 x) =
      P.toLinearMap (P.root (P.weylGroupToPerm w i)) x := by
  have h := LinearMap.congr_fun (Hom.weight_coweight_transpose_apply P P x w.1.toHom) (P.root i)
  rw [LinearMap.dualMap_apply, Hom.root_weightMap_apply] at h
  exact h.symm

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- On `C_Θ`, a sum of simple roots is `≥ 0`, and `0` only on the span of `Θ`. -/
theorem nonneg_of_mem_closure {Θ : Set ι} {x : N} (hx : x ∈ b.fundamentalChamber Θ) {m : M}
    (hm : m ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) :
    0 ≤ P.toLinearMap m x ∧ (P.toLinearMap m x = 0 → m ∈ Submodule.span ℝ (P.root '' Θ)) := by
  induction hm using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨j, hj, rfl⟩ := hm
    by_cases hjΘ : j ∈ Θ
    · have h0 : P.toLinearMap (P.root j) x = 0 :=
        toLinearMap_eq_zero_of_mem_span hx.1 (Submodule.subset_span ⟨j, hjΘ, rfl⟩)
      exact ⟨h0.ge, fun _ => Submodule.subset_span ⟨j, hjΘ, rfl⟩⟩
    · have := hx.2 j hj hjΘ
      exact ⟨this.le, fun h => absurd h this.ne'⟩
  | zero => simp
  | add m₁ m₂ _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨add_nonneg h₁.1 h₂.1, fun h => add_mem (h₁.2 (by linarith [h₁.1, h₂.1]))
      (h₂.2 (by linarith [h₁.1, h₂.1]))⟩

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- Roots outside `Σ_Θ` do not vanish on `C_Θ`. -/
theorem toLinearMap_root_ne_zero {Θ : Set ι} {x : N} (hx : x ∈ b.fundamentalChamber Θ) {i : ι}
    (hi : i ∉ P.rootSubsystem Θ) : P.toLinearMap (P.root i) x ≠ 0 := by
  intro h
  rcases b.root_mem_or_neg_mem i with hm | hm
  · exact hi ((b.nonneg_of_mem_closure hx hm).2 h)
  · refine hi ?_
    have := (b.nonneg_of_mem_closure hx hm).2 (by simp [h])
    show P.root i ∈ Submodule.span ℝ (P.root '' Θ)
    simpa using neg_mem this

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- `C_∅ = C`, the cone `{x ∈ 𝔞 | α(x) > 0 for all α ∈ Δ}` of §1.1.
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
theorem fundamentalChamber_empty :
    b.fundamentalChamber ∅ = {x | ∀ i ∈ b.support, 0 < P.toLinearMap (P.root i) x} := by
  ext x
  simp [fundamentalChamber, rootVanishingSubspace]

omit [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- `C_Θ` consists of regular points of `𝔞_Θ`.
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
theorem fundamentalChamber_subset_regularPoints (Θ : Set ι) :
    Subtype.val ⁻¹' b.fundamentalChamber Θ ⊆ P.regularPoints Θ := by
  intro y hy hyU
  rw [mem_iUnion₂] at hyU
  obtain ⟨_, ⟨i, hi, -, rfl⟩, hyH⟩ := hyU
  exact b.toLinearMap_root_ne_zero hy hi hyH

/-- `C_Θ`, when nonempty, is a chamber of the arrangement of `𝔞_Θ`.
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
theorem isChamber_fundamentalChamber {Θ : Set ι} (hne : (b.fundamentalChamber Θ).Nonempty) :
    (P.rootArrangement Θ).IsChamber (Subtype.val ⁻¹' b.fundamentalChamber Θ) := by
  obtain ⟨x, hx⟩ := hne
  let x' : P.rootVanishingSubspace Θ := ⟨x, hx.1⟩
  have hsub := b.fundamentalChamber_subset_regularPoints Θ
  have hconv : Convex ℝ (Subtype.val ⁻¹' b.fundamentalChamber Θ :
      Set (P.rootVanishingSubspace Θ)) := by
    intro y hy z hz s t hs ht hst
    simp only [mem_preimage, fundamentalChamber, mem_ofPred_eq]
    refine ⟨(s • y + t • z).2, fun i hi hiΘ => ?_⟩
    have h1 : 0 < P.toLinearMap (P.root i) y := hy.2 i hi hiΘ
    have h2 : 0 < P.toLinearMap (P.root i) z := hz.2 i hi hiΘ
    have he : P.toLinearMap (P.root i) ((s • y + t • z : P.rootVanishingSubspace Θ) : N) =
        s * P.toLinearMap (P.root i) y + t * P.toLinearMap (P.root i) z := by simp
    rw [he]
    rcases hs.eq_or_lt with h | h
    · subst h
      rw [zero_add] at hst
      subst hst
      simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg ht h2.le)
  have hcomp : connectedComponentIn (P.regularPoints Θ) x' ⊆
      Subtype.val ⁻¹' b.fundamentalChamber Θ := by
    intro y hy
    simp only [mem_preimage, fundamentalChamber, mem_ofPred_eq]
    refine ⟨y.2, fun j hj hjΘ => ?_⟩
    set f := (P.toLinearMap (P.root j)).domRestrict (P.rootVanishingSubspace Θ) with hf
    have hxj : 0 < f x' := hx.2 j hj hjΘ
    have hjsub : j ∉ P.rootSubsystem Θ := fun h =>
      hxj.ne' (toLinearMap_eq_zero_of_mem_span hx.1 h)
    have hfne : f ≠ 0 := fun h0 => by rw [h0] at hxj; simp at hxj
    have hpc : IsPreconnected (f '' connectedComponentIn (P.regularPoints Θ) x') :=
      isPreconnected_connectedComponentIn.image _ f.continuous_of_finiteDimensional.continuousOn
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have h0 : (0 : ℝ) ∈ f '' connectedComponentIn (P.regularPoints Θ) x' :=
      hpc.Icc_subset (mem_image_of_mem f hy)
        (mem_image_of_mem f (mem_connectedComponentIn (hsub (show x' ∈ _ from hx))))
        ⟨hneg, hxj.le⟩
    obtain ⟨z, hz, hz0⟩ := h0
    exact connectedComponentIn_subset _ _ hz
      (mem_iUnion₂.mpr ⟨_, ⟨j, hjsub, hfne, rfl⟩, LinearMap.mem_ker.mpr hz0⟩)
  exact ⟨x', hsub (show x' ∈ _ from hx), Subset.antisymm
    (hconv.isPreconnected.subset_connectedComponentIn (show x' ∈ _ from hx) hsub) hcomp⟩

/-- `ht(C_Θ) = 0` (for `Θ = ∅`: `ht(C_∅) = 0`), when `C_Θ` is nonempty.
Catalogue: nt-def-regular-points-of-a-the-fundamental-chamber-c-and-height-of. -/
theorem chamberHeight_fundamentalChamber {Θ : Set ι} (hne : (b.fundamentalChamber Θ).Nonempty) :
    b.chamberHeight Θ (Subtype.val ⁻¹' b.fundamentalChamber Θ) = 0 :=
  (P.rootArrangement Θ).chamberDist_self_of_isChamber (b.isChamber_fundamentalChamber hne)

omit [Finite ι] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N] in
/-- On the chamber `w C_Ω` of `𝔞_Θ`, `wα > 0` for every `α ∈ Δ ∖ Ω`.
Catalogue: nt-def-height-of-an-element-w-w. -/
theorem toLinearMap_root_pos_of_mem_translateChamber {Θ Ω : Set ι} {w : P.weylGroup}
    {x : P.rootVanishingSubspace Θ} (hx : x ∈ b.translateChamber Θ Ω w) {i : ι}
    (hi : i ∈ b.support) (hiΩ : i ∉ Ω) :
    0 < P.toLinearMap (P.root (P.weylGroupToPerm w i)) x := by
  have h : 0 < P.toLinearMap (P.root i) (Equiv.coweightEquiv P P w.1 x) := hx.2 i hi hiΩ
  rwa [toLinearMap_root_coweightEquiv] at h

/-- `ht(1) = 0` for `1 ∈ W(Θ, Θ)`, when `C_Θ` is nonempty.
Catalogue: nt-def-height-of-an-element-w-w. -/
theorem weylHeight_one {Θ : Set ι} (hne : (b.fundamentalChamber Θ).Nonempty) :
    b.weylHeight Θ Θ 1 = 0 := by
  have h1 : b.translateChamber Θ Θ 1 = Subtype.val ⁻¹' b.fundamentalChamber Θ := by
    ext x
    rfl
  rw [weylHeight, h1]
  exact b.chamberHeight_fundamentalChamber hne

/-- For `Θ = Δ` every element has height `0` (`𝔞_Δ` has no walls): heights depend on `Θ`.
Catalogue: nt-def-height-of-an-element-w-w. -/
theorem weylHeight_support (w : P.weylGroup) : b.weylHeight b.support b.support w = 0 := by
  have hnone : (P.rootArrangement b.support).hyperplanes = ∅ := by
    ext H
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, -⟩
    exact hj (b.root_mem_span_support j)
  have huniv : b.translateChamber b.support b.support w = univ := by
    ext x
    simp only [mem_univ, iff_true]
    refine ⟨?_, fun j hj hj' => absurd hj hj'⟩
    simp only [rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro j _
    rw [toLinearMap_root_coweightEquiv]
    exact toLinearMap_eq_zero_of_mem_span x.2 (b.root_mem_span_support _)
  have hC : (Subtype.val ⁻¹' b.fundamentalChamber b.support :
      Set (P.rootVanishingSubspace b.support)) = univ := by
    ext x
    simp only [mem_univ, iff_true]
    exact ⟨x.2, fun j hj hj' => absurd hj hj'⟩
  have hch : (P.rootArrangement b.support).IsChamber univ := by
    refine ⟨0, by simp [hnone], Subset.antisymm ?_ (subset_univ _)⟩
    exact convex_univ.isPreconnected.subset_connectedComponentIn (mem_univ _) (by simp [hnone])
  rw [weylHeight, chamberHeight, huniv, hC]
  exact (P.rootArrangement b.support).chamberDist_self_of_isChamber hch

namespace LabelledGallery
variable {b} {Θ : Set ι} (g : b.LabelledGallery Θ)

/-- `wₙ = x₁ ⋯ xₙ`: the word of a labelled gallery multiplies to its last element.
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
theorem prod_word : g.word.prod = g.elt (Fin.last _) := by
  rw [LabelledGallery.word, List.prod_ofFn_inv_mul_succ, g.elt_zero, inv_one, one_mul]

/-- The word has one letter per step of the gallery.
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
theorem length_word : g.word.length = g.gallery.length := by
  simp [LabelledGallery.word]

/-- The letter law: the `k`-th letter `x_k = w_{k-1}⁻¹ w_k` maps `Ω_k` onto `Ω_{k-1}`
(`x_k ∈ W(Ω_{k-1}, Ω_k)`).
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
theorem image_label_succ_word (k : Fin g.gallery.length) :
    P.weylGroupToPerm (g.word[(k : ℕ)]'(by simp [LabelledGallery.word])) '' g.label k.succ =
      g.label k.castSucc := by
  simp only [LabelledGallery.word, List.getElem_ofFn]
  have h1 := g.image_label k.succ
  have h0 := g.image_label k.castSucc
  calc _ = P.weylGroupToPerm (g.elt k.castSucc)⁻¹ ''
        (P.weylGroupToPerm (g.elt k.succ) '' g.label k.succ) := by
        rw [map_mul, Equiv.Perm.coe_mul, image_comp]
    _ = P.weylGroupToPerm (g.elt k.castSucc)⁻¹ ''
        (P.weylGroupToPerm (g.elt k.castSucc) '' g.label k.castSucc) := by rw [h1, h0]
    _ = _ := by
        rw [← image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one,
          Equiv.Perm.coe_one, image_id]

/-- A gallery of length `0` (the empty word) is primitive.
Catalogue: nt-def-primitive-representation-as-a-product-of-elementary-conjugat. -/
theorem isPrimitive_of_length_eq_zero (h : g.gallery.length = 0) : g.IsPrimitive := by
  intro k
  have := k.isLt
  omega

/-- For `Θ = ∅` no gallery of positive length is primitive: every label is forced to be `∅`
(the ordinary galleries of `𝔞` are never primitive).
Catalogue: nt-def-primitive-representation-as-a-product-of-elementary-conjugat. -/
theorem not_isPrimitive_empty (g : b.LabelledGallery ∅) (h : 0 < g.gallery.length) :
    ¬ g.IsPrimitive := by
  intro hp
  have hl : ∀ k, g.label k = ∅ := fun k => image_eq_empty.mp (g.image_label k)
  exact hp ⟨0, h⟩ (by rw [hl, hl])

end LabelledGallery

end Chamber

end Base

end RootPairing

noncomputable section

namespace RootPairing.Base.LabelledGalleryPrep

/-- The multiplication pairing `ℝ × ℝ → ℝ` is perfect. -/
instance mulPerfPair : (LinearMap.mul ℝ ℝ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩

/-- Roots `±1` of `A₁`. -/
def rootA1 : Fin 2 ↪ ℝ :=
  ⟨![1, -1], by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Coroots `±2` of `A₁`. -/
def corootA1 : Fin 2 ↪ ℝ :=
  ⟨![2, -2], by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num⟩

@[simp] lemma rootA1_apply (i : Fin 2) : rootA1 i = ![1, -1] i := rfl
@[simp] lemma corootA1_apply (i : Fin 2) : corootA1 i = ![2, -2] i := rfl

/-- The root pairing of `A₁` on `𝔞 = 𝔞* = ℝ`. -/
def pairingA1 : RootPairing (Fin 2) ℝ ℝ ℝ where
  toLinearMap := LinearMap.mul ℝ ℝ
  isPerfPair_toLinearMap := mulPerfPair
  root := rootA1
  coroot := corootA1
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

lemma pairingA1_toLinearMap_root (i : Fin 2) (x : ℝ) :
    pairingA1.toLinearMap (pairingA1.root i) x = ![1, -1] i * x := rfl

/-- The simple reflection `s_α`. -/
def sA1 : pairingA1.weylGroup := weylGroup.ofIdx pairingA1 0

lemma weylGroupToPerm_sA1 (i : Fin 2) : pairingA1.weylGroupToPerm sA1 i = Equiv.swap 0 1 i :=
  rfl

/-- `𝔞_∅ = 𝔞`, as a subtype. -/
abbrev aA1 : Type := pairingA1.rootVanishingSubspace (∅ : Set (Fin 2))

/-- The point of `𝔞_∅` with coordinate `t`. -/
def ptA1 (t : ℝ) : aA1 := ⟨t, by simp [rootVanishingSubspace]⟩

/-- `α` restricted to `𝔞_∅`. -/
lemma domRestrict_apply (x : aA1) :
    (pairingA1.toLinearMap (pairingA1.root 0)).domRestrict
      (pairingA1.rootVanishingSubspace ∅) x = (x : ℝ) := by
  rw [LinearMap.domRestrict_apply, pairingA1_toLinearMap_root]
  simp

/-- The base `Δ = {α}` of `A₁` (`α = 1`). -/
def baseA1 : pairingA1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1, rootA1_apply]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1, corootA1_apply]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pairingA1]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pairingA1]⟩)

/-- The opposite base `{-α}` of `A₁`: its fundamental chamber is `s_α C = {x < 0}`. -/
def baseA1' : pairingA1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp [pairingA1]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp [pairingA1]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp⟩)

/-- `x ∈ w C_∅` iff `α(w⁻¹ x) > 0`, for `Θ = Ω = ∅` in `A₁`. -/
lemma mem_translateChamber_iff (w : pairingA1.weylGroup)
    (x : pairingA1.rootVanishingSubspace ∅) :
    x ∈ baseA1.translateChamber ∅ ∅ w ↔
      0 < ![1, -1] (pairingA1.weylGroupToPerm w 0) * (x : ℝ) := by
  show (_ ∈ pairingA1.rootVanishingSubspace ∅ ∧ ∀ i ∈ baseA1.support, i ∉ (∅ : Set (Fin 2)) →
    0 < pairingA1.toLinearMap (pairingA1.root i) (Equiv.coweightEquiv _ _ w.1 x)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h0 := h 0 (Finset.mem_singleton_self 0) (notMem_empty 0)
    rwa [Base.toLinearMap_root_coweightEquiv, pairingA1_toLinearMap_root] at h0
  · intro h
    refine ⟨by simp [rootVanishingSubspace], fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, Base.toLinearMap_root_coweightEquiv,
      pairingA1_toLinearMap_root]
    exact h

/-- `C_∅` of the opposite base is `{x < 0}`. -/
lemma mem_fundamentalChamber'_iff (x : aA1) :
    (x : ℝ) ∈ baseA1'.fundamentalChamber ∅ ↔ (x : ℝ) < 0 := by
  show (_ ∈ pairingA1.rootVanishingSubspace ∅ ∧ ∀ i ∈ baseA1'.support, i ∉ (∅ : Set (Fin 2)) →
    0 < pairingA1.toLinearMap (pairingA1.root i) (x : ℝ)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h1 := h 1 (Finset.mem_singleton_self 1) (notMem_empty 1)
    rw [pairingA1_toLinearMap_root] at h1
    simp at h1
    linarith
  · intro h
    refine ⟨x.2, fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, pairingA1_toLinearMap_root]
    simp
    linarith

/-- The labels `w₀ = 1`, `w₁ = s_α`. -/
def eltA1 : Fin 2 → pairingA1.weylGroup := ![1, sA1]

/-- The chamber `C₀ = C_∅ = {x > 0}`. -/
lemma translateChamber_eltA1_zero :
    baseA1.translateChamber ∅ ∅ (eltA1 0) = {x : aA1 | 0 < (x : ℝ)} := by
  ext x
  rw [mem_translateChamber_iff]
  simp [eltA1]

/-- The chamber `C₁ = s_α C = {x < 0}`. -/
lemma translateChamber_eltA1_one :
    baseA1.translateChamber ∅ ∅ (eltA1 1) = {x : aA1 | (x : ℝ) < 0} := by
  ext x
  rw [mem_translateChamber_iff]
  simp only [eltA1, Matrix.cons_val_one, Matrix.cons_val_zero, weylGroupToPerm_sA1,
    Equiv.swap_apply_left, mem_ofPred_eq]
  simp

/-- Both labelled sets `wᵢ C_∅` are chambers of `𝔞_∅`. -/
lemma isChamber_eltA1 (k : Fin 2) :
    (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 k)) := by
  fin_cases k
  · have he : baseA1.translateChamber ∅ ∅ (eltA1 0) =
        Subtype.val ⁻¹' baseA1.fundamentalChamber ∅ := by
      ext x
      rfl
    show (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 0))
    rw [he]
    refine baseA1.isChamber_fundamentalChamber ⟨1, ?_⟩
    refine ⟨by simp [rootVanishingSubspace], fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, pairingA1_toLinearMap_root]
    simp
  · have he : baseA1.translateChamber ∅ ∅ (eltA1 1) =
        Subtype.val ⁻¹' baseA1'.fundamentalChamber ∅ := by
      rw [translateChamber_eltA1_one]
      ext x
      exact (mem_fundamentalChamber'_iff x).symm
    show (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 1))
    rw [he]
    refine baseA1'.isChamber_fundamentalChamber ⟨(ptA1 (-1) : ℝ), ?_⟩
    rw [mem_fundamentalChamber'_iff]
    show (-1 : ℝ) < 0
    norm_num

/-- `C_∅` and `s_α C` are adjacent across the wall `ker α = 0`. -/
lemma adjacent_eltA1 : (pairingA1.rootArrangement ∅).Adjacent
    (baseA1.translateChamber ∅ ∅ (eltA1 0)) (baseA1.translateChamber ∅ ∅ (eltA1 1)) := by
  rw [translateChamber_eltA1_zero, translateChamber_eltA1_one]
  set f := (pairingA1.toLinearMap (pairingA1.root 0)).domRestrict
    (pairingA1.rootVanishingSubspace ∅) with hf
  have hf0 : f ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (ptA1 1)
    rw [hf, domRestrict_apply] at this
    simp [ptA1] at this
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [hf, domRestrict_apply] at hx
    exact Subtype.ext hx
  refine ⟨fun h => ?_, _, ⟨0, fun h0 => ?_, hf0, rfl⟩, ?_⟩
  · have : ptA1 1 ∈ {x : aA1 | (x : ℝ) < 0} := by
      rw [← h]
      show (0 : ℝ) < 1
      norm_num
    simp [ptA1] at this
    linarith
  · have h0' : pairingA1.root 0 ∈ Submodule.span ℝ (pairingA1.root '' ∅) := h0
    rw [image_empty, Submodule.span_empty, Submodule.mem_bot] at h0'
    simp [pairingA1] at h0'
  · rw [hker, Submodule.span_eq_bot]
    rintro x ⟨h1, h2⟩
    have c1 : closure {x : aA1 | 0 < (x : ℝ)} ⊆ {x : aA1 | 0 ≤ (x : ℝ)} :=
      closure_minimal (fun _ hy => by simp only [mem_ofPred_eq] at hy ⊢; exact hy.le)
        (isClosed_le continuous_const continuous_subtype_val)
    have c2 : closure {x : aA1 | (x : ℝ) < 0} ⊆ {x : aA1 | (x : ℝ) ≤ 0} :=
      closure_minimal (fun _ hy => by simp only [mem_ofPred_eq] at hy ⊢; exact hy.le)
        (isClosed_le continuous_subtype_val continuous_const)
    exact Subtype.ext (le_antisymm (c2 h2) (c1 h1))

/-- The gallery `C_∅, s_α C` of `𝔞_∅ = 𝔞` in type `A₁`, of length one. -/
def galleryA1 : (pairingA1.rootArrangement ∅).Gallery where
  length := 1
  chamber k := baseA1.translateChamber ∅ ∅ (eltA1 k)
  isChamber := isChamber_eltA1
  adjacent k := by
    fin_cases k
    exact adjacent_eltA1

end RootPairing.Base.LabelledGalleryPrep

namespace RootPairing.Base

open LabelledGalleryPrep

/-- An instance: the labelled gallery `C_∅ = C₀, C₁ = s_α C` of `𝔞_∅ = 𝔞` in type `A₁`
(`Θ = ∅`), with labels `(Ω₀, w₀) = (∅, 1)`, `(Ω₁, w₁) = (∅, s_α)`; its word is `x₁ = s_α`,
the elementary conjugation of `∅ ⊂ Δ`.
See more: casselman-admissible-representations, §1.2, unnumbered (p. 9).
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
def labelledGallery_prepWitness : baseA1.LabelledGallery (∅ : Set (Fin 2)) where
  gallery := galleryA1
  label _ := ∅
  elt := eltA1
  label_subset _ := empty_subset _
  image_label _ := image_empty _
  chamber_eq _ := rfl
  label_zero := rfl
  elt_zero := rfl

/-- Non-degeneracy of `labelledGallery_prepWitness`: the gallery has length one and its word is
`[s_α]`, with `s_α ≠ 1`.
Catalogue: nt-con-representation-of-w-as-a-product-of-elementary-conjugations. -/
theorem labelledGallery_prepWitness_word :
    labelledGallery_prepWitness.word = [sA1] ∧ sA1 ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · simp [LabelledGallery.word, labelledGallery_prepWitness, galleryA1, eltA1]
  · have := congrArg (fun w => pairingA1.weylGroupToPerm w 0) h
    simp only [weylGroupToPerm_sA1, map_one, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_left] at this
    exact absurd this (by simp)

end RootPairing.Base

end

