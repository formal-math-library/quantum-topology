/-
Primitives of sums of translates of dual cocycles, over the end of the covering space.
-/
import Canon.Lemmas.Duality.OrientationOpenPart
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverFilling
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverStokes
import Canon.Lemmas.MixedLemmas.HalfSolvable.CutReading

/-!
# Primitives over the end of the covering space

Let `E` be an infinite cyclic covering of an oriented 4-manifold with an end `β : ℝ × V → X`, with
cycles `l i` and dual cocycles `α i` as in `IsCoverLagrangian`.  If `ξ` is a primitive of a sum of
translates of the `α i` and `ω` a cocycle of bounded height, the integral of `ξ ∪ ω` over the
covering of a slice of the end is the corresponding sum of the values of `ω` on the translates of
the `l i`.  So the primitives, restricted to the slice, are orthogonal to each other for the pairing
of the covering of `V`, which cuts one of them off at a height.

Here `X` is an open part of a manifold `Y` which is compact off the end.  Near the rest of `Y`, for
instance a locally flat sphere, the closed 1-cochains of the covering have to be exact.  Then a
primitive can be made zero there, and the rest of `Y` does not contribute to the integral.

## Main definitions

* `MixedLemmas.HalfSolvable.IsExactNear`: the condition near the rest of `Y`.

## Main results

* `MixedLemmas.HalfSolvable.IsCoverLagrangian.linearCombination_transfer_slice`: the integral.
* `MixedLemmas.HalfSolvable.IsCoverLagrangian.linearCombination_transfer_cut`: primitives are
  orthogonal to each other.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- The translates of a cochain vanish over the sets which its support does not meet. -/
theorem isVanishingOn_translateSum {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}
    {α : singularCochain E ℚ n} {K : Set E} (hα : IsVanishingOn α Kᶜ) {L : Set X} (hL : p '' K ⊆ L)
    (c : ℤ → ℚ) : IsVanishingOn (translateSum hp c α) (p ⁻¹' L)ᶜ := fun σ hσ =>
  finsum_eq_zero_of_forall_eq_zero fun k => mul_eq_zero_of_right _ (hα _ fun t ht => hσ t (by
    have h1 := hL ⟨_, ht, rfl⟩
    rwa [show p (SingularSimplex.toMap (singularSimplexMap n (deck hp k) σ) t) = _ from
      hp.map_vadd k] at h1))

/-- A cocycle over the end has the same value on a cycle in all slices. -/
theorem linearCombination_push_slice {V M : Type} [TopologicalSpace V] [TopologicalSpace M]
    {β : C(ℝ × V, M)} {n : ℕ} {φ : singularCochain M ℚ n} (hφ : φ ∈ cocyclesOn (End.band β) n)
    {c : singularChain V n} (hc : singularChainBoundary V n c = 0) {s t : ℝ} (hs : s < 0)
    (ht : t < 0) : Finsupp.linearCombination ℤ φ (singularChainPush n (End.slice β s) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (End.slice β t) c) := by
  let H : C(unitInterval × V, M) := β.comp
    ⟨fun r => ((1 - (r.1 : ℝ)) * t + (r.1 : ℝ) * s, r.2), by fun_prop⟩
  have h0 : homotopySlice H 0 = End.slice β t := ContinuousMap.ext fun v => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * t + ((0 : unitInterval) : ℝ) * s, v) = β (t, v)
    simp
  have h1 : homotopySlice H 1 = End.slice β s := ContinuousMap.ext fun v => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * t + ((1 : unitInterval) : ℝ) * s, v) = β (s, v)
    simp
  rw [← h0, ← h1]
  refine linearCombination_singularChainPush_eq_of_homotopy H (fun r => ?_) hφ hc
  exact mem_image_of_mem β ⟨(convex_Iio (0 : ℝ)) ht hs (sub_nonneg.2 r.1.2.2) r.1.2.1
    (sub_add_cancel _ _), mem_univ _⟩

/-- The sum of the translates by negative integers agrees high up with the whole sum, and it
vanishes far below. -/
theorem IsTurnHeight.translateSum_indicator {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) {θ : C(E, ℝ)}
    (hθ : IsTurnHeight θ) {n : ℕ} {α : singularCochain E ℚ n} {K : Set E}
    (hα : IsVanishingOn α Kᶜ) {r : ℝ} (hK : θ '' K ⊆ Icc (-r) r) (c : ℤ → ℚ) :
    IsVanishingOn (translateSum hp c α - translateSum hp ((Iio 0).indicator c) α) (θ ⁻¹' Ioi r) ∧
      IsVanishingOn (translateSum hp ((Iio 0).indicator c) α) (θ ⁻¹' Iio (-r)) := by
  refine ⟨fun σ hσ => sub_eq_zero.2 (finsum_congr fun k => ?_), fun σ hσ =>
    finsum_eq_zero_of_forall_eq_zero fun k => ?_⟩
  · by_cases hk : k < 0
    · rw [indicator_of_mem (mem_Iio.2 hk)]
    · rw [hα (singularSimplexMap n (deck hp k) σ) fun t ht => ?_, mul_zero, mul_zero]
      have h1 : r < θ (SingularSimplex.toMap σ t) := hσ t
      have h2 := (hθ k (SingularSimplex.toMap σ t)).symm.trans_le (hK ⟨_, ht, rfl⟩).2
      have h3 : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
      nlinarith [Real.pi_pos]
  · by_cases hk : k < 0
    · rw [hα (singularSimplexMap n (deck hp k) σ) fun t ht => ?_, mul_zero]
      have h1 : θ (SingularSimplex.toMap σ t) < -r := hσ t
      have h2 := (hK ⟨_, ht, rfl⟩).1.trans_eq (hθ k (SingularSimplex.toMap σ t))
      have h3 : (k : ℝ) < 0 := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    · rw [indicator_of_notMem (mt mem_Iio.1 hk), zero_mul]

section Closed

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] [T2Space X] {β : C(ℝ × V, X)}
  {f : C(X, Circle)} {p : C(V, Circle)} (hf : ∀ s v, f (β (s, v)) = p v)
  {O : singularChain X 4 → X → Prop} (hO : IsOrientation O) {m : ℕ}
  {α : Fin m → singularCochain (LineCover f) ℚ 2} {l : Fin m → singularChain (LineCover f) 2}
  (h : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O (End.band β)ᶜ α l)

omit [T2Space X] in
include h in
/-- The primitives are closed over the end. -/
theorem IsCoverLagrangian.mem_cocyclesOn_band {ξ : singularCochain (LineCover f) ℚ 1}
    (hξ : IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ) :
    ξ ∈ cocyclesOn (End.band (LineCover.endMap hf)) 1 := by
  obtain ⟨c, hc⟩ := hξ
  obtain ⟨K, -, hL, hα⟩ := h.support
  refine mem_cocyclesOn.2 fun σ hσ => ?_
  rw [hc, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => isVanishingOn_translateSum _ (hα i) hL (c i) σ fun t ht => ?_
  have h1 := hσ t
  rw [End.band, LineCover.endMap_image_prod_univ] at h1
  exact ht h1

include hO in
omit h in
/-- **The integral over the covering of a slice** of the product of a primitive with a cocycle of
bounded height, where a chain of the base has the slice as its boundary up to a chain over which the
product vanishes. -/
theorem IsCoverLagrangian.linearCombination_transfer_slice {L : Set X}
    (h : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O L α l) {z : singularChain X 4}
    (hz : IsOrientedFundamentalChain O L z) {c₀ : singularChain V 3} {U : Set X}
    {e : singularChain X 3} (he : e ∈ singularChainsIn X U 3)
    (hzc : singularChainBoundary X 4 z = singularChainPush 3 (End.slice β (-1)) c₀ + e)
    {c : Fin m → ℤ → ℚ} {ξ : singularCochain (LineCover f) ℚ 1}
    (hξ : singularCoboundary ℚ (LineCover f) ℚ 1 ξ =
      ∑ i, translateSum (LineCover.isAddQuotientCoveringMap f) (c i) (α i))
    {ω : singularCochain (LineCover f) ℚ 2} (hω : singularCoboundary ℚ (LineCover f) ℚ 2 ω = 0)
    {K : Set (LineCover f)} (hK : Bornology.IsBounded (LineCover.height f '' K))
    (hωK : IsVanishingOn ω Kᶜ)
    (hU : IsVanishingOn (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ ω)
      ((fun x : LineCover f => x.1.1) ⁻¹' U)) {a : Fin m → ℤ →₀ ℚ}
    (ha : ∀ i k, Finsupp.linearCombination ℤ ω
      (singularChainPush 2 (deck (LineCover.isAddQuotientCoveringMap f) (-k)) (l i)) = a i k) :
    Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
        (singularCochainMap ℚ ℚ 3 (End.slice (LineCover.endMap hf) (-1))
          (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ ω))) c₀ =
      ∑ i, Finsupp.linearCombination ℚ (c i) (a i) := by
  have hθ := LineCover.isTurnHeight_height f
  have hp := LineCover.isAddQuotientCoveringMap f
  have hξω := IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 ξ hωK
  have hd := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 1 2 ξ ω
  rw [hω, map_zero, smul_zero, add_zero, hξ] at hd
  obtain ⟨Z, hZ⟩ := hθ.exists_chain_transfer hp hK z
  obtain ⟨K', hK', hL, hα⟩ := h.support
  rw [← linearCombination_transfer_singularCoboundary hf he hzc hK hξω hU,
    hZ _ (hξω.singularCoboundary ℚ), hd, map_sum, LinearMap.sum_apply,
    ← Finsupp.bilinearCombination_apply (S := ℤ) ℤ, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.bilinearCombination_apply, ← hθ.linearCombination_transfer_cup_translateSum hp hz
    (h.cocycle i) hK' (hα i) hL hO (h.dual i) hω hK hωK (ha i), hZ _
    (IsVanishingOn.cochainCupAux_right _ 2 4 _ hωK)]

omit [T2Space X] in
include h in
/-- The coboundary of a cut off primitive, over the end, extends to a cocycle of bounded height
which vanishes on the translates of the `l i`. -/
theorem IsCoverLagrangian.exists_cut_cocycle {ξ : singularCochain (LineCover f) ℚ 1}
    (hξ : IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ) (r : ℝ) :
    ∃ (ω : singularCochain (LineCover f) ℚ 2) (K : Set (LineCover f)),
      Bornology.IsBounded (LineCover.height f '' K) ∧ IsVanishingOn ω Kᶜ ∧
      singularCoboundary ℚ (LineCover f) ℚ 2 ω = 0 ∧
      (∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush 2
        (deck (LineCover.isAddQuotientCoveringMap f) k) (l i)) = 0) ∧
      ∀ s < 0, singularCochainMap ℚ ℚ 2 (End.slice (LineCover.endMap hf) s) ω =
        singularCoboundary ℚ (LineCover p) ℚ 1 (scaleCochain
          ((LineCover.height p ⁻¹' Ioi r).indicator 1)
          (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) s) ξ)) := by
  obtain ⟨c, hc⟩ := hξ
  obtain ⟨K, hK, hL, hα⟩ := h.support
  have hθ := LineCover.isTurnHeight_height f
  have hp := LineCover.isAddQuotientCoveringMap f
  have hb := (hK.image (LineCover.height f).continuous).isBounded
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hM
  let c' : Fin m → ℤ → ℚ := fun i => (Iio 0).indicator (c i)
  let τ : singularCochain (LineCover f) ℚ 2 := ∑ i, translateSum hp (c' i) (α i)
  -- high up and far down
  have hhigh : IsVanishingOn (∑ i, translateSum hp (c i) (α i) - τ)
      (LineCover.height f ⁻¹' Ioi M) := fun σ hσ => by
    rw [← Finset.sum_sub_distrib, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (hθ.translateSum_indicator hp (hα i) hM (c i)).1 σ hσ
  have hlow : IsVanishingOn τ (LineCover.height f ⁻¹' Iio (-M)) := fun σ hσ =>
    (Finset.sum_apply σ _ _).trans
      (Finset.sum_eq_zero fun i _ => (hθ.translateSum_indicator hp (hα i) hM (c i)).2 σ hσ)
  let ξ' := scaleCochain ((LineCover.height f ⁻¹' Ioi r).indicator 1) ξ
  have hcut : IsVanishingOn (ξ' - ξ) (LineCover.height f ⁻¹' Ioi r) := fun σ hσ =>
    sub_eq_zero.2 ((congrArg (· * ξ σ) (indicator_of_mem (hσ _) _)).trans (one_mul _))
  have hcut' : IsVanishingOn ξ' (LineCover.height f ⁻¹' Iio r) := fun σ hσ => by
    have h1 : LineCover.height f (SingularSimplex.toMap σ (stdSimplex.vertex 0)) < r := hσ _
    have h2 : SingularSimplex.toMap σ (stdSimplex.vertex 0) ∉ LineCover.height f ⁻¹' Ioi r :=
      notMem_Ioi.2 h1.le
    exact (congrArg (· * ξ σ) (indicator_of_notMem h2 _)).trans (zero_mul _)
  refine ⟨singularCoboundary ℚ _ ℚ 1 ξ' - τ,
    LineCover.height f ⁻¹' Icc (min r (-M)) (max r M), ?_, ?_, ?_, fun i k => ?_, fun s hs => ?_⟩
  · exact (Metric.isBounded_Icc _ _).subset (image_preimage_subset _ _)
  · refine IsVanishingOn.mono (IsVanishingOn.union_of_disjoint
      (U := LineCover.height f ⁻¹' Iio (min r (-M))) (V := LineCover.height f ⁻¹' Ioi (max r M))
      ?_ ?_ (isOpen_Iio.preimage (LineCover.height f).continuous)
      (isOpen_Ioi.preimage (LineCover.height f).continuous) ?_) ?_
    · exact ((hcut'.singularCoboundary ℚ).mono
        (preimage_mono (Iio_subset_Iio (min_le_left _ _)))).sub
          (hlow.mono (preimage_mono (Iio_subset_Iio (min_le_right _ _))))
    · have h1 := ((hcut.singularCoboundary ℚ).mono
        (preimage_mono (Ioi_subset_Ioi (le_max_left r M)))).add
          (hhigh.mono (preimage_mono (Ioi_subset_Ioi (le_max_right r M))))
      rwa [map_sub, hc, sub_add_sub_cancel] at h1
    · exact Disjoint.preimage _ (disjoint_left.2 fun x hx hx' => by
        have h1 := (mem_Iio.1 hx).trans_le (min_le_left r (-M))
        have h2 := (le_max_left r M).trans_lt (mem_Ioi.1 hx')
        exact lt_asymm h1 h2)
    · intro x hx
      by_contra hx'
      simp only [mem_union, mem_preimage, mem_Iio, mem_Ioi, not_or, not_lt] at hx'
      exact hx hx'
  · rw [map_sub, singularCoboundary_sq_apply, zero_sub, neg_eq_zero, map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      hθ.singularCoboundary_translateSum_eq_zero hp hb (hα i) (h.cocycle i) (c' i)
  · rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq,
      singularChainBoundary_singularChainPush, h.cycle, map_zero, map_zero, zero_sub, neg_eq_zero]
    rw [← Finsupp.bilinearCombination_apply (S := ℤ) ℤ, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hθ.linearCombination_translateSum_deck_eq_zero hp hb (hα j)
      (h.isotropic j i) (c' j) k
  · rw [map_sub, singularCochainMap_singularCoboundary]
    refine (sub_eq_self.2 (funext fun σ => ?_)).trans rfl
    change (∑ i, translateSum hp (c' i) (α i)) (singularSimplexMap 2 _ σ) = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => isVanishingOn_translateSum hp (hα i) hL (c' i) _
      fun t ht => ht ⟨(s, _), ⟨hs, mem_univ _⟩, rfl⟩

omit [T2Space X] in
include h in
/-- The restriction of a primitive to a slice of the end is closed. -/
theorem IsCoverLagrangian.singularCoboundary_slice {ξ : singularCochain (LineCover f) ℚ 1}
    (hξ : IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ) {s : ℝ} (hs : s < 0) :
    singularCoboundary ℚ (LineCover p) ℚ 1
      (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) s) ξ) = 0 := by
  rw [← singularCochainMap_singularCoboundary]
  exact funext fun σ => mem_cocyclesOn.1 (h.mem_cocyclesOn_band hf hξ) _ fun t =>
    ⟨(s, _), ⟨hs, mem_univ _⟩, rfl⟩

end Closed

section Open

variable {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  {β : C(ℝ × V, X)} {f : C(X, Circle)} {p : C(V, Circle)} (hf : ∀ s v, f (β (s, v)) = p v)
  {j : C(X, Y)}

/-- The 1-cochains of the covering of `X` which are closed near the rest of `Y` are exact near
it. -/
def IsExactNear (j : C(X, Y)) (f : C(X, Circle)) : Prop :=
  ∀ N ∈ 𝓝ˢ (range j)ᶜ, ∃ N' ∈ 𝓝ˢ (range j)ᶜ,
    cocyclesOn ((fun x : LineCover f => j x.1.1) ⁻¹' N) 1 ≤
      coboundariesOn ((fun x : LineCover f => j x.1.1) ⁻¹' N') 1

/-- If nothing of `Y` is missing in `X`, there is no condition. -/
theorem isExactNear_of_surjective (hj : Function.Surjective j) : IsExactNear j f := fun N _ =>
  ⟨∅, by rw [hj.range_eq, compl_univ, nhdsSet_empty]; trivial, fun _ _ =>
    mem_coboundariesOn_of_isVanishingOn fun _ hσ => (hσ (stdSimplex.vertex 0)).elim⟩

/-- A 1-cochain which is closed near the rest of `Y` agrees near it with the coboundary of a
cochain which is zero elsewhere. -/
theorem IsExactNear.exists_isVanishingOn (h : IsExactNear j f) {N : Set Y}
    (hN : N ∈ 𝓝ˢ (range j)ᶜ) {ξ : singularCochain (LineCover f) ℚ 1}
    (hξ : ξ ∈ cocyclesOn ((fun x : LineCover f => j x.1.1) ⁻¹' N) 1) :
    ∃ N' ⊆ N, IsOpen N' ∧ (range j)ᶜ ⊆ N' ∧ ∃ g : singularCochain (LineCover f) ℚ 0,
      IsVanishingOn g ((fun x : LineCover f => j x.1.1) ⁻¹' N')ᶜ ∧
        IsVanishingOn (ξ - singularCoboundary ℚ (LineCover f) ℚ 0 g)
          ((fun x : LineCover f => j x.1.1) ⁻¹' N') := by
  obtain ⟨N₁, hN₁, hle⟩ := h N hN
  obtain ⟨N', hN', hjN', hsub⟩ := mem_nhdsSet_iff_exists.1 (Filter.inter_mem hN hN₁)
  obtain ⟨g, hg⟩ := mem_coboundariesOn_succ.1 (hle hξ)
  set T := (fun x : LineCover f => j x.1.1) ⁻¹' N' with hT
  refine ⟨N', hsub.trans inter_subset_left, hN', hjN', scaleCochain (T.indicator 1) g,
    fun σ hσ => mul_eq_zero_of_left (indicator_of_notMem (hσ _) _) _, ?_⟩
  have h1 : IsVanishingOn (scaleCochain (T.indicator 1) g - g) T := fun σ hσ =>
    sub_eq_zero.2 ((congrArg (· * g σ) (indicator_of_mem (hσ _) _)).trans (one_mul _))
  have h2 := (hg.mono (preimage_mono (hsub.trans inter_subset_right))).sub (h1.singularCoboundary ℚ)
  rwa [map_sub, sub_sub, add_sub_cancel] at h2

variable [T2Space Y] (hj : IsOpenEmbedding j) {O : singularChain Y 4 → Y → Prop}
  (hO : IsOrientation O) {m : ℕ} {α : Fin m → singularCochain (LineCover f) ℚ 2}
  {l : Fin m → singularChain (LineCover f) 2}
  (h : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) (pullbackOrientation j O)
    (End.band β)ᶜ α l)

include hj hO h in
/-- **The primitives are orthogonal to each other**, restricted to a slice of the end, for the
pairing of the covering of `V` which cuts one of them off at a height. -/
theorem IsCoverLagrangian.linearCombination_transfer_cut [T2Space V] [CompactSpace V]
    [PreconnectedSpace V] [Nonempty V] (hexact : IsExactNear j f) (hβ : IsOpenEmbedding β)
    (hclosed : ∀ a : ℝ, IsClosed (j.comp β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (End.band (j.comp β))ᶜ)
    {O' : singularChain V 3 → V → Prop} (hO' : IsOrientation O') {z₀ : singularChain V 3}
    (hz₀ : IsOrientedFundamentalChain O' univ z₀) {ξ ξ' : singularCochain (LineCover f) ℚ 1}
    (hξ : IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ)
    (hξ' : IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ') (r : ℝ) :
    Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
      (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3
        (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) (-1)) ξ')
        (singularCoboundary ℚ (LineCover p) ℚ 1 (scaleCochain
          ((LineCover.height p ⁻¹' Ioi r).indicator 1)
          (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) (-1)) ξ))))) z₀ = 0 := by
  have := hj.isEmbedding.t2Space
  obtain ⟨z, c₀, μ, hz, -, hzc, hμ, hμz⟩ :=
    exists_core_chain (β := j.comp β) (hj.comp hβ) hO' hO three_ne_zero hclosed hcpt
  obtain ⟨K₀, hK₀, hL, hα⟩ := h.support
  -- near the rest of `Y` the second primitive can be made zero
  obtain ⟨c, hc⟩ := id hξ'
  have hK₀j : IsCompact ((fun x : LineCover f => j x.1.1) '' K₀) := hK₀.image (by fun_prop)
  obtain ⟨N, hNN, hN, hjN, g, hg, hξg⟩ := hexact.exists_isVanishingOn
    (N := ((fun x : LineCover f => j x.1.1) '' K₀ ∪ j.comp β '' (Iic 0 ×ˢ univ))ᶜ) (by
      refine ((hK₀j.isClosed.union (hclosed 0)).isOpen_compl.mem_nhdsSet).2
        (compl_subset_compl.2 (union_subset ?_ ?_))
      · rintro _ ⟨x, -, rfl⟩
        exact mem_range_self _
      · rintro _ ⟨x, -, rfl⟩
        exact mem_range_self _) (ξ := ξ') (mem_cocyclesOn.2 fun σ hσ => by
      rw [hc, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ =>
        isVanishingOn_translateSum _ (hα i) subset_rfl (c i) σ fun t ht => hσ t (Or.inl ?_)
      obtain ⟨x, hx, hxt⟩ := ht
      exact ⟨x, hx, congrArg j hxt⟩)
  obtain ⟨z', e, he, hz', hze⟩ := exists_isOrientedFundamentalChain_diff hj hO hN hjN hz
    (hzc.trans (singularChainPush_comp 3 j (End.slice β (-1)) c₀))
  obtain ⟨ω, K, hK, hωK, hω, hωl, hωs⟩ := h.exists_cut_cocycle hf hξ r
  have h' : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) (pullbackOrientation j O)
      (j ⁻¹' ((End.band (j.comp β))ᶜ \ N)) α l :=
    { h with support := ⟨K₀, hK₀, by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, fun hx' => hNN hx' (Or.inl ⟨x, hx, rfl⟩)⟩
        rintro ⟨y, hy, hyx⟩
        exact hL ⟨x, hx, rfl⟩ ⟨y, hy, hj.injective hyx⟩, hα⟩ }
  have hslice : singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) (-1))
      (singularCoboundary ℚ (LineCover f) ℚ 0 g) = 0 := by
    rw [singularCochainMap_singularCoboundary]
    refine (congrArg _ (funext fun σ => hg _ fun t ht => hNN ht (Or.inr ?_))).trans (map_zero _)
    exact ⟨(-1, _), ⟨by norm_num, mem_univ _⟩, rfl⟩
  have h1 := h'.linearCombination_transfer_slice hf (hO.pullback hj.isLocalHomeomorph) hz' he hze
    (ξ := ξ' - singularCoboundary ℚ (LineCover f) ℚ 0 g) (c := c) (by
      rw [map_sub, singularCoboundary_sq_apply, sub_zero, hc]) hω hK hωK
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 3 ω hξg) (a := 0) fun i k => hωl i (-k)
  have hζ := h.singularCoboundary_slice hf hξ (s := -1) (by norm_num)
  rw [singularCochainMap_cochainCupAux, map_sub, hslice, sub_zero, hωs _ (by norm_num),
    hμz _ ?_ z₀ hz₀] at h1
  · simpa [hμ] using h1
  · refine LineCover.singularCoboundary_transfer_cochainCupAux
      (h.singularCoboundary_slice hf hξ' (by norm_num)) (singularCoboundary_sq_apply _ _ _ _ _)
      (K := LineCover.height p ⁻¹' {r}) ?_ (LineCover.isVanishingOn_coboundary_cut r hζ)
    exact Bornology.isBounded_singleton.subset (image_preimage_subset _ _)

end Open

end MixedLemmas.HalfSolvable
