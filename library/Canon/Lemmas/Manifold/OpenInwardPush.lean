/-
Pushing a manifold with boundary inwards, compact or not.
-/
import Canon.Lemmas.Manifold.InwardSpeed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a manifold with boundary inwards, compact or not

A compact piece of a manifold with boundary is pushed inwards by a finite composition of pushes in
charts.  Slowed down by a cutoff function the push moves only points near the piece.  On a countable
union of compact sets the pushes of the shells of an exhaustion, applied one after the other, form
one push of the whole manifold, since near each point only finitely many of them move anything.

## Main results

* `Manifold.exists_isInwardPush_univ`: the push of the whole manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] {V : Set M} {Ψ : EuclideanHalfSpace 1 × M → M}

/-- A push is slowed down at each point by the value of a function there. -/
theorem IsInwardPush.slow (h : IsInwardPush n V Ψ) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ χ) (h0 : ∀ x, 0 ≤ χ x) :
    IsInwardPush n (V ∩ support χ) fun p => Ψ (halfLineMk (χ p.2 * halfLineCoord p.1), p.2) := by
  have hspeed : ∀ x, normalSpeed n
      (fun p => Ψ (halfLineMk (χ p.2 * halfLineCoord p.1), p.2)) x = χ x * normalSpeed n Ψ x := by
    intro x
    set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
    set s : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
      fun t => halfLineMk (χ x * halfLineCoord t) with hs
    have hsm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ s := contMDiff_halfLineMk_comp
      (contMDiff_const.mul contMDiff_halfLineCoord)
      fun t => mul_nonneg (h0 x) (halfLineCoord_nonneg t)
    have hs0 : s t₀ = t₀ := by simp [hs, ht₀]
    have hsd := hsm.mdifferentiableAt (x := t₀) (by simp)
    have hd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) (s t₀) :=
      (h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    -- the speed of the change of time
    have he : (mfderiv (𝓡∂ 1) (𝓡∂ 1) s t₀ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 1)) = χ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      have h1 := (hasMFDerivAt_halfLineCoord (s t₀)).comp t₀ hsd.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ s) t₀
          (χ x • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :=
        ((hasMFDerivAt_halfLineCoord t₀).const_smul (χ x)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => halfLineCoord_mk_of_nonneg
            (mul_nonneg (h0 x) (halfLineCoord_nonneg t)))
      refine PiLp.ext fun i => ?_
      fin_cases i
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have key : ∀ t, t = t₀ → ∀ v : EuclideanSpace ℝ (Fin 1),
        v = χ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) →
        EuclideanSpace.proj (0 : Fin n) (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) t v) =
          χ x * normalSpeed n Ψ x := by
      rintro _ rfl _ rfl
      exact (congrArg (EuclideanSpace.proj (0 : Fin n)) (map_smul _ _ _)).trans (map_smul _ _ _)
    exact (congrArg (fun D => EuclideanSpace.proj (0 : Fin n)
      (D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) (mfderiv_comp t₀ hd hsd)).trans
        (key _ hs0 _ he)
  refine ⟨h.contMDiff.comp ((contMDiff_halfLineMk_comp ((hχ.comp contMDiff_snd).mul
    (contMDiff_halfLineCoord.comp contMDiff_fst)) fun p => mul_nonneg (h0 _)
      (halfLineCoord_nonneg _)).prodMk contMDiff_snd), fun x => ?_, fun t x hx => ?_,
    fun t ht x hx => ?_, fun t x hx => ?_, fun x hx => ?_, fun x hx hxV => ?_⟩
  · simp [h.zero]
  · exact h.isInteriorPoint _ _ hx
  · refine h.isInteriorPoint_of_mem _ ?_ _ hx.1
    rw [halfLineCoord_mk]
    exact lt_max_of_lt_left (mul_pos ((h0 x).lt_of_ne' hx.2) ht)
  · by_cases hV : x ∈ V
    · have : χ x = 0 := by_contra fun hc => hx ⟨hV, hc⟩
      simp [this, h.zero]
    · exact h.eq_self _ _ hV
  · rw [hspeed]
    exact mul_nonneg (h0 x) (h.normalSpeed_nonneg x hx)
  · rw [hspeed]
    exact mul_pos ((h0 x).lt_of_ne' hxV.2) (h.normalSpeed_pos x hx hxV.1)

/-- Inward pushes that move only finitely many members of a locally finite family near each point
form one push. -/
theorem exists_isInwardPush_iUnion {V : ℕ → Set M} {Ψ : ℕ → EuclideanHalfSpace 1 × M → M}
    (h : ∀ k, IsInwardPush n (V k) (Ψ k)) (hV : LocallyFinite V) :
    ∃ Ψ', IsInwardPush n (⋃ k, V k) Ψ' := by
  let Φ : ℕ → EuclideanHalfSpace 1 × M → M := fun k =>
    Nat.rec Prod.snd (fun k Φ p => Φ (p.1, Ψ k p)) k
  have hΦ : ∀ k, IsInwardPush n (⋃ j ∈ Finset.range k, V j) (Φ k) := fun k => by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact isInwardPush_snd
    | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      exact (h k).comp ih
  obtain ⟨F, hF⟩ := LocallyFinite.exists_forall_eventually_atTop_eventuallyEq (f := Φ)
    ((hV.preimage_continuous (continuous_snd (X := EuclideanHalfSpace 1))).subset
      fun k p hp => by
        by_contra hk
        exact hp (congrArg (Φ k) (Prod.ext rfl ((h k).eq_self p.1 p.2 hk))))
  have hmem : ∀ {x : M} {k j : ℕ}, x ∈ V k → k < j → x ∈ ⋃ i ∈ Finset.range j, V i :=
    fun hx hk => mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) hx
  have hspeed : ∀ x, ∀ᶠ k in atTop, normalSpeed n F x = normalSpeed n (Φ k) x := fun x => by
    filter_upwards [hF (halfLineMk 0, x)] with k hk
    have hx : (fun t => F (t, x)) =ᶠ[𝓝 (halfLineMk 0)] fun t => Φ k (t, x) :=
      ((Continuous.prodMk_left x).tendsto _).eventually hk.symm
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      EuclideanSpace.proj (0 : Fin n) (D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
      (hx.mfderiv_eq (I := 𝓡∂ 1) (I' := 𝓡∂ n))
  refine ⟨F, fun p => ?_, fun x => ?_, fun t x hx => ?_, fun t ht x hx => ?_, fun t x hx => ?_,
    fun x hx => ?_, fun x hx hxV => ?_⟩
  · obtain ⟨k, hk⟩ := (hF p).exists
    exact ((hΦ k).contMDiff p).congr_of_eventuallyEq hk.symm
  · obtain ⟨k, hk⟩ := (hF (halfLineMk 0, x)).exists
    rw [← hk.eq_of_nhds, (hΦ k).zero]
  · obtain ⟨k, hk⟩ := (hF (t, x)).exists
    rw [← hk.eq_of_nhds]
    exact (hΦ k).isInteriorPoint t x hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk, hjk⟩ := ((hF (t, x)).and (eventually_gt_atTop j)).exists
    rw [← hk.eq_of_nhds]
    exact (hΦ k).isInteriorPoint_of_mem t ht x (hmem hj hjk)
  · obtain ⟨k, hk⟩ := (hF (t, x)).exists
    rw [← hk.eq_of_nhds]
    exact (hΦ k).eq_self t x fun hx' => hx (iUnion₂_subset (fun j _ => subset_iUnion V j) hx')
  · obtain ⟨k, hk⟩ := (hspeed x).exists
    exact hk ▸ (hΦ k).normalSpeed_nonneg x hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hxV
    obtain ⟨k, hk, hjk⟩ := ((hspeed x).and (eventually_gt_atTop j)).exists
    exact hk ▸ (hΦ k).normalSpeed_pos x hx (hmem hj hjk)

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M]

/-- **A manifold with boundary can be pushed inwards**, compact or not, with positive speed at the
boundary. -/
theorem exists_isInwardPush_univ [SigmaCompactSpace M] :
    ∃ Ψ : EuclideanHalfSpace 1 × M → M, IsInwardPush n univ Ψ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  let L : CompactExhaustion M := (CompactExhaustion.choice M).shiftr.shiftr
  have hL : L 1 = ∅ := rfl
  have hR : ∀ k, IsCompact (L (k + 2) \ interior (L (k + 1))) := fun k =>
    (L.isCompact _).diff isOpen_interior
  choose V Ψ _ hV hΨ using fun k => exists_isInwardPush_of_isCompact (n := n) (hR k)
  choose χ hχ0 hχ1 hχ using fun k => exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ n) (n := ⊤)
    (isOpen_interior.sdiff (L.isCompact k).isClosed).isClosed_compl (hR k).isClosed
    (disjoint_left.2 fun x hx hx' => hx ⟨L.subset_interior_succ _ hx'.1,
      fun h => hx'.2 (L.subset_interior_succ _ h)⟩)
  obtain ⟨Ψ', hΨ'⟩ := exists_isInwardPush_iUnion (fun k => (hΨ k).slow (χ k).contMDiff
    fun x => (hχ k x).1) fun x => by
      obtain ⟨N, hN⟩ := L.exists_mem_nhds x
      refine ⟨L N, hN, (finite_lt_nat N).subset ?_⟩
      rintro k ⟨y, hy, hyN⟩
      by_contra hk
      exact hy.2 (hχ0 k fun h => h.2 (L.subset (not_lt.1 hk) hyN))
  suffices h : ⋃ k, V k ∩ support (χ k) = univ from ⟨Ψ', h ▸ hΨ'⟩
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨L.find x - 2, ?_⟩
  have h2 : 2 ≤ L.find x := by
    by_contra h2
    exact hL.subset (L.subset (by omega : L.find x ≤ 1) (L.mem_find x))
  have hx : x ∈ L (L.find x - 2 + 2) \ interior (L (L.find x - 2 + 1)) :=
    ⟨by rw [Nat.sub_add_cancel h2]; exact L.mem_find x, fun h => by
      have := L.mem_iff_find_le.1 (interior_subset h)
      omega⟩
  exact ⟨hV _ hx, by rw [mem_support, hχ1 _ hx]; exact one_ne_zero⟩

end Manifold
