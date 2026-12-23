import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.ConnectedSum.Smooth
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Properties of connected sums

A disc lies in the interior, the two punctured summands are open in the sum, and for summands
without boundary the maps only have to be smooth. The complements of the two open half balls are
closed pieces that cover the sum and meet in the sphere along which they are glued; hence a sum
of Hausdorff or compact manifolds is one.
-/

noncomputable section

open Set Metric Topology Module Function
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {H₁ H₂ H : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M₁ M₂ M : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o₁ : ManifoldOrientation I₁ M₁} {o₂ : ManifoldOrientation I₂ M₂}
  {o : ManifoldOrientation I M}
  {i₁ : EuclideanSpace ℝ (Fin n) → M₁} {i₂ : EuclideanSpace ℝ (Fin n) → M₂}
  {ψ₁ : puncturedAt I₁ (i₁ 0) → M} {ψ₂ : puncturedAt I₂ (i₂ 0) → M}
  {i : EuclideanSpace ℝ (Fin n) → M}

/-- A disc lies in the interior. -/
theorem IsOrientedDisc.isInteriorPoint (h : IsOrientedDisc o i) (v : EuclideanSpace ℝ (Fin n)) :
    I.IsInteriorPoint (i v) :=
  ((h.isLocalDiffeomorph v).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The vector `t u` of a unit vector `u` has norm `t`. -/
theorem norm_smul_of_mem_sphere {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ sphere 0 1) {t : ℝ}
    (ht : 0 ≤ t) : ‖t • u‖ = t := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg ht]

namespace IsOrientedConnectedSumBy

/-- Without boundary, smooth injective maps that preserve orientation are enough. -/
theorem of_contMDiff {M₁ M₂ M : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {o₁ : ManifoldOrientation (𝓡 n) M₁} {o₂ : ManifoldOrientation (𝓡 n) M₂}
    {o : ManifoldOrientation (𝓡 n) M}
    {i₁ : EuclideanSpace ℝ (Fin n) → M₁} {i₂ : EuclideanSpace ℝ (Fin n) → M₂}
    {ψ₁ : puncturedAt (𝓡 n) (i₁ 0) → M} {ψ₂ : puncturedAt (𝓡 n) (i₂ 0) → M}
    (disc₁ : IsOrientedDisc o₁ i₁) (disc₂ : IsOrientedDisc (-o₂) i₂)
    (hs₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ₁) (hs₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ₂)
    (hi₁ : Injective ψ₁) (hi₂ : Injective ψ₂)
    (ho₁ : IsOrientationPreserving (o₁.restrict (puncturedAt (𝓡 n) (i₁ 0))) o ψ₁)
    (ho₂ : IsOrientationPreserving (o₂.restrict (puncturedAt (𝓡 n) (i₂ 0))) o ψ₂)
    (cover : range ψ₁ ∪ range ψ₂ = univ)
    (eq_iff : ∀ p q, ψ₁ p = ψ₂ q ↔
      ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        (p : M₁) = i₁ (t • u) ∧ (q : M₂) = i₂ ((1 - t) • u)) :
    IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂ where
  disc₁ := disc₁
  disc₂ := disc₂
  isLocalDiffeomorph₁ p :=
    have : Nonempty (puncturedAt (𝓡 n) (i₁ 0)) := ⟨p⟩
    isLocalDiffeomorphAt_of_injOn isOpen_univ hs₁.contMDiffOn hi₁.injOn
      (fun y _ => (ho₁ y).bijective) (mem_univ p)
  isLocalDiffeomorph₂ p :=
    have : Nonempty (puncturedAt (𝓡 n) (i₂ 0)) := ⟨p⟩
    isLocalDiffeomorphAt_of_injOn isOpen_univ hs₂.contMDiffOn hi₂.injOn
      (fun y _ => (ho₂ y).bijective) (mem_univ p)
  injective₁ := hi₁
  injective₂ := hi₂
  orientation₁ := ho₁
  orientation₂ := ho₂
  cover := cover
  eq_iff := eq_iff

variable (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂)
include h

/-- The first punctured summand is an open subset of the sum. -/
theorem isOpenEmbedding₁ : IsOpenEmbedding ψ₁ :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph₁.contMDiff.continuous h.injective₁
    h.isLocalDiffeomorph₁.isOpenMap

/-- The second punctured summand is an open subset of the sum. -/
theorem isOpenEmbedding₂ : IsOpenEmbedding ψ₂ :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph₂.contMDiff.continuous h.injective₂
    h.isLocalDiffeomorph₂.isOpenMap

/-- A point of the sum is in one of the two punctured summands. -/
theorem exists_eq (x : M) : (∃ p, ψ₁ p = x) ∨ ∃ q, ψ₂ q = x :=
  h.cover.ge (mem_univ x)

/-- A point of the first summand is identified exactly if it is in the punctured unit ball. -/
theorem mem_range_iff (p : puncturedAt I₁ (i₁ 0)) :
    ψ₁ p ∈ range ψ₂ ↔ (p : M₁) ∈ i₁ '' ball 0 1 := by
  refine ⟨fun ⟨q, hq⟩ => ?_, ?_⟩
  · obtain ⟨u, hu, t, ht, hp, -⟩ := (h.eq_iff p q).1 hq.symm
    exact ⟨t • u, by simpa [norm_smul_of_mem_sphere hu ht.1.le] using ht.2, hp.symm⟩
  · rintro ⟨v, hv, hp⟩
    rw [mem_ball_zero_iff] at hv
    have hv0 : v ≠ 0 := fun e => p.2 (show (p : M₁) = i₁ 0 by rw [← hp, e])
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [norm_smul, hn.ne']
    have hw : (1 - ‖v‖) • (‖v‖⁻¹ • v) ≠ 0 :=
      smul_ne_zero (by linarith) (by simp [hn.ne', hv0])
    exact ⟨⟨i₂ _, fun e => hw (h.disc₂.isOpenEmbedding.injective e)⟩,
      ((h.eq_iff p _).2 ⟨_, hu, ‖v‖, ⟨hn, hv⟩, by simp [smul_smul, hn.ne', hp], rfl⟩).symm⟩

/-- A point outside the open half ball of the first disc and one outside that of the second give
the same point only on the two spheres, at corresponding places. -/
theorem eq_iff_of_notMem {p : puncturedAt I₁ (i₁ 0)} {q : puncturedAt I₂ (i₂ 0)}
    (hp : (p : M₁) ∉ i₁ '' ball 0 (1 / 2)) (hq : (q : M₂) ∉ i₂ '' ball 0 (1 / 2)) :
    ψ₁ p = ψ₂ q ↔ ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      (p : M₁) = i₁ v ∧ (q : M₂) = i₂ v := by
  rw [h.eq_iff]
  constructor
  · rintro ⟨u, hu, t, ⟨ht0, ht1⟩, ep, eq⟩
    have h1 : 1 / 2 ≤ t := not_lt.1 fun hlt => hp ⟨t • u, by
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hu ht0.le]; exact hlt, ep.symm⟩
    have h2 : 1 / 2 ≤ 1 - t := not_lt.1 fun hlt => hq ⟨(1 - t) • u, by
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hu (by linarith)]; exact hlt, eq.symm⟩
    obtain rfl : t = 1 / 2 := by linarith
    refine ⟨(1 / 2 : ℝ) • u, ?_, ep, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul_of_mem_sphere hu (by norm_num)]
    · rw [eq]; norm_num
  · rintro ⟨v, hv, ep, eq⟩
    rw [mem_sphere_zero_iff_norm] at hv
    refine ⟨(2 : ℝ) • v, by simp [norm_smul, hv], 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
      norm_num [smul_smul, ep, eq]

/-- The two complements of open half balls cover the sum. -/
theorem image_union_image :
    ψ₁ '' {p | (p : M₁) ∉ i₁ '' ball 0 (1 / 2)} ∪ ψ₂ '' {q | (q : M₂) ∉ i₂ '' ball 0 (1 / 2)} =
      univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases h.exists_eq x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : (p : M₁) ∈ i₁ '' ball 0 (1 / 2)
    · obtain ⟨q, hq⟩ := (h.mem_range_iff p).2 (image_mono (ball_subset_ball (by norm_num)) hp)
      refine .inr ⟨q, fun hq' => ?_, hq⟩
      obtain ⟨u, hu, t, ⟨ht0, ht1⟩, ep, eq⟩ := (h.eq_iff p q).1 hq.symm
      obtain ⟨v, hv, ev⟩ := hp
      obtain ⟨w, hw, ew⟩ := hq'
      obtain rfl := h.disc₁.isOpenEmbedding.injective (ev.trans ep)
      obtain rfl := h.disc₂.isOpenEmbedding.injective (ew.trans eq)
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hu ht0.le] at hv
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hu (by linarith)] at hw
      linarith
    · exact .inl ⟨p, hp, rfl⟩
  · by_cases hq : (q : M₂) ∈ i₂ '' ball 0 (1 / 2)
    · obtain ⟨v, hv, ev⟩ := hq
      rw [mem_ball_zero_iff] at hv
      have hv0 : v ≠ 0 := fun e => q.2 (show (q : M₂) = i₂ 0 by rw [← ev, e])
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, hn.ne']
      have hw : ‖(1 - ‖v‖) • (‖v‖⁻¹ • v)‖ = 1 - ‖v‖ :=
        norm_smul_of_mem_sphere hu (by linarith)
      refine .inl ⟨⟨i₁ ((1 - ‖v‖) • (‖v‖⁻¹ • v)), fun e => ?_⟩, fun hp => ?_,
        (h.eq_iff _ q).2 ⟨_, hu, 1 - ‖v‖, ⟨by linarith, by linarith⟩, rfl,
          by simp [smul_smul, hn.ne', ev]⟩⟩
      · rw [h.disc₁.isOpenEmbedding.injective e, norm_zero] at hw
        linarith
      · obtain ⟨w, hw', ew⟩ := hp
        rw [h.disc₁.isOpenEmbedding.injective ew, mem_ball_zero_iff, hw] at hw'
        linarith
    · exact .inr ⟨q, hq, rfl⟩

/-- In a Hausdorff second summand the complement of the open half ball in the first summand gives
a closed piece of the sum. -/
theorem isClosed_image₁ [T2Space M₂] :
    IsClosed (ψ₁ '' {p | (p : M₁) ∉ i₁ '' ball 0 (1 / 2)}) := by
  have hV : IsOpen (ψ₂ '' {q | (q : M₂) ∉ i₂ '' closedBall 0 (1 / 2)}) :=
    h.isOpenEmbedding₂.isOpenMap _
      (((isCompact_closedBall _ _).image h.disc₂.isOpenEmbedding.continuous).isClosed.isOpen_compl
        |>.preimage continuous_subtype_val)
  convert hV.isClosed_compl using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨v, hv, -, eq⟩ := (h.eq_iff_of_notMem hp
      (fun hq' => hq (image_mono ball_subset_closedBall hq'))).1 e.symm
    exact hq ⟨v, sphere_subset_closedBall hv, eq.symm⟩
  · intro hx
    rcases h.image_union_image.ge (mem_univ x) with hx' | ⟨q, hq, rfl⟩
    · exact hx'
    · obtain ⟨v, hv, ev⟩ : (q : M₂) ∈ i₂ '' closedBall 0 (1 / 2) :=
        not_not.1 fun hq' => hx ⟨q, hq', rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      have hn : ‖v‖ = 1 / 2 := le_antisymm hv (not_lt.1 fun hlt =>
        hq ⟨v, mem_ball_zero_iff.2 hlt, ev⟩)
      have hv0 : v ≠ 0 := fun e => by norm_num [e] at hn
      have hp : i₁ v ∉ i₁ '' ball 0 (1 / 2) := fun ⟨w, hw, ew⟩ => by
        rw [h.disc₁.isOpenEmbedding.injective ew, mem_ball_zero_iff, hn] at hw
        exact lt_irrefl _ hw
      exact ⟨⟨i₁ v, fun e => hv0 (h.disc₁.isOpenEmbedding.injective e)⟩, hp,
        (h.eq_iff_of_notMem hp hq).2 ⟨v, mem_sphere_zero_iff_norm.2 hn, rfl, ev.symm⟩⟩

/-- In a Hausdorff first summand the complement of the open half ball in the second summand gives
a closed piece of the sum. -/
theorem isClosed_image₂ [T2Space M₁] :
    IsClosed (ψ₂ '' {q | (q : M₂) ∉ i₂ '' ball 0 (1 / 2)}) := by
  have hV : IsOpen (ψ₁ '' {p | (p : M₁) ∉ i₁ '' closedBall 0 (1 / 2)}) :=
    h.isOpenEmbedding₁.isOpenMap _
      (((isCompact_closedBall _ _).image h.disc₁.isOpenEmbedding.continuous).isClosed.isOpen_compl
        |>.preimage continuous_subtype_val)
  convert hV.isClosed_compl using 1
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    obtain ⟨v, hv, ep, -⟩ := (h.eq_iff_of_notMem
      (fun hp' => hp (image_mono ball_subset_closedBall hp')) hq).1 e
    exact hp ⟨v, sphere_subset_closedBall hv, ep.symm⟩
  · intro hx
    rcases h.image_union_image.ge (mem_univ x) with ⟨p, hp, rfl⟩ | hx'
    · obtain ⟨v, hv, ev⟩ : (p : M₁) ∈ i₁ '' closedBall 0 (1 / 2) :=
        not_not.1 fun hp' => hx ⟨p, hp', rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      have hn : ‖v‖ = 1 / 2 := le_antisymm hv (not_lt.1 fun hlt =>
        hp ⟨v, mem_ball_zero_iff.2 hlt, ev⟩)
      have hv0 : v ≠ 0 := fun e => by norm_num [e] at hn
      have hq : i₂ v ∉ i₂ '' ball 0 (1 / 2) := fun ⟨w, hw, ew⟩ => by
        rw [h.disc₂.isOpenEmbedding.injective ew, mem_ball_zero_iff, hn] at hw
        exact lt_irrefl _ hw
      exact ⟨⟨i₂ v, fun e => hv0 (h.disc₂.isOpenEmbedding.injective e)⟩, hq,
        ((h.eq_iff_of_notMem hp hq).2 ⟨v, mem_sphere_zero_iff_norm.2 hn, ev.symm, rfl⟩).symm⟩
    · exact hx'

/-- A sum of compact Hausdorff manifolds is compact. -/
theorem compactSpace [CompactSpace M₁] [CompactSpace M₂] : CompactSpace M := by
  refine ⟨h.image_union_image ▸ IsCompact.union ?_ ?_⟩
  · refine IsCompact.image ?_ h.isOpenEmbedding₁.continuous
    rw [Subtype.isCompact_iff]
    have : Subtype.val '' {p : puncturedAt I₁ (i₁ 0) | (p : M₁) ∉ i₁ '' ball 0 (1 / 2)} =
        (i₁ '' ball 0 (1 / 2))ᶜ := by
      refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun x hx => ?_
      exact ⟨⟨x, fun e => hx (e ▸ mem_image_of_mem _ (mem_ball_self (by norm_num)))⟩, hx, rfl⟩
    exact this ▸ (h.disc₁.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  · refine IsCompact.image ?_ h.isOpenEmbedding₂.continuous
    rw [Subtype.isCompact_iff]
    have : Subtype.val '' {q : puncturedAt I₂ (i₂ 0) | (q : M₂) ∉ i₂ '' ball 0 (1 / 2)} =
        (i₂ '' ball 0 (1 / 2))ᶜ := by
      refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun x hx => ?_
      exact ⟨⟨x, fun e => hx (e ▸ mem_image_of_mem _ (mem_ball_self (by norm_num)))⟩, hx, rfl⟩
    exact this ▸ (h.disc₂.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact

/-- A sum of Hausdorff manifolds is Hausdorff. -/
theorem t2Space [T2Space M₁] [T2Space M₂] : T2Space M := by
  refine ⟨fun x y hxy => ?_⟩
  have sep₁ : ∀ p p', ψ₁ p ≠ ψ₁ p' → SeparatedNhds {ψ₁ p} {ψ₁ p'} := fun p p' e => by
    obtain ⟨U, V, hU, hV, hp, hp', hd⟩ := t2_separation (ne_of_apply_ne ψ₁ e)
    exact ⟨_, _, h.isOpenEmbedding₁.isOpenMap U hU, h.isOpenEmbedding₁.isOpenMap V hV,
      singleton_subset_iff.2 ⟨p, hp, rfl⟩, singleton_subset_iff.2 ⟨p', hp', rfl⟩,
      disjoint_image_of_injective h.injective₁ hd⟩
  have sep₂ : ∀ q q', ψ₂ q ≠ ψ₂ q' → SeparatedNhds {ψ₂ q} {ψ₂ q'} := fun q q' e => by
    obtain ⟨U, V, hU, hV, hq, hq', hd⟩ := t2_separation (ne_of_apply_ne ψ₂ e)
    exact ⟨_, _, h.isOpenEmbedding₂.isOpenMap U hU, h.isOpenEmbedding₂.isOpenMap V hV,
      singleton_subset_iff.2 ⟨q, hq, rfl⟩, singleton_subset_iff.2 ⟨q', hq', rfl⟩,
      disjoint_image_of_injective h.injective₂ hd⟩
  have mixed : ∀ p q, ψ₁ p ≠ ψ₂ q → SeparatedNhds {ψ₁ p} {ψ₂ q} := fun p q e => by
    by_cases hp : ψ₁ p ∈ range ψ₂
    · obtain ⟨q', hq'⟩ := hp
      exact hq' ▸ sep₂ q' q (hq' ▸ e)
    by_cases hq : ψ₂ q ∈ range ψ₁
    · obtain ⟨p', hp'⟩ := hq
      exact hp' ▸ sep₁ p p' (hp' ▸ e)
    refine ⟨ψ₁ '' {a | (a : M₁) ∉ i₁ '' closedBall 0 (1 / 2)},
      ψ₂ '' {b | (b : M₂) ∉ i₂ '' closedBall 0 (1 / 2)},
      h.isOpenEmbedding₁.isOpenMap _
        (((isCompact_closedBall _ _).image h.disc₁.isOpenEmbedding.continuous).isClosed.isOpen_compl
          |>.preimage continuous_subtype_val),
      h.isOpenEmbedding₂.isOpenMap _
        (((isCompact_closedBall _ _).image h.disc₂.isOpenEmbedding.continuous).isClosed.isOpen_compl
          |>.preimage continuous_subtype_val), ?_, ?_, disjoint_left.2 ?_⟩
    · exact singleton_subset_iff.2 ⟨p, fun hp' => hp ((h.mem_range_iff p).2
        (image_mono (closedBall_subset_ball (by norm_num)) hp')), rfl⟩
    · refine singleton_subset_iff.2 ⟨q, fun ⟨v, hv, ev⟩ => hq ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      have hv0 : v ≠ 0 := fun e => q.2 (show (q : M₂) = i₂ 0 by rw [← ev, e])
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, hn.ne']
      exact ⟨⟨i₁ ((1 - ‖v‖) • (‖v‖⁻¹ • v)), fun e => smul_ne_zero (by linarith)
        (by simp [hn.ne', hv0]) (h.disc₁.isOpenEmbedding.injective e)⟩,
        (h.eq_iff _ q).2 ⟨_, hu, 1 - ‖v‖, ⟨by linarith, by linarith⟩, rfl,
          by simp [smul_smul, hn.ne', ev]⟩⟩
    · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, eab⟩
      obtain ⟨v, hv, ev, -⟩ := (h.eq_iff_of_notMem
        (fun ha' => ha (image_mono ball_subset_closedBall ha'))
        fun hb' => hb (image_mono ball_subset_closedBall hb')).1 eab.symm
      exact ha ⟨v, sphere_subset_closedBall hv, ev.symm⟩
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ : SeparatedNhds {x} {y} := by
    rcases h.exists_eq x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases h.exists_eq y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [sep₁ p q hxy, mixed p q hxy, (mixed q p hxy.symm).symm, sep₂ p q hxy]
  exact ⟨U, V, hU, hV, singleton_subset_iff.1 hx, singleton_subset_iff.1 hy, hd⟩

/-- A point of the first summand is a boundary point of the sum exactly if it is one of the
summand. -/
theorem isBoundaryPoint_iff₁ (p : puncturedAt I₁ (i₁ 0)) :
    I.IsBoundaryPoint (ψ₁ p) ↔ I₁.IsBoundaryPoint (p : M₁) :=
  ((h.isLocalDiffeomorph₁ p).isBoundaryPoint_iff (by simp)).symm.trans
    (((puncturedAt I₁ (i₁ 0)).isLocalDiffeomorph_val p).isBoundaryPoint_iff (n := ∞) (by simp))

end IsOrientedConnectedSumBy

end Canon
