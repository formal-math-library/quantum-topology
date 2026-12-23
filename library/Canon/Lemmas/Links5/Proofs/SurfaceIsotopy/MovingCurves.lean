/-
Isotopies of a compact surface that follow moving curves.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.CurveMotion
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.Isotopy
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Isotopies that follow moving curves

Disjoint simple closed curves and proper arcs move smoothly on a compact surface and stay disjoint
and embedded, the arcs transverse to the boundary.  Then an isotopy of the surface moves them, and
it fixes any given closed set that the curves do not meet.

## Main definitions

* `Links5.IsMovingCurves`: curves that move on a surface.

## Main results

* `Links5.IsMovingCurves.exists_isotopy`: the isotopy of the surface.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- Finitely many closed curves and arcs of a surface that move smoothly and at all times are
disjoint and embedded.  The closed curves lie inside the surface, and the arcs are transverse to the
boundary and have exactly their ends there.  The first argument is the time. -/
structure IsMovingCurves (c : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F) : Prop where
  loop_smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (c i)
  loop_periodic : ∀ i s, Function.Periodic (fun t => c i (s, t)) 1
  loop_interior : ∀ i q, (𝓡∂ 2).IsInteriorPoint (c i q)
  loop_velocity : ∀ i s t, mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => c i (s, t)) t (1 : ℝ) ≠ 0
  loop_injective : ∀ i j s t u, c i (s, t) = c j (s, u) → i = j ∧ ∃ k : ℤ, u = t + k
  arc_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (a i) (univ ×ˢ Icc 0 1)
  arc_interior : ∀ i s, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (a i (s, t))
  arc_boundary : ∀ i s, (𝓡∂ 2).IsBoundaryPoint (a i (s, 0)) ∧ (𝓡∂ 2).IsBoundaryPoint (a i (s, 1))
  arc_velocity : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => a i (s, t)) (Icc 0 1) t (1 : ℝ) ≠ 0
  arc_transverse : ∀ i s, ∀ t ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 2)
    (fun t => a i (s, t)) (Icc 0 1) t (1 : ℝ) ∉ Manifold.boundaryTangentSpace (𝓡∂ 2) (a i (s, t))
  arc_injective : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    a i (s, t) = a j (s, u) → i = j ∧ t = u
  disjoint : ∀ i j s t, ∀ u ∈ Icc (0 : ℝ) 1, c i (s, t) ≠ a j (s, u)

namespace IsMovingCurves

variable {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F} {B : Set F}

/-- The closed curves have period `1`. -/
theorem loop_add_intCast (h : IsMovingCurves c a) (i : Fin n) (s t : ℝ) (k : ℤ) :
    c i (s, t + k) = c i (s, t) := by
  simpa using (h.loop_periodic i s).int_mul k t

/-- Every point of a closed curve has a parameter between `0` and `1`. -/
theorem loop_fract (h : IsMovingCurves c a) (i : Fin n) (s t : ℝ) :
    c i (s, Int.fract t) = c i (s, t) := by
  rw [← h.loop_add_intCast i s (Int.fract t) ⌊t⌋, Int.fract_add_floor]

variable [T2Space F]

/-- A closed curve that does not pass through a point does not pass near it. -/
theorem eventually_loop_ne (h : IsMovingCurves c a) {i : Fin n} {s₀ : ℝ} {x₀ : F}
    (hi : ∀ t, c i (s₀, t) ≠ x₀) : ∀ᶠ q : ℝ × F in 𝓝 (s₀, x₀), ∀ t, c i (q.1, t) ≠ q.2 :=
  (eventually_forall_mem_of_eq (V := ∅) (h.loop_smooth i).continuous.continuousOn
    fun t _ ht => (hi t ht).elim).mono fun q hq t ht =>
      hq _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ((h.loop_fract i q.1 t).trans ht)

/-- An arc that does not pass through a point does not pass near it. -/
theorem eventually_arc_ne (h : IsMovingCurves c a) {i : Fin m} {s₀ : ℝ} {x₀ : F}
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, a i (s₀, t) ≠ x₀) :
    ∀ᶠ q : ℝ × F in 𝓝 (s₀, x₀), ∀ t ∈ Icc (0 : ℝ) 1, a i (q.1, t) ≠ q.2 :=
  (eventually_forall_mem_of_eq (V := ∅) (h.arc_smooth i).continuousOn
    fun t ht hxt => (hi t ht hxt).elim).mono fun _ hq t ht hqt => hq t ht hqt

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Near a point of a closed curve there are no other curves; a smooth family `g` of maps of the
surface moves the points of the curve, and a smooth function `τ` gives their parameters. -/
theorem exists_motion_of_loop (h : IsMovingCurves c a) (i : Fin n) (s₀ t₀ : ℝ) :
    ∃ (g : ℝ → ℝ → F → F) (τ : ℝ × F → ℝ), ∀ᶠ q : ℝ × F in 𝓝 (s₀, c i (s₀, t₀)),
      (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
      ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ τ q ∧
      (∀ j t, c j (q.1, t) = q.2 → c i (q.1, τ q) = q.2 ∧
        ∀ᶠ v in 𝓝 0, c j (q.1 + v, t) = g q.1 v q.2) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (q.1, t) ≠ q.2 := by
  obtain ⟨g, τ, V, hV, hg⟩ := exists_isFollowedAt_of_isInteriorPoint isOpen_univ
    (h.loop_smooth i).contMDiffOn (q₀ := (s₀, t₀)) (mem_univ _) (h.loop_interior i _)
    (h.loop_velocity i s₀ t₀)
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, c i (s₀, t) = c i (s₀, t₀) →
      {p : ℝ × ℝ | ∃ k : ℤ, (p.1, p.2 + k) ∈ V} ∈ 𝓝 (s₀, t) := fun t _ ht => by
    obtain ⟨k, rfl⟩ := (h.loop_injective i i s₀ t t₀ ht).2
    have hcont : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + k)) (𝓝 (s₀, t)) (𝓝 (s₀, t + k)) :=
      Continuous.tendsto (f := fun p : ℝ × ℝ => (p.1, p.2 + k)) (by fun_prop) _
    exact (hcont.eventually hV).mono fun p hp => ⟨k, hp⟩
  have hothers : ∀ᶠ q : ℝ × F in 𝓝 (s₀, c i (s₀, t₀)), ∀ j, j ≠ i → ∀ t, c j (q.1, t) ≠ q.2 :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun q hji => (hji hj).elim
      · exact (h.eventually_loop_ne fun t ht =>
          hj (h.loop_injective j i s₀ t t₀ ht).1).mono fun q hq _ => hq
  have harcs : ∀ᶠ q : ℝ × F in 𝓝 (s₀, c i (s₀, t₀)), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      a j (q.1, t) ≠ q.2 :=
    eventually_all.2 fun j => h.eventually_arc_ne fun t ht hjt =>
      h.disjoint i j s₀ t₀ t ht hjt.symm
  refine ⟨g, τ, ?_⟩
  filter_upwards [hg, eventually_forall_mem_of_eq (h.loop_smooth i).continuous.continuousOn hW,
    hothers, harcs] with q hq hqW hqo hqa
  refine ⟨hq.1, hq.2.1, fun j t hjt => ?_, hqa⟩
  obtain rfl : j = i := by_contra fun hj => hqo j hj t hjt
  obtain ⟨k, hk⟩ := hqW _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    ((h.loop_fract j q.1 t).trans hjt)
  have hkt : c j (q.1, Int.fract t + k) = q.2 := by rw [h.loop_add_intCast, h.loop_fract, hjt]
  obtain ⟨hτ, hfol⟩ := hq.2.2 _ (mem_univ _) hk hkt
  refine ⟨hτ ▸ hkt, ?_⟩
  simpa only [h.loop_add_intCast, h.loop_fract] using hfol

/-- Near a point of an arc there are no other curves; a smooth family `g` of maps of the surface
moves the points of the arc, and a smooth function `τ` gives their parameters. -/
theorem exists_motion_of_arc (h : IsMovingCurves c a) (i : Fin m) (s₀ : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (g : ℝ → ℝ → F → F) (τ : ℝ × F → ℝ), ∀ᶠ q : ℝ × F in 𝓝 (s₀, a i (s₀, t₀)),
      (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
      ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ τ q ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (q.1, t) = q.2 → j = i ∧ τ q = t ∧
        ∀ᶠ v in 𝓝 0, a j (q.1 + v, t) = g q.1 v q.2) ∧ ∀ j t, c j (q.1, t) ≠ q.2 := by
  obtain ⟨g, τ, V, hV, hg⟩ := exists_isFollowedAt_of_arc (h.arc_smooth i) (h.arc_interior i)
    (h.arc_boundary i) (h.arc_velocity i) (h.arc_transverse i) s₀ ht₀
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, a i (s₀, t) = a i (s₀, t₀) → V ∈ 𝓝 (s₀, t) :=
    fun t ht hjt => (h.arc_injective i i s₀ t ht t₀ ht₀ hjt).2 ▸ hV
  have hothers : ∀ᶠ q : ℝ × F in 𝓝 (s₀, a i (s₀, t₀)), ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1,
      a j (q.1, t) ≠ q.2 :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun q hji => (hji hj).elim
      · exact (h.eventually_arc_ne fun t ht hjt =>
          hj (h.arc_injective j i s₀ t ht t₀ ht₀ hjt).1).mono fun q hq _ => hq
  have hloops : ∀ᶠ q : ℝ × F in 𝓝 (s₀, a i (s₀, t₀)), ∀ j t, c j (q.1, t) ≠ q.2 :=
    eventually_all.2 fun j => h.eventually_loop_ne fun t => h.disjoint j i s₀ t t₀ ht₀
  refine ⟨g, τ, ?_⟩
  filter_upwards [hg, eventually_forall_mem_of_eq (h.arc_smooth i).continuousOn hW,
    hothers, hloops] with q hq hqW hqo hqa
  refine ⟨hq.1, hq.2.1, fun j t ht hjt => ?_, hqa⟩
  obtain rfl : j = i := by_contra fun hj => hqo j hj t ht hjt
  exact ⟨rfl, hq.2.2 t ht (hqW t ht hjt) hjt⟩

/-- Near each time and each point of the surface, a smooth family of maps of the surface moves the
points of moving curves and fixes those of a closed set that the curves do not meet. -/
theorem exists_motion (h : IsMovingCurves c a) (hB : IsClosed B)
    (hc : ∀ i q, c i q ∉ B) (ha : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, a i (s, t) ∉ B) (s₀ : ℝ) (x₀ : F) :
    ∃ g : ℝ → ℝ → F → F, ∀ᶠ q : ℝ × F in 𝓝 (s₀, x₀),
      (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
      (∀ i t, c i (q.1, t) = q.2 → ∀ᶠ v in 𝓝 0, c i (q.1 + v, t) = g q.1 v q.2) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, a i (q.1, t) = q.2 →
        ∀ᶠ v in 𝓝 0, a i (q.1 + v, t) = g q.1 v q.2) ∧
      ∀ b ∈ B, b = q.2 → ∀ᶠ v in 𝓝 0, b = g q.1 v q.2 := by
  have hBfar : x₀ ∉ B → ∀ᶠ q : ℝ × F in 𝓝 (s₀, x₀), q.2 ∉ B := fun hx =>
    (hB.isOpen_compl.preimage continuous_snd).mem_nhds (x := (s₀, x₀)) hx
  by_cases hx : ∃ i t, c i (s₀, t) = x₀
  · obtain ⟨i, t₀, rfl⟩ := hx
    obtain ⟨g, τ, hg⟩ := h.exists_motion_of_loop i s₀ t₀
    refine ⟨g, ?_⟩
    filter_upwards [hg, hBfar (hc i _)] with q hq hqB
    exact ⟨hq.1, fun j t hjt => (hq.2.2.1 j t hjt).2, fun j t ht hjt => (hq.2.2.2 j t ht hjt).elim,
      fun b hb hbq => (hqB (hbq ▸ hb)).elim⟩
  by_cases hx' : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, a i (s₀, t) = x₀
  · obtain ⟨i, t₀, ht₀, rfl⟩ := hx'
    obtain ⟨g, τ, hg⟩ := h.exists_motion_of_arc i s₀ ht₀
    refine ⟨g, ?_⟩
    filter_upwards [hg, hBfar (ha i s₀ t₀ ht₀)] with q hq hqB
    exact ⟨hq.1, fun j t hjt => (hq.2.2.2 j t hjt).elim,
      fun j t ht hjt => (hq.2.2.1 j t ht hjt).2.2, fun b hb hbq => (hqB (hbq ▸ hb)).elim⟩
  · push Not at hx hx'
    refine ⟨fun _ _ x => x, ?_⟩
    filter_upwards [eventually_all.2 fun i => h.eventually_loop_ne (hx i),
      eventually_all.2 fun i => h.eventually_arc_ne (hx' i)] with q hqc hqa
    exact ⟨⟨contMDiffAt_snd, rfl⟩, fun i t hit => (hqc i t hit).elim,
      fun i t ht hit => (hqa i t ht hit).elim, fun b _ hbq => Eventually.of_forall fun _ => hbq⟩

/-- **Isotopies that follow moving curves.**  An isotopy of a compact surface moves given moving
curves from their position at time `0` to that at time `1`, and fixes the points of a given closed
set that the curves do not meet. -/
theorem exists_isotopy [CompactSpace F] (h : IsMovingCurves c a) (hB : IsClosed B)
    (hc : ∀ i q, c i q ∉ B) (ha : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, a i (s, t) ∉ B) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧ (∀ t, ∀ b ∈ B, Φ (t, b) = (t, b)) ∧
      (∀ i t, Φ (1, c i (0, t)) = (1, c i (1, t))) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ (1, a i (0, t)) = (1, a i (1, t)) := by
  -- the curves go to and fro, periodically
  set β : ℝ → ℝ := fun s => (1 - Real.cos s) / (1 - Real.cos 1) with hβ
  have hβs : ContDiff ℝ ∞ β := (contDiff_const.sub Real.contDiff_cos).div_const _
  have hβ0 : β 0 = 0 := by simp [hβ]
  have hβ1 : β 1 = 1 := div_self (by linarith [Real.cos_one_le])
  have hβp : ∀ s, β (s + 2 * π) = β s := fun s => by simp [hβ]
  have hβt : ∀ s, Tendsto (fun v => β (s + v) - β s) (𝓝 0) (𝓝 0) := fun s =>
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨Φ, h1, h0, hΦ⟩ := exists_isotopy_of_moving
    (c := fun i : (Fin n × ℝ) ⊕ (Fin m × Icc (0 : ℝ) 1) ⊕ B => fun s =>
      Sum.elim (fun i => c i.1 (β s, i.2)) (Sum.elim (fun i => a i.1 (β s, i.2)) (↑)) i)
    (by rintro (i | i | i) s <;> simp [hβp]) fun s₀ x₀ => by
      obtain ⟨g, hg⟩ := h.exists_motion hB hc ha (β s₀) x₀
      have hβx : Tendsto (fun q : ℝ × F => (β q.1, q.2)) (𝓝 (s₀, x₀)) (𝓝 (β s₀, x₀)) :=
        Continuous.tendsto (f := fun q : ℝ × F => (β q.1, q.2)) (by fun_prop) _
      refine ⟨fun s v x => g (β s) (β (s + v) - β s) x, ?_⟩
      filter_upwards [hβx.eventually hg] with q hq
      refine ⟨?_, by simpa using hq.1.2, ?_⟩
      · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (p.1 + p.2) - β p.1 := by fun_prop
        have hp : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => p :=
          contMDiff_fst.prodMk_space contMDiff_snd
        exact ContMDiffAt.comp_of_eq (g := fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) hq.1.1
          ((((hβs.contMDiff.comp contMDiff_fst).prodMk (h2.contMDiff.comp hp)).comp
            contMDiff_fst).prodMk contMDiff_snd).contMDiffAt (by simp)
      · rintro (i | i | i) hi
        · have := (hβt q.1).eventually (hq.2.1 i.1 i.2 hi)
          simpa using this
        · have := (hβt q.1).eventually (hq.2.2.1 i.1 i.2 i.2.2 hi)
          simpa using this
        · exact (hβt q.1).eventually (hq.2.2.2 i i.2 hi)
  refine ⟨Φ, h1, h0, fun t b hb => hΦ (Sum.inr (Sum.inr ⟨b, hb⟩)) t, fun i t => ?_,
    fun i t ht => ?_⟩
  · simpa [hβ0, hβ1] using hΦ (Sum.inl (i, t)) 1
  · simpa [hβ0, hβ1] using hΦ (Sum.inr (Sum.inl (i, ⟨t, ht⟩))) 1

/-- A function on the points of the curves that is smooth in their parameters agrees there with a
smooth function on the surface. -/
theorem exists_contMDiff_eq [SigmaCompactSpace F] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (h : IsMovingCurves c a) (s₀ : ℝ) {f : F → V}
    (hc : ∀ i, ContDiff ℝ ∞ fun t => f (c i (s₀, t)))
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun t => f (a i (s₀, t))) (Icc 0 1)) :
    ∃ G : F → V, ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ G ∧ (∀ i t, G (c i (s₀, t)) = f (c i (s₀, t))) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G (a i (s₀, t)) = f (a i (s₀, t)) := by
  set C : Set F := (⋃ i, (fun t => c i (s₀, t)) '' Icc 0 1) ∪ ⋃ i, (fun t => a i (s₀, t)) '' Icc 0 1
    with hC
  have hcC : ∀ i t, c i (s₀, t) ∈ C := fun i t => Or.inl (mem_iUnion.2 ⟨i, Int.fract t,
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h.loop_fract i s₀ t⟩)
  have haC : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, a i (s₀, t) ∈ C := fun i t ht =>
    Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hclosed : IsClosed C := by
    refine (isClosed_iUnion_of_finite fun i => ?_).union (isClosed_iUnion_of_finite fun i => ?_)
    · exact (isCompact_Icc.image ((h.loop_smooth i).continuous.comp (by fun_prop))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn ((h.arc_smooth i).continuousOn.comp (by fun_prop)
        fun t ht => ⟨mem_univ _, ht⟩)).isClosed
  have hι : ∀ x : F, Tendsto (fun y : F => (s₀, y)) (𝓝 x) (𝓝 (s₀, x)) := fun x =>
    Continuous.tendsto (by fun_prop) x
  obtain ⟨G, hG, hGf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡∂ 2) hclosed
    (f := f) fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨i, t₀, -, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨g, τ, hg⟩ := h.exists_motion_of_loop i s₀ t₀
        refine ⟨_, (hι _).eventually hg, fun y => f (c i (s₀, τ (s₀, y))), fun y hy => ?_, ?_⟩
        · exact ((hc i).contMDiff.contMDiffAt.comp y (hy.2.1.comp y
            (contMDiffAt_const.prodMk contMDiffAt_id))).contMDiffWithinAt
        · rintro y ⟨hy, hyC | hyC⟩
          · obtain ⟨j, t, -, hjt⟩ := mem_iUnion.1 hyC
            exact congrArg f (hy.2.2.1 j t hjt).1
          · obtain ⟨j, t, ht, hjt⟩ := mem_iUnion.1 hyC
            exact (hy.2.2.2 j t ht hjt).elim
      · obtain ⟨i, t₀, ht₀, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨g, τ, hg⟩ := h.exists_motion_of_arc i s₀ ht₀
        obtain ⟨e, he, hef⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
          (P := ℝ) convex_univ (by simp) isClosed_univ zero_lt_one
          (f := fun q => f (a i (s₀, q.2))) ((ha i).comp contDiff_snd.contDiffOn fun q hq => hq.2)
        rw [univ_prod_univ, contDiffOn_univ] at he
        refine ⟨_, (hι _).eventually hg, fun y => e (0, τ (s₀, y)), fun y hy => ?_, ?_⟩
        · exact (he.contMDiff.contMDiffAt.comp y (contMDiffAt_const.prodMk_space (hy.2.1.comp y
            (contMDiffAt_const.prodMk contMDiffAt_id)))).contMDiffWithinAt
        · rintro y ⟨hy, hyC | hyC⟩
          · obtain ⟨j, t, -, hjt⟩ := mem_iUnion.1 hyC
            exact (hy.2.2.2 j t hjt).elim
          · obtain ⟨j, t, ht, hjt⟩ := mem_iUnion.1 hyC
            obtain ⟨rfl, hτ, -⟩ := hy.2.2.1 j t ht hjt
            simp only [hτ, hef 0 (mem_univ _) t ht]
            exact congrArg f hjt
  exact ⟨G, hG, fun i t => hGf (hcC i t), fun i t ht => hGf (haC i t ht)⟩

end IsMovingCurves

end Links5
