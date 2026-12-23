/-
A solution with a trajectory glued at its late end: the half-line of solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedBorder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Speed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFraming

/-!
# The half-line of a broken solution

A solution of a time dependent equation, which is the equation of trajectories after the time `1`,
and a trajectory starting at its late end are spliced in the time of the solution: all the spliced
paths are then approximate solutions of one equation.  With the solution regular and the
trajectory bordered by a function looking at a bounded interval of times, long spliced paths have
exactly one small correction in the kernel of the moved function.  The corrected paths form a
continuous injective half-line of solutions, each with a bordered linearisation.  The first piece
may be bordered as well, by a function which is then carried along unmoved.  The linearised
equations may carry further terms `E`, such as those of a gauge condition at the spliced path, and
weights which are `1` on the neck, so that the corrections decay at both ends at one rate.

* `FarTopology.InstantonClosed.shiftPath`: a path moved in time.
* `FarTopology.InstantonClosed.exists_shiftedSplice`: the spliced paths in the time of the
  solution.
* `FarTopology.InstantonClosed.exists_shiftedBorder`: their bordered equations.
* `FarTopology.InstantonClosed.exists_gluedPair`: the half-line of solutions, the first piece
  bordered as well.
* `FarTopology.InstantonClosed.exists_gluedEnd`: the half-line of solutions at a regular solution.
-/

open Set Filter Topology
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- A bounded path moved in time by `h`. -/
def shiftPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : ℝ) :
    (ℝ →ᵇ Z) →L[ℝ] (ℝ →ᵇ Z) :=
  BoundedContinuousFunction.compContinuousCLM Z ℝ (ContinuousMap.addRight h)

/-- The value of a moved path. -/
@[simp]
theorem shiftPath_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : ℝ)
    (v : ℝ →ᵇ Z) (t : ℝ) : shiftPath h v t = v (t + h) :=
  rfl

/-- Moving in time does not enlarge a path. -/
theorem norm_shiftPath_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : ℝ)
    (v : ℝ →ᵇ Z) : ‖shiftPath h v‖ ≤ ‖v‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg v)).2 fun t => v.norm_coe_le_norm (t + h)

/-- Two moves in time make one. -/
theorem shiftPath_shiftPath {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h h' : ℝ)
    (v : ℝ →ᵇ Z) : shiftPath h (shiftPath h' v) = shiftPath (h + h') v :=
  BoundedContinuousFunction.ext fun t => by simp [add_assoc]

/-- A path moved there and back is the path. -/
theorem shiftPath_shiftPath_of_add_eq_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {h h' : ℝ} (hh : h + h' = 0) (v : ℝ →ᵇ Z) : shiftPath h (shiftPath h' v) = v :=
  BoundedContinuousFunction.ext fun t => by simp [add_assoc, hh]

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H}
  {A : ℝ → S →ₗ[ℝ] H} {A₁ : S →ₗ[ℝ] H}

/-- A function of paths that looks at a bounded interval and moves slowly with it gives slowly
moving functions. -/
theorem norm_comp_shiftPath_sub_le {Q : (ℝ →ᵇ H) →L[ℝ] Y} {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ h v, ‖Q (shiftPath h v) - Q v‖ ≤ q * |h| * ‖v‖) (T T' : ℝ) :
    ‖Q.comp (shiftPath T) - Q.comp (shiftPath T')‖ ≤ q * |T - T'| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h := hQ (T - T') (shiftPath T' v)
  rw [shiftPath_shiftPath, sub_add_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) (by positivity))

variable {b : H} {p d p' d' g g' : ℝ → H} {C δ : ℝ} {G : ℝ → H → H} {G₁ : H → H}

/-- **The spliced paths in the time of the solution**: approximate solutions of its equation with
exponentially small and slowly varying errors. -/
theorem exists_shiftedSplice (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    (hA : ∀ s, 1 ≤ s → A s = A₁) (hG : ∀ s, 1 ≤ s → G s = G₁) {K : ℝ≥0}
    (hG₁ : LipschitzOnWith K G₁ (Metric.closedBall 0 C))
    (hwp : IsWeakPath i A 0 (fun s => g s - G s (p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - G₁ (p' s)) p') :
    ∃ (P a : ℝ → ℝ →ᵇ H) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ T, 2 ≤ T →
      (∀ s, P T s = preglue b p p' T (s - T)) ∧
      IsWeakPath i A 0 (fun s => preglue 0 g g' T (s - T) + a T s - G s (P T s)) (P T) ∧
      (∀ s, 1 ≤ |s - T| → a T s = 0) ∧ ‖P T‖ ≤ C ∧ ‖a T‖ ≤ C₁ * Real.exp (-δ * T) ∧
      ∀ T', T ≤ T' →
        ‖P T - P T'‖ ≤ C₁ * |T - T'| ∧ ‖a T - a T'‖ ≤ C₁ * Real.exp (-δ * T) * |T - T'| := by
  obtain ⟨a, C₀, hC₀, ha⟩ := exists_gluedDefect_family hp hp' hδ hG
    (G' := fun _ => G₁) (fun _ _ => rfl) hG₁
  obtain ⟨L, hL, hP⟩ := exists_norm_preglue_sub_le hp hp'
  have hC := hp.nonneg
  have hPc : ∀ T, Continuous fun s => preglue b p p' T (s - T) := fun T =>
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun t t' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL, Real.norm_eq_abs]
      simpa [sub_sub_sub_cancel_right] using hP T T (t - T) (t' - T)).continuous
  refine ⟨fun T => BoundedContinuousFunction.ofNormedAddCommGroup _ (hPc T) C fun s =>
      norm_preglue_le hp hp' T (s - T), fun T => shiftPath (-T) (a T), 2 * L + 2 * C₀,
    by positivity, fun T hT => ?_⟩
  obtain ⟨hval, hsize, htime, hlen⟩ := ha T hT
  refine ⟨fun s => rfl, ?_, fun s hs => ?_, ?_, ?_, fun T' hT' => ⟨?_, ?_⟩⟩
  · have hw := (isWeakPath_preglue (g := g) (g' := g') (b := b) (T := T) (G := G)
      (G' := fun _ => G₁) (A := fun t => A (t + T)) (A₁ := fun _ => A₁)
      hwp hwp' (fun t _ => rfl) (fun t ht => hA _ (by linarith))).comp_add_time (-T)
    have eG : ∀ s, gluedField G (fun _ => G₁) T (s - T) = G s := fun s => by
      unfold gluedField
      split
      · rw [sub_add_cancel]
      · rw [hG s (by linarith)]
    convert hw using 1
    · funext s
      rw [neg_add_cancel_right]
    · funext s
      rfl
    · funext s
      rw [← sub_eq_add_neg, eG, shiftPath_apply, hval, ← sub_eq_add_neg]
      rfl
    · funext s
      rw [← sub_eq_add_neg]
      rfl
  · rw [shiftPath_apply, hval, ← sub_eq_add_neg, gluedDefect_eq_zero b p p' G _ T hs]
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC _
  · exact (norm_shiftPath_le _ _).trans (hsize.trans (mul_le_mul_of_nonneg_right
      (by linarith) (Real.exp_pos _).le))
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    refine (hP T T' (s - T) (s - T')).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm T' T]
    nlinarith [abs_nonneg (T - T'), mul_nonneg hC₀ (abs_nonneg (T - T'))]
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    have h1 := htime (s + -T) (s + -T')
    rw [add_sub_add_left_eq_sub, neg_sub_neg, abs_sub_comm T' T] at h1
    have h2 := ((a T - a T').norm_coe_le_norm (s + -T')).trans (hlen T' hT')
    refine (norm_sub_le_norm_sub_add_norm_sub _ (a T (s + -T')) _).trans
      ((add_le_add h1 h2).trans ?_)
    have := mul_nonneg (mul_nonneg hL (Real.exp_pos (-δ * T)).le) (abs_nonneg (T - T'))
    nlinarith

variable {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

variable [CompleteSpace H] {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)}
  {R₁ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)} {Q₁ : (ℝ →ᵇ H) →L[ℝ] Y}
  {R₀ : (ℝ →ᵇ H) × Y₀ →L[ℝ] (ℝ →ᵇ H)} {Q₀ : (ℝ →ᵇ H) →L[ℝ] Y₀}

/-- **The bordered equations along the spliced paths.**  Near the operators of the two pieces,
each on its side, the equation bordered by the function of the first piece and the moved function
of the second is bounded below and solvable, with one bound. -/
theorem exists_shiftedBorder (hA : ∀ s, 1 ≤ s → A s = A₁) {r₀ r : ℝ}
    (hR₀ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B₀ w.1 v ∧ Q₀ v = w.2) ↔ v = R₀ w)
    (hQr₀ : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r₀ → v s = w s) → Q₀ v = Q₀ w)
    (hR₁ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i (fun _ => A₁) B₁ w.1 v ∧ Q₁ v = w.2) ↔ v = R₁ w)
    (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w) :
    ∃ c L ε : ℝ, 0 ≤ c ∧ 1 ≤ L ∧ 0 < ε ∧ ∀ T, L ≤ T → ∀ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ s, s ≤ T + L → ‖B s - B₀ s‖ ≤ ε) →
      (∀ s, T - L ≤ s → ‖B s - B₁ (s - 2 * T)‖ ≤ ε) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
        ‖v‖ ≤ c * (‖f‖ + ‖(Q₀ v, Q₁ (shiftPath (2 * T) v))‖)) ∧
      ∀ (f : ℝ →ᵇ H) (y : Y₀ × Y),
        ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ (Q₀ v, Q₁ (shiftPath (2 * T) v)) = y := by
  set c := ‖R₀‖ + ‖R₁‖ with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨L, ε, η, hL, hε, hη, hlow⟩ := exists_norm_le_of_gluedBorder (i := i)
    (P := Fin 0 → ℝ) (P' := Fin 0 → ℝ) (Y := Y₀) (Y' := Y) (S := S) hc0
  obtain ⟨L', ε', η', hL', hε', hη', hex⟩ := exists_solution_of_gluedBorder (i := i)
    (P := Fin 0 → ℝ) (P' := Fin 0 → ℝ) (Y := Y₀) (Y' := Y) (S := S) hc0
  set M := max 1 (max L L') with hM
  refine ⟨8 * c, 2 * M + |r| + |r₀| + 1, min ε ε', by positivity,
    by linarith [le_max_left 1 (max L L'), abs_nonneg r, abs_nonneg r₀], lt_min hε hε',
    fun T hT B hn₀ hn₁ => ?_⟩
  have hM1 : 1 ≤ M := le_max_left _ _
  have hLM : L ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hL'M : L' ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  -- The two pieces in the time centred at the neck.
  let Bt := B.compContinuous (ContinuousMap.addRight T)
  let Bp := B₀.compContinuous (ContinuousMap.addRight T)
  let Bp' := B₁.compContinuous (ContinuousMap.addRight (-T))
  have hzero : ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin 0 → ℝ)
      (L : (Fin 0 → ℝ) →L[ℝ] E), L x = 0 := fun x L => by
    rw [Subsingleton.elim x 0, map_zero]
  have hpiece₀ : ∀ (f v : ℝ →ᵇ H) (y : Y₀),
      (IsWeakPath i (fun t => A (t + T)) Bp f v ∧ Q₀ (shiftPath (-T) v) = y) ↔
        v = shiftPath T (R₀ (shiftPath (-T) f, y)) := by
    intro f v y
    constructor <;> intro h
    · have h' := h.1.comp_add_time (-T)
      have h'' : IsWeakPath i A B₀ (shiftPath (-T) f) (shiftPath (-T) v) := by
        convert h' using 1 <;> funext s <;> simp [Bp, neg_add_cancel_right]
      rw [← (hR₀ (shiftPath (-T) f, y) _).1 ⟨h'', h.2⟩,
        shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel T)]
    · subst h
      obtain ⟨hw, hy⟩ := (hR₀ (shiftPath (-T) f, y) _).2 rfl
      refine ⟨?_, by rwa [shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel T)]⟩
      convert hw.comp_add_time T using 1 <;> funext s <;> simp [Bp, add_neg_cancel_right]
  have hpiece₁ : ∀ (f v : ℝ →ᵇ H) (y : Y),
      (IsWeakPath i (fun _ => A₁) Bp' f v ∧ Q₁ (shiftPath T v) = y) ↔
        v = shiftPath (-T) (R₁ (shiftPath T f, y)) := by
    intro f v y
    constructor <;> intro h
    · have h' : IsWeakPath i (fun _ => A₁) B₁ (shiftPath T f) (shiftPath T v) := by
        convert h.1.comp_add_time T using 1 <;> funext s <;> simp [Bp', add_neg_cancel_right]
      rw [← (hR₁ (shiftPath T f, y) _).1 ⟨h', h.2⟩,
        shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel T)]
    · subst h
      obtain ⟨hw, hy⟩ := (hR₁ (shiftPath T f, y) _).2 rfl
      refine ⟨?_, by rwa [shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel T)]⟩
      convert hw.comp_add_time (-T) using 1 <;> funext s <;> simp [Bp', neg_add_cancel_right]
  have hB₀ : ∀ t, t ≤ M → ‖Bt t - Bp t‖ ≤ min ε ε' := fun t ht =>
    hn₀ (t + T) (by linarith [abs_nonneg r, abs_nonneg r₀])
  have hB₁ : ∀ t, -M ≤ t → ‖Bt t - Bp' t‖ ≤ min ε ε' := fun t ht => by
    have h := hn₁ (t + T) (by linarith [abs_nonneg r, abs_nonneg r₀])
    rwa [show t + T - 2 * T = t + -T by ring] at h
  have hA₁ : ∀ t, -M ≤ t → A (t + T) = A₁ := fun t ht =>
    hA _ (by linarith [abs_nonneg r, abs_nonneg r₀])
  have hQ₀ : ∀ v w : ℝ →ᵇ H, (∀ t, t ≤ -M → v t = w t) →
      Q₀ (shiftPath (-T) v) = Q₀ (shiftPath (-T) w) := fun v w h => hQr₀ _ _ fun s hs =>
    h (s + -T) (by linarith [(abs_le.1 hs).2, le_abs_self r₀, abs_nonneg r])
  have hQ₁ : ∀ v w : ℝ →ᵇ H, (∀ t, M ≤ t → v t = w t) → Q₁ (shiftPath T v) = Q₁ (shiftPath T w) :=
    fun v w h => hQr _ _ fun s hs =>
      h (s + T) (by linarith [(abs_le.1 hs).1, le_abs_self r, abs_nonneg r₀])
  -- Solutions in the time of the solution piece are those in the centred time, moved.
  have hcentre : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
      IsWeakPath i (fun t => A (t + T)) Bt (shiftPath T f) (shiftPath T v) := fun f v h =>
    h.comp_add_time T
  have hzs : ∀ v : ℝ →ᵇ H, shiftPath 0 v = v := fun v =>
    BoundedContinuousFunction.ext fun t => by simp
  constructor
  · intro f v hv
    have hb := hlow (fun t => A (t + T)) (fun t => A (t + T)) (fun _ => A₁) Bt Bp Bp' 0 0
      (Q₀.comp (shiftPath (-T))) (Q₁.comp (shiftPath T)) 0 0
      (fun g u x hu => by
        rw [hzero x 0, sub_zero] at hu
        rw [(hpiece₀ g u _).1 ⟨hu, rfl⟩, Subsingleton.elim x 0, norm_zero, add_zero]
        refine (norm_shiftPath_le _ _).trans ((R₀.le_opNorm _).trans ?_)
        refine mul_le_mul (le_add_of_nonneg_right R₁.opNorm_nonneg) ?_ (norm_nonneg _) hc0
        rw [Prod.norm_def, ← (hpiece₀ g u _).1 ⟨hu, rfl⟩]
        refine max_le ((norm_shiftPath_le _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
          (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
        simp)
      (fun g u x hu => by
        rw [hzero x 0, sub_zero] at hu
        rw [(hpiece₁ g u _).1 ⟨hu, rfl⟩, Subsingleton.elim x 0, norm_zero, add_zero]
        refine (norm_shiftPath_le _ _).trans ((R₁.le_opNorm _).trans ?_)
        refine mul_le_mul (le_add_of_nonneg_left R₀.opNorm_nonneg) ?_ (norm_nonneg _) hc0
        rw [Prod.norm_def, ← (hpiece₁ g u _).1 ⟨hu, rfl⟩]
        refine max_le ((norm_shiftPath_le _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
          (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
        simp)
      (fun _ _ => rfl) (fun t ht => hA₁ t (by linarith))
      (fun t ht => (hB₀ t (ht.trans hLM)).trans (min_le_left _ _))
      (fun t ht => (hB₁ t (by linarith)).trans (min_le_left _ _))
      (fun _ _ _ => by simp; positivity) (fun _ _ _ => by simp; positivity)
      (fun u w h => hQ₀ u w fun t ht => h t (by linarith))
      (fun u w h => hQ₁ u w fun t ht => h t (by linarith))
      (shiftPath T f) (shiftPath T v) 0 0 (by simpa using hcentre f v hv)
    have hQ : Q₁ (shiftPath T (shiftPath T v)) = Q₁ (shiftPath (2 * T) v) := by
      rw [shiftPath_shiftPath, two_mul]
    have hQ' : Q₀ (shiftPath (-T) (shiftPath T v)) = Q₀ v := by
      rw [shiftPath_shiftPath, neg_add_cancel, hzs]
    have hv' : ‖v‖ = ‖shiftPath T v‖ := le_antisymm (by
      have h := norm_shiftPath_le (-T) (shiftPath T v)
      rwa [shiftPath_shiftPath, neg_add_cancel, hzs] at h)
      (norm_shiftPath_le _ _)
    simp only [norm_zero, add_zero, map_zero, ContinuousLinearMap.comp_apply, hQ, hQ'] at hb
    rw [hv', show 8 * c = 4 * c * 2 by ring, mul_assoc]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [norm_shiftPath_le T f, norm_nonneg f,
      norm_fst_le (Q₀ v, Q₁ (shiftPath (2 * T) v)), norm_snd_le (Q₀ v, Q₁ (shiftPath (2 * T) v))]
  · intro f y
    let E₀ : (ℝ →ᵇ H) × Y₀ →L[ℝ] (ℝ →ᵇ H) × (Fin 0 → ℝ) :=
      ((shiftPath T).comp (R₀.comp
        (((shiftPath (-T)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _)))).prod 0
    let E₁ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × (Fin 0 → ℝ) :=
      ((shiftPath (-T)).comp (R₁.comp
        (((shiftPath T).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _)))).prod 0
    obtain ⟨v, x, x', hv, hy₀, hy⟩ := hex (fun t => A (t + T)) (fun t => A (t + T)) (fun _ => A₁)
      Bt Bp Bp' 0 0 (Q₀.comp (shiftPath (-T))) (Q₁.comp (shiftPath T)) 0 0 E₀ E₁
      (fun w => by simpa [E₀] using (hpiece₀ w.1 _ w.2).2 rfl)
      (fun w => by simpa [E₁] using (hpiece₁ w.1 _ w.2).2 rfl)
      (ContinuousLinearMap.opNorm_le_bound _ hc0 fun w => by
        simp only [E₀, ContinuousLinearMap.prod_apply]
        refine max_le ((norm_shiftPath_le _ _).trans ((R₀.le_opNorm _).trans ?_))
          (by simp; positivity)
        exact mul_le_mul (le_add_of_nonneg_right R₁.opNorm_nonneg)
          (max_le ((norm_shiftPath_le _ _).trans (norm_fst_le w)) (norm_snd_le w))
          (norm_nonneg _) hc0)
      (ContinuousLinearMap.opNorm_le_bound _ hc0 fun w => by
        simp only [E₁, ContinuousLinearMap.prod_apply]
        refine max_le ((norm_shiftPath_le _ _).trans ((R₁.le_opNorm _).trans ?_))
          (by simp; positivity)
        exact mul_le_mul (le_add_of_nonneg_left R₀.opNorm_nonneg)
          (max_le ((norm_shiftPath_le _ _).trans (norm_fst_le w)) (norm_snd_le w))
          (norm_nonneg _) hc0)
      (fun _ _ => rfl) (fun t ht => hA₁ t (by linarith))
      (fun t ht => (hB₀ t (ht.trans hL'M)).trans (min_le_right _ _))
      (fun t ht => (hB₁ t (by linarith)).trans (min_le_right _ _))
      (fun _ _ _ => by simp; positivity) (fun _ _ _ => by simp; positivity)
      (fun u w h => hQ₀ u w fun t ht => h t (by linarith))
      (fun u w h => hQ₁ u w fun t ht => h t (by linarith))
      (shiftPath T f) y.1 y.2
    refine ⟨shiftPath (-T) v, ?_, Prod.ext ?_ ?_⟩
    · convert hv.comp_add_time (-T) using 1 <;> funext s <;>
        simp [Bt, neg_add_cancel_right]
    · simpa using hy₀
    · show Q₁ (shiftPath (2 * T) (shiftPath (-T) v)) = y.2
      rw [show (2 * T) = T + T by ring, ← shiftPath_shiftPath, shiftPath_shiftPath T (-T) v,
        add_neg_cancel, hzs]
      simpa using hy

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Beside the neck a perturbed spliced path is near each piece on its side. -/
theorem norm_preglue_add_sub_le [NormedSpace ℝ H] (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ) {L T s : ℝ}
    (hL : 0 ≤ L) (hT : L + 2 ≤ T) (x : H) :
    (s ≤ T + L →
        ‖preglue b p p' T (s - T) + x - p s‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) ∧
      (T - L ≤ s → ‖preglue b p p' T (s - T) + x - p' (s - 2 * T)‖ ≤
        2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) := by
  have hC := hp.nonneg
  have hexp : ∀ {u : ℝ}, T - L - 1 ≤ u →
      C * Real.exp (-δ * u) ≤ C * Real.exp (-δ * (T - L - 1)) := fun hu =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC
  rw [preglue_eq, sub_add_cancel, show s - T - T = s - 2 * T by ring]
  have hI := spliceCutOff_mem (s - T)
  have hmid : T - L - 1 ≤ s → s ≤ T + L + 1 →
      ‖p s - p' (s - 2 * T)‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) := fun h1 h2 => by
    have e1 := hp.norm_sub_le s (by linarith)
    have e2 := hp'.norm_sub_le (2 * T - s) (by linarith)
    rw [neg_sub] at e2
    have e3 := norm_sub_le_norm_sub_add_norm_sub (p s) b (p' (s - 2 * T))
    rw [norm_sub_rev b] at e3
    linarith [hexp (u := s) h1, hexp (u := 2 * T - s) (by linarith)]
  have hkey : ∀ (χ : ℝ) (w : H), 0 ≤ χ → χ ≤ 1 →
      (χ ≠ 0 → ‖w‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1))) →
      ‖χ • w + x‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖ := fun χ w h0 h1 hw => by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg h0]
    rcases eq_or_ne χ 0 with h | h
    · rw [h, zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hw h)
  constructor
  · intro hs
    rw [show spliceCutOff (s - T) • p s + (1 - spliceCutOff (s - T)) • p' (s - 2 * T) + x - p s =
      (1 - spliceCutOff (s - T)) • (p' (s - 2 * T) - p s) + x by module]
    refine hkey _ _ (by linarith [hI.2]) (by linarith [hI.1]) fun h => ?_
    rw [norm_sub_rev]
    refine hmid (not_lt.1 fun hlt => h ?_) (by linarith)
    rw [spliceCutOff_of_le (by linarith), sub_self]
  · intro hs
    rw [show spliceCutOff (s - T) • p s + (1 - spliceCutOff (s - T)) • p' (s - 2 * T) + x -
      p' (s - 2 * T) = spliceCutOff (s - T) • (p s - p' (s - 2 * T)) + x by module]
    refine hkey _ _ hI.1 hI.2 fun h => hmid (by linarith) (not_lt.1 fun hlt => h ?_)
    rw [spliceCutOff_of_ge (by linarith)]

/-- The inverse weight moves slowly with the length. -/
theorem abs_exp_neg_sub_le {φ₁ d₁ : ℝ → ℝ} {x₀ D : ℝ} (hx₀ : 0 ≤ x₀)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ |d₁ s| ≤ D) (T T' s : ℝ) :
    |Real.exp (-(x₀ + φ₁ (s - 2 * T))) - Real.exp (-(x₀ + φ₁ (s - 2 * T')))| ≤
      2 * D * |T - T'| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := D)
    (f := fun x => Real.exp (-φ₁ x))
    (fun x _ => ((hφ₁ x).1.neg.exp).hasDerivWithinAt) (fun x _ => by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ₁ x).2.1))).trans (hφ₁ x).2.2)
    (mem_univ (s - 2 * T')) (mem_univ (s - 2 * T))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two,
    abs_sub_comm T'] at h
  have e : ∀ u, Real.exp (-(x₀ + u)) = Real.exp (-x₀) * Real.exp (-u) := fun u => by
    rw [← Real.exp_add, neg_add]
  rw [e, e, ← mul_sub, abs_mul, Real.abs_exp]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 hx₀))).trans (h.trans_eq (by ring))

omit [CompleteSpace H] in
/-- The linear term moves twice as fast as both its parts. -/
theorem norm_linearTerm_sub_le {E : ℝ → H → H →L[ℝ] H} {k R : ℝ}
    (hGK : ∀ s x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    (s : ℝ) {x y : H} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖fderiv ℝ (G s) x + E s x - (fderiv ℝ (G s) y + E s y)‖ ≤ 2 * k * ‖x - y‖ := by
  rw [add_sub_add_comm]
  obtain ⟨h1, h2⟩ := hGK s x y hx hy
  linarith [norm_add_le (fderiv ℝ (G s) x - fderiv ℝ (G s) y) (E s x - E s y)]

omit [CompleteSpace H] in
/-- The linear terms along a bounded path, less the rates of the weights, form a bounded path. -/
theorem exists_linearTerm {E : ℝ → H → H →L[ℝ] H} {k R D : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hDc : Continuous (Function.uncurry fun s => fderiv ℝ (G s)))
    (hEc : Continuous (Function.uncurry E))
    (hGK : ∀ s x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {d₀ d₁ : ℝ → ℝ} (hd₀ : Continuous d₀) (hd₁ : ∀ s t, |d₁ s - d₁ t| ≤ D * |s - t|)
    (hd₁b : ∀ s, |d₁ s| ≤ D) (hp : ∀ s, ‖p s‖ ≤ R)
    (hB₀ : ∀ s, B₀ s = fderiv ℝ (G s) (p s) + E s (p s) - d₀ s • ContinuousLinearMap.id ℝ H)
    (P : ℝ →ᵇ H) (hP : ‖P‖ ≤ R) (h : ℝ) :
    ∃ B : ℝ →ᵇ (H →L[ℝ] H), ∀ s, B s = fderiv ℝ (G s) (P s) + E s (P s) -
      (d₀ s + d₁ (s - h)) • ContinuousLinearMap.id ℝ H := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hP
  have hd₁c : Continuous d₁ := (LipschitzWith.of_dist_le_mul (K := D.toNNReal) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal D hD]
    exact hd₁ x y).continuous
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
    (((hDc.comp (continuous_id.prodMk P.continuous)).add
      (hEc.comp (continuous_id.prodMk P.continuous))).sub
      ((hd₀.add (hd₁c.comp (continuous_sub_right h))).smul continuous_const))
    (‖B₀‖ + (2 * k * (2 * R) + D)) fun s => ?_, fun s => rfl⟩
  have e : fderiv ℝ (G s) (P s) + E s (P s) -
      (d₀ s + d₁ (s - h)) • ContinuousLinearMap.id ℝ H = B₀ s +
        (fderiv ℝ (G s) (P s) + E s (P s) - (fderiv ℝ (G s) (p s) + E s (p s)) -
          d₁ (s - h) • ContinuousLinearMap.id ℝ H) := by
    rw [hB₀, add_smul]
    abel
  show ‖fderiv ℝ (G s) (P s) + E s (P s) -
    (d₀ s + d₁ (s - h)) • ContinuousLinearMap.id ℝ H‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (B₀.norm_coe_le_norm s) ((norm_sub_le _ _).trans
    (add_le_add ((norm_linearTerm_sub_le hGK s ((P.norm_coe_le_norm s).trans hP) (hp s)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
        linarith [P.norm_coe_le_norm s, hp s])) (by linarith))) ?_)))
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hd₁b _)

/-- **The half-line of solutions, both pieces bordered.**  Two pieces with bordered
linearisations glue, for all long necks, to solutions near the spliced paths in the time of the
first piece, unique in the kernel of its function and of the moved function of the second.  The
corrections `v T` are the `w T` with the weight removed.  They move exponentially slowly, the
solutions depend continuously and injectively on the length, and the bordered linearisations near
the spliced paths are bounded below and solvable. -/
theorem exists_gluedPair (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hmove : ∃ s, d' s ≠ 0) (hA : ∀ s, 1 ≤ s → A s = A₁) (hG : ∀ s, 1 ≤ s → G s = G₁)
    {K : ℝ≥0} (hG₁ : LipschitzOnWith K G₁ (Metric.closedBall 0 C))
    {E : ℝ → H → H →L[ℝ] H} {E₁ : H → H →L[ℝ] H} (hE : ∀ s, 1 ≤ s → E s = E₁)
    (hGd : ∀ s, Differentiable ℝ (G s)) (hGc : Continuous (Function.uncurry G))
    (hDc : Continuous (Function.uncurry fun s => fderiv ℝ (G s)))
    (hEc : Continuous (Function.uncurry E)) {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ |d₁ s| ≤ D)
    (hd₁ : ∀ s t, |d₁ s - d₁ t| ≤ D * |s - t|) (hd₀ : Continuous d₀)
    (hz₀ : ∀ s, 1 ≤ s → φ₀ s = 0 ∧ d₀ s = 0) (hz₁ : ∀ s, s ≤ -1 → φ₁ s = 0 ∧ d₁ s = 0)
    (hwp : IsWeakPath i A 0 (fun s => g s - G s (p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - G₁ (p' s)) p')
    (hB₀ : ∀ s, B₀ s = fderiv ℝ (G s) (p s) + E s (p s) - d₀ s • ContinuousLinearMap.id ℝ H)
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p' s) + E₁ (p' s) - d₁ s • ContinuousLinearMap.id ℝ H)
    (hR₀ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B₀ w.1 v ∧ Q₀ v = w.2) ↔ v = R₀ w)
    {r₀ : ℝ} (hQr₀ : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r₀ → v s = w s) → Q₀ v = Q₀ w)
    (hR₁ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i (fun _ => A₁) B₁ w.1 v ∧ Q₁ v = w.2) ↔ v = R₁ w)
    {r q : ℝ} (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w) (hq : 0 ≤ q)
    (hQq : ∀ h v, ‖Q₁ (shiftPath h v) - Q₁ v‖ ≤ q * |h| * ‖v‖) :
    ∃ (w v P : ℝ → ℝ →ᵇ H) (T₀ C' c ρ : ℝ), 0 < ρ ∧ 2 ≤ T₀ ∧
      ContinuousOn (fun T => P T + v T) (Ici T₀) ∧ InjOn (fun T => P T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T → (∀ s, P T s = preglue b p p' T (s - T)) ∧
        (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • w T s) ∧
        IsWeakPath i A 0 (fun s => preglue 0 g g' T (s - T) - G s (P T s + v T s) -
          E s (P T s) (v T s)) (fun s => P T s + v T s) ∧
        ‖w T‖ ≤ C' * Real.exp (-δ * T) ∧
        Q₀ (w T) = 0 ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i A 0
            (fun s => preglue 0 g g' T (s - T) -
              G s (P T s + Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s) -
              E s (P T s) (Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s))
            (fun s => P T s + Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s) →
          Q₀ u = 0 → Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B s = fderiv ℝ (G s) (P T s + x s) + E s (P T s + x s) -
            (d₀ s + d₁ (s - 2 * T)) • ContinuousLinearMap.id ℝ H) →
          (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
            ‖v‖ ≤ c * (‖f‖ + ‖(Q₀ v, Q₁ (shiftPath (2 * T) v))‖)) ∧
          ∀ (f : ℝ →ᵇ H) (y : Y₀ × Y),
            ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ (Q₀ v, Q₁ (shiftPath (2 * T) v)) = y := by
  obtain ⟨P, a, C₁, hC₁, hPa⟩ := exists_shiftedSplice hp hp' hδ.le hA hG hG₁ hwp hwp'
  obtain ⟨c, L, ε, hc, hL, hε, hborder⟩ := exists_shiftedBorder hA hR₀ hQr₀ hR₁ hQr
  obtain ⟨κ, T₁, hκ, hspeed⟩ := exists_preglue_lower_bound_left hp hp' hδ hmove
  have hC := hp.nonneg
  -- On each side the spliced path is near the piece.
  have hside : ∀ {T s : ℝ}, L + 2 ≤ T → ∀ x : H,
      (s ≤ T + L → ‖P T s + x - p s‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) ∧
        (T - L ≤ s →
          ‖P T s + x - p' (s - 2 * T)‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) :=
    fun {T s} hT x => by
      rw [(hPa T (by linarith)).1 s]
      exact norm_preglue_add_sub_le hp hp' hδ.le (by linarith) hT x
  have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  let φ : ℝ → ℝ → ℝ := fun T s => φ₀ s + φ₁ (s - 2 * T)
  have hφ : ∀ T s, HasDerivAt (φ T) (d₀ s + d₁ (s - 2 * T)) s := fun T s =>
    (hφ₀ s).1.add ((hφ₁ _).1.comp_sub_const s (2 * T))
  have hφ0 : ∀ T s, 0 ≤ φ T s := fun T s => add_nonneg (hφ₀ s).2 (hφ₁ _).2.1
  have hφc : ∀ T, Continuous (φ T) := fun T =>
    continuous_iff_continuousAt.2 fun s => (hφ T s).continuousAt
  have hweight : ∀ T T' s, |Real.exp (-φ T s) - Real.exp (-φ T' s)| ≤ 2 * D * |T - T'| :=
    fun T T' s => abs_exp_neg_sub_le (hφ₀ s).2 hφ₁ T T' s
  set ρ₀ := min 1 (1 / (2 * (c * k) + 1)) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min one_pos (by positivity)
  have hρsmall : 2 * (c * (k * ρ₀)) ≤ 1 := by
    have h1 : ρ₀ * (2 * (c * k) + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  set ρ₂ := min 1 (ε / (4 * k + 4)) with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min one_pos (by positivity)
  have hev : ∀ {x : ℝ}, 0 < x → ∀ M : ℝ, ∀ᶠ T in atTop, M * Real.exp (-δ * T) ≤ x := fun hx M => by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul M)
    rw [mul_zero] at h
    exact h.eventually_le_const hx
  set M₀ := 2 * c * C₁ with hM₀
  set l₀ := 2 * c * (C₁ + (3 * k * C₁ + 4 * k * D + k * C₁ + 2 * D + 2 * q) * M₀) + 2 * D * M₀
    with hl₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (L + 2)).and
    ((eventually_ge_atTop T₁).and ((hev hρ₀0 M₀).and
      ((hev (by positivity : 0 < ε / (4 * k + 4)) (2 * C * Real.exp (δ * (L + 1)))).and
        ((hev (half_pos hκ) l₀).and (hev (div_pos hκ four_pos) M₀))))))
  let S' := Ici (max T₀ 2)
  have hS : ∀ {T}, T ∈ S' → 2 ≤ T ∧ L + 2 ≤ T ∧ T₁ ≤ T ∧ M₀ * Real.exp (-δ * T) ≤ ρ₀ :=
    fun {T} hT => ⟨(le_max_right _ _).trans hT, (hT₀ T ((le_max_left _ _).trans hT)).1,
      (hT₀ T ((le_max_left _ _).trans hT)).2.1, (hT₀ T ((le_max_left _ _).trans hT)).2.2.1⟩
  -- The linearisations near the spliced paths.
  have hnear : ∀ {T}, T ∈ S' → ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ s, ‖x s‖ ≤ ρ₂) →
      (∀ s, B s = fderiv ℝ (G s) (P T s + x s) + E s (P T s + x s) -
        (d₀ s + d₁ (s - 2 * T)) • ContinuousLinearMap.id ℝ H) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
        ‖v‖ ≤ c * (‖f‖ + ‖(Q₀ v, Q₁ (shiftPath (2 * T) v))‖)) ∧
      ∀ (f : ℝ →ᵇ H) (y : Y₀ × Y),
        ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ (Q₀ v, Q₁ (shiftPath (2 * T) v)) = y := by
    intro T hT x B hx hB
    obtain ⟨hT2, hTL, -⟩ := hS hT
    have hMε := (hT₀ T ((le_max_left _ _).trans hT)).2.2.2.1
    have hball : ∀ s, ‖P T s + x s‖ ≤ C + 1 := fun s => (norm_add_le _ _).trans
      (add_le_add (((P T).norm_coe_le_norm s).trans (hPa T hT2).2.2.2.1)
        ((hx s).trans (min_le_left _ _)))
    have he : 2 * C * Real.exp (-δ * (T - L - 1)) =
        2 * C * Real.exp (δ * (L + 1)) * Real.exp (-δ * T) := by
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      ring_nf
    have hsmall : ∀ (s : ℝ) {y : H}, ‖y‖ ≤ C + 1 →
        ‖P T s + x s - y‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x s‖ →
        ‖fderiv ℝ (G s) (P T s + x s) + E s (P T s + x s) - (fderiv ℝ (G s) y + E s y)‖ ≤ ε := by
      intro s y hy hw
      refine (norm_linearTerm_sub_le hGK s (hball s) hy).trans ?_
      have h3 : ‖P T s + x s - y‖ ≤ 2 * (ε / (4 * k + 4)) := by
        linarith [(hx s).trans (min_le_right _ _)]
      have h4 : ε / (4 * k + 4) * (4 * k + 4) = ε := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left h3 hk, div_pos hε (by positivity : 0 < 4 * k + 4)]
    refine hborder T (by linarith) B (fun s hs => ?_) fun s hs => ?_
    · rw [hB, hB₀, (hz₁ (s - 2 * T) (by linarith)).2, add_zero, sub_sub_sub_cancel_right]
      exact hsmall s ((hp.norm_le s).trans (le_add_of_nonneg_right zero_le_one))
        ((hside hTL (x s)).1 hs)
    · have h' := hp'.norm_le (-(s - 2 * T))
      rw [neg_neg] at h'
      rw [hB, hB₁, ← hG s (by linarith), ← hE s (by linarith), (hz₀ s (by linarith)).2, zero_add,
        sub_sub_sub_cancel_right]
      exact hsmall s (h'.trans (le_add_of_nonneg_right zero_le_one)) ((hside hTL (x s)).2 hs)
  have hBex : ∀ T, ∃ B : ℝ →ᵇ (H →L[ℝ] H), T ∈ S' → ∀ s, B s = fderiv ℝ (G s) (P T s) +
      E s (P T s) - (d₀ s + d₁ (s - 2 * T)) • ContinuousLinearMap.id ℝ H := by
    intro T
    by_cases hT : T ∈ S'
    swap
    · exact ⟨0, fun h => absurd h hT⟩
    have hC1 : ∀ {x : H}, ‖x‖ ≤ C → ‖x‖ ≤ C + 1 := fun h =>
      h.trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨B, hB⟩ := exists_linearTerm hk hD hDc hEc hGK hd₀ hd₁ (fun s => (hφ₁ s).2.2)
      (fun s => hC1 (hp.norm_le s)) hB₀ (P T)
      ((hPa T (hS hT).1).2.2.2.1.trans (le_add_of_nonneg_right zero_le_one)) (2 * T)
    exact ⟨B, fun _ => hB⟩
  choose B hB using hBex
  have hb₀ : ∀ {T}, T ∈ S' → (∀ f v : ℝ →ᵇ H, IsWeakPath i A (B T) f v →
      ‖v‖ ≤ c * (‖f‖ + ‖(Q₀ v, Q₁ (shiftPath (2 * T) v))‖)) ∧ ∀ (f : ℝ →ᵇ H) (y : Y₀ × Y),
        ∃ v : ℝ →ᵇ H, IsWeakPath i A (B T) f v ∧ (Q₀ v, Q₁ (shiftPath (2 * T) v)) = y :=
    fun {T} hT => hnear hT 0 (B T) (fun _ => by simpa using hρ₂0.le) fun s => by
      simpa using hB T hT s
  obtain ⟨w, hw⟩ := exists_correctedSolutions (i := i) (A := A) (s := S') E
    (fun T s => preglue 0 g g' T (s - T)) P a φ (fun T s => d₀ s + d₁ (s - 2 * T)) B
    (fun T => Q₀.prod (Q₁.comp (shiftPath (2 * T)))) (r := C + 1) hc hk (min_le_left _ _) hρsmall
    (fun T hT => (hPa T (hS hT).1).2.1) (fun T _ => hφ T) (fun T _ => hφ0 T)
    (fun T hT s => by
      by_cases h : 1 ≤ |s - T|
      · simp [(hPa T (hS hT).1).2.2.1 s h]
      · obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
        simp [φ, (hz₀ s (by linarith [(hS hT).1])).1,
          (hz₁ (s - 2 * T) (by linarith [(hS hT).1])).1])
    (fun T hT => hB T hT) hGd hGc hDc (fun s x y hx hy => (hGK s x y hx hy).1)
    (fun T hT => by linarith [(hPa T (hS hT).1).2.2.2.1])
    (fun T hT => (hb₀ hT).1) (fun T hT f => (hb₀ hT).2 f 0)
    (fun T hT => (mul_le_mul_of_nonneg_left (hPa T (hS hT).1).2.2.2.2.1 (by positivity)).trans
      (by linarith [(hS hT).2.2.2]))
  have hwb : ∀ {T}, T ∈ S' → ‖w T‖ ≤ M₀ * Real.exp (-δ * T) := fun {T} hT => by
    refine (hw T hT).2.2.1.trans ?_
    rw [hM₀, mul_assoc (2 * c)]
    exact mul_le_mul_of_nonneg_left (hPa T (hS hT).1).2.2.2.2.1 (by positivity)
  have hvex : ∀ T, ∃ v : ℝ →ᵇ H, (∀ s, v s = Real.exp (-φ T s) • w T s) ∧ ‖v‖ ≤ ‖w T‖ := fun T => by
    have hb : ∀ s, ‖Real.exp (-φ T s) • w T s‖ ≤ ‖w T‖ := fun s => by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 T s)))).trans ((w T).norm_coe_le_norm s)
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      ((Real.continuous_exp.comp (hφc T).neg).smul (w T).continuous) _ hb, fun s => rfl,
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) hb⟩
  choose v hv hvn using hvex
  have hlip : ∀ {T}, T ∈ S' → ∀ {T'}, T' ∈ S' → T ≤ T' →
      ‖w T - w T'‖ ≤ l₀ * Real.exp (-δ * T) * |T - T'| ∧
        ‖v T - v T'‖ ≤ l₀ * Real.exp (-δ * T) * |T - T'| := by
    intro T hT T' hT' hle
    obtain ⟨hP, ha⟩ := (hPa T (hS hT).1).2.2.2.2.2 T' hle
    have hQ := norm_comp_shiftPath_sub_le hq hQq (2 * T) (2 * T')
    rw [← mul_sub, abs_mul, abs_two] at hQ
    have hQ : ‖Q₀.prod (Q₁.comp (shiftPath (2 * T))) - Q₀.prod (Q₁.comp (shiftPath (2 * T')))‖ ≤
        q * (2 * |T - T'|) := by
      refine (ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (Q₁.comp (shiftPath (2 * T)) - Q₁.comp (shiftPath (2 * T'))))
        fun v => ?_).trans hQ
      rw [sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
        Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (Q₁.comp (shiftPath (2 * T)) - Q₁.comp (shiftPath (2 * T'))).le_opNorm v
    have hB' : ‖B T - B T'‖ ≤ 2 * k * (C₁ * |T - T'|) + 2 * D * |T - T'| :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hB T hT s, hB T' hT' s,
          sub_sub_sub_comm, ← sub_smul, add_sub_add_left_eq_sub]
        have hball : ∀ {U}, U ∈ S' → ‖P U s‖ ≤ C + 1 := fun {U} hU =>
          (((P U).norm_coe_le_norm s).trans (hPa U (hS hU).1).2.2.2.1).trans
            (le_add_of_nonneg_right zero_le_one)
        refine (norm_sub_le _ _).trans (add_le_add ((norm_linearTerm_sub_le hGK s (hball hT)
          (hball hT')).trans (mul_le_mul_of_nonneg_left
            (((P T - P T').norm_coe_le_norm s).trans hP) (by linarith))) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg _) hid).trans ((hd₁ _ _).trans_eq ?_)
        rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two, abs_sub_comm T']
        ring
    have hw' : ‖w T'‖ ≤ M₀ * Real.exp (-δ * T) := (hwb hT').trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
    have hw1 : ‖w T'‖ ≤ 1 := (hwb hT').trans ((hS hT').2.2.2.trans (min_le_left _ _))
    have hM0 : 0 ≤ M₀ := by positivity
    have hwd : ‖w T - w T'‖ ≤ 2 * c * (C₁ + (3 * k * C₁ + 4 * k * D + k * C₁ + 2 * D + 2 * q) *
        M₀) * Real.exp (-δ * T) * |T - T'| := by
      refine ((hw T hT).2.2.2.2 T' hT' _ fun s => hweight T T' s).trans ?_
      calc 2 * c * (‖a T - a T'‖ + (2 * k * ‖P T - P T'‖ + 2 * k * ‖w T'‖ * (2 * D * |T - T'|) +
            ‖B T - B T'‖ + ‖Q₀.prod (Q₁.comp (shiftPath (2 * T))) -
                Q₀.prod (Q₁.comp (shiftPath (2 * T')))‖) *
              ‖w T'‖)
          ≤ 2 * c * (C₁ * Real.exp (-δ * T) * |T - T'| + (2 * k * (C₁ * |T - T'|) +
            2 * k * 1 * (2 * D * |T - T'|) + (2 * k * (C₁ * |T - T'|) + 2 * D * |T - T'|) +
              q * (2 * |T - T'|)) * (M₀ * Real.exp (-δ * T))) := by gcongr
        _ = _ := by ring
    have hl : 2 * c * (C₁ + (3 * k * C₁ + 4 * k * D + k * C₁ + 2 * D + 2 * q) * M₀) ≤ l₀ :=
      le_add_of_nonneg_right (by positivity)
    refine ⟨hwd.trans (by gcongr),
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_⟩
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hv, hv]
    rw [norm_sub_rev]
    refine (norm_smul_sub_smul_le _ _ _ _).trans ((add_le_add (mul_le_mul
      ((abs_sub_comm _ _).trans_le (hweight T T' s))
      (((w T').norm_coe_le_norm s).trans hw') (norm_nonneg _) (by positivity))
      (mul_le_mul ((Real.abs_exp _).trans_le (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 T s))))
        ((norm_sub_rev _ _).trans_le (((w T - w T').norm_coe_le_norm s).trans hwd))
        (norm_nonneg _) zero_le_one)).trans_eq ?_)
    rw [hl₀]
    ring
  have hlip' : ∀ {T}, T ∈ S' → ∀ {T'}, T' ∈ S' → ‖v T - v T'‖ ≤ κ / 2 * |T - T'| := by
    intro T hT T' hT'
    have hle : ∀ {u}, u ∈ S' → l₀ * Real.exp (-δ * u) ≤ κ / 2 := fun {u} hu =>
      (hT₀ u ((le_max_left _ _).trans hu)).2.2.2.2.1
    rcases le_total T T' with h | h
    · exact (hlip hT hT' h).2.trans (mul_le_mul_of_nonneg_right (hle hT) (abs_nonneg _))
    · rw [norm_sub_rev, abs_sub_comm]
      exact (hlip hT' hT h).2.trans (mul_le_mul_of_nonneg_right (hle hT') (abs_nonneg _))
  have hPlip : ∀ {T}, T ∈ S' → ∀ {T'}, T' ∈ S' → ‖P T - P T'‖ ≤ C₁ * |T - T'| := by
    intro T hT T' hT'
    rcases le_total T T' with h | h
    · exact ((hPa T (hS hT).1).2.2.2.2.2 T' h).1
    · rw [norm_sub_rev, abs_sub_comm]
      exact ((hPa T' (hS hT').1).2.2.2.2.2 T h).1
  refine ⟨w, v, P, max T₀ 2, max M₀ l₀, c, min ρ₀ ρ₂, lt_min hρ₀0 hρ₂0, le_max_right _ _, ?_, ?_,
    fun T hT => ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := (C₁ + κ / 2).toNNReal)
      fun T hT T' hT' => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), add_mul,
      Real.norm_eq_abs]
    refine le_trans ?_ (add_le_add (hPlip hT hT') (hlip' hT hT'))
    rw [show P T + v T - (P T' + v T') = P T - P T' + (v T - v T') by abel]
    exact norm_add_le _ _
  · refine injOn_add_correction_of_min (k := κ) (l := κ / 2) (b := κ / 4) (half_lt_self hκ)
      (by linarith) (fun T hT T' hT' => ?_) (fun T hT T' hT' => hlip' hT hT') fun T hT =>
        (hvn T).trans ((hwb hT).trans (hT₀ T ((le_max_left _ _).trans hT)).2.2.2.2.2)
    obtain ⟨t, ht⟩ := hspeed T T' (hS hT).2.2.1 (hS hT').2.2.1
    refine ht.trans ?_
    rw [← (hPa T (hS hT).1).1 t, ← (hPa T' (hS hT').1).1 t]
    exact (P T - P T').norm_coe_le_norm t
  obtain ⟨h1, h2, -, h4, -⟩ := hw T hT
  have h1' : IsWeakPath i A 0
      (fun s => preglue 0 g g' T (s - T) - G s (P T s + v T s) - E s (P T s) (v T s))
      (fun s => P T s + v T s) := by
    simp only [hv]
    exact h1
  refine ⟨(hPa T (hS hT).1).1, hv T, h1',
    (hwb hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    (Prod.ext_iff.1 h2).1, (Prod.ext_iff.1 h2).2, fun T' hT' => ?_,
    fun u hu hu' hQ₀' hQ => h4 u (hu.trans (min_le_left _ _)) hu' (Prod.ext hQ₀' hQ),
    fun x B' hx hB' => hnear hT x B' (fun s => (hx s).trans (min_le_right _ _)) hB'⟩
  have h := hlip hT (mem_Ici.2 ((mem_Ici.1 hT).trans hT')) hT'
  exact ⟨h.1.trans (by gcongr; exact le_max_right _ _),
    h.2.trans (by gcongr; exact le_max_right _ _)⟩


/-- **The half-line of solutions.**  A regular solution and a trajectory with a bordered
linearisation glue, for all long necks, to solutions near the spliced paths in the time of the
solution, unique in the kernel of the moved function.  The corrections `v T` are the `w T` with
the weight removed.  They move exponentially slowly, the solutions depend continuously and
injectively on the length, and the bordered linearisations near the spliced paths are bounded
below and solvable. -/
theorem exists_gluedEnd {R₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hmove : ∃ s, d' s ≠ 0) (hA : ∀ s, 1 ≤ s → A s = A₁) (hG : ∀ s, 1 ≤ s → G s = G₁)
    {K : ℝ≥0} (hG₁ : LipschitzOnWith K G₁ (Metric.closedBall 0 C))
    {E : ℝ → H → H →L[ℝ] H} {E₁ : H → H →L[ℝ] H} (hE : ∀ s, 1 ≤ s → E s = E₁)
    (hGd : ∀ s, Differentiable ℝ (G s)) (hGc : Continuous (Function.uncurry G))
    (hDc : Continuous (Function.uncurry fun s => fderiv ℝ (G s)))
    (hEc : Continuous (Function.uncurry E)) {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ |d₁ s| ≤ D)
    (hd₁ : ∀ s t, |d₁ s - d₁ t| ≤ D * |s - t|) (hd₀ : Continuous d₀)
    (hz₀ : ∀ s, 1 ≤ s → φ₀ s = 0 ∧ d₀ s = 0) (hz₁ : ∀ s, s ≤ -1 → φ₁ s = 0 ∧ d₁ s = 0)
    (hwp : IsWeakPath i A 0 (fun s => g s - G s (p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - G₁ (p' s)) p')
    (hB₀ : ∀ s, B₀ s = fderiv ℝ (G s) (p s) + E s (p s) - d₀ s • ContinuousLinearMap.id ℝ H)
    (hB₁ : ∀ s, B₁ s = fderiv ℝ G₁ (p' s) + E₁ (p' s) - d₁ s • ContinuousLinearMap.id ℝ H)
    (hR₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B₀ f v ↔ v = R₀ f)
    (hR₁ : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i (fun _ => A₁) B₁ w.1 v ∧ Q₁ v = w.2) ↔ v = R₁ w)
    {r q : ℝ} (hQr : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w) (hq : 0 ≤ q)
    (hQq : ∀ h v, ‖Q₁ (shiftPath h v) - Q₁ v‖ ≤ q * |h| * ‖v‖) :
    ∃ (w v P : ℝ → ℝ →ᵇ H) (T₀ C' c ρ : ℝ), 0 < ρ ∧ 2 ≤ T₀ ∧
      ContinuousOn (fun T => P T + v T) (Ici T₀) ∧ InjOn (fun T => P T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T → (∀ s, P T s = preglue b p p' T (s - T)) ∧
        (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • w T s) ∧
        IsWeakPath i A 0 (fun s => preglue 0 g g' T (s - T) - G s (P T s + v T s) -
          E s (P T s) (v T s)) (fun s => P T s + v T s) ∧
        ‖w T‖ ≤ C' * Real.exp (-δ * T) ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C' * Real.exp (-δ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i A 0
            (fun s => preglue 0 g g' T (s - T) -
              G s (P T s + Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s) -
              E s (P T s) (Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s))
            (fun s => P T s + Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • u s) →
          Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B s = fderiv ℝ (G s) (P T s + x s) + E s (P T s + x s) -
            (d₀ s + d₁ (s - 2 * T)) • ContinuousLinearMap.id ℝ H) →
          (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
            ‖v‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (2 * T) v)‖)) ∧
          ∀ (f : ℝ →ᵇ H) (y : Y),
            ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ Q₁ (shiftPath (2 * T) v) = y := by
  obtain ⟨w, v, P, T₀, C', c, ρ, hρ, hT₀, hcont, hinj, h⟩ :=
    exists_gluedPair (i := i) (Y₀ := Fin 0 → ℝ) (Q₀ := 0)
      (R₀ := R₀.comp (ContinuousLinearMap.fst ℝ _ _)) hp hp' hδ hmove hA hG hG₁ hE hGd hGc hDc
      hEc hk hGK hD hφ₀ hφ₁ hd₁ hd₀ hz₀ hz₁ hwp hwp' hB₀ hB₁
      (fun z u => ⟨fun h => (hR₀ z.1 u).1 h.1,
        fun h => ⟨(hR₀ z.1 u).2 h, Subsingleton.elim _ _⟩⟩)
      (r₀ := 0) (fun _ _ _ => rfl) hR₁ hQr hq hQq
  have hnorm : ∀ y : Y, ‖((0 : Fin 0 → ℝ), y)‖ = ‖y‖ := fun y => by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
  refine ⟨w, v, P, T₀, C', c, ρ, hρ, hT₀, hcont, hinj, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, h5, h6, h7, h8⟩ := h T hT
  refine ⟨h1, h2, h3, h4, h5, h6, fun u hu hu' => h7 u hu hu' rfl, fun x B hx hB => ?_⟩
  obtain ⟨hlow, hsol⟩ := h8 x B hx hB
  refine ⟨fun f u hu => (hlow f u hu).trans_eq (by rw [← hnorm]; rfl), fun f y => ?_⟩
  obtain ⟨u, hu, hy⟩ := hsol f (0, y)
  exact ⟨u, hu, (Prod.ext_iff.1 hy).2⟩

end FarTopology.InstantonClosed

end
