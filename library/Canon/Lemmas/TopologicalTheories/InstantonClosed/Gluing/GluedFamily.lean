/-
The family of glued equations of two pieces with a common end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Neck
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedGreen
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The family of glued equations

Two pieces solve time dependent equations with the fields `G`, `G'`, which are one field `G₀`
after the time `1` respectively before the time `-1`: trajectories, or solutions of interpolating
data and trajectories in either order.  Spliced with the length `T` they solve the equation of
the glued field up to a defect on the neck, exponentially small in `T` together with its variation
in the length and in the time.  A field taken along the spliced path is Lipschitz in both and
exponentially near the fields along the translated pieces on their sides.

## Main definitions

* `FarTopology.InstantonClosed.gluedField`: the field of the glued equation.
* `FarTopology.InstantonClosed.gluedDefect`: the defect of the spliced path.

## Main results

* `FarTopology.InstantonClosed.exists_gluedDefect_family`: the defect, as bounded paths.
* `FarTopology.InstantonClosed.exists_gluedTerm_family`: a field along the spliced path.
* `FarTopology.InstantonClosed.isWeakPath_preglue`: the equation of the spliced path.
* `FarTopology.InstantonClosed.isWeakPath_preglue_add`: the equation of a corrected path.
-/

open Set Filter Topology
open scoped ContDiff NNReal RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- The field at the time `t` of the glued equation: the first one translated back by `T` up to
the time `0`, then the second one translated forward by `T`. -/
def gluedField {V : Type*} (F F' : ℝ → V) (T t : ℝ) : V :=
  if t ≤ 0 then F (t + T) else F' (t - T)

section Field

variable {V : Type*} {F F' : ℝ → V} {F₀ : V}

/-- On the side of the first piece the glued field is the translated first one. -/
theorem gluedField_eq_left (hF : ∀ s, 1 ≤ s → F s = F₀) (hF' : ∀ s, s ≤ -1 → F' s = F₀) {T t : ℝ}
    (ht : t ≤ T - 1) : gluedField F F' T t = F (t + T) := by
  rcases le_or_gt t 0 with h | h
  · exact if_pos h
  · rw [gluedField, if_neg h.not_ge, hF' _ (by linarith), hF _ (by linarith)]

/-- On the side of the second piece the glued field is the translated second one. -/
theorem gluedField_eq_right (hF : ∀ s, 1 ≤ s → F s = F₀) (hF' : ∀ s, s ≤ -1 → F' s = F₀) {T t : ℝ}
    (ht : 1 - T ≤ t) : gluedField F F' T t = F' (t - T) := by
  rcases le_or_gt t 0 with h | h
  · rw [gluedField, if_pos h, hF _ (by linarith), hF' _ (by linarith)]
  · exact if_neg h.not_ge

end Field

variable {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]

omit [NormedSpace ℝ Z] in
/-- **A glued field is Lipschitz in the length, the time and the point together**, if both fields
are Lipschitz in time and point and agree where they meet. -/
theorem norm_gluedField_sub_le {F F' : ℝ → Z → W} {F₀ : Z → W} {r : ℝ} {K : ℝ≥0}
    (hF : ∀ s, 1 ≤ s → F s = F₀) (hF' : ∀ s, s ≤ -1 → F' s = F₀)
    (hK : LipschitzOnWith K (Function.uncurry F) (univ ×ˢ Metric.closedBall 0 r))
    (hK' : LipschitzOnWith K (Function.uncurry F') (univ ×ˢ Metric.closedBall 0 r))
    {T T' t t' : ℝ} {z z' : Z} (hT : 2 ≤ T) (hT' : 2 ≤ T') (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
    ‖gluedField F F' T t z - gluedField F F' T' t' z'‖ ≤
      2 * K * (|T - T'| + |t - t'| + ‖z - z'‖) := by
  have hb : ∀ {E : ℝ → Z → W}, LipschitzOnWith K (Function.uncurry E)
      (univ ×ˢ Metric.closedBall 0 r) → ∀ {u u' : ℝ} {x x' : Z}, ‖x‖ ≤ r → ‖x'‖ ≤ r →
      ‖E u x - E u' x'‖ ≤ K * (|u - u'| + ‖x - x'‖) := fun {E} hE {u u' x x'} hx hx' => by
    refine (hE.norm_sub_le (x := (u, x)) (y := (u', x')) ⟨trivial, mem_closedBall_zero_iff.2 hx⟩
      ⟨trivial, mem_closedBall_zero_iff.2 hx'⟩).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hle : ∀ {u u'}, u - u' = (T - T') + (t - t') ∨ u - u' = -(T - T') + (t - t') →
      |u - u'| + ‖z - z'‖ ≤ |T - T'| + |t - t'| + ‖z - z'‖ := fun h => by
    refine add_le_add ?_ le_rfl
    rcases h with h | h <;> rw [h] <;> refine (abs_add_le _ _).trans_eq ?_
    · rfl
    · rw [abs_neg]
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hR : 0 ≤ |T - T'| + |t - t'| + ‖z - z'‖ := by positivity
  rcases le_or_gt t (T - 1) with h | h <;> rcases le_or_gt t' (T' - 1) with h' | h'
  · rw [gluedField_eq_left hF hF' h, gluedField_eq_left hF hF' h']
    exact ((hb hK hz hz').trans (mul_le_mul_of_nonneg_left (hle (Or.inl (by ring))) hK0)).trans
      (by nlinarith)
  · rcases le_or_gt (1 - T) t with g | g
    · rw [gluedField_eq_right hF hF' g,
        gluedField_eq_right hF hF' (by linarith : 1 - T' ≤ t')]
      exact ((hb hK' hz hz').trans (mul_le_mul_of_nonneg_left (hle (Or.inr (by ring))) hK0)).trans
        (by nlinarith)
    · rw [gluedField_eq_left hF hF' h,
        gluedField_eq_right hF hF' (by linarith : 1 - T' ≤ t')]
      have e : F 1 z = F' (-1) z := by rw [hF 1 le_rfl, hF' (-1) le_rfl]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F 1 z) _).trans ((add_le_add
        (hb hK (u' := 1) hz hz) (e ▸ hb hK' (u := -1) hz hz')).trans ?_)
      simp only [sub_self, norm_zero, add_zero]
      have h1 : |t + T - 1| ≤ |T - T'| + |t - t'| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (show t - t' ≤ 0 by linarith)]
        linarith [abs_nonneg (T - T')]
      have h2 : |-1 - (t' - T')| ≤ |T - T'| + |t - t'| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (show t - t' ≤ 0 by linarith)]
        linarith [abs_nonneg (T - T')]
      nlinarith [norm_nonneg (z - z'), mul_le_mul_of_nonneg_left h1 hK0,
        mul_le_mul_of_nonneg_left h2 hK0]
  · rcases le_or_gt (1 - T') t' with g | g
    · rw [gluedField_eq_right hF hF' (by linarith : 1 - T ≤ t),
        gluedField_eq_right hF hF' g]
      exact ((hb hK' hz hz').trans (mul_le_mul_of_nonneg_left (hle (Or.inr (by ring))) hK0)).trans
        (by nlinarith)
    · rw [gluedField_eq_right hF hF' (by linarith : 1 - T ≤ t),
        gluedField_eq_left hF hF' h']
      have e : F 1 z' = F' (-1) z' := by rw [hF 1 le_rfl, hF' (-1) le_rfl]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F' (-1) z') _).trans ((add_le_add
        (hb hK' (u' := -1) hz hz') (le_of_eq_of_le
          (congrArg (‖· - F (t' + T') z'‖) e.symm) (hb hK (u := 1) hz' hz'))).trans ?_)
      simp only [sub_self, norm_zero, add_zero]
      have h1 : |t - T - -1| ≤ |T - T'| + |t - t'| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (show 0 ≤ t - t' by linarith)]
        linarith [abs_nonneg (T - T')]
      have h2 : |1 - (t' + T')| ≤ |T - T'| + |t - t'| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (show 0 ≤ t - t' by linarith)]
        linarith [abs_nonneg (T - T')]
      nlinarith [norm_nonneg (z - z'), mul_le_mul_of_nonneg_left h1 hK0,
        mul_le_mul_of_nonneg_left h2 hK0]
  · rw [gluedField_eq_right hF hF' (by linarith : 1 - T ≤ t),
      gluedField_eq_right hF hF' (by linarith : 1 - T' ≤ t')]
    exact ((hb hK' hz hz').trans (mul_le_mul_of_nonneg_left (hle (Or.inr (by ring))) hK0)).trans
      (by nlinarith)

/-- The defect of the spliced path: the derivative of the cut-off times the difference of the
pieces, and the glued field along the spliced path less the fields along the pieces. -/
def gluedDefect (b : Z) (p p' : ℝ → Z) (G G' : ℝ → Z → Z) (T t : ℝ) : Z :=
  deriv spliceCutOff t • (p (t + T) - p' (t - T)) +
    (gluedField G G' T t (preglue b p p' T t) -
      (spliceCutOff t • G (t + T) (p (t + T)) + (1 - spliceCutOff t) • G' (t - T) (p' (t - T))))

variable {p d p' d' : ℝ → Z} {b : Z} {C δ : ℝ} {G G' : ℝ → Z → Z} {G₀ : Z → Z}

/-- Outside the neck the spliced path has no defect. -/
theorem gluedDefect_eq_zero (b : Z) (p p' : ℝ → Z) (G G' : ℝ → Z → Z) (T : ℝ) {t : ℝ}
    (ht : 1 ≤ |t|) : gluedDefect b p p' G G' T t = 0 := by
  obtain ⟨D, -, -, -, -, h0⟩ := exists_spliceCutOff_bounds
  rcases le_abs.1 ht with h | h
  · rw [gluedDefect, h0 t ht, preglue_eq, spliceCutOff_of_ge h, gluedField,
      if_neg (by linarith : ¬t ≤ 0)]
    simp
  · rw [gluedDefect, h0 t ht, preglue_eq, spliceCutOff_of_le (t := t) (by linarith), gluedField,
      if_pos (by linarith : t ≤ 0)]
    simp

/-- **The defect is exponentially small in the length, and so is its variation** in the length and
in the time. -/
theorem exists_norm_gluedDefect_le (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    (hG : ∀ s, 1 ≤ s → G s = G₀) (hG' : ∀ s, s ≤ -1 → G' s = G₀) {K : ℝ≥0}
    (hK : LipschitzOnWith K G₀ (Metric.closedBall 0 C)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ m T T', 2 ≤ m → m ≤ T → m ≤ T' → ∀ t t',
      ‖gluedDefect b p p' G G' T t‖ ≤ C₁ * Real.exp (-δ * m) ∧
        ‖gluedDefect b p p' G G' T t - gluedDefect b p p' G G' T' t'‖ ≤
          C₁ * Real.exp (-δ * m) * (|T - T'| + |t - t'|) := by
  obtain ⟨D, hD, hDb, hcut, hDl, -⟩ := exists_spliceCutOff_bounds
  obtain ⟨N, hN, hneck⟩ := exists_neck_bounds hp hp' hδ
  have hK0 : 0 ≤ (K : ℝ) := K.2
  refine ⟨(2 * D + 2 * K) * N + (4 * D + (4 * D + 2) * K) * N, by positivity,
    fun m T T' hm hT hT' => ?_⟩
  set ε := N * Real.exp (-δ * m) with hε
  have hε0 : 0 ≤ ε := by positivity
  have key : ∀ t t', |t| ≤ 1 → |t'| ≤ 1 → ‖gluedDefect b p p' G G' T t‖ ≤ (2 * D + 2 * K) * ε ∧
      ‖gluedDefect b p p' G G' T t - gluedDefect b p p' G G' T' t'‖ ≤
        (4 * D + (4 * D + 2) * K) * ε * (|T - T'| + |t - t'|) := fun t t' ht ht' => by
    obtain ⟨⟨a₁, a₂, a₃⟩, c₁, c₂, c₃⟩ := hneck m T T' t t' (by linarith) hT hT' ht ht'
    obtain ⟨⟨e₁, e₂, e₃⟩, -⟩ := hneck m T' T' t' t' (by linarith) hT' hT' ht' ht'
    rw [← hε] at a₁ a₂ a₃ c₁ c₂ c₃ e₁ e₂ e₃
    set Δ := |T - T'| + |t - t'| with hΔ
    have hΔ0 : 0 ≤ Δ := by positivity
    have htΔ : |t - t'| ≤ Δ := le_add_of_nonneg_left (abs_nonneg _)
    set x := p (t + T)
    set y := p' (t - T)
    set u := preglue b p p' T t
    set x' := p (t' + T')
    set y' := p' (t' - T')
    set u' := preglue b p p' T' t'
    have hmem : ∀ T t, ‖p (t + T)‖ ≤ C ∧ ‖p' (t - T)‖ ≤ C ∧ ‖preglue b p p' T t‖ ≤ C := fun T t =>
      ⟨hp.norm_le _, by simpa using hp'.norm_le (-(t - T)), norm_preglue_le hp hp' T t⟩
    have hLip : ∀ {z w : Z}, ‖z‖ ≤ C → ‖w‖ ≤ C → ‖G₀ z - G₀ w‖ ≤ K * ‖z - w‖ := fun hz hw =>
      hK.norm_sub_le (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw)
    have hval : ∀ {T t : ℝ}, m ≤ T → |t| ≤ 1 → gluedDefect b p p' G G' T t =
        deriv spliceCutOff t • (p (t + T) - p' (t - T)) +
          (spliceCutOff t • (G₀ (preglue b p p' T t) - G₀ (p (t + T))) +
            (1 - spliceCutOff t) • (G₀ (preglue b p p' T t) - G₀ (p' (t - T)))) := by
      intro T t hT ht
      obtain ⟨hl, hr⟩ := abs_le.1 ht
      rw [gluedDefect, gluedField_eq_left hG hG' (by linarith), hG _ (by linarith),
        hG' _ (by linarith)]
      module
    have hnear : ∀ {z w : Z}, ‖z - b‖ ≤ ε → ‖w - b‖ ≤ ε → ‖z - w‖ ≤ 2 * ε := fun {z w} hz hw => by
      have h := norm_sub_le_norm_sub_add_norm_sub z b w
      rw [norm_sub_rev b w] at h
      linarith
    have hux : ∀ {z : Z}, ‖z - b‖ ≤ ε → ‖z‖ ≤ C → ‖G₀ u - G₀ z‖ ≤ K * (2 * ε) := fun hz hz' =>
      (hLip (hmem T t).2.2 hz').trans (mul_le_mul_of_nonneg_left (hnear a₃ hz) hK0)
    refine ⟨?_, ?_⟩
    · rw [hval hT ht]
      refine (norm_add_le _ _).trans ((add_le_add ?_ (norm_spliceCutOff_add_le
        (hux a₁ (hmem T t).1) (hux a₂ (hmem T t).2.1))).trans_eq
        (show D * (2 * ε) + K * (2 * ε) = _ by ring))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hDb t) (hnear a₁ a₂) (norm_nonneg _) hD
    · have hvar : ∀ {z z' : Z}, ‖z‖ ≤ C → ‖z'‖ ≤ C → ‖z - z'‖ ≤ ε * Δ →
          ‖(G₀ u - G₀ z) - (G₀ u' - G₀ z')‖ ≤ 2 * K * (ε * Δ) := fun {z z'} hz hz' h => by
        rw [show (G₀ u - G₀ z) - (G₀ u' - G₀ z') = (G₀ u - G₀ u') - (G₀ z - G₀ z') by abel]
        exact ((norm_sub_le _ _).trans (add_le_add
          ((hLip (hmem T t).2.2 (hmem T' t').2.2).trans (mul_le_mul_of_nonneg_left c₃ hK0))
          ((hLip hz hz').trans (mul_le_mul_of_nonneg_left h hK0)))).trans_eq (by ring)
      have heq : gluedDefect b p p' G G' T t - gluedDefect b p p' G G' T' t' =
          ((deriv spliceCutOff t - deriv spliceCutOff t') • (x - y) +
            deriv spliceCutOff t' • ((x - x') - (y - y'))) +
          ((spliceCutOff t - spliceCutOff t') • ((G₀ u - G₀ x) - (G₀ u - G₀ y)) +
            (spliceCutOff t' • ((G₀ u - G₀ x) - (G₀ u' - G₀ x')) +
              (1 - spliceCutOff t') • ((G₀ u - G₀ y) - (G₀ u' - G₀ y')))) := by
        rw [hval hT ht, hval hT' ht']
        module
      rw [heq]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        ((norm_add_le _ _).trans (add_le_add ?_ (norm_spliceCutOff_add_le
          (hvar (hmem T t).1 (hmem T' t').1 c₁)
          (hvar (hmem T t).2.1 (hmem T' t').2.1 c₂))))).trans_eq
        (show D * Δ * (2 * ε) + D * (2 * (ε * Δ)) + (D * Δ * (4 * K * ε) + 2 * K * (ε * Δ)) =
          _ by ring))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((hDl t t').trans (mul_le_mul_of_nonneg_left htΔ hD)) (hnear a₁ a₂)
          (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hDb t') ((norm_sub_le _ _).trans ((add_le_add c₁ c₂).trans_eq (by ring)))
          (norm_nonneg _) hD
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul ((hcut t t').trans (mul_le_mul_of_nonneg_left htΔ hD))
          ((norm_sub_le _ _).trans (add_le_add (hux a₁ (hmem T t).1) (hux a₂ (hmem T t).2.1)))
          (norm_nonneg _) (by positivity)).trans ?_
        nlinarith [mul_nonneg (mul_nonneg hD hΔ0) (mul_nonneg hK0 hε0), mul_nonneg hK0 hε0,
          mul_nonneg hε0 hΔ0]
  intro t t'
  have hproj : ∀ T t, gluedDefect b p p' G G' T t =
      gluedDefect b p p' G G' T (projIcc (-1 : ℝ) 1 (by norm_num) t) := fun T t => by
    rcases lt_or_ge 1 |t| with h | h
    · rw [gluedDefect_eq_zero b p p' G G' T h.le, gluedDefect_eq_zero b p p' G G' T ?_]
      rcases lt_abs.1 h with h | h
      · simp [projIcc_of_right_le _ h.le]
      · simp [projIcc_of_le_left _ (by linarith : t ≤ -1)]
    · rw [projIcc_of_mem _ (abs_le.1 h)]
  set P := projIcc (-1 : ℝ) 1 (by norm_num)
  obtain ⟨h₁, h₂⟩ := key (P t) (P t') (abs_le.2 (P t).2) (abs_le.2 (P t').2)
  rw [hproj T t, hproj T' t']
  have hlip : |(P t : ℝ) - P t'| ≤ |t - t'| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 1)).dist_le_mul t t'
  have hc : 0 ≤ (4 * D + (4 * D + 2) * K) * ε := by positivity
  have hc' : 0 ≤ (2 * D + 2 * K) * ε := by positivity
  rw [show ((2 * D + 2 * K) * N + (4 * D + (4 * D + 2) * K) * N) * Real.exp (-δ * m) =
    (2 * D + 2 * K) * ε + (4 * D + (4 * D + 2) * K) * ε by rw [hε]; ring]
  refine ⟨h₁.trans (le_add_of_nonneg_right hc), h₂.trans (mul_le_mul (le_add_of_nonneg_left hc')
    (add_le_add le_rfl hlip) (by positivity) (by positivity))⟩

/-- A family of functions with one bound, Lipschitz in the parameter and the time together, is a
family of bounded continuous paths. -/
theorem exists_path_family {f : ℝ → ℝ → W} {a c k : ℝ} (hf : ∀ T, a ≤ T → ∀ t, ‖f T t‖ ≤ c)
    (hl : ∀ T, a ≤ T → ∀ t t', ‖f T t - f T t'‖ ≤ k * |t - t'|) :
    ∃ F : ℝ → ℝ →ᵇ W, ∀ T, a ≤ T → ∀ t, F T t = f T t :=
  ⟨fun T => BoundedContinuousFunction.ofNormedAddCommGroup (fun t => f (max T a) t)
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal k) fun t t' => by
      rw [dist_eq_norm, Real.dist_eq]
      exact (hl _ (le_max_right T a) t t').trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal k) (abs_nonneg _))).continuous c
    fun t => hf _ (le_max_right T a) t,
    fun T hT t => by simp [max_eq_left hT]⟩

/-- **The defect of the spliced paths as a family of bounded paths.**  It is exponentially small
and exponentially slowly varying in the length. -/
theorem exists_gluedDefect_family (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    (hG : ∀ s, 1 ≤ s → G s = G₀) (hG' : ∀ s, s ≤ -1 → G' s = G₀) {K : ℝ≥0}
    (hK : LipschitzOnWith K G₀ (Metric.closedBall 0 C)) :
    ∃ (a : ℝ → ℝ →ᵇ Z) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ T, 2 ≤ T →
      (∀ t, a T t = gluedDefect b p p' G G' T t) ∧ ‖a T‖ ≤ C₁ * Real.exp (-δ * T) ∧
      (∀ t t', ‖a T t - a T t'‖ ≤ C₁ * Real.exp (-δ * T) * |t - t'|) ∧
      ∀ T', T ≤ T' → ‖a T - a T'‖ ≤ C₁ * Real.exp (-δ * T) * |T - T'| := by
  obtain ⟨C₁, hC₁, h⟩ := exists_norm_gluedDefect_le hp hp' hδ hG hG' hK
  obtain ⟨a, ha⟩ := exists_path_family (f := gluedDefect b p p' G G') (a := 2)
    (c := C₁ * Real.exp (-δ * 2)) (k := C₁ * Real.exp (-δ * 2))
    (fun T hT t => (h 2 T T le_rfl hT hT t t).1)
    (fun T hT t t' => (h 2 T T le_rfl hT hT t t').2.trans_eq (by simp))
  refine ⟨a, C₁, hC₁, fun T hT => ⟨ha T hT, ?_, fun t t' => ?_, fun T' hT' => ?_⟩⟩
  · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
      (congrArg norm (ha T hT t)).trans_le (h T T T hT le_rfl le_rfl t t).1
  · simp only [ha T hT]
    exact (h T T T hT le_rfl le_rfl t t').2.trans_eq (by simp)
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ha T hT t, ha T' (hT.trans hT') t]
    exact (h T T T' hT le_rfl hT' t t).2.trans_eq (by simp)

/-- **A field along the spliced paths**, for instance the linear term of the glued equation, as a
family of bounded paths: it is Lipschitz in length and time and on each side exponentially near
the field along the translated piece. -/
theorem exists_gluedTerm_family (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 ≤ δ)
    {F F' : ℝ → Z → W} {F₀ : Z → W} (hF : ∀ s, 1 ≤ s → F s = F₀)
    (hF' : ∀ s, s ≤ -1 → F' s = F₀) {K : ℝ≥0}
    (hK : LipschitzOnWith K (Function.uncurry F) (univ ×ˢ Metric.closedBall 0 C))
    (hK' : LipschitzOnWith K (Function.uncurry F') (univ ×ˢ Metric.closedBall 0 C)) {k : ℝ}
    (hb : ∀ s z, ‖z‖ ≤ C → ‖F s z‖ ≤ k ∧ ‖F' s z‖ ≤ k) :
    ∃ (B : ℝ → ℝ →ᵇ W) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ T, 2 ≤ T →
      (∀ t, B T t = gluedField F F' T t (preglue b p p' T t)) ∧ ‖B T‖ ≤ C₁ ∧
      (∀ T', 2 ≤ T' → ∀ t t', ‖B T t - B T' t'‖ ≤ C₁ * (|T - T'| + |t - t'|)) ∧
      (∀ T', 2 ≤ T' → ‖B T - B T'‖ ≤ C₁ * |T - T'|) ∧
      ∀ r, 1 ≤ r → r ≤ T - 1 →
        (∀ t, t ≤ r → ‖B T t - F (t + T) (p (t + T))‖ ≤ C₁ * Real.exp (-δ * (T - r))) ∧
        ∀ t, -r ≤ t → ‖B T t - F' (t - T) (p' (t - T))‖ ≤ C₁ * Real.exp (-δ * (T - r)) := by
  obtain ⟨L, hL, hP⟩ := exists_norm_preglue_sub_le hp hp'
  have hC := hp.nonneg
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hball : ∀ T t, ‖p (t + T)‖ ≤ C ∧ ‖p' (t - T)‖ ≤ C := fun T t =>
    ⟨hp.norm_le _, by simpa using hp'.norm_le (-(t - T))⟩
  have hval : ∀ T t, ‖gluedField F F' T t (preglue b p p' T t)‖ ≤ |k| := fun T t => by
    rcases le_or_gt t 0 with h | h
    · rw [gluedField, if_pos h]
      exact ((hb _ _ (norm_preglue_le hp hp' T t)).1).trans (le_abs_self k)
    · rw [gluedField, if_neg h.not_ge]
      exact ((hb _ _ (norm_preglue_le hp hp' T t)).2).trans (le_abs_self k)
  have hlip : ∀ T T' t t', 2 ≤ T → 2 ≤ T' →
      ‖gluedField F F' T t (preglue b p p' T t) - gluedField F F' T' t' (preglue b p p' T' t')‖ ≤
        2 * K * (1 + L) * (|T - T'| + |t - t'|) := fun T T' t t' hT hT' =>
    (norm_gluedField_sub_le hF hF' hK hK' hT hT' (norm_preglue_le hp hp' T t)
      (norm_preglue_le hp hp' T' t')).trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hP T T' t t')) (by positivity)).trans_eq (by ring))
  obtain ⟨B, hB⟩ := exists_path_family (f := fun T t => gluedField F F' T t (preglue b p p' T t))
    (a := 2) (c := |k|) (k := 2 * K * (1 + L)) (fun T _ t => hval T t)
    (fun T hT t t' => (hlip T T t t' hT hT).trans_eq (by simp))
  refine ⟨B, |k| + 2 * K * (1 + L) + K * (2 * C), by positivity, fun T hT =>
    ⟨hB T hT, ?_, fun T' hT' t t' => ?_, fun T' hT' => ?_, fun r hr hrT => ?_⟩⟩
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [hB T hT]
    linarith [hval T t, mul_nonneg (mul_nonneg zero_le_two hK0) (add_nonneg zero_le_one hL),
      mul_nonneg hK0 (mul_nonneg zero_le_two hC)]
  · rw [hB T hT, hB T' hT']
    exact (hlip T T' t t' hT hT').trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg k, mul_nonneg hK0 (mul_nonneg zero_le_two hC)]) (by positivity))
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hB T hT, hB T' hT']
    refine (hlip T T' t t hT hT').trans ?_
    rw [sub_self, abs_zero, add_zero]
    exact mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg k, mul_nonneg hK0 (mul_nonneg zero_le_two hC)]) (abs_nonneg _)
  · have hexp : ∀ {s}, T - r ≤ s → C * Real.exp (-δ * s) ≤ C * Real.exp (-δ * (T - r)) :=
      fun hs => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC
    have hpq : ∀ t, -r ≤ t → t ≤ r → ‖p (t + T) - p' (t - T)‖ ≤
        2 * C * Real.exp (-δ * (T - r)) := fun t htl htr => by
      have a₁ := (hp.norm_sub_le (t + T) (by linarith)).trans (hexp (by linarith))
      have a₂ := (hp'.norm_sub_le (-(t - T)) (by linarith)).trans (hexp (by linarith))
      simp only [neg_neg] at a₂
      refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans ?_
      rw [norm_sub_rev b]
      linarith
    have hK2 : K * (2 * C * Real.exp (-δ * (T - r))) ≤
        (|k| + 2 * K * (1 + L) + K * (2 * C)) * Real.exp (-δ * (T - r)) := by
      nlinarith [Real.exp_pos (-δ * (T - r)), mul_nonneg (mul_nonneg zero_le_two hK0)
        (add_nonneg zero_le_one hL), abs_nonneg k]
    have h0 : 0 ≤ (|k| + 2 * K * (1 + L) + K * (2 * C)) * Real.exp (-δ * (T - r)) := by
      positivity
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [hB T hT, gluedField_eq_left hF hF' (by linarith)]
      rcases le_or_gt t (-1) with h | h
      · rw [preglue_eq, spliceCutOff_of_le h]
        simpa using h0
      · refine (hK.norm_sub_le (x := (t + T, preglue b p p' T t)) (y := (t + T, p (t + T)))
          ⟨trivial, mem_closedBall_zero_iff.2 (norm_preglue_le hp hp' T t)⟩
          ⟨trivial, mem_closedBall_zero_iff.2 (hball T t).1⟩).trans
          (le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hK2)
        rw [Prod.norm_def]
        refine max_le (by simpa using (by positivity : 0 ≤ 2 * C * Real.exp (-δ * (T - r)))) ?_
        show ‖preglue b p p' T t - p (t + T)‖ ≤ _
        rw [show preglue b p p' T t - p (t + T) =
          (1 - spliceCutOff t) • -(p (t + T) - p' (t - T)) by rw [preglue_eq]; module,
          norm_smul, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 (spliceCutOff_mem t).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (spliceCutOff_mem t).1)).trans
          (hpq t (by linarith) ht)
    · rw [hB T hT, gluedField_eq_right hF hF' (by linarith)]
      rcases le_or_gt 1 t with h | h
      · rw [preglue_eq, spliceCutOff_of_ge h]
        simpa using h0
      · refine (hK'.norm_sub_le (x := (t - T, preglue b p p' T t)) (y := (t - T, p' (t - T)))
          ⟨trivial, mem_closedBall_zero_iff.2 (norm_preglue_le hp hp' T t)⟩
          ⟨trivial, mem_closedBall_zero_iff.2 (hball T t).2⟩).trans
          (le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hK2)
        rw [Prod.norm_def]
        refine max_le (by simpa using (by positivity : 0 ≤ 2 * C * Real.exp (-δ * (T - r)))) ?_
        show ‖preglue b p p' T t - p' (t - T)‖ ≤ _
        rw [show preglue b p p' T t - p' (t - T) =
          spliceCutOff t • (p (t + T) - p' (t - T)) by rw [preglue_eq]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (spliceCutOff_mem t).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (spliceCutOff_mem t).2).trans
          (hpq t ht (by linarith))

section Weak

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A A₀ A₁ : ℝ → S →ₗ[ℝ] H}

/-- **The equation of the spliced path.**  If the pieces solve their equations with forcings `g`,
`g'`, and the operator is on each side the translated one of the piece, the spliced path solves the
equation of the glued field with the spliced forcing, up to the defect. -/
theorem isWeakPath_preglue {b : H} {p p' g g' : ℝ → H} {G G' : ℝ → H → H} {T : ℝ}
    (hp : IsWeakPath i A₀ 0 (fun s => g s - G s (p s)) p)
    (hp' : IsWeakPath i A₁ 0 (fun s => g' s - G' s (p' s)) p')
    (hA : ∀ t, t ≤ 1 → A t = A₀ (t + T)) (hA' : ∀ t, -1 ≤ t → A t = A₁ (t - T)) :
    IsWeakPath i A 0 (fun t => preglue 0 g g' T t + gluedDefect b p p' G G' T t -
      gluedField G G' T t (preglue b p p' T t)) (preglue b p p' T) := by
  have hd : ∀ t, HasDerivAt spliceCutOff (deriv spliceCutOff t) t := fun t =>
    (contDiff_spliceCutOff.differentiable (by simp) t).hasDerivAt
  have h₀ := IsWeakPath.congr_operator (A := A) ((hp.comp_add_time T).timeSmul hd) fun t => by
    rcases le_or_gt t 1 with h | h
    · exact Or.inr (hA t h)
    · exact Or.inl (by simp [spliceCutOff_of_ge h.le])
  have h₁ := IsWeakPath.congr_operator (A := A)
    ((hp'.comp_add_time (-T)).timeSmul fun t => (hd t).const_sub 1) fun t => by
      rcases le_or_gt (-1) t with h | h
      · exact Or.inr (by simp [hA' t h, sub_eq_add_neg])
      · exact Or.inl (by simp [spliceCutOff_of_le h.le])
  have h := h₀.add h₁
  simp only [← sub_eq_add_neg, Pi.zero_apply] at h
  convert h using 1
  · rfl
  · funext t
    simp only [Pi.add_apply, gluedDefect, preglue_eq]
    module
  · funext t
    simp only [Pi.add_apply, preglue_eq]

/-- **The equation of a corrected path.**  A solution of the equation at the spliced path with the
linear term `B` and the remainder `N` gives one of the glued field. -/
theorem isWeakPath_preglue_add {b : H} {p p' g g' v : ℝ → H} {G G' : ℝ → H → H}
    {B : ℝ → H →L[ℝ] H} {N : ℝ → H} {T : ℝ}
    (hp : IsWeakPath i A₀ 0 (fun s => g s - G s (p s)) p)
    (hp' : IsWeakPath i A₁ 0 (fun s => g' s - G' s (p' s)) p')
    (hA : ∀ t, t ≤ 1 → A t = A₀ (t + T)) (hA' : ∀ t, -1 ≤ t → A t = A₁ (t - T))
    (hv : IsWeakPath i A B (fun t => -(gluedDefect b p p' G G' T t + N t)) v) :
    IsWeakPath i A 0 (fun t => preglue 0 g g' T t - gluedField G G' T t (preglue b p p' T t) -
      B t (v t) - N t) fun t => preglue b p p' T t + v t := by
  convert (isWeakPath_preglue hp hp' hA hA').add (hv.change 0) using 1
  · funext t
    simp only [Pi.add_apply, Pi.zero_apply, sub_apply, zero_apply]
    abel
  · rfl

end Weak

end FarTopology.InstantonClosed

end
