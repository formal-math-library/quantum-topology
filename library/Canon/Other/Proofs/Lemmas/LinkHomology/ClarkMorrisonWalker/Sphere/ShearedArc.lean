import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.ArcTurn
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.StraightCrossing
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection

/-!
# A far arc of a link in any position

Let the rest of a link with a far arc be in the horizontal plane or well inside the ball. A small
shear then puts the link and the swung link in general position and keeps the arc, so the line
under the top is forgotten without any hypothesis on the projection.

## Main results

* `ClarkMorrisonWalker.SwingsAgree.isForgotten_lineLoop_of_margin`.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology
open Real (smoothTransition)
open scoped Real

namespace Canon

open SphereTurn SphereIsotopy GeneralPosition

namespace SphereTurn

theorem shearBy_of_apply_two_eq_zero {v : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 = 0) :
    shearBy v x = x := by
  ext j
  fin_cases j <;> simp [shearBy, h]

theorem norm_shearBy_le (v : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖shearBy v x‖ ≤ ‖x‖ + (|v.1| + |v.2|) * |x 2| := by
  have e : shearBy v x = x + ((v.1 * x 2) • EuclideanSpace.single 0 (1 : ℝ) +
      (v.2 * x 2) • EuclideanSpace.single 1 (1 : ℝ)) := by
    ext j
    fin_cases j <;> simp [shearBy]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans_eq ?_))
  simp [norm_smul]
  ring

/-- Arbitrarily small shears put two links in general position at once. -/
theorem exists_small_shear (L L' : Link) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ × ℝ, |v.1| < ε ∧ |v.2| < ε ∧ (shearLink L v).IsGeneric ∧
      (shearLink L' v).IsGeneric := by
  by_contra h
  refine (Metric.isOpen_ball.measure_pos volume
    ⟨(0 : ℝ × ℝ), Metric.mem_ball_self hε⟩).ne' (measure_mono_null (fun v hv => ?_)
      (measure_union_null (volume_not_isGeneric_shearLink L) (volume_not_isGeneric_shearLink L')))
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    max_lt_iff] at hv
  by_contra hg
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hg
  exact h ⟨v, hv.1, hv.2, hg⟩

theorem move_shearIsotopy (L : Link) (v : ℝ × ℝ) :
    L.move (shearIsotopy v) = shearLink L v := by
  simp only [Link.move, shearLink, shearIsotopy, one_smul]

end SphereTurn

namespace Link.FarArc

variable {L : Link} (F : L.FarArc) {δ : ℝ} {v : ℝ × ℝ}

/-- The far arc of a sheared link, when the rest is in the plane or well inside the ball. -/
def sheared (hrest : ∀ i t, ¬F.OnArc i t → L.curve i t 2 = 0 ∨ ‖L.curve i t‖ ≤ F.radius - δ)
    (hv : (|v.1| + |v.2|) * F.radius ≤ δ) : (shearLink L v).FarArc where
  component := F.component
  first := F.first
  last := F.last
  radius := F.radius
  height := F.height
  first_lt_last := F.first_lt_last
  last_lt := F.last_lt
  radius_pos := F.radius_pos
  radius_lt_height := F.radius_lt_height
  norm_le i t h := by
    show ‖shearBy v (L.curve i t)‖ ≤ F.radius
    rcases hrest i t fun ⟨hi, k, hk⟩ => h k hi hk with h' | h'
    · rw [shearBy_of_apply_two_eq_zero h']
      exact F.norm_le i t h
    · have h2 : |L.curve i t 2| ≤ F.radius :=
        (PiLp.norm_apply_le (L.curve i t) 2).trans (F.norm_le i t h)
      have := norm_shearBy_le v (L.curve i t)
      have := mul_le_mul_of_nonneg_left h2 (add_nonneg (abs_nonneg v.1) (abs_nonneg v.2))
      linarith
  lt_norm t ht := by
    show F.radius < ‖shearBy v (L.curve F.component t)‖
    rw [shearBy_of_apply_two_eq_zero (F.apply_two t ht)]
    exact F.lt_norm t ht
  apply_two t ht := F.apply_two t ht
  apply_one_nonneg t ht := by
    show 0 ≤ shearBy v (L.curve F.component t) 1
    rw [shearBy_of_apply_two_eq_zero (F.apply_two t ht)]
    exact F.apply_one_nonneg t ht
  eventually_on_axis t ht := by
    filter_upwards [F.eventually_on_axis t ht] with t' h
    show shearBy v (L.curve F.component t') 1 = 0 ∧ shearBy v (L.curve F.component t') 2 = 0
    rwa [shearBy_of_apply_two_eq_zero h.2]
  straight t ht h := by
    have he : (fun t' => shearBy v (L.curve F.component t') 0) =ᶠ[𝓝 t]
        fun t' => L.curve F.component t' 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      rw [shearBy_of_apply_two_eq_zero (F.apply_two t' ht')]
    change |shearBy v (L.curve F.component t) 0| ≤ F.radius at h
    show shearBy v (L.curve F.component t) 1 = F.height ∧
      deriv (fun t' => shearBy v (L.curve F.component t') 0) t ≠ 0
    rw [shearBy_of_apply_two_eq_zero (F.apply_two t ht)] at h ⊢
    rw [he.deriv_eq]
    exact F.straight t ht h

theorem hasRegularAxisPart_sheared (hreg : F.HasRegularAxisPart) {hrest} {hv} :
    (F.sheared (δ := δ) (v := v) hrest hv).HasRegularAxisPart := by
  have he : ∀ t ∈ Ioo F.first F.last,
      (shearLink L v).curve F.component t = L.curve F.component t := fun t ht =>
    shearBy_of_apply_two_eq_zero (F.apply_two t ht)
  refine ⟨hreg.two_radius_lt, hreg.injOn.congr fun t ht => ?_, fun t ht => ?_⟩
  · show _ = (shearLink L v).curve F.component t 0 / sqLength ((shearLink L v).curve F.component t)
    rw [he t ht]
  · have e : (fun t => (shearLink L v).curve F.component t 0 /
        sqLength ((shearLink L v).curve F.component t)) =ᶠ[𝓝 t]
          fun t => L.curve F.component t 0 / sqLength (L.curve F.component t) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      rw [he t' ht']
    exact e.deriv_eq.trans_ne (hreg.deriv_ne_zero t ht)

theorem hasTwoTurns_sheared (htwo : F.HasTwoTurns) {hrest} {hv} :
    (F.sheared (δ := δ) (v := v) hrest hv).HasTwoTurns := by
  obtain ⟨hH, a, b, h⟩ := htwo
  have he : ∀ t ∈ Ioo F.first F.last, (fun t' => (shearLink L v).curve F.component t' 0) =ᶠ[𝓝 t]
      fun t' => L.curve F.component t' 0 := fun t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    show shearBy v (L.curve F.component t') 0 = _
    rw [shearBy_of_apply_two_eq_zero (F.apply_two t' ht')]
  refine ⟨hH, a, b, h.first_lt, h.lt, h.lt_last, fun t ht => ?_, ?_, ?_⟩
  · exact (he t ht).deriv_eq ▸ h.deriv_eq_zero_iff t ht
  · exact (he a ⟨h.first_lt, h.lt.trans h.lt_last⟩).deriv.deriv_eq.trans_ne h.second_left
  · exact (he b ⟨h.first_lt.trans h.lt, h.lt_last⟩).deriv.deriv_eq.trans_ne h.second_right

theorem swung_sheared {hrest} {hv} :
    (F.sheared (δ := δ) (v := v) hrest hv).swung π = shearLink (F.swung π) v := by
  classical
  have h : ∀ i t, (F.sheared (δ := δ) (v := v) hrest hv).swungCurve i π t =
      shearBy v (F.swungCurve i π t) := fun i t => by
    have hon : (F.sheared (δ := δ) (v := v) hrest hv).OnArc i t ↔ F.OnArc i t := Iff.rfl
    simp only [swungCurve, hon]
    split_ifs with h
    · obtain ⟨hi, k, hk⟩ := h
      have h2 : L.curve i t 2 = 0 := by
        rw [hi, ← L.curve_add_int _ _ k]
        exact F.apply_two _ hk
      show roll π (shearBy v (L.curve i t)) = _
      rw [shearBy_of_apply_two_eq_zero h2, shearBy_of_apply_two_eq_zero]
      simp [roll, h2]
    · rfl
  simp only [swung, shearLink]
  congr 1
  funext i t
  exact h i t

end Link.FarArc

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- The line under the top of a far arc is forgotten, in any position of the link, when the rest
is in the plane or well inside the ball. -/
theorem SwingsAgree.isForgotten_lineLoop_of_margin (hF : IsMovieFunctor hsq cls)
    (hS : SwingsAgree cls) {L : Link} {F : L.FarArc} (hreg : F.HasRegularAxisPart)
    (htwo : F.HasTwoTurns) {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ i t, ¬F.OnArc i t → L.curve i t 2 = 0 ∨ ‖L.curve i t‖ ≤ F.radius - δ) :
    IsForgotten cls L (lineLoop (0, F.height / 2)) := by
  have hR := F.radius_pos
  have hH := hreg.two_radius_lt
  obtain ⟨v, hv₁, hv₂, hL, hL'⟩ := exists_small_shear L (F.swung π)
    (ε := min (δ / (2 * F.radius)) ((F.height / 2 - F.radius) / F.radius))
    (lt_min (by positivity) (div_pos (by linarith) hR))
  have hv : (|v.1| + |v.2|) * F.radius ≤ δ := by
    have h₁ := mul_le_mul_of_nonneg_right (hv₁.le.trans (min_le_left _ _)) hR.le
    have h₂ := mul_le_mul_of_nonneg_right (hv₂.le.trans (min_le_left _ _)) hR.le
    have e : δ / (2 * F.radius) * F.radius = δ / 2 := by field_simp
    linarith
  have hgen : ((F.sheared hrest hv).swung π).IsGeneric := by rwa [Link.FarArc.swung_sheared]
  have key := hS.isForgotten_lineLoop hF (F.hasRegularAxisPart_sheared hreg)
    (F.hasTwoTurns_sheared htwo) hL hgen
  refine (isForgotten_iff_of_isotopy (avoidsPole_ofAmbient L (shearIsotopy v))
    (isRestingPath_lineLoop _) fun i τ s t => ?_).1 ((move_shearIsotopy L v).symm ▸ key)
  refine (ofAmbient_curve L _ i τ t).trans_ne (toSphereThree_ne_vertPoint (fun e => ?_) _)
  -- the stages stay off the line
  simp only [Prod.mk.injEq, shearIsotopy, shearBy, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  change L.curve i t 0 + _ = _ ∧ L.curve i t 1 + _ = _ at e
  by_cases h : F.OnArc i t
  · obtain ⟨k, hk, -, hq⟩ := Link.FarArc.exists_mem_of_onArc h
    have h2 : L.curve i t 2 = 0 := hq ▸ F.apply_two _ hk
    rw [h2, mul_zero, mul_zero, add_zero, add_zero] at e
    rw [show L.curve i t 0 = _ from congrArg (· 0) hq, show L.curve i t 1 = _ from
      congrArg (· 1) hq] at e
    have := (F.straight _ hk (by rw [e.1, abs_zero]; exact hR.le)).1
    linarith [F.radius_lt_height, e.2]
  · have hn := F.norm_le_of_not_onArc h
    have h1 := (abs_le.1 ((PiLp.norm_apply_le (L.curve i t) 1).trans hn)).2
    have h2 := (PiLp.norm_apply_le (L.curve i t) 2).trans hn
    have hv₂' : |v.2| * F.radius < F.height / 2 - F.radius :=
      (lt_div_iff₀ hR).1 (hv₂.trans_le (min_le_right _ _))
    have hσ : |smoothTransition τ * v.2 * L.curve i t 2| ≤ |v.2| * F.radius := by
      rw [abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg τ)]
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one τ)) h2
        (abs_nonneg _) (abs_nonneg _)
    linarith [e.2, (abs_le.1 hσ).2]

end ClarkMorrisonWalker

end Canon

end
