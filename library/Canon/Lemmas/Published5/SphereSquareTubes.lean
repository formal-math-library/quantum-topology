/-
Solid tori about the attaching circles in the product of two spheres.
-/
import Canon.Lemmas.Published5.MorseLevel
import Canon.Lemmas.Published5.SaddleOrbits
import Canon.Lemmas.Published5.SolidTorus
import Canon.Lemmas.Published5.SphereSquare

/-!
# Solid tori in `S² × S²`

The Morse function on `S² × S²` has two critical points of index two.  In a chart centred at one of
them the function and the field have their normal forms, and the descending disc meets a level of
the function in a circle with a solid torus about it.

## Main definitions

* `Published5.SphereSquare.saddle`: the critical points of index two.
* `Published5.SphereSquare.tube`: the solid tori.
-/

open Filter Set Metric Export.Manifold Manifold Manifold.HandleModels
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5

namespace SphereSquare

/-- Near the upper pole the function of a sphere is its value there less the sum of the squares. -/
theorem sphereFun_of_norm_stereo_neg_le {n : ℕ} (v : Sn n) (K : ℝ) {x : Sn n} (hx : x ≠ -v)
    (h : ‖stereo (-v) x‖ ≤ 1) : sphereFun v K x = K - ‖stereo (-v) x‖ ^ 2 := by
  by_cases hv : x = v
  · subst hv
    simp [stereo_self]
  have hpos : 0 < ‖stereo v x‖ := norm_pos_iff.2 fun h0 => hx ((stereo_eq_zero_iff hv).1 h0)
  rw [norm_stereo_neg hv hx] at h ⊢
  rw [sphereFun, if_neg hv, profile_of_two_le]
  · field_simp
    ring
  · rw [div_le_one hpos] at h
    nlinarith

/-- Near the lower pole it is the sum of the squares. -/
theorem sphereFun_of_norm_stereo_le {n : ℕ} (v : Sn n) (K : ℝ) {x : Sn n} (hx : x ≠ v)
    (h : ‖stereo v x‖ ≤ 1) : sphereFun v K x = ‖stereo v x‖ ^ 2 := by
  rw [sphereFun, if_neg hx, profile_of_le_one]
  nlinarith [norm_nonneg (stereo v x)]

variable (v₁ v₂ : Sn 2)

/-- The two critical points of index two. -/
def saddle (b : Bool) : SphereSquare := bif b then mk (-v₁) v₂ else mk v₁ (-v₂)

/-- The chart at such a point with the coordinates of the descending plane first. -/
def saddleChart (b : Bool) : OpenPartialHomeomorph SphereSquare E4 :=
  bif b then chart true v₁ (-v₂) else chart false (-v₁) v₂

theorem saddleChart_mem (b : Bool) :
    saddleChart v₁ v₂ b ∈ IsManifold.maximalAtlas (𝓡 4) ∞ SphereSquare := by
  cases b <;> exact chart_mem _ _ _

theorem saddle_mem_source (b : Bool) : saddle v₁ v₂ b ∈ (saddleChart v₁ v₂ b).source := by
  cases b
  · exact mem_chart_source.2 ⟨self_ne_neg v₁, (self_ne_neg v₂).symm⟩
  · exact mem_chart_source.2 ⟨(self_ne_neg v₁).symm, self_ne_neg v₂⟩

theorem saddleChart_saddle (b : Bool) : saddleChart v₁ v₂ b (saddle v₁ v₂ b) = 0 := by
  cases b
  · show chart false (-v₁) v₂ (mk v₁ (-v₂)) = 0
    rw [chart_apply, fst_mk, snd_mk, stereo_self, stereo_neg_self]
    exact map_zero (coordOf false)
  · show chart true v₁ (-v₂) (mk (-v₁) v₂) = 0
    rw [chart_apply, fst_mk, snd_mk, stereo_self, stereo_neg_self]
    exact map_zero (coordOf true)

theorem height_saddle (b : Bool) : height v₁ v₂ (saddle v₁ v₂ b) = 30 := by
  cases b <;> simp [height, saddle]

/-- In the chart the function has its normal form on the unit ball. -/
theorem height_of_norm_le (b : Bool) {x : SphereSquare} (hx : x ∈ (saddleChart v₁ v₂ b).source)
    (h : ‖saddleChart v₁ v₂ b x‖ ≤ 1) :
    height v₁ v₂ x = 30 - saddleChart v₁ v₂ b x 0 ^ 2 - saddleChart v₁ v₂ b x 1 ^ 2 +
      saddleChart v₁ v₂ b x 2 ^ 2 + saddleChart v₁ v₂ b x 3 ^ 2 := by
  have hn : saddleChart v₁ v₂ b x 0 ^ 2 + saddleChart v₁ v₂ b x 1 ^ 2 +
      saddleChart v₁ v₂ b x 2 ^ 2 + saddleChart v₁ v₂ b x 3 ^ 2 ≤ 1 := by
    rw [← Fin.sum_univ_four fun i => saddleChart v₁ v₂ b x i ^ 2,
      ← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg (saddleChart v₁ v₂ b x)]
  have hsq : ∀ y : En 2, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hle : ∀ y : En 2, y 0 ^ 2 + y 1 ^ 2 ≤ 1 → ‖y‖ ≤ 1 := fun y hy => by
    rw [← hsq] at hy
    nlinarith [norm_nonneg y]
  cases b
  · simp only [saddleChart, cond_false] at hx hn ⊢
    obtain ⟨h1, h2⟩ := mem_chart_source.1 hx
    simp only [chart_apply, coordOf_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hn ⊢
    rw [height, sphereFun_of_norm_stereo_neg_le v₁ 30 h1 (hle _ (by nlinarith)),
      sphereFun_of_norm_stereo_le v₂ 30 h2 (hle _ (by nlinarith)), hsq, hsq]
    ring
  · simp only [saddleChart, cond_true] at hx hn ⊢
    obtain ⟨h1, h2⟩ := mem_chart_source.1 hx
    simp only [chart_apply, coordOf_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hn ⊢
    rw [height, sphereFun_of_norm_stereo_neg_le v₂ 30 h2 (hle _ (by nlinarith)),
      sphereFun_of_norm_stereo_le v₁ 30 h1 (hle _ (by nlinarith)), hsq, hsq]
    ring

theorem saddleChart_target (b : Bool) : (saddleChart v₁ v₂ b).target = univ := by
  cases b <;> exact chart_target _ _ _

/-- In the chart the field is the gradient. -/
theorem mfderiv_saddleChart (b : Bool) {x : SphereSquare}
    (hx : x ∈ (saddleChart v₁ v₂ b).source) :
    (show E4 from mfderiv (𝓡 4) (𝓡 4) (saddleChart v₁ v₂ b) x (field v₁ v₂ x)) =
      !₂[-2 * saddleChart v₁ v₂ b x 0, -2 * saddleChart v₁ v₂ b x 1,
        2 * saddleChart v₁ v₂ b x 2, 2 * saddleChart v₁ v₂ b x 3] := by
  cases b
  · refine ((velocity_of_linearCharts (flow_zero v₁ v₂) (linearCharts v₁ v₂)).2.2 _
      (chart_mem false (-v₁) v₂) _ (isLinearIn_chart v₁ v₂ false (Or.inr rfl) (Or.inl rfl)) x
      hx).trans ?_
    ext i
    fin_cases i <;> simp [weight, poleSign, (self_ne_neg v₁).symm, saddleChart]
  · refine ((velocity_of_linearCharts (flow_zero v₁ v₂) (linearCharts v₁ v₂)).2.2 _
      (chart_mem true v₁ (-v₂)) _ (isLinearIn_chart v₁ v₂ true (Or.inl rfl) (Or.inr rfl)) x
      hx).trans ?_
    ext i
    fin_cases i <;> simp [weight, poleSign, (self_ne_neg v₂).symm, saddleChart]

/-- The solid torus about the circle in which the descending disc meets the level. -/
def tube (b : Bool) (p : ℝ × ℂ) : SphereSquare :=
  (saddleChart v₁ v₂ b).symm (SolidTorus.point (1 / 4) p.1 (SolidTorus.squash p.2))

theorem tube_mem_source (b : Bool) (p : ℝ × ℂ) :
    tube v₁ v₂ b p ∈ (saddleChart v₁ v₂ b).source :=
  (saddleChart v₁ v₂ b).map_target (saddleChart_target v₁ v₂ b ▸ mem_univ _)

theorem saddleChart_tube (b : Bool) (p : ℝ × ℂ) : saddleChart v₁ v₂ b (tube v₁ v₂ b p) =
    SolidTorus.point (1 / 4) p.1 (SolidTorus.squash p.2) :=
  (saddleChart v₁ v₂ b).right_inv (saddleChart_target v₁ v₂ b ▸ mem_univ _)

theorem norm_saddleChart_tube_le (b : Bool) (p : ℝ × ℂ) :
    ‖saddleChart v₁ v₂ b (tube v₁ v₂ b p)‖ ^ 2 ≤ 1 / 2 := by
  rw [saddleChart_tube, SolidTorus.norm_point_sq]
  nlinarith [SolidTorus.norm_squash_sq_le p.2]

theorem height_tube (b : Bool) (p : ℝ × ℂ) : height v₁ v₂ (tube v₁ v₂ b p) = 239 / 8 := by
  rw [height_of_norm_le v₁ v₂ b (tube_mem_source v₁ v₂ b p)
    (by nlinarith [norm_saddleChart_tube_le v₁ v₂ b p]), saddleChart_tube]
  linarith [SolidTorus.quadric_point (1 / 4) p.1 (SolidTorus.squash p.2)]

theorem contMDiff_tube (b : Bool) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (tube v₁ v₂ b) := by
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (saddleChart v₁ v₂ b).symm := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas (saddleChart_mem v₁ v₂ b)
    rwa [saddleChart_target, contMDiffOn_univ] at h
  refine h1.comp ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((SolidTorus.contDiff_point (1 / 4)).comp (contDiff_fst.prodMk
    (SolidTorus.contDiff_squash.comp contDiff_snd))).contMDiff

theorem tube_add_two_pi (b : Bool) (t : ℝ) (w : ℂ) :
    tube v₁ v₂ b (t + 2 * Real.pi, w) = tube v₁ v₂ b (t, w) := by
  simp only [tube, SolidTorus.point_add_two_pi]

/-- The parametrisation is injective on the solid torus. -/
theorem tube_injective (b : Bool) {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : tube v₁ v₂ b (s, w) = tube v₁ v₂ b (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h' := congrArg (saddleChart v₁ v₂ b) h
  rw [saddleChart_tube, saddleChart_tube] at h'
  simp only [SolidTorus.squash_of_norm_le_one hw, SolidTorus.squash_of_norm_le_one hw'] at h'
  exact SolidTorus.point_injective (by norm_num) h'

/-- The differential of the parametrisation is injective on the solid torus. -/
theorem mfderiv_tube_injective (b : Bool) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (tube v₁ v₂ b) (t, w)) := by
  have hs : MDifferentiableAt (𝓡 4) (𝓡 4) (saddleChart v₁ v₂ b)
      (tube v₁ v₂ b (t, w)) :=
    (contMDiffAt_of_mem_maximalAtlas (saddleChart_mem v₁ v₂ b)
      (tube_mem_source v₁ v₂ b (t, w))).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (tube v₁ v₂ b) (t, w) :=
    (contMDiff_tube v₁ v₂ b).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (t, w) hs hT
  have heq : saddleChart v₁ v₂ b ∘ tube v₁ v₂ b =ᶠ[𝓝 (t, w)]
      fun p : ℝ × ℂ => SolidTorus.point (1 / 4) p.1 p.2 := by
    have hlt : ‖w‖ ^ 2 < 2 := by nlinarith [norm_nonneg w]
    filter_upwards [(isOpen_lt ((_root_.continuous_snd (X := ℝ)).norm.pow 2)
      continuous_const).mem_nhds hlt] with p hp
    rw [Function.comp_apply, saddleChart_tube, SolidTorus.squash_of_le (le_of_lt hp)]
  have hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
      (saddleChart v₁ v₂ b ∘ tube v₁ v₂ b) (t, w)) := by
    rw [heq.mfderiv_eq]
    have h := SolidTorus.fderiv_point_injective (δ := 1 / 4) (by norm_num) (t, w)
    rw [← mfderiv_eq_fderiv, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  rw [hcomp] at hinj
  exact Function.Injective.of_comp hinj

/-- The two solid tori are disjoint. -/
theorem tube_false_ne_tube_true (p q : ℝ × ℂ) : tube v₁ v₂ false p ≠ tube v₁ v₂ true q := by
  intro h
  have h1 := norm_saddleChart_tube_le v₁ v₂ false p
  have h2 := norm_saddleChart_tube_le v₁ v₂ true q
  have s1 := tube_mem_source v₁ v₂ false p
  have s2 := tube_mem_source v₁ v₂ true q
  rw [← h] at h2 s2
  set x := tube v₁ v₂ false p
  simp only [saddleChart, cond_false, cond_true] at h1 h2 s1 s2
  have a1 := (mem_chart_source.1 s1).2
  have a2 := (mem_chart_source.1 s2).2
  rw [chart_apply, coordOf_false, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h1
  rw [chart_apply, coordOf_true, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  have b1 : ‖stereo v₂ x.snd‖ ^ 2 ≤ 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  have b2 : ‖stereo (-v₂) x.snd‖ ^ 2 ≤ 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  have hpos : ‖stereo v₂ x.snd‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h0 => a2 ((stereo_eq_zero_iff a1).1 h0)
  have h16 : ‖stereo (-v₂) x.snd‖ ^ 2 * ‖stereo v₂ x.snd‖ ^ 2 = 16 := by
    rw [norm_stereo_neg a1 a2]
    field_simp
    norm_num
  nlinarith [sq_nonneg ‖stereo v₂ x.snd‖, sq_nonneg ‖stereo (-v₂) x.snd‖]

theorem eq_of_tube_eq {b c : Bool} {p q : ℝ × ℂ} (h : tube v₁ v₂ b p = tube v₁ v₂ c q) : b = c := by
  cases b <;> cases c
  · rfl
  · exact absurd h (tube_false_ne_tube_true v₁ v₂ p q)
  · exact absurd h.symm (tube_false_ne_tube_true v₁ v₂ q p)
  · rfl

/-- A point is critical exactly if it is a pair of poles. -/
theorem isCriticalPoint_iff {x : SphereSquare} :
    IsCriticalPoint (𝓡 4) (height v₁ v₂) x ↔ x ∈ poles v₁ v₂ := by
  obtain ⟨hpg, hz, -⟩ := pseudoGradient v₁ v₂
  rw [← hz]
  refine ⟨fun h => hpg.eq_zero x h, fun h => ?_⟩
  by_contra hn
  have h' := hpg.pos x hn
  rw [show field v₁ v₂ x = 0 from h, map_zero] at h'
  exact lt_irrefl _ h'

/-- The chart restricted to the open unit ball of coordinates. -/
def ballChart (b : Bool) : OpenPartialHomeomorph SphereSquare E4 :=
  (saddleChart v₁ v₂ b).restr ((saddleChart v₁ v₂ b).source ∩ saddleChart v₁ v₂ b ⁻¹' ball 0 1)

theorem mem_ballChart_source {b : Bool} {x : SphereSquare} : x ∈ (ballChart v₁ v₂ b).source ↔
    x ∈ (saddleChart v₁ v₂ b).source ∧ ‖saddleChart v₁ v₂ b x‖ < 1 := by
  rw [ballChart, OpenPartialHomeomorph.restr_source,
    ((saddleChart v₁ v₂ b).isOpen_inter_preimage isOpen_ball).interior_eq]
  simp

theorem ballChart_mem (b : Bool) :
    ballChart v₁ v₂ b ∈ IsManifold.maximalAtlas (𝓡 4) ∞ SphereSquare :=
  restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 4)) (saddleChart_mem v₁ v₂ b)
    ((saddleChart v₁ v₂ b).isOpen_inter_preimage isOpen_ball)

theorem ball_subset_ballChart_target (b : Bool) : ball 0 1 ⊆ (ballChart v₁ v₂ b).target := by
  intro y hy
  have ht : y ∈ (saddleChart v₁ v₂ b).target := saddleChart_target v₁ v₂ b ▸ mem_univ y
  have h : (saddleChart v₁ v₂ b).symm y ∈ (ballChart v₁ v₂ b).source := by
    refine (mem_ballChart_source v₁ v₂).2 ⟨(saddleChart v₁ v₂ b).map_target ht, ?_⟩
    rw [(saddleChart v₁ v₂ b).right_inv ht]
    simpa using hy
  have h' := (ballChart v₁ v₂ b).map_source h
  rwa [show ballChart v₁ v₂ b ((saddleChart v₁ v₂ b).symm y) = y from
    (saddleChart v₁ v₂ b).right_inv ht] at h'

/-- The restricted chart shows a saddle. -/
theorem isSaddleChart_ballChart (b : Bool) :
    Saddle.IsSaddleChart (height v₁ v₂) (field v₁ v₂) (saddle v₁ v₂ b) (ballChart v₁ v₂ b) := by
  refine ⟨ballChart_mem v₁ v₂ b, (mem_ballChart_source v₁ v₂).2 ⟨saddle_mem_source v₁ v₂ b, ?_⟩,
    saddleChart_saddle v₁ v₂ b, fun x hx => ?_⟩
  · rw [saddleChart_saddle, norm_zero]
    exact one_pos
  · obtain ⟨h1, h2⟩ := (mem_ballChart_source v₁ v₂).1 hx
    rw [height_saddle]
    exact ⟨height_of_norm_le v₁ v₂ b h1 h2.le, mfderiv_saddleChart v₁ v₂ b h1⟩

theorem ballChart_target_subset (b : Bool) : (ballChart v₁ v₂ b).target ⊆ ball 0 1 := by
  intro y hy
  rw [mem_ball, dist_zero_right, ← (ballChart v₁ v₂ b).right_inv hy]
  exact ((mem_ballChart_source v₁ v₂).1 ((ballChart v₁ v₂ b).map_target hy)).2

theorem closedBall_subset_ballChart_target (b : Bool) :
    closedBall 0 (2 * (1 / 4)) ⊆ (ballChart v₁ v₂ b).target :=
  subset_trans (closedBall_subset_ball (by norm_num)) (ball_subset_ballChart_target v₁ v₂ b)

theorem ballChart_symm_point (b : Bool) {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (ballChart v₁ v₂ b).symm (SolidTorus.point (1 / 4) t w) = tube v₁ v₂ b (t, w) := by
  rw [tube, SolidTorus.squash_of_norm_le_one hw]
  rfl

/-- There is an orbit through every point. -/
theorem exists_isMIntegralCurve (x : SphereSquare) :
    ∃ γ : ℝ → SphereSquare, IsMIntegralCurve γ (field v₁ v₂) ∧ x ∈ range γ :=
  ⟨fun s => flow v₁ v₂ s x, isMIntegralCurve_flow v₁ v₂ x, 0, flow_zero v₁ v₂ x⟩

/-- The critical points with their indices and values. -/
theorem cases_of_isCriticalPoint {P : SphereSquare → ℕ → ℝ → Prop} (h0 : P (mk (-v₁) (-v₂)) 0 0)
    (h2 : ∀ b, P (saddle v₁ v₂ b) 2 30) (h4 : P (mk v₁ v₂) 4 60) {p : SphereSquare}
    (hp : IsCriticalPoint (𝓡 4) (height v₁ v₂) p) :
    P p (morseIndexB (𝓡 4) (height v₁ v₂) p) (height v₁ v₂ p) := by
  obtain ⟨-, -, i0, i1, i2, i4⟩ := pseudoGradient v₁ v₂
  obtain ⟨a, b⟩ := (isCriticalPoint_iff v₁ v₂).1 hp
  rw [← mk_fst_snd p]
  rcases a with a | a <;> rcases b with b | b <;> rw [a, b]
  · rw [i4, show height v₁ v₂ (mk v₁ v₂) = 60 by norm_num [height]]
    exact h4
  · rw [i1, show height v₁ v₂ (mk v₁ (-v₂)) = 30 from height_saddle v₁ v₂ false]
    exact h2 false
  · rw [i2, show height v₁ v₂ (mk (-v₁) v₂) = 30 from height_saddle v₁ v₂ true]
    exact h2 true
  · rw [i0, show height v₁ v₂ (mk (-v₁) (-v₂)) = 0 by norm_num [height]]
    exact h0

theorem isCriticalPoint_saddle (b : Bool) :
    IsCriticalPoint (𝓡 4) (height v₁ v₂) (saddle v₁ v₂ b) ∧
      morseIndexB (𝓡 4) (height v₁ v₂) (saddle v₁ v₂ b) = 2 := by
  obtain ⟨-, -, -, i1, i2, -⟩ := pseudoGradient v₁ v₂
  cases b
  · exact ⟨(isCriticalPoint_iff v₁ v₂).2 ⟨Or.inl rfl, Or.inr rfl⟩, i1⟩
  · exact ⟨(isCriticalPoint_iff v₁ v₂).2 ⟨Or.inr rfl, Or.inl rfl⟩, i2⟩

/-- The critical points of index two. -/
def saddleEquiv : Fin 2 ≃ {q // IsCriticalPoint (𝓡 4) (height v₁ v₂) q ∧
    morseIndexB (𝓡 4) (height v₁ v₂) q = 2} :=
  Equiv.ofBijective (fun i => ⟨saddle v₁ v₂ (finTwoEquiv i), isCriticalPoint_saddle v₁ v₂ _⟩) <| by
    refine ⟨fun i j h => finTwoEquiv.injective ?_, fun q => ?_⟩
    · have h' := congrArg (fun q => (Subtype.val q).fst) h
      dsimp only at h'
      generalize finTwoEquiv i = b at h' ⊢
      generalize finTwoEquiv j = c at h' ⊢
      cases b <;> cases c <;> first
        | rfl
        | exact absurd h' (self_ne_neg v₁)
        | exact absurd h' (self_ne_neg v₁).symm
    · obtain ⟨q, hq, hi⟩ := q
      have h := cases_of_isCriticalPoint v₁ v₂ (P := fun q i _ => i = 2 → ∃ b, saddle v₁ v₂ b = q)
        (by norm_num) (fun b _ => ⟨b, rfl⟩) (by norm_num) hq hi
      obtain ⟨b, rfl⟩ := h
      exact ⟨finTwoEquiv.symm b, Subtype.ext (by simp)⟩

/-- The critical values are `0`, `30` and `60`. -/
theorem height_ne {c : ℝ} (hc : c ≠ 0 ∧ c ≠ 30 ∧ c ≠ 60) (p : SphereSquare)
    (hp : IsCriticalPoint (𝓡 4) (height v₁ v₂) p) : height v₁ v₂ p ≠ c :=
  cases_of_isCriticalPoint v₁ v₂ (P := fun _ _ d => d ≠ c) hc.1.symm (fun _ => hc.2.1.symm)
    hc.2.2.symm hp

/-- The field crosses every level without critical points upwards. -/
theorem mfderiv_height_sub_pos {c : ℝ} (hc : c ≠ 0 ∧ c ≠ 30 ∧ c ≠ 60) {x : SphereSquare}
    (hx : height v₁ v₂ x - c = 0) :
    (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height v₁ v₂ x - c) x (field v₁ v₂ x) :=
  mfderiv_sub_const_pos (pseudoGradient v₁ v₂).1 (height_ne v₁ v₂ hc) hx

/-- Every level without critical points is regular. -/
theorem isRegularValue_height_sub {c : ℝ} (hc : c ≠ 0 ∧ c ≠ 30 ∧ c ≠ 60) :
    IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height v₁ v₂ x - c) 0 :=
  isRegularValue_sub_const (pseudoGradient v₁ v₂).1 (height_ne v₁ v₂ hc)

/-- The part below a level is compact. -/
theorem isCompact_height_sub_nonpos (c : ℝ) : IsCompact {x | height v₁ v₂ x - c ≤ 0} :=
  (isClosed_le ((contMDiff_height v₁ v₂).continuous.sub continuous_const)
    continuous_const).isCompact

/-- The critical points below a level are non-degenerate. -/
theorem isNondegenerate_height_sub (c : ℝ) (p : SphereSquare)
    (hp : IsCriticalPoint (𝓡 4) (fun x => height v₁ v₂ x - c) p) (_ : height v₁ v₂ p - c < 0) :
    IsNondegenerateCriticalPointB (𝓡 4) (fun x => height v₁ v₂ x - c) p :=
  (isNondegenerateCriticalPointB_sub_const c).2
    ((pseudoGradient v₁ v₂).1.isMorseFunction.nondegenerate p ((isCriticalPoint_sub_const c).1 hp))

/-- The lowest point is the only one below the two saddles. -/
theorem morseIndexB_height_sub_le_one {c : ℝ} (hc : c ≤ 30) (p : SphereSquare)
    (hp : IsCriticalPoint (𝓡 4) (fun x => height v₁ v₂ x - c) p) (h : height v₁ v₂ p - c < 0) :
    morseIndexB (𝓡 4) (fun x => height v₁ v₂ x - c) p ≤ 1 :=
  (morseIndexB_sub_const c).trans_le (cases_of_isCriticalPoint v₁ v₂
    (P := fun _ i d => d < c → i ≤ 1) (fun _ => zero_le_one) (fun _ h => absurd h hc.not_gt)
    (fun h => absurd h (hc.trans (by norm_num)).not_gt) ((isCriticalPoint_sub_const c).1 hp)
    (sub_neg.1 h))

/-- The critical points of index at most one are below the level. -/
theorem height_sub_neg {p : SphereSquare} (hp : IsCriticalPoint (𝓡 4) (height v₁ v₂) p)
    (hi : morseIndexB (𝓡 4) (height v₁ v₂) p ≤ 1) : height v₁ v₂ p - 239 / 8 < 0 :=
  cases_of_isCriticalPoint v₁ v₂ (P := fun _ i c => i ≤ 1 → c - 239 / 8 < 0) (by norm_num)
    (by norm_num) (by norm_num) hp hi

/-- The critical points of index at least two are above the level. -/
theorem height_sub_pos {p : SphereSquare} (hp : IsCriticalPoint (𝓡 4) (height v₁ v₂) p)
    (hi : 2 ≤ morseIndexB (𝓡 4) (height v₁ v₂) p) : 0 < height v₁ v₂ p - 239 / 8 :=
  cases_of_isCriticalPoint v₁ v₂ (P := fun _ i c => 2 ≤ i → 0 < c - 239 / 8) (by norm_num)
    (by norm_num) (by norm_num) hp hi

end SphereSquare

end Published5
