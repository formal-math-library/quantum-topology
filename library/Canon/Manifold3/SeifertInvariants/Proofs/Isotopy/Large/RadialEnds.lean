/-
Bands that are radial next to a tube get standard ends.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.UnitInterval

/-!
# Bands with standard ends

Let a band of circles meet a neighbourhood of the edge of an open tube in whole fibres of the tube
over radii. Its middle is then the middle of a product that goes on into the tube and is, next to
the edge, the product of the radii, an arc of directions and the fibres in their own parameter:
the change of the parameters of the arc and of the circles is spread over the radii near the edge,
by convex combinations of increasing maps and by an isotopy of one circle.

## Main definitions

* `Manifold3.SeifertIsotopy.radialPoint`: the point of a fibre over a radius and a direction.

## Main results

* `Manifold3.SeifertIsotopy.exists_product_radialEnds`
-/

open Set Function Topology Metric
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point with parameter `w` on the fibre of twist `p` over the point of the plane with the
radius `ρ` and the direction `a`. -/
def radialPoint (p : ℤ) (ρ : ℝ) (a w : Circle) : ℂ × Circle :=
  ((ρ : ℂ) * ((a * w ^ p : Circle) : ℂ), w)

@[simp]
theorem norm_radialPoint_fst (p : ℤ) (ρ : ℝ) (a w : Circle) :
    ‖(radialPoint p ρ a w).1‖ = |ρ| := by
  rw [radialPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Radial points with positive radius have one radius, direction and parameter. -/
theorem radialPoint_inj {p : ℤ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') {a a' w w' : Circle}
    (h : radialPoint p ρ a w = radialPoint p ρ' a' w') : ρ = ρ' ∧ a = a' ∧ w = w' := by
  obtain rfl : w = w' := (Prod.ext_iff.1 h).2
  obtain rfl : ρ = ρ' := by
    have hn := congrArg (fun x : ℂ × Circle => ‖x.1‖) h
    rwa [norm_radialPoint_fst, norm_radialPoint_fst, abs_of_pos hρ, abs_of_pos hρ'] at hn
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (Prod.ext_iff.1 h).1
  exact ⟨rfl, mul_right_cancel (Circle.coe_injective h1), rfl⟩

/-- Radial points depend continuously on their data. -/
theorem continuous_radialPoint {X : Type*} [TopologicalSpace X] {p : ℤ} {ρ : X → ℝ}
    {a w : X → Circle} (hρ : Continuous ρ) (ha : Continuous a) (hw : Continuous w) :
    Continuous fun x => radialPoint p (ρ x) (a x) (w x) :=
  ((Complex.continuous_ofReal.comp hρ).mul
    (continuous_subtype_val.comp (ha.mul (hw.zpow p)))).prodMk hw

variable {M : Type*} [TopologicalSpace M] {φ : ℂ × Circle → M} {p : ℤ}

/-- The range of an arc of directions contains a symmetric arc about its middle, on which the
parameter increases. -/
theorem exists_increasing_arc {a : ℝ → Circle} (ha : IsOpenEmbedding a) :
    ∃ (η : ℝ) (g : ℝ → ℝ), η ≠ 0 ∧ Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧
      ∀ r, a (g r) = a 0 * Circle.exp (η * Real.arctan r) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (ha.isOpen_range.preimage (f := fun x : ℝ => a 0 * Circle.exp x) (by fun_prop)) 0
    ⟨0, by simp⟩
  set κ := min (δ / 4) 1 with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) one_pos
  have key : ∀ η, |η| = κ → ∃ g : ℝ → ℝ, Continuous g ∧ Injective g ∧ g 0 = 0 ∧
      ∀ r, a (g r) = a 0 * Circle.exp (η * Real.arctan r) := by
    intro η hη
    have hsmall : ∀ r, |η * Real.arctan r| < 2 * κ := fun r => by
      rw [abs_mul, hη, mul_comm 2 κ]
      refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) hκ0
      · linarith [Real.neg_pi_div_two_lt_arctan r, Real.pi_le_four]
      · linarith [Real.arctan_lt_pi_div_two r, Real.pi_le_four]
    have hmem : ∀ r, ∃ s, a s = a 0 * Circle.exp (η * Real.arctan r) := fun r => hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith [hsmall r, min_le_left (δ / 4) 1])
    choose g hg using hmem
    refine ⟨g, ?_, fun r τ h => ?_, ha.injective ?_, hg⟩
    · rw [ha.isInducing.continuous_iff]
      exact Continuous.congr (by fun_prop) fun r => (hg r).symm
    · have h1 : Circle.exp (η * Real.arctan r) = Circle.exp (η * Real.arctan τ) :=
        mul_left_cancel ((hg r).symm.trans ((congrArg a h).trans (hg τ)))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have h2 : |(m : ℝ) * (2 * Real.pi)| < 4 * κ := by
        rw [show (m : ℝ) * (2 * Real.pi) = η * Real.arctan r - η * Real.arctan τ by linarith]
        linarith [abs_sub (η * Real.arctan r) (η * Real.arctan τ), hsmall r, hsmall τ]
      have hm0 : m = 0 := by
        by_contra hne
        have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
        nlinarith [Real.pi_gt_three, min_le_right (δ / 4) (1 : ℝ)]
      have hη0 : η ≠ 0 := fun h0 => hκ0.ne' (by rw [← hη, h0, abs_zero])
      refine Real.arctan_strictMono.injective (mul_left_cancel₀ hη0 ?_)
      simpa [hm0] using hm
    · rw [hg]
      simp
  obtain ⟨g, hgc, hgi, hg0, hg⟩ := key κ (abs_of_pos hκ0)
  rcases hgc.strictMono_of_inj hgi with hmono | hanti
  · exact ⟨κ, g, hκ0.ne', hgc, hmono, hg0, hg⟩
  · exact ⟨-κ, fun r => g (-r), neg_ne_zero.2 hκ0.ne', hgc.comp continuous_neg,
      fun r τ h => hanti (neg_lt_neg h), by simp [hg0],
      fun r => by simp [hg, Real.arctan_neg]⟩

/-- **One end.** A band whose circles next to the rim are fibres over radii is continued into the
tube so that, short of its height `t₀`, it is standard. -/
theorem exists_end (hφ : IsOpenEmbedding φ) {c : (Circle × I) × ℝ → M} (hc : Continuous c)
    (hci : Injective c) {a : ℝ → Circle} (ha : IsOpenEmbedding a) {t₀ : I} (ht₀ : 0 < (t₀ : ℝ))
    (hfib : ∀ s, (range fun z => c ((z, t₀), s)) =
      range fun w => φ (radialPoint p (1 + t₀) (a s) w)) :
    ∃ (F : (Circle × ℝ) × ℝ → ℂ × Circle) (η : ℝ) (d : ℤ), Continuous F ∧ η ≠ 0 ∧
      (d = 1 ∨ d = -1) ∧
      (∀ z u r, u ≤ Real.log (1 + t₀) / 3 → F ((z, u), r) =
        radialPoint p (Real.exp u) (a 0 * Circle.exp (η * Real.arctan r)) (z ^ d)) ∧
      (∀ z r, φ (F ((z, Real.log (1 + t₀)), r)) = c ((z, t₀), r)) ∧
      (∀ z u r, ∃ s w, F ((z, u), r) = radialPoint p (Real.exp u) (a s) w) ∧
      (∀ u z z' r r', F ((z, u), r) = F ((z', u), r') → z = z' ∧ r = r') ∧
      (∀ z u, ∃ w, F ((z, u), 0) = radialPoint p (Real.exp u) (a 0) w) ∧
      ∀ u w, ∃ z, F ((z, u), 0) = radialPoint p (Real.exp u) (a 0) w := by
  set u₀ := Real.log (1 + t₀) with hu₀
  have hρ : 0 < 1 + (t₀ : ℝ) := by linarith
  have hu₀0 : 0 < u₀ := Real.log_pos (by linarith)
  -- the parameter of the circles at the height
  choose ω hω using fun q : Circle × ℝ => (hfib q.2).subset ⟨q.1, rfl⟩
  have hωc : Continuous ω := by
    have h : Continuous fun q : Circle × ℝ => radialPoint p (1 + t₀) (a q.2) (ω q) := by
      rw [hφ.isInducing.continuous_iff]
      exact Continuous.congr (by fun_prop) fun q => (hω q).symm
    exact h.snd
  have hωi : ∀ z z' s, ω (z, s) = ω (z', s) → z = z' := fun z z' s h => by
    have h' := hci ((hω (z, s)).symm.trans ((by rw [h] : φ _ = φ _).trans (hω (z', s))))
    exact congrArg (fun q : (Circle × I) × ℝ => q.1.1) h'
  have hωs : ∀ w s, ∃ z, ω (z, s) = w := fun w s => by
    obtain ⟨z, hz⟩ := (hfib s).superset ⟨w, rfl⟩
    simp only at hz
    exact ⟨z, (radialPoint_inj hρ hρ (hφ.injective ((hω (z, s)).trans hz))).2.2⟩
  let θ : Circle ≃ₜ Circle := (hωc.comp (Continuous.prodMk_left 0)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => ω (z, 0)) ⟨fun z z' => hωi z z' 0, fun w => hωs w 0⟩)
  obtain ⟨d, hd, G, hGc, hGb, hG0, hG1⟩ := Circle.exists_isotopy_zpow θ
  obtain ⟨η, g, hη, hgc, hgm, hg0, hg⟩ := exists_increasing_arc ha
  -- the two changes
  let l : ℝ → I := fun u => projIcc 0 1 zero_le_one (3 * u / u₀ - 1)
  let m : ℝ → I := fun u => projIcc 0 1 zero_le_one (3 * u / u₀ - 2)
  have hlc : Continuous l := continuous_projIcc.comp (by fun_prop)
  have hmc : Continuous m := continuous_projIcc.comp (by fun_prop)
  have hl0 : ∀ u, u ≤ u₀ / 3 → l u = 0 := fun u hu => projIcc_of_le_left _ (by
    rw [sub_nonpos, div_le_one hu₀0]; linarith)
  have hl1 : ∀ u, 2 * u₀ / 3 ≤ u → l u = 1 := fun u hu => projIcc_of_right_le _ (by
    rw [le_sub_iff_add_le, le_div_iff₀ hu₀0]; linarith)
  have hm0 : ∀ u, u ≤ 2 * u₀ / 3 → m u = 0 := fun u hu => projIcc_of_le_left _ (by
    rw [sub_nonpos, div_le_iff₀ hu₀0]; linarith)
  let A : ℝ → ℝ → ℝ := fun u r => (1 - (l u : ℝ)) * g r + (l u : ℝ) * r
  have hA : ∀ u, StrictMono (A u) := fun u x y hxy => by
    rcases (l u).2.1.lt_or_eq with h | h
    · have h1 := mul_nonneg (sub_nonneg.2 (l u).2.2) (sub_nonneg.2 (hgm hxy).le)
      have h2 := mul_pos h (sub_pos.2 hxy)
      show (1 - (l u : ℝ)) * g x + _ < (1 - (l u : ℝ)) * g y + _
      nlinarith
    · simpa [A, ← h] using hgm hxy
  have hA0 : ∀ u, A u 0 = 0 := fun u => by simp [A, hg0]
  let W : (Circle × ℝ) × ℝ → Circle := fun q =>
    if q.1.2 ≤ 2 * u₀ / 3 then G (unitInterval.symm (l q.1.2)) q.1.1
    else ω (q.1.1, m q.1.2 * q.2)
  have hWc : Continuous W := by
    refine Continuous.if_le (hGc.comp (by fun_prop : Continuous fun q : (Circle × ℝ) × ℝ =>
      (unitInterval.symm (l q.1.2), q.1.1))) (hωc.comp (by fun_prop)) (by fun_prop) (by fun_prop)
      fun q hq => ?_
    rw [hl1 _ hq.ge, hm0 _ hq.le, unitInterval.symm_one, hG0, Icc.coe_zero, zero_mul]
    rfl
  have hWi : ∀ u r z z', W ((z, u), r) = W ((z', u), r) → z = z' := fun u r z z' h => by
    by_cases hu : u ≤ 2 * u₀ / 3
    · simp only [W, if_pos hu] at h
      exact (hGb _).1 h
    · simp only [W, if_neg hu] at h
      exact hωi _ _ _ h
  refine ⟨fun q => radialPoint p (Real.exp q.1.2) (a (A q.1.2 q.2)) (W q), η, d,
    continuous_radialPoint (by fun_prop) (ha.continuous.comp (by fun_prop)) hWc, hη, hd,
    fun z u r hu => ?_, fun z r => ?_, fun z u r => ⟨_, _, rfl⟩, fun u z z' r r' h => ?_,
    fun z u => ⟨W ((z, u), 0), by simp only [hA0]⟩, fun u w => ?_⟩
  · have h3 : u ≤ 2 * u₀ / 3 := by linarith
    simp only [A, W, hl0 u hu, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hg,
      if_pos h3, unitInterval.symm_zero, hG1]
  · have h1 : l u₀ = 1 := hl1 _ (by linarith)
    have h2 : m u₀ = 1 := projIcc_of_right_le _ (by
      rw [le_sub_iff_add_le, le_div_iff₀ hu₀0]; linarith)
    simp only [A, W, h1, h2, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
      if_neg (show ¬ u₀ ≤ 2 * u₀ / 3 by linarith)]
    rw [hu₀, Real.exp_log hρ]
    exact hω (z, r)
  · obtain ⟨-, h1, h2⟩ := radialPoint_inj (Real.exp_pos u) (Real.exp_pos u) h
    obtain rfl := (hA u).injective (ha.injective h1)
    exact ⟨hWi u r z z' h2, rfl⟩
  · obtain ⟨z, hz⟩ : ∃ z, W ((z, u), 0) = w := by
      by_cases hu : u ≤ 2 * u₀ / 3
      · simp only [W, if_pos hu]
        exact (hGb _).2 w
      · simp only [W, if_neg hu, mul_zero]
        exact hωs w 0
    exact ⟨z, by simp only [hA0, hz]⟩

/-- Continuous injective maps of the product of the circle and the plane into a 3-manifold without
boundary are open embeddings. -/
theorem isOpenEmbedding_circle_prod_line [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {e : (Circle × ℝ) × ℝ → M} (he : Continuous e) (hi : Injective e) : IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap he hi <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (1 + 1 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
      (fun q => TopManifold.exists_chart_prod
        (TopManifold.exists_chart_prod (TopManifold.exists_chart_circle q.1.1)
          ⟨(ContinuousLinearEquiv.ofFinrankEq (E := ℝ) (F := EuclideanSpace ℝ (Fin 1))
            ((Module.finrank_self ℝ).trans finrank_euclideanSpace_fin.symm)).toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩)
        ⟨(ContinuousLinearEquiv.ofFinrankEq (E := ℝ) (F := EuclideanSpace ℝ (Fin 1))
          ((Module.finrank_self ℝ).trans finrank_euclideanSpace_fin.symm)).toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩)
      (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) he hi

/-- **A band with standard ends.** A band outside the closed unit tube whose circles next to
either rim are fibres over radii has the middle of a product that continues into the tube and is
standard next to the edge and inside. -/
theorem exists_product_radialEnds [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hφ : IsOpenEmbedding φ) {c : (Circle × I) × ℝ → M} (hc : Continuous c) (hci : Injective c)
    (hout : ∀ z (t : I) s, 0 < (t : ℝ) → (t : ℝ) < 1 →
      c ((z, t), s) ∉ φ '' (closedBall 0 1 ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ → Circle} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hfa : ∀ (t : I) s, (t : ℝ) ≤ ε → (range fun z => c ((z, t), s)) =
      range fun w => φ (radialPoint p (1 + t) (a s) w))
    (hfb : ∀ (t : I) s, 1 - ε ≤ (t : ℝ) → (range fun z => c ((z, t), s)) =
      range fun w => φ (radialPoint p (2 - t) (b s) w)) :
    ∃ (e : (Circle × ℝ) × ℝ → M) (δ η η' : ℝ) (d d' : ℤ), IsOpenEmbedding e ∧ 0 < δ ∧ δ < 1 / 2 ∧
      η ≠ 0 ∧ η' ≠ 0 ∧ (d = 1 ∨ d = -1) ∧ (d' = 1 ∨ d' = -1) ∧
      (∀ z u r, u ≤ δ → e ((z, u), r) =
        φ (radialPoint p (Real.exp u) (a 0 * Circle.exp (η * Real.arctan r)) (z ^ d))) ∧
      (∀ z u r, 1 - δ ≤ u → e ((z, u), r) =
        φ (radialPoint p (Real.exp (1 - u)) (b 0 * Circle.exp (η' * Real.arctan r)) (z ^ d'))) ∧
      ((range fun q : Circle × I => e ((q.1, (q.2 : ℝ)), 0)) = range fun q => c (q, 0)) ∧
      (∀ z u r, 0 < u → u < 1 → e ((z, u), r) ∉ φ '' (closedBall 0 1 ×ˢ univ)) ∧
      ∀ z u r, 0 ≤ u → u ≤ 1 → e ((z, u), r) ∈ range c := by
  set t₀ : I := ⟨min ε (1 / 4), le_min hε.le (by norm_num),
    (min_le_right ε (1 / 4)).trans (by norm_num)⟩
  have ht₀ : 0 < (t₀ : ℝ) := lt_min hε (by norm_num)
  have ht4 : (t₀ : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hte : (t₀ : ℝ) ≤ ε := min_le_left _ _
  set u₀ := Real.log (1 + t₀) with hu₀
  have hu₀0 : 0 < u₀ := Real.log_pos (by linarith)
  have hexp₀ : Real.exp u₀ = 1 + t₀ := Real.exp_log (by linarith)
  have hu₀t : u₀ ≤ t₀ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (t₀ : ℝ) by linarith)]
  let c' : (Circle × I) × ℝ → M := fun q => c ((q.1.1, unitInterval.symm q.1.2), q.2)
  have hc'i : Injective c' := fun q q' h => by
    have h' := hci h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Prod.ext h3 (unitInterval.symm_involutive.injective h4)) h2
  have hfb' : ∀ (t : I) s, (t : ℝ) ≤ ε → (range fun z => c' ((z, t), s)) =
      range fun w => φ (radialPoint p (1 + t) (b s) w) := fun t s ht => by
    refine (hfb (unitInterval.symm t) s (by rw [unitInterval.coe_symm_eq]; linarith)).trans ?_
    rw [unitInterval.coe_symm_eq, show (2 : ℝ) - (1 - t) = 1 + t by ring]
  obtain ⟨F, η, d, hFc, hη, hd, hFl, hFm, hFr, hFi, hF0, hF0s⟩ :=
    exists_end hφ hc hci ha ht₀ fun s => hfa t₀ s hte
  obtain ⟨F', η', d', hF'c, hη', hd', hF'l, hF'm, hF'r, hF'i, hF'0, hF'0s⟩ :=
    exists_end hφ (show Continuous c' by fun_prop) hc'i hb ht₀ fun s => hfb' t₀ s hte
  let τ : ℝ → I := fun u =>
    projIcc 0 1 zero_le_one (t₀ + (u - u₀) * ((1 - 2 * t₀) / (1 - 2 * u₀)))
  have hτc : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hk : 0 < (1 - 2 * (t₀ : ℝ)) / (1 - 2 * u₀) := div_pos (by linarith) (by linarith)
  have hτ : ∀ u ∈ Icc u₀ (1 - u₀),
      (τ u : ℝ) = t₀ + (u - u₀) * ((1 - 2 * t₀) / (1 - 2 * u₀)) ∧
      (t₀ : ℝ) ≤ τ u ∧ (τ u : ℝ) ≤ 1 - t₀ ∧ (u₀ < u → (t₀ : ℝ) < τ u) ∧
      (u < 1 - u₀ → (τ u : ℝ) < 1 - t₀) := fun u hu => by
    set k := (1 - 2 * (t₀ : ℝ)) / (1 - 2 * u₀) with hk'
    have h1 : (1 - 2 * u₀) * k = 1 - 2 * t₀ := mul_div_cancel₀ _ (by linarith)
    have h0 : 0 ≤ (u - u₀) * k := mul_nonneg (by linarith [hu.1]) hk.le
    have h2 : (u - u₀) * k ≤ (1 - 2 * u₀) * k :=
      mul_le_mul_of_nonneg_right (by linarith [hu.2]) hk.le
    have he : (τ u : ℝ) = t₀ + (u - u₀) * k :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith, by linarith⟩)
    refine ⟨he, by rw [he]; linarith, by rw [he]; linarith, fun h => ?_, fun h => ?_⟩
    · rw [he]; linarith [mul_pos (sub_pos.2 h) hk]
    · rw [he]; nlinarith
  let e : (Circle × ℝ) × ℝ → M := fun q =>
    if q.1.2 ≤ u₀ then φ (F q) else
    if q.1.2 ≤ 1 - u₀ then c ((q.1.1, τ q.1.2), q.2) else φ (F' ((q.1.1, 1 - q.1.2), q.2))
  have hec : Continuous e := by
    have hin : Continuous fun q : (Circle × ℝ) × ℝ => if q.1.2 ≤ 1 - u₀ then
        c ((q.1.1, τ q.1.2), q.2) else φ (F' ((q.1.1, 1 - q.1.2), q.2)) := by
      refine Continuous.if_le (by fun_prop) (hφ.continuous.comp (hF'c.comp (by fun_prop)))
        (by fun_prop) (by fun_prop) fun q hq => ?_
      rw [hq, sub_sub_cancel, hF'm]
      refine congrArg c (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl)
      rw [(hτ _ ⟨by linarith, le_rfl⟩).1, unitInterval.coe_symm_eq,
        show (1 : ℝ) - u₀ - u₀ = 1 - 2 * u₀ by ring, mul_div_cancel₀ _ (by linarith)]
      ring
    refine Continuous.if_le (hφ.continuous.comp hFc) hin (by fun_prop) (by fun_prop) fun q hq => ?_
    rw [if_pos (by linarith), show q = ((q.1.1, u₀), q.2) from
      Prod.ext (Prod.ext rfl hq) rfl, hFm]
    exact congrArg c (Prod.ext (Prod.ext rfl (Subtype.ext (by
      rw [(hτ u₀ ⟨le_rfl, by linarith⟩).1]; ring))) rfl)
  have hL : ∀ z u r, u ≤ u₀ → e ((z, u), r) = φ (F ((z, u), r)) := fun z u r h => if_pos h
  have hM' : ∀ z u r, u₀ < u → u ≤ 1 - u₀ → e ((z, u), r) = c ((z, τ u), r) := fun z u r h h' =>
    (if_neg h.not_ge).trans (if_pos h')
  have hR : ∀ z u r, 1 - u₀ < u → e ((z, u), r) = φ (F' ((z, 1 - u), r)) := fun z u r h =>
    (if_neg (show ¬ u ≤ u₀ by linarith)).trans (if_neg h.not_ge)
  have hlevel : ∀ u, 0 ≤ u → u ≤ u₀ →
      ∃ t : I, (t : ℝ) = Real.exp u - 1 ∧ (t : ℝ) ≤ t₀ := fun u h h' => by
    have h1 := Real.exp_le_exp.2 h'
    rw [hexp₀] at h1
    exact ⟨⟨Real.exp u - 1, by linarith [Real.one_le_exp h], by linarith⟩, rfl,
      show Real.exp u - 1 ≤ _ by linarith⟩
  have hback : ∀ t : I, (t : ℝ) ≤ t₀ →
      0 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ u₀ ∧ Real.exp (Real.log (1 + t)) = 1 + t :=
    fun t ht => ⟨Real.log_nonneg (by linarith [t.2.1]),
      Real.log_le_log (by linarith [t.2.1]) (by linarith), Real.exp_log (by linarith [t.2.1])⟩
  -- a point short of the height is on the band or in the tube
  have hnear : ∀ z u r, u ≤ u₀ → (∃ z' : Circle, ∃ t : I, ∃ s : ℝ, (t : ℝ) ≤ t₀ ∧ e ((z, u), r) = c ((z', t), s)) ∨
      e ((z, u), r) ∈ φ '' (closedBall 0 1 ×ˢ univ) := fun z u r h => by
    obtain ⟨s, w, hs⟩ := hFr z u r
    rw [hL z u r h, hs]
    rcases le_or_gt 0 u with h0 | h0
    · obtain ⟨t, ht, ht'⟩ := hlevel u h0 h
      obtain ⟨z', hz'⟩ := (hfa t s (ht'.trans hte)).superset ⟨w, rfl⟩
      simp only at hz'
      exact Or.inl ⟨z', t, s, ht', by rw [hz', ht]; simp⟩
    · refine Or.inr ⟨_, ⟨mem_closedBall_zero_iff.2 ?_, mem_univ _⟩, rfl⟩
      rw [norm_radialPoint_fst, abs_of_pos (Real.exp_pos u)]
      exact (Real.exp_lt_one_iff.2 h0).le
  have hnear' : ∀ z u r, 1 - u₀ < u → (∃ z' : Circle, ∃ t : I, ∃ s : ℝ, 1 - (t₀ : ℝ) ≤ t ∧
      e ((z, u), r) = c ((z', t), s)) ∨ e ((z, u), r) ∈ φ '' (closedBall 0 1 ×ˢ univ) :=
      fun z u r h => by
    obtain ⟨s, w, hs⟩ := hF'r z (1 - u) r
    rw [hR z u r h, hs]
    rcases le_or_gt 0 (1 - u) with h0 | h0
    · obtain ⟨t, ht, ht'⟩ := hlevel (1 - u) h0 (by linarith)
      obtain ⟨z', hz'⟩ := (hfb' t s (ht'.trans hte)).superset ⟨w, rfl⟩
      simp only at hz'
      exact Or.inl ⟨z', unitInterval.symm t, s, by rw [unitInterval.coe_symm_eq]; linarith,
        (by rw [hz', ht]; simp : _ = c' ((z', t), s))⟩
    · refine Or.inr ⟨_, ⟨mem_closedBall_zero_iff.2 ?_, mem_univ _⟩, rfl⟩
      rw [norm_radialPoint_fst, abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_lt_one_iff.2 h0).le
  -- the directions at the two rims differ
  have hab : ∀ s s', a s ≠ b s' := fun s s' h => by
    obtain ⟨z, hz⟩ := (hfa 0 s (by simpa using hε.le)).superset ⟨1, rfl⟩
    simp only at hz
    obtain ⟨z', hz'⟩ := (hfb' 0 s' (by simpa using hε.le)).superset ⟨1, rfl⟩
    simp only at hz'
    have := congrArg (fun q : (Circle × I) × ℝ => (q.1.2 : ℝ))
      (hci (hz.trans ((by rw [h] : φ _ = φ _).trans hz'.symm)))
    simp at this
  have hei : Injective e := by
    have hmid : ∀ z u r, u₀ < u → u ≤ 1 - u₀ → ∀ z' u' r', (u' ≤ u₀ ∨ 1 - u₀ < u') →
        e ((z, u), r) ≠ e ((z', u'), r') := fun z u r h1 h2 z' u' r' hu' heq => by
      rw [hM' z u r h1 h2] at heq
      obtain ⟨-, h3, h4, h5, -⟩ := hτ u ⟨h1.le, h2⟩
      rcases hu' with hu' | hu'
      · rcases hnear z' u' r' hu' with ⟨z'', t, s, ht, he⟩ | he
        · have := congrArg (fun q : (Circle × I) × ℝ => (q.1.2 : ℝ)) (hci (heq.trans he))
          simp only at this
          linarith [h5 h1]
        · exact hout z (τ u) r (by linarith) (by linarith) (heq ▸ he)
      · rcases hnear' z' u' r' hu' with ⟨z'', t, s, ht, he⟩ | he
        · have hq := hci (heq.trans he)
          have := congrArg (fun q : (Circle × I) × ℝ => (q.1.2 : ℝ)) hq
          simp only at this
          rcases h2.lt_or_eq with h2 | h2
          · linarith [(hτ u ⟨h1.le, h2.le⟩).2.2.2.2 h2]
          · -- the height itself is standard on the far side
            have he2 : c ((z, τ u), r) = φ (F' ((z, u₀), r)) := by
              rw [hF'm]
              refine congrArg c (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl)
              rw [h2, (hτ _ ⟨by linarith, le_rfl⟩).1, unitInterval.coe_symm_eq,
                show (1 : ℝ) - u₀ - u₀ = 1 - 2 * u₀ by ring,
                mul_div_cancel₀ _ (by linarith)]
              ring
            rw [he2, hR z' u' r' hu'] at heq
            obtain ⟨s₁, w₁, e₁⟩ := hF'r z u₀ r
            obtain ⟨s₂, w₂, e₂⟩ := hF'r z' (1 - u') r'
            have h6 := hφ.injective heq
            rw [e₁, e₂] at h6
            linarith [Real.exp_injective
              (radialPoint_inj (Real.exp_pos _) (Real.exp_pos _) h6).1]
        · exact hout z (τ u) r (by linarith) (by linarith) (heq ▸ he)
    rintro ⟨⟨z, u⟩, r⟩ ⟨⟨z', u'⟩, r'⟩ heq
    have hside : ∀ v : ℝ, v ≤ u₀ ∨ (u₀ < v ∧ v ≤ 1 - u₀) ∨ 1 - u₀ < v := fun v =>
      (le_or_gt v u₀).imp id fun h => (le_or_gt v (1 - u₀)).imp (⟨h, ·⟩) id
    have hLR : ∀ z u r z' u' r', u ≤ u₀ → 1 - u₀ < u' → e ((z, u), r) ≠ e ((z', u'), r') :=
      fun z u r z' u' r' h h' heq => by
      obtain ⟨s, w, hs⟩ := hFr z u r
      obtain ⟨s', w', hs'⟩ := hF'r z' (1 - u') r'
      rw [hL z u r h, hR z' u' r' h', hs, hs'] at heq
      exact hab s s' (radialPoint_inj (Real.exp_pos _) (Real.exp_pos _)
        (hφ.injective heq)).2.1
    rcases hside u with h | ⟨h, h'⟩ | h <;> rcases hside u' with g | ⟨g, g'⟩ | g
    · rw [hL z u r h, hL z' u' r' g] at heq
      have h6 := hφ.injective heq
      obtain ⟨s, w, hs⟩ := hFr z u r
      obtain ⟨s', w', hs'⟩ := hFr z' u' r'
      obtain rfl : u = u' := Real.exp_injective (radialPoint_inj (Real.exp_pos _)
        (Real.exp_pos _) (hs.symm.trans (h6.trans hs'))).1
      obtain ⟨rfl, rfl⟩ := hFi u z z' r r' h6
      rfl
    · exact absurd heq.symm (hmid z' u' r' g g' z u r (Or.inl h))
    · exact absurd heq (hLR z u r z' u' r' h g)
    · exact absurd heq (hmid z u r h h' z' u' r' (Or.inl g))
    · rw [hM' z u r h h', hM' z' u' r' g g'] at heq
      have hq := hci heq
      have h1 : (τ u : ℝ) = τ u' := congrArg (fun q : (Circle × I) × ℝ => (q.1.2 : ℝ)) hq
      rw [(hτ u ⟨h.le, h'⟩).1, (hτ u' ⟨g.le, g'⟩).1] at h1
      obtain rfl : u = u' := by
        have := mul_right_cancel₀ hk.ne' (add_left_cancel h1)
        linarith
      obtain rfl : z = z' := congrArg (fun q : (Circle × I) × ℝ => q.1.1) hq
      obtain rfl : r = r' := congrArg (fun q : (Circle × I) × ℝ => q.2) hq
      rfl
    · exact absurd heq (hmid z u r h h' z' u' r' (Or.inr g))
    · exact absurd heq.symm (hLR z' u' r' z u r g h)
    · exact absurd heq.symm (hmid z' u' r' g g' z u r (Or.inr h))
    · rw [hR z u r h, hR z' u' r' g] at heq
      have h6 := hφ.injective heq
      obtain ⟨s, w, hs⟩ := hF'r z (1 - u) r
      obtain ⟨s', w', hs'⟩ := hF'r z' (1 - u') r'
      obtain rfl : u = u' := by
        linarith [Real.exp_injective (radialPoint_inj (Real.exp_pos _)
          (Real.exp_pos _) (hs.symm.trans (h6.trans hs'))).1]
      obtain ⟨rfl, rfl⟩ := hF'i (1 - u) z z' r r' h6
      rfl
  refine ⟨e, u₀ / 4, η, η', d, d', isOpenEmbedding_circle_prod_line hec hei, by positivity,
    by linarith, hη, hη', hd, hd', fun z u r h => ?_, fun z u r h => ?_, ?_,
    fun z u r h0 h1 hmem => ?_, fun z u r h0 h1 => ?_⟩
  · rw [hL z u r (by linarith), hFl z u r (by rw [← hu₀]; linarith)]
  · rw [hR z u r (by linarith), hF'l z (1 - u) r (by rw [← hu₀]; linarith)]
  · refine subset_antisymm (range_subset_iff.2 fun ⟨z, u⟩ => ?_) (range_subset_iff.2 fun ⟨z, t⟩ => ?_)
    · rcases le_or_gt (u : ℝ) u₀ with h | h
      · obtain ⟨w, hw⟩ := hF0 z u
        obtain ⟨t, ht, ht'⟩ := hlevel u u.2.1 h
        obtain ⟨z', hz'⟩ := (hfa t 0 (ht'.trans hte)).superset ⟨w, rfl⟩
        simp only at hz'
        exact ⟨(z', t), show c ((z', t), 0) = _ by rw [hz', hL z u 0 h, hw, ht]; simp⟩
      rcases le_or_gt (u : ℝ) (1 - u₀) with h' | h'
      · exact ⟨(z, τ u), (hM' z u 0 h h').symm⟩
      · obtain ⟨w, hw⟩ := hF'0 z (1 - u)
        obtain ⟨t, ht, ht'⟩ := hlevel (1 - u) (by linarith [u.2.2]) (by linarith)
        obtain ⟨z', hz'⟩ := (hfb' t 0 (ht'.trans hte)).superset ⟨w, rfl⟩
        simp only at hz'
        exact ⟨(z', unitInterval.symm t),
          show c' ((z', t), 0) = _ by rw [hz', hR z u 0 h', hw, ht]; simp⟩
    · rcases le_or_gt (t : ℝ) t₀ with h | h
      · obtain ⟨hu1, hu2, hu3⟩ := hback t h
        obtain ⟨w, hw⟩ := (hfa t 0 (h.trans hte)).subset ⟨z, rfl⟩
        simp only at hw
        obtain ⟨z', hz'⟩ := hF0s (Real.log (1 + t)) w
        refine ⟨(z', ⟨Real.log (1 + t), hu1, by linarith⟩), ?_⟩
        show e ((z', Real.log (1 + t)), 0) = _
        rw [hL _ _ _ hu2, hz', hu3]
        exact hw
      rcases lt_or_ge (t : ℝ) (1 - t₀) with h' | h'
      · set k := (1 - 2 * (t₀ : ℝ)) / (1 - 2 * u₀) with hk'
        set u := u₀ + (t - t₀) / k with hu
        have h1 : (1 - 2 * u₀) * k = 1 - 2 * t₀ := mul_div_cancel₀ _ (by linarith)
        have hu1 : u₀ < u := by linarith [div_pos (sub_pos.2 h) hk]
        have hu2 : u ≤ 1 - u₀ := by
          have : (t - t₀) / k ≤ 1 - 2 * u₀ := by rw [div_le_iff₀ hk]; linarith
          linarith
        refine ⟨(z, ⟨u, by linarith, by linarith⟩), ?_⟩
        show e ((z, u), 0) = _
        rw [hM' z u 0 hu1 hu2]
        refine congrArg c (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl)
        rw [(hτ u ⟨hu1.le, hu2⟩).1, show (u - u₀) * k = t - t₀ by
          rw [hu, add_sub_cancel_left, div_mul_cancel₀ _ hk.ne']]
        ring
      · set t' := unitInterval.symm t
        have ht' : (t' : ℝ) ≤ t₀ := by rw [unitInterval.coe_symm_eq]; linarith
        obtain ⟨hu1, hu2, hu3⟩ := hback t' ht'
        obtain ⟨w, hw⟩ := (hfb' t' 0 (ht'.trans hte)).subset ⟨z, rfl⟩
        simp only at hw
        have hw' : φ (radialPoint p (1 + t') (b 0) w) = c ((z, t), 0) := by
          rw [hw]
          simp [c', t']
        rcases hu2.lt_or_eq with hu2 | hu2
        · obtain ⟨z', hz'⟩ := hF'0s (Real.log (1 + t')) w
          refine ⟨(z', ⟨1 - Real.log (1 + t'), by linarith, by linarith⟩), ?_⟩
          show e ((z', 1 - Real.log (1 + t')), 0) = _
          rw [hR _ _ _ (by linarith), sub_sub_cancel, hz', hu3]
          exact hw'
        · -- at the height itself
          refine ⟨(z, ⟨1 - u₀, by linarith, by linarith⟩), ?_⟩
          show e ((z, 1 - u₀), 0) = _
          rw [hM' z _ 0 (by linarith) le_rfl]
          refine congrArg c (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl)
          have h7 : (t' : ℝ) = t₀ := by
            have := congrArg Real.exp hu2
            rw [hu3, hexp₀] at this
            linarith
          rw [unitInterval.coe_symm_eq] at h7
          rw [(hτ _ ⟨by linarith, le_rfl⟩).1, show (1 : ℝ) - u₀ - u₀ = 1 - 2 * u₀ by ring,
            mul_div_cancel₀ _ (by linarith)]
          linarith
  · rcases le_or_gt u u₀ with h | h
    · obtain ⟨s, w, hs⟩ := hFr z u r
      rw [hL z u r h, hs, hφ.injective.mem_set_image, mem_prod, mem_closedBall_zero_iff,
        norm_radialPoint_fst, abs_of_pos (Real.exp_pos u)] at hmem
      linarith [Real.one_lt_exp_iff.2 h0, hmem.1]
    rcases le_or_gt u (1 - u₀) with h' | h'
    · rw [hM' z u r h h'] at hmem
      obtain ⟨-, h3, h4, -⟩ := hτ u ⟨h.le, h'⟩
      exact hout z (τ u) r (by linarith) (by linarith) hmem
    · obtain ⟨s, w, hs⟩ := hF'r z (1 - u) r
      rw [hR z u r h', hs, hφ.injective.mem_set_image, mem_prod, mem_closedBall_zero_iff,
        norm_radialPoint_fst, abs_of_pos (Real.exp_pos _)] at hmem
      linarith [Real.one_lt_exp_iff.2 (show 0 < 1 - u by linarith), hmem.1]
  · rcases le_or_gt u u₀ with h | h
    · obtain ⟨s, w, hs⟩ := hFr z u r
      obtain ⟨t, ht, ht'⟩ := hlevel u h0 h
      obtain ⟨z', hz'⟩ := (hfa t s (ht'.trans hte)).superset ⟨w, rfl⟩
      simp only at hz'
      exact ⟨((z', t), s), by rw [hz', hL z u r h, hs, ht]; simp⟩
    rcases le_or_gt u (1 - u₀) with h' | h'
    · exact ⟨_, (hM' z u r h h').symm⟩
    · obtain ⟨s, w, hs⟩ := hF'r z (1 - u) r
      obtain ⟨t, ht, ht'⟩ := hlevel (1 - u) (by linarith) (by linarith)
      obtain ⟨z', hz'⟩ := (hfb' t s (ht'.trans hte)).superset ⟨w, rfl⟩
      simp only at hz'
      exact ⟨((z', unitInterval.symm t), s),
        show c' ((z', t), s) = _ by rw [hz', hR z u r h', hs, ht]; simp⟩

end Manifold3.SeifertIsotopy
