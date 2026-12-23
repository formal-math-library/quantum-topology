import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Arc
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent

/-!
# Raising a free arc

A free arc of a braided component can be raised above the link without changing the shadow. On
the raised arc the vertical part of a framing can be traded for a turning horizontal field.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.BraidTwist

open SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M ε : ℝ} {z : ℝ → ℝ}

lemma lt_liftHeight_one (hε : ε = 1 ∨ ε = -1) {t : ℝ} (k : ℤ) (h : |t - k| ≤ 1 / 5) :
    M < liftHeight M ε z 1 t := by
  rw [liftHeight_one k h]
  have h1 : |ε * sin (2 * π * (t - k))| ≤ 1 := by
    rw [abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul]
    exact abs_sin_le_one _
  linarith [(abs_le.1 h1).1]

lemma mul_deriv_liftHeight_pos (hε : ε = 1 ∨ ε = -1) {t : ℝ} (k : ℤ) (h : |t - k| < 1 / 5) :
    0 < ε * deriv (liftHeight M ε z 1) t := by
  rw [deriv_liftHeight_one k h]
  have h1 : 0 < 2 * π * cos (2 * π * (t - k)) :=
    mul_pos (by positivity) (cos_pos_of_abs_lt (by linarith))
  rcases hε with rfl | rfl <;> linarith

variable {F : SpatialFramedLink} {i : Fin F.numComponents}

/-- The raised arc has no self-intersection. -/
lemma eq_imp_raised (ha : HasFreeArc F.toLink i) {u s t : ℝ}
    (h : raised (F.curve i) M ε u s = raised (F.curve i) M ε u t) : ∃ m : ℤ, t = s + m := by
  have e0 := congrArg (fun v : E => v 0) h
  have e1 := congrArg (fun v : E => v 1) h
  have e2 := congrArg (fun v : E => v 2) h
  simp [raised, vec, coord] at e0 e1 e2
  rcases le_total |s - round s| (2 / 5) with hs | hs
  · obtain ⟨-, m, hm⟩ := ha.free i t s (round s) hs (Prod.ext e0.symm e1.symm)
    exact ⟨m, hm⟩
  rcases le_total |t - round t| (2 / 5) with ht | ht
  · obtain ⟨-, m, hm⟩ := ha.free i s t (round t) ht (Prod.ext e0 e1)
    exact ⟨-m, by push_cast; linarith⟩
  rw [liftHeight_eq _ (by linarith) (abs_sub_round s),
    liftHeight_eq _ (by linarith) (abs_sub_round t)] at e2
  refine (F.eq_imp i i s t ?_).2
  ext l; fin_cases l <;> assumption

/-- The raised arc misses the other components. -/
lemma raised_ne_curve (ha : HasFreeArc F.toLink i) {j : Fin F.numComponents} (hj : j ≠ i)
    (u s t : ℝ) : raised (F.curve i) M ε u s ≠ F.curve j t := by
  intro e
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp [raised, vec, coord] at e0 e1 e2
  rcases le_total |s - round s| (2 / 5) with h | h
  · exact hj (ha.free j t s (round s) h (Prod.ext e0.symm e1.symm)).1
  rw [liftHeight_eq _ (by linarith) (abs_sub_round s)] at e2
  refine hj (F.eq_imp i j s t ?_).1.symm
  ext l; fin_cases l <;> assumption

lemma contDiff_liftHeight_slice (hz : ContDiff ℝ ∞ z) (u : ℝ) :
    ContDiff ℝ ∞ (liftHeight M ε z u) :=
  (contDiff_liftHeight hz).comp (contDiff_const.prodMk contDiff_id)

lemma deriv_raised (F : SpatialFramedLink) (i : Fin F.numComponents) (u t : ℝ) :
    deriv (raised (F.curve i) M ε u) t = !₂[deriv (coord (F.curve i) 0) t,
      deriv (coord (F.curve i) 1) t, deriv (liftHeight M ε (coord (F.curve i) 2) u) t] :=
  deriv_vec (contDiff_coord (F.smooth i) 0) (contDiff_coord (F.smooth i) 1)
    (contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) u) t

lemma isShadowImmersed_raised (hb : F.toLink.IsBraided) (i : Fin F.numComponents) (u : ℝ) :
    IsShadowImmersed (raised (F.curve i) M ε u) :=
  ⟨contDiff_vec (contDiff_coord (F.smooth i) 0) (contDiff_coord (F.smooth i) 1)
      (contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) u),
    fun t => by
      simp [raised, vec, periodic_coord (F.periodic i) 0 t, periodic_coord (F.periodic i) 1 t,
        periodic_liftHeight (periodic_coord (F.periodic i) 2) u t],
    fun t => by rw [deriv_raised]; simpa using sq_pos hb i t⟩

lemma turnedField_raised (θ : ℝ → ℝ) (u : ℝ) :
    turnedField (raised (F.curve i) M ε u) θ = turnedField (F.curve i) θ := funext fun t => by
  simp [turnedField, normalField, blackboardField, deriv_raised, deriv_coord_eq (F.smooth i)]

lemma fitsAt_raised (hb : F.toLink.IsBraided) (ha : HasFreeArc F.toLink i) (u : ℝ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hk : ∀ t, θ (t + 1) = θ t + k * (2 * π)) :
    FitsAt F i (raised (F.curve i) M ε u) (turnedField (F.curve i) θ) where
  smooth := (isShadowImmersed_raised hb i u).smooth
  periodic := (isShadowImmersed_raised hb i u).periodic
  deriv_ne_zero t h := by
    have := (isShadowImmersed_raised (M := M) (ε := ε) hb i u).sq_pos t
    simp [h] at this
  eq_imp _ _ h := eq_imp_raised ha h
  ne_curve _ hj := raised_ne_curve ha hj u
  isFraming := turnedField_raised (M := M) (ε := ε) θ u ▸
    (isShadowImmersed_raised hb i u).isFraming_turnedField hθ hk

/-- On a raised arc the turned field is deformed to the rotated horizontal field. -/
lemma areFramingsHomotopic_rotField (hb : F.toLink.IsBraided) (i : Fin F.numComponents)
    (hε : ε = 1 ∨ ε = -1) (N : ℕ) :
    AreFramingsHomotopic (raised (F.curve i) M ε 1)
      (turnedField (F.curve i) fun t => ε * angle N t)
      (rotField (angle N) (deriv (coord (F.curve i) 0)) (deriv (coord (F.curve i) 1))) := by
  set z := coord (F.curve i) 2
  set g := deriv (liftHeight M ε z 1) with hg
  set c := raised (F.curve i) M ε 1 with hc
  set σ := Real.smoothTransition with hσ
  set b : ℝ → ℝ → ℝ := fun u t => sin (angle N t) * ((1 - σ u) * ε + σ u * g t)
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have himm : IsShadowImmersed c := isShadowImmersed_raised hb i 1
  have hgs : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp
    (contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) 1)).2
  have hgp : Periodic g 1 :=
    periodic_deriv (periodic_liftHeight (periodic_coord (F.periodic i) 2) 1)
  have hcs : ∀ t, cos (angle N (t + 1)) = cos (angle N t) ∧
      sin (angle N (t + 1)) = sin (angle N t) := fun t => by
    simpa using cos_angle_add_int (N := N) t 1
  have hbs : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2 :=
    (contDiff_angle.comp contDiff_snd).sin.mul
      (((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul (hgs.comp contDiff_snd)))
  refine ⟨fun u t => normalField c (fun t => cos (angle N t)) (b u) t -
    (σ u * sin (angle N t)) • deriv c t, ?_, fun u => ?_, ?_, ?_⟩
  · exact (himm.contDiff_normalField (b := fun p => cos (angle N p.2))
      (c := fun p => b p.1 p.2) (contDiff_angle.comp contDiff_snd).cos hbs).sub
      ((hσs.mul (contDiff_angle.comp contDiff_snd).sin).smul
        (himm.contDiff_deriv.comp contDiff_snd))
  · have hbu : ContDiff ℝ ∞ (b u) :=
      contDiff_angle.sin.mul (contDiff_const.add (contDiff_const.mul hgs))
    have hn : IsFraming c (normalField c (fun t => cos (angle N t)) (b u)) := by
      refine himm.isFraming_normalField (b := fun t => cos (angle N t)) (c := b u)
        contDiff_angle.cos hbu (fun t => (hcs t).1)
        (fun t => by simp [b, hcs t, hgp t]) fun t => ?_
      by_cases h : sin (angle N t) = 0
      · refine .inl fun h0 => ?_
        have := sin_sq_add_cos_sq (angle N t)
        simp [h, h0] at this
      · refine .inr (mul_ne_zero h fun h0 => ?_)
        have h10 : |t - round t| < 1 / 10 := by
          by_contra hge
          push Not at hge
          have := cos_angle_eq (N := N) hge (by linarith [abs_sub_round t])
          rw [← (cos_angle_add_int (N := N) (t - round t) (round t)).2, sub_add_cancel] at this
          exact h this.2
        have hp := mul_deriv_liftHeight_pos (M := M) (z := z) (t := t) hε (round t) (by linarith)
        rw [← hg] at hp
        have h0' : 0 = ε * ((1 - σ u) * ε + σ u * g t) := by simp [h0]
        have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        rcases (Real.smoothTransition.le_one u).eq_or_lt with e | e
        · rw [hσ, e] at h0'; linarith
        · nlinarith [mul_nonneg (Real.smoothTransition.nonneg u) hp.le]
    refine ⟨hn.smooth.sub ((contDiff_const.mul contDiff_angle.sin).smul himm.contDiff_deriv),
      fun t => by simp [hn.periodic t, hcs t, himm.periodic_deriv], fun t a h =>
        hn.ne_smul_deriv t (a + σ u * sin (angle N t)) (by rw [add_smul, ← h, sub_add_cancel])⟩
  · funext t
    have hb0 : b 0 = fun t => sin (ε * angle N t) := funext fun s => by
      rcases hε with rfl | rfl <;> simp [b, hσ, sin_neg]
    have hc0 : ∀ s, cos (angle N s) = cos (ε * angle N s) := fun s => by
      rcases hε with rfl | rfl <;> simp
    rw [← turnedField_raised (M := M) (ε := ε) (F := F) (i := i) (fun t => ε * angle N t) 1]
    simp [turnedField, hb0, hc0, hσ, hc]
  · funext t
    ext j
    fin_cases j <;>
      simp [b, hσ, hg, hc, z, rotField, normalField, blackboardField, vec, deriv_raised]
    ring

end Canon.BraidTwist
