import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSector
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.PolygonShape
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening prescribed rays to the rays of roots of unity

For finitely many, say `p`, points of the circle the plane maps onto the open unit disc so that
the rays of the `p`-th roots of unity go into the rays through the points, in the same cyclic
order, and each side of a ray goes to the same side.

## Main results

* `Canon.exists_homeomorph_turn`: a periodic increasing bijection of the line turns the plane.
* `Canon.exists_sectorChart`: the straightening.
-/

noncomputable section

open Filter Topology Real Set Metric Function

namespace Canon

/-- Two angles of one ray differ by whole turns. -/
private lemma exists_int_of_coe_eq {a b : ℝ} (h : (a : Real.Angle) = b) :
    ∃ k : ℤ, a = b + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

/-- An increasing bijection of the line that commutes with a full turn commutes with all turns. -/
private lemma turn_add_int {Θ : ℝ ≃o ℝ} (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) (x : ℝ) (k : ℤ) :
    Θ (x + k * (2 * π)) = Θ x + k * (2 * π) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hΘ, ih]; ring
  | pred k ih =>
    have h := hΘ (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = x + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The inverse commutes with a full turn as well. -/
private lemma turn_symm {Θ : ℝ ≃o ℝ} (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) (x : ℝ) :
    Θ.symm (x + 2 * π) = Θ.symm x + 2 * π := by
  rw [OrderIso.symm_apply_eq, hΘ, OrderIso.apply_symm_apply]

/-- The argument of a point of the circle is its angle. -/
private lemma coe_arg_exp (θ : ℝ) : ((Circle.exp θ : ℂ).arg : Real.Angle) = θ := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, Complex.arg_cos_add_sin_mul_I_coe_angle]

/-- The turn of the plane by a periodic bijection of the line. -/
private def turnFun (Θ : ℝ ≃o ℝ) (w : ℂ) : ℂ := (‖w‖ : ℂ) * Circle.exp (Θ w.arg)

/-- The turn can be read from any angle. -/
private lemma turnFun_eq {Θ : ℝ ≃o ℝ} (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) {w : ℂ} {θ : ℝ}
    (h : (w.arg : Real.Angle) = θ) : turnFun Θ w = (‖w‖ : ℂ) * Circle.exp (Θ θ) := by
  obtain ⟨k, hk⟩ := exists_int_of_coe_eq h
  rw [turnFun, hk, turn_add_int hΘ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- A turn keeps the norm. -/
private lemma norm_turnFun (Θ : ℝ ≃o ℝ) (w : ℂ) : ‖turnFun Θ w‖ = ‖w‖ := by
  simp [turnFun]

/-- A turn is continuous. -/
private lemma continuous_turnFun {Θ : ℝ ≃o ℝ} (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) :
    Continuous (turnFun Θ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, show turnFun Θ 0 = 0 by simp [turnFun],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_turnFun]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · obtain ⟨θ, -, hθc, hθ⟩ := exists_continuous_arg hw
    refine ContinuousAt.congr ?_ (hθ.mono fun v hv => (turnFun_eq hΘ hv.2).symm)
    have h : ContinuousAt (fun v => ((Circle.exp (Θ (θ v)) : Circle) : ℂ)) w :=
      continuous_subtype_val.continuousAt.comp (Circle.exp.continuous.continuousAt.comp
        (Θ.continuous.continuousAt.comp hθc))
    exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul h

/-- The turns by mutually inverse bijections are mutually inverse. -/
private lemma turnFun_symm {Θ : ℝ ≃o ℝ} (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) (w : ℂ) :
    turnFun Θ.symm (turnFun Θ w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [turnFun]
  have harg : ((turnFun Θ w).arg : Real.Angle) = Θ w.arg := by
    rw [turnFun, Complex.arg_real_mul _ (norm_pos_iff.2 hw), coe_arg_exp]
  rw [turnFun_eq (turn_symm hΘ) harg, norm_turnFun, OrderIso.symm_apply_apply]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- **Turning the plane** by an increasing bijection of the line commuting with a full turn. -/
theorem exists_homeomorph_turn (Θ : ℝ ≃o ℝ) (hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ w, ‖R w‖ = ‖w‖) ∧ ∀ (w : ℂ) (θ : ℝ), (w.arg : Real.Angle) = θ →
      R w = (‖w‖ : ℂ) * Circle.exp (Θ θ) :=
  ⟨{ toFun := turnFun Θ
     invFun := turnFun Θ.symm
     left_inv := turnFun_symm hΘ
     right_inv := fun w => by simpa using turnFun_symm (turn_symm hΘ) w
     continuous_toFun := continuous_turnFun hΘ
     continuous_invFun := continuous_turnFun (turn_symm hΘ) },
    norm_turnFun Θ, fun _ _ h => turnFun_eq hΘ h⟩

/-- A periodic increasing bijection of the line through finitely many prescribed angles. -/
private lemma exists_turn {p : ℕ} [NeZero p] (Z : Finset Circle) (hZ : Z.card = p) :
    ∃ (Θ : ℝ ≃o ℝ), (∀ x, Θ (x + 2 * π) = Θ x + 2 * π) ∧
      ∀ θ : ℝ, Circle.exp (Θ θ) ∈ Z ↔ ∃ j : ℤ, θ = 2 * π * j / p := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set A : Finset ℝ := Z.image fun z : Circle => (z : ℂ).arg
  have hA : A.card = p := by
    rw [Finset.card_image_of_injective _ Circle.injective_arg, hZ]
  set a := A.orderEmbOfFin hA
  have hmem : ∀ i, ∃ z ∈ Z, (z : ℂ).arg = a i := fun i =>
    Finset.mem_image.1 (A.orderEmbOfFin_mem hA i)
  have hspan : ∀ i k, a i < a k + 2 * π := fun i k => by
    obtain ⟨z, -, hz⟩ := hmem i
    obtain ⟨z', -, hz'⟩ := hmem k
    linarith [Complex.arg_le_pi (z : ℂ), Complex.neg_pi_lt_arg (z' : ℂ)]
  let i₀ : Fin p := ⟨0, hp⟩
  let b : ℕ → ℝ := fun i => if h : i < p then a ⟨i, h⟩ else a i₀ + 2 * π
  have hb : ∀ i < p, b i < b (i + 1) := fun i hi => by
    simp only [b, dif_pos hi]
    by_cases h : i + 1 < p
    · rw [dif_pos h]
      exact a.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    · rw [dif_neg h]
      exact hspan _ _
  obtain ⟨Φ, hper, hval⟩ := exists_orderIso_of_pieces hp Real.two_pi_pos
    (fun i t => b i + t * (b (i + 1) - b i))
    (fun i hi x _ y _ hxy => by
      have := hb i hi
      show b i + x * (b (i + 1) - b i) < b i + y * (b (i + 1) - b i)
      nlinarith)
    (fun i _ => by fun_prop) (fun i _ => by ring)
    (by
      show b (p - 1) + 1 * (b (p - 1 + 1) - b (p - 1)) = b 0 + 0 * (b (0 + 1) - b 0) + 2 * π
      rw [Nat.sub_add_cancel hp]
      simp [b, hp, i₀])
  have hΦ : ∀ i : Fin p, Φ (i : ℕ) = a i := fun i => by
    simpa [b, i.2] using hval i i.2 0 ⟨le_rfl, zero_le_one⟩
  have hc : (0 : ℝ) < p / (2 * π) := by positivity
  let Θ : ℝ ≃o ℝ := (OrderIso.mulRight₀ _ hc).trans Φ
  have hΘ : ∀ x, Θ (x + 2 * π) = Θ x + 2 * π := fun x => by
    show Φ ((x + 2 * π) * (p / (2 * π))) = Φ (x * (p / (2 * π))) + 2 * π
    rw [← hper]
    congr 1
    field_simp
  refine ⟨Θ, hΘ, fun θ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ : ∃ i, a i = (Circle.exp (Θ θ) : ℂ).arg := by
      have : (Circle.exp (Θ θ) : ℂ).arg ∈ Set.range a := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem _ h
      exact this
    obtain ⟨k, hk⟩ := exists_int_of_coe_eq (a := Θ θ) (b := a i) (by
      rw [hi, coe_arg_exp])
    have : θ = (i : ℕ) * (2 * π / p) + k * (2 * π) := Θ.injective (by
      rw [turn_add_int hΘ, hk]
      congr 1
      show a i = Φ ((i : ℕ) * (2 * π / p) * (p / (2 * π)))
      rw [← hΦ i]
      congr 1
      field_simp)
    refine ⟨(i : ℕ) + k * p, this.trans ?_⟩
    push_cast
    field_simp
  · rintro ⟨j, rfl⟩
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    obtain ⟨i, hi⟩ : ∃ i : Fin p, ((i : ℕ) : ℤ) = j % p :=
      ⟨⟨(j % p).toNat, by have := Int.emod_lt_of_pos j hp'; omega⟩,
        Int.toNat_of_nonneg (Int.emod_nonneg j hp'.ne')⟩
    have hj : 2 * π * (j : ℝ) / p = (i : ℕ) * (2 * π / p) + (j / p : ℤ) * (2 * π) := by
      rw [show (j : ℝ) = ((j % p : ℤ) : ℝ) + (p : ℝ) * ((j / p : ℤ) : ℝ) by
        exact_mod_cast (Int.emod_add_mul_ediv j p).symm, ← hi]
      push_cast
      field_simp
    rw [hj, turn_add_int hΘ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    obtain ⟨z, hz, hza⟩ := hmem i
    have : Θ ((i : ℕ) * (2 * π / p)) = a i := by
      show Φ ((i : ℕ) * (2 * π / p) * (p / (2 * π))) = a i
      rw [← hΦ i]
      congr 1
      field_simp
    rw [this, ← hza, Circle.exp_arg]
    exact hz

/-- **Straightening the rays.** The plane maps onto the open unit disc, the rays of the `p`-th
roots of unity into the rays through the points of `Z`, each side of a ray to the same side. -/
theorem exists_sectorChart {p : ℕ} [NeZero p] (Z : Finset Circle) (hZ : Z.card = p) :
    ∃ (g : ℂ → ℂ) (e : ZMod p → Circle), IsOpenEmbedding g ∧ range g = ball 0 1 ∧ g 0 = 0 ∧
      Injective e ∧ range e = (Z : Set Circle) ∧
      (∀ j, g (rayRoot p j) = (‖g (rayRoot p j)‖ : ℂ) * (e j : ℂ)) ∧
      (∀ w, w ≠ 0 → (Circle.exp (g w).arg ∈ Z ↔ (w ^ p).im = 0 ∧ 0 < (w ^ p).re)) ∧
      ∀ w, w ≠ 0 → Circle.exp (g w).arg ∈ Z →
        ∀ᶠ w' in 𝓝 w, 0 ≤ (w' ^ p).im ↔ 0 ≤ (g w' / g w).arg := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  obtain ⟨Θ, hΘ, hΘZ⟩ := exists_turn Z hZ
  obtain ⟨R, hRn, hR⟩ := exists_homeomorph_turn Θ hΘ
  let g : ℂ → ℂ := fun w => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • R w
  have hgU : g = OpenPartialHomeomorph.univUnitBall ∘ R := funext fun w => by
    simp [g, OpenPartialHomeomorph.univUnitBall_apply, hRn]
  have hpos : ∀ w : ℂ, 0 < (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ := fun w => by positivity
  have hg : ∀ (w : ℂ) (θ : ℝ), (w.arg : Real.Angle) = θ →
      g w = (((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ : ℝ) : ℂ) * Circle.exp (Θ θ) := fun w θ h => by
    simp [g, hR w θ h, Complex.real_smul, mul_assoc]
  have harg : ∀ (w : ℂ) (θ : ℝ), w ≠ 0 → (w.arg : Real.Angle) = θ →
      Circle.exp (g w).arg = Circle.exp (Θ θ) := fun w θ hw h => by
    rw [hg w θ h, Complex.arg_real_mul _ (mul_pos (hpos w) (norm_pos_iff.2 hw)), Circle.exp_arg]
  have hrel : ∀ (w : ℂ) (θ : ℝ), w ≠ 0 → (w.arg : Real.Angle) = θ →
      (((w ^ p).im = 0 ∧ 0 < (w ^ p).re) ↔ ∃ j : ℤ, θ = 2 * π * j / p) := by
    intro w θ hw h
    obtain ⟨hre, him⟩ := pow_re_im (p := p) h
    have hn : 0 < ‖w‖ ^ p := by positivity
    rw [him, hre]
    constructor
    · rintro ⟨h1, h2⟩
      have hs := (mul_eq_zero.1 h1).resolve_left hn.ne'
      have hc := pos_of_mul_pos_right h2 hn.le
      obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1
        ((sin_eq_zero_iff_cos_eq.1 hs).resolve_right fun h => by linarith)
      exact ⟨k, by field_simp; linarith⟩
    · rintro ⟨j, rfl⟩
      have : (p : ℝ) * (2 * π * j / p) = j * (2 * π) := by field_simp
      rw [this, cos_int_mul_two_pi, show sin (j * (2 * π)) = 0 by
        simpa using sin_add_int_mul_two_pi 0 j]
      simp [hn]
  have hroot : ∀ j : ZMod p, rayRoot p j ≠ 0 := fun j => Complex.exp_ne_zero _
  let e : ZMod p → Circle := fun j => Circle.exp (Θ (2 * π * j.val / p))
  refine ⟨g, e, ?_, ?_, by simp [g, hR 0 0 (by simp)], ?_, ?_, fun j => ?_, fun w hw => ?_,
    fun w hw hwZ => ?_⟩
  · rw [hgU]
    exact (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp R.isOpenEmbedding
  · rw [hgU, range_comp, R.surjective.range_eq]
    exact OpenPartialHomeomorph.univUnitBall.image_source_eq_target
  · intro i j h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    rw [← turn_add_int hΘ] at hk
    have h1 : (i.val : ℝ) = j.val + k * p := by
      have := Θ.injective hk
      field_simp at this
      nlinarith [Real.pi_pos]
    have h2 : (i.val : ℤ) = j.val + k * p := by exact_mod_cast h1
    exact ZMod.val_injective p (by
      have hi := ZMod.val_lt i
      have hj := ZMod.val_lt j
      have : k = 0 := by nlinarith
      subst this
      omega)
  · refine subset_antisymm (range_subset_iff.2 fun j => (hΘZ _).2 ⟨j.val, by simp⟩) fun z hz => ?_
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp (Θ θ) = z :=
      ⟨Θ.symm (z : ℂ).arg, by rw [OrderIso.apply_symm_apply, Circle.exp_arg]⟩
    obtain ⟨j, hj⟩ := (hΘZ θ).1 hz
    refine ⟨(j : ZMod p), ?_⟩
    have hv : (((j : ZMod p).val : ℤ)) = j % p := ZMod.val_intCast j
    have hj' : θ = 2 * π * ((j : ZMod p).val : ℝ) / p + (j / p : ℤ) * (2 * π) := by
      rw [hj, show (j : ℝ) = ((j % p : ℤ) : ℝ) + (p : ℝ) * ((j / p : ℤ) : ℝ) by
        exact_mod_cast (Int.emod_add_mul_ediv j p).symm, ← hv]
      push_cast
      field_simp
    simp only [e]
    rw [hj', turn_add_int hΘ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · rw [hg _ _ (arg_rayRoot j), norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg
      (mul_nonneg (hpos _).le (norm_nonneg _))]
  · rw [harg w w.arg hw rfl, hrel w w.arg hw rfl, hΘZ]
  · obtain ⟨θ, hθw, hθc, hθ⟩ := exists_continuous_arg hw
    rw [harg w w.arg hw rfl] at hwZ
    obtain ⟨j, hj⟩ := (hΘZ _).1 hwZ
    have hsmall : ∀ᶠ v in 𝓝 w, |θ v - θ w| < π / p ∧ |Θ (θ v) - Θ (θ w)| < π := by
      have h1 : ∀ᶠ v in 𝓝 w, |θ v - θ w| < π / p :=
        hθc.eventually (eventually_abs_sub_lt (θ w) (by positivity))
      exact h1.and ((Θ.continuous.continuousAt.comp hθc).eventually
        (eventually_abs_sub_lt (Θ (θ w)) Real.pi_pos))
    filter_upwards [hθ, hsmall] with v hv hd
    have hn : 0 < ‖v‖ ^ p := by have := hv.1; positivity
    have hquot : (g v / g w).arg = Θ (θ v) - Θ (θ w) := by
      rw [hg v _ hv.2, hg w (θ w) (by rw [hθw]), mul_div_mul_comm, ← Complex.ofReal_div,
        ← Circle.coe_div, ← Circle.exp_sub, Complex.arg_real_mul _
          (div_pos (mul_pos (hpos v) (norm_pos_iff.2 hv.1))
            (mul_pos (hpos w) (norm_pos_iff.2 hw))), Circle.coe_exp, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [(abs_lt.1 hd.2).1],
          by linarith [(abs_lt.1 hd.2).2]⟩]
    have him : (v ^ p).im = ‖v‖ ^ p * sin ((p : ℝ) * (θ v - θ w)) := by
      rw [(pow_re_im hv.2).2, ← sin_add_int_mul_two_pi ((p : ℝ) * (θ v - θ w)) j]
      congr 2
      rw [hθw, hj]
      field_simp
      ring
    have hlt : |(p : ℝ) * (θ v - θ w)| < π := by
      rw [abs_mul, Nat.abs_cast]
      have := mul_lt_mul_of_pos_left hd.1 (show (0 : ℝ) < p by positivity)
      rwa [mul_div_cancel₀ _ hp0] at this
    have hsin : 0 ≤ sin ((p : ℝ) * (θ v - θ w)) ↔ 0 ≤ (p : ℝ) * (θ v - θ w) := by
      refine ⟨fun h => le_of_not_gt fun h' => ?_, fun h =>
        sin_nonneg_of_nonneg_of_le_pi h (abs_lt.1 hlt).2.le⟩
      exact not_le.2 (sin_neg_of_neg_of_neg_pi_lt h' (abs_lt.1 hlt).1) h
    rw [him, hquot, mul_nonneg_iff_of_pos_left hn, hsin,
      mul_nonneg_iff_of_pos_left (show (0 : ℝ) < p by positivity), sub_nonneg, sub_nonneg,
      Θ.le_iff_le]

end Canon
