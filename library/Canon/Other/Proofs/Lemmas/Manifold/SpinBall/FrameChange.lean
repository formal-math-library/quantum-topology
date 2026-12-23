import Canon.Other.Proofs.Lemmas.Analysis.PlaneWinding
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkParity
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# The parity of a changed frame

Along a loop, exchanging the second vector of a frame changes the parity of the frame by the
winding of the new vector about the old one.

## Main results

* `Canon.frameParity_eq_add_winding`: the change of the second vector adds the winding.
-/

noncomputable section

open Set Function Topology Matrix
open scoped Real unitInterval Matrix RealInnerProductSpace

namespace Canon

open SpinBall (parity)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parity along the diagonal of a torus of frames is the sum of those along the axes. -/
theorem frameParity_diagonal (A B : C(Circle × Circle, E3))
    (h : ∀ p, LinearIndependent ℝ ![A p, B p]) :
    parity (loopHomologyClass (spacePairMap (A.comp ⟨fun z => (z, z), by fun_prop⟩)
        (B.comp ⟨fun z => (z, z), by fun_prop⟩) fun z => h (z, z))) =
      parity (loopHomologyClass (spacePairMap (A.comp ⟨fun z => (z, 1), by fun_prop⟩)
          (B.comp ⟨fun z => (z, 1), by fun_prop⟩) fun z => h (z, 1))) +
        parity (loopHomologyClass (spacePairMap (A.comp ⟨fun z => (1, z), by fun_prop⟩)
          (B.comp ⟨fun z => (1, z), by fun_prop⟩) fun z => h (1, z))) := by
  have e := congrArg parity
    (closedCurveClass_comp_prodMk (spacePairMap A B h) (ContinuousMap.id Circle)
      (ContinuousMap.id Circle))
  simp only [map_add, closedCurveClass_eq_loopHomologyClass] at e
  exact e

/-- Frames joined by a family of frames have the same parity. -/
theorem frameParity_eq_of_family (A B : C(I × Circle, E3))
    (h : ∀ p, LinearIndependent ℝ ![A p, B p]) (a b a' b' : C(Circle, E3))
    (hab : ∀ z, LinearIndependent ℝ ![a z, b z]) (hab' : ∀ z, LinearIndependent ℝ ![a' z, b' z])
    (h0 : ∀ z, A (0, z) = a z ∧ B (0, z) = b z) (h1 : ∀ z, A (1, z) = a' z ∧ B (1, z) = b' z) :
    parity (loopHomologyClass (spacePairMap a b hab)) =
      parity (loopHomologyClass (spacePairMap a' b' hab')) := by
  have key : ∀ (s : I) (x y : C(Circle, E3)) (hxy : ∀ z, LinearIndependent ℝ ![x z, y z]),
      (∀ z, A (s, z) = x z ∧ B (s, z) = y z) →
        ∀ z, spacePairMap A B h (s, z) = spacePairMap x y hxy z := fun s x y hxy e z => by
    refine Subtype.ext ?_
    show SpinBall.framePair 1 (spaceQuaternion (A (s, z))) (spaceQuaternion (B (s, z))) = _
    rw [(e z).1, (e z).2]
    rfl
  let H : ContinuousMap.Homotopy (spacePairMap a b hab) (spacePairMap a' b' hab') :=
    { toContinuousMap := spacePairMap A B h
      map_zero_left := key 0 a b hab h0
      map_one_left := key 1 a' b' hab' h1 }
  rw [← closedCurveClass_eq_loopHomologyClass, ← closedCurveClass_eq_loopHomologyClass,
    closedCurveClass_eq_of_homotopic ⟨H⟩]

/-- The first of two independent vectors, the second and their cross product give a frame. -/
lemma linearIndependent_axis_combination {a b : E3} (h : LinearIndependent ℝ ![a, b]) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (r : ℝ) :
    LinearIndependent ℝ ![a, r • a + x • b + y • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)] := by
  have h3 := (Matrix.linearIndependent_rows_of_det_ne_zero (det_crossRows_pos h).ne').map'
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h0 := Fintype.linearIndependent_iff.1 h3 ![s + t * r, t * x, t * y] (by
    simp only [Fin.sum_univ_three, Function.comp_apply]
    show (s + t * r) • a + (t * x) • b + (t * y) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) = 0
    rw [← e]
    module)
  have ht : t = 0 := hxy.elim (fun hx => (mul_eq_zero.1 (h0 1)).resolve_right hx)
    fun hy => (mul_eq_zero.1 (h0 2)).resolve_right hy
  exact ⟨by simpa [ht] using h0 0, ht⟩

/-- A second vector turning uniformly in the plane of two adds its number of turns. -/
theorem frameParity_turn (a b w : C(Circle, E3)) (hab : ∀ z, LinearIndependent ℝ ![a z, b z])
    (hcomb : ∀ z (x y : ℝ), (x ≠ 0 ∨ y ≠ 0) → LinearIndependent ℝ ![a z, x • b z + y • w z])
    (k : ℤ) (d : C(Circle, E3))
    (hd : ∀ z, d z = ((z ^ k : Circle) : ℂ).re • b z + ((z ^ k : Circle) : ℂ).im • w z)
    (had : ∀ z, LinearIndependent ℝ ![a z, d z]) :
    parity (loopHomologyClass (spacePairMap a d had)) =
      parity (loopHomologyClass (spacePairMap a b hab)) + k := by
  have hcirc : ∀ z : Circle, (z : ℂ).re ≠ 0 ∨ (z : ℂ).im ≠ 0 := fun z => by
    by_contra! h
    exact z.coe_ne_zero (Complex.ext h.1 h.2)
  have hturn : ∀ {X : Type} [TopologicalSpace X] (g : X → Circle) (B W : X → E3), Continuous g →
      Continuous B → Continuous W →
        Continuous fun x => (g x : ℂ).re • B x + (g x : ℂ).im • W x := fun g B W hg hB hW => by
    have hz : Continuous fun x => ((g x : Circle) : ℂ) := continuous_subtype_val.comp hg
    exact ((Complex.continuous_re.comp hz).smul hB).add ((Complex.continuous_im.comp hz).smul hW)
  let φ : ℤ → ZMod 2 := fun j => parity (loopHomologyClass (
    spacePairMap (ContinuousMap.const _ (a 1))
    ⟨fun z => ((z ^ j : Circle) : ℂ).re • b 1 + ((z ^ j : Circle) : ℂ).im • w 1,
      hturn _ _ _ (continuous_zpow j) continuous_const continuous_const⟩
    fun z => hcomb 1 _ _ (hcirc _)))
  have hadd : ∀ i j, φ (i + j) = φ i + φ j := fun i j => by
    let B : C(Circle × Circle, E3) := ⟨fun p => ((p.1 ^ i * p.2 ^ j : Circle) : ℂ).re • b 1 +
      ((p.1 ^ i * p.2 ^ j : Circle) : ℂ).im • w 1,
      hturn _ _ _ (((continuous_zpow i).comp continuous_fst).mul
        ((continuous_zpow j).comp continuous_snd)) continuous_const continuous_const⟩
    refine Eq.trans ?_ ((frameParity_diagonal (ContinuousMap.const _ (a 1)) B
      fun p => hcomb 1 _ _ (hcirc _)).trans ?_)
    · refine congrArg (fun p => parity (loopHomologyClass p))
        (ContinuousMap.ext fun z => Subtype.ext ?_)
      simp [spacePairMap, B, zpow_add₀ z.coe_ne_zero]
    · refine congrArg₂ (· + ·) ?_ ?_ <;>
      · refine congrArg (fun p => parity (loopHomologyClass p))
          (ContinuousMap.ext fun z => Subtype.ext ?_)
        simp [spacePairMap, B]
  have hone : φ 1 = 1 :=
    (frameParity_loopHomologyClass_id _ _ _).symm.trans
      (frameParity_eq_one_of_linear (A := b 1) (B := w 1) _ _ (fun _ => rfl) (fun z => by simp) _)
  have hφ : φ k = k := by
    have hm := map_zsmul (AddMonoidHom.mk' φ hadd) k 1
    simpa [hone] using hm
  rw [← hφ]
  let A : C(Circle × Circle, E3) := ⟨fun p => a p.2, a.continuous.comp continuous_snd⟩
  let B : C(Circle × Circle, E3) := ⟨fun p =>
    ((p.1 ^ k : Circle) : ℂ).re • b p.2 + ((p.1 ^ k : Circle) : ℂ).im • w p.2,
    hturn _ _ _ ((continuous_zpow k).comp continuous_fst) (b.continuous.comp continuous_snd)
      (w.continuous.comp continuous_snd)⟩
  have hd' := frameParity_diagonal A B fun p => hcomb p.2 _ _ (hcirc _)
  obtain rfl : d = B.comp ⟨fun z => (z, z), by fun_prop⟩ := ContinuousMap.ext hd
  refine hd'.trans ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ rfl))
  refine congrArg (fun p => parity (loopHomologyClass p))
    (ContinuousMap.ext fun z => Subtype.ext ?_)
  simp [spacePairMap, A, B]
  rfl

/-- Exchanging the second vector of a frame for another adds the winding of the new one about the
old one. -/
theorem frameParity_eq_add_winding (a b d : C(Circle, E3))
    (hab : ∀ z, LinearIndependent ℝ ![a z, b z]) (had : ∀ z, LinearIndependent ℝ ![a z, d z])
    {k : ℤ} (hk : HasLogShift (fun t => acrossCoord (a (Circle.exp (2 * π * t)))
      (b (Circle.exp (2 * π * t))) (d (Circle.exp (2 * π * t)))) k) :
    parity (loopHomologyClass (spacePairMap a d had)) =
      parity (loopHomologyClass (spacePairMap a b hab)) + k := by
  let w : C(Circle, E3) := ⟨fun z => WithLp.toLp 2 ((a z).ofLp ⨯₃ (b z).ofLp), by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [cross_apply] <;> fun_prop⟩
  set G : Circle → ℝ := fun z => (acrossCoord (a z) (b z) (b z)).re with hG
  set P : Circle → ℝ := fun z => (acrossCoord (a z) (b z) (w z)).im with hP
  have hGpos : ∀ z, 0 < G z := fun z => re_acrossCoord_self_pos (hab z)
  have hPpos : ∀ z, 0 < P z := fun z => by
    have ha : 0 < ‖a z‖ := norm_pos_iff.2 (by simpa using (hab z).ne_zero 0)
    exact mul_pos ha (det_crossRows_pos (hab z))
  have hw0 : ∀ z, (acrossCoord (a z) (b z) (w z)).re = 0 := fun z => by
    simp [re_acrossCoord, w, PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
    ring
  let f : Circle → ℂ := fun z => ⟨(acrossCoord (a z) (b z) (d z)).re / G z,
    (acrossCoord (a z) (b z) (d z)).im / P z⟩
  have hcoord : ∀ (g : Circle → E3), Continuous g →
      Continuous fun z => acrossCoord (a z) (b z) (g z) := fun g hg =>
    continuous_acrossCoord a.continuous b.continuous hg
  have hf : Continuous f := by
    have hd := hcoord d d.continuous
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (((Complex.continuous_re.comp hd).div
        (Complex.continuous_re.comp (hcoord b b.continuous)) fun z => (hGpos z).ne').prodMk
      ((Complex.continuous_im.comp hd).div
        (Complex.continuous_im.comp (hcoord w w.continuous)) fun z => (hPpos z).ne'))).congr
      fun z => ?_
    apply Complex.ext <;> simp [f, hG, hP]
  -- the new vector is a combination of the frame
  have hdec : ∀ z, ∃ r : ℝ, d z = r • a z + (f z).re • b z + (f z).im • w z := fun z => by
    have hG' : (acrossCoord (a z) (b z) (b z)).re ≠ 0 := (hGpos z).ne'
    have hP' : (acrossCoord (a z) (b z) (w z)).im ≠ 0 := (hPpos z).ne'
    obtain ⟨r, hr⟩ := exists_eq_smul_of_acrossCoord_eq_zero (hab z)
      (d := d z + (-(f z).re) • b z + (-(f z).im) • w z) (by
        apply Complex.ext <;>
          simp only [acrossCoord_add, acrossCoord_smul] <;> simp [hw0, f, hG, hP,
            im_acrossCoord_self] <;>
          field_simp <;> ring)
    exact ⟨r, by rw [← hr]; module⟩
  have hf0 : ∀ z, f z ≠ 0 := fun z e => by
    obtain ⟨r, hr⟩ := hdec z
    rw [e] at hr
    simp at hr
    have := LinearIndependent.pair_iff.1 (had z) r (-1) (by rw [hr]; module)
    simp at this
  set e : ℝ → Circle := fun t => Circle.exp (2 * π * t) with he
  have hper : ∀ t, e (t + 1) = e t := fun t => by
    simp [he, mul_add, Circle.exp_add]
  have hec : Continuous e := by fun_prop
  obtain ⟨θ, hθ, eθ, pθ⟩ : HasLogShift (fun t => f (e t)) k := by
    refine hk.of_segment ((hcoord d d.continuous).comp hec) (hf.comp hec)
      (fun t => by show acrossCoord _ _ _ = _; rw [show Circle.exp (2 * π * (t + 1)) = e t from
        hper t]) (fun t => congrArg f (hper t)) fun s hs t h0 => ?_
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [f] at hre him
    refine acrossCoord_ne_zero (hab (e t)) (had (e t)) (Complex.ext ?_ ?_)
    · have hG' := hGpos (e t)
      field_simp at hre
      rcases mul_eq_zero.1 (show (acrossCoord (a (e t)) (b (e t)) (d (e t))).re *
          ((1 - s) * G (e t) + s) = 0 by linear_combination hre) with h | h
      · exact h
      · exfalso
        obtain rfl : s = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hG'.le, hs.1]
        linarith
    · have hP' := hPpos (e t)
      field_simp at him
      rcases mul_eq_zero.1 (show (acrossCoord (a (e t)) (b (e t)) (d (e t))).im *
          ((1 - s) * P (e t) + s) = 0 by linear_combination him) with h | h
      · exact h
      · exfalso
        obtain rfl : s = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hP'.le, hs.1]
        linarith
  -- the frame that turns uniformly
  let turn : ℤ → C(Circle, E3) := fun j => ⟨fun z =>
    ((z ^ j : Circle) : ℂ).re • b z + ((z ^ j : Circle) : ℂ).im • w z, by
      have hz : Continuous fun z : Circle => ((z ^ j : Circle) : ℂ) :=
        continuous_subtype_val.comp (continuous_zpow j)
      exact ((Complex.continuous_re.comp hz).smul b.continuous).add
        ((Complex.continuous_im.comp hz).smul w.continuous)⟩
  have hcomb : ∀ z (x y : ℝ), (x ≠ 0 ∨ y ≠ 0) → LinearIndependent ℝ ![a z, x • b z + y • w z] :=
    fun z x y hxy => by
      have h := linearIndependent_axis_combination (hab z) hxy 0
      rw [zero_smul, zero_add] at h
      exact h
  have hcirc : ∀ z : ℂ, z ≠ 0 → z.re ≠ 0 ∨ z.im ≠ 0 := fun z hz => by
    by_contra! h
    exact hz (Complex.ext h.1 h.2)
  have hturn : ∀ (j : ℤ) z, LinearIndependent ℝ ![a z, turn j z] := fun j z =>
    hcomb z _ _ (hcirc _ (Circle.coe_ne_zero _))
  obtain ⟨r, hr⟩ : ∃ r : C(Circle, ℝ), ∀ z, d z = r z • a z + (f z).re • b z + (f z).im • w z := by
    choose r hr using hdec
    have ha0 : ∀ z, ⟪a z, a z⟫ ≠ 0 := fun z =>
      inner_self_ne_zero.2 (by simpa using (hab z).ne_zero 0)
    refine ⟨⟨fun z => ⟪a z, d z - (f z).re • b z - (f z).im • w z⟫ / ⟪a z, a z⟫,
      (Continuous.inner a.continuous (by fun_prop)).div (by fun_prop) ha0⟩, fun z => ?_⟩
    show _ = (⟪a z, d z - _ - _⟫ / ⟪a z, a z⟫) • a z + _ + _
    conv_rhs => rw [show d z - (f z).re • b z - (f z).im • w z = r z • a z by rw [hr z]; module,
      inner_smul_right, mul_div_cancel_right₀ _ (ha0 z)]
    exact hr z
  -- the homotopy of the second vector
  obtain ⟨H, hH⟩ : ∃ H : C(I × Circle, ℂ), ∀ (s : I) t, H (s, e t) =
      Complex.exp (
        (1 - ((s : ℝ) : ℂ)) * θ t + ((s : ℝ) : ℂ) * ((t : ℂ) * k * (2 * π * Complex.I))) :=
    SpinBall.exists_continuousMap_circle (S := I) ⟨fun y =>
      Complex.exp ((1 - ((y.1 : ℝ) : ℂ)) * θ y.2 +
        ((y.1 : ℝ) : ℂ) * ((y.2 : ℂ) * k * (2 * π * Complex.I))), by fun_prop⟩ fun s t => by
      show Complex.exp _ = Complex.exp _
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      simp only [pθ]
      push_cast
      ring
  have hH0 : ∀ p : I × Circle, H p ≠ 0 := fun ⟨s, z⟩ => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [hH]
    exact Complex.exp_ne_zero _
  have step1 : parity (loopHomologyClass (spacePairMap a d had)) =
      parity (loopHomologyClass (spacePairMap a (turn k) (hturn k))) := by
    refine frameParity_eq_of_family ⟨fun y => a y.2, by fun_prop⟩
      ⟨fun y => ((1 - (y.1 : ℝ)) * r y.2) • a y.2 + (H y).re • b y.2 + (H y).im • w y.2,
        by fun_prop⟩
      (fun y => linearIndependent_axis_combination (hab y.2) (hcirc _ (hH0 y)) _) _ _ _ _ _ _
      (fun z => ⟨rfl, ?_⟩) fun z => ⟨rfl, ?_⟩
    · obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      show _ = d (e t)
      rw [show Circle.exp (2 * π * t) = e t from rfl]
      simp only [ContinuousMap.coe_mk, hH, hr (e t), Icc.coe_zero, sub_zero, Complex.ofReal_zero,
        one_mul, zero_mul, add_zero, eθ]
    · obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      show _ = ((e t ^ k : Circle) : ℂ).re • b (e t) + ((e t ^ k : Circle) : ℂ).im • w (e t)
      rw [show Circle.exp (2 * π * t) = e t from rfl]
      have hz : ((e t ^ k : Circle) : ℂ) = Complex.exp ((t : ℂ) * k * (2 * π * Complex.I)) := by
        rw [he, ← Circle.exp_zsmul, Circle.coe_exp]
        congr 1
        simp
        ring
      simp only [ContinuousMap.coe_mk, hH, hz, Icc.coe_one, sub_self, Complex.ofReal_one,
        one_mul, zero_mul, zero_add, zero_smul]
  rw [step1]
  exact frameParity_turn a b w hab hcomb k (turn k) (fun _ => rfl) (hturn k)

end Canon

end
