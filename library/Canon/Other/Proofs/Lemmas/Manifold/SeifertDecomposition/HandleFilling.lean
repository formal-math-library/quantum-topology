import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.HandleEnd
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.HandleTubes
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# A handle as a filling inside the solid torus

A filling of the handle gives, cut along a round torus far out, a filling of what the two tubes
leave of the solid torus: the product of the circle with the torus less an open disc about the
puncture, glued along the longitudes of the tubes and parametrised on the outer torus by the
boundary of the disc.

## Main results

* `Canon.SeifertHandle.Filling.exists_handleFilling`
-/

noncomputable section

open Set Metric Topology
open scoped ComplexConjugate

namespace Canon.SeifertHandle

/-- The point of the torus with the coordinates of a point of the plane. -/
def torusPoint (p : ℂ) : Torus := (Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im))

/-- The disc of the torus about the puncture whose boundary point `z` has the coordinates
`R z`. -/
def torusDisc (R : ℝ) (w : ℂ) : Torus := torusPoint (endDisc R (conj w))

theorem torusPoint_injOn {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (h : torusPoint p = torusPoint q) : p = q := by
  have key : ∀ a b : ℝ, |a| < 1 → |b| < 1 →
      Circle.exp (Real.pi * a) = Circle.exp (Real.pi * b) → a = b := fun a b ha hb e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have hk' : a - b = 2 * k :=
      mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have k1 : -1 < k := by
      have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    have k2 : k < 1 := by
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain rfl : k = 0 := by omega
    simpa [sub_eq_zero] using hk'
  simp only [torusPoint, Prod.mk.injEq] at h
  exact Complex.ext
    (key _ _ ((Complex.abs_re_le_norm p).trans_lt hp) ((Complex.abs_re_le_norm q).trans_lt hq) h.1)
    (key _ _ ((Complex.abs_im_le_norm p).trans_lt hp) ((Complex.abs_im_le_norm q).trans_lt hq) h.2)

theorem continuous_torusPoint : Continuous torusPoint := by unfold torusPoint; fun_prop

variable {R : ℝ}

theorem conj_mem_closedBall {w : ℂ} {r : ℝ} (hw : w ∈ closedBall (0 : ℂ) r) :
    conj w ∈ closedBall (0 : ℂ) r := by simpa using hw

theorem norm_endDisc_lt_one (hR : 32 ≤ R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) :
    ‖endDisc R (conj w)‖ < 1 := by
  refine (norm_endDisc_le (by linarith) (conj_mem_closedBall hw)).trans_lt ?_
  rw [div_lt_one (by linarith)]
  have := mem_closedBall_zero_iff.1 hw
  simp only [Complex.norm_conj]
  linarith

theorem continuousOn_torusDisc (hR : 32 ≤ R) :
    ContinuousOn (torusDisc R) (closedBall (0 : ℂ) 2) :=
  continuous_torusPoint.comp_continuousOn ((continuousOn_endDisc (by linarith)).comp
    Complex.continuous_conj.continuousOn fun _ hw => conj_mem_closedBall hw)

theorem injOn_torusDisc (hR : 32 ≤ R) : InjOn (torusDisc R) (closedBall (0 : ℂ) 2) :=
  fun _ hv _ hw e => (starRingEnd ℂ).injective (injOn_endDisc (by linarith)
    (conj_mem_closedBall hv) (conj_mem_closedBall hw)
    (torusPoint_injOn (norm_endDisc_lt_one hR hv) (norm_endDisc_lt_one hR hw) e))

/-- The stretch of the disc onto that of radius `R` which multiplies by four near the centre. -/
def stretch (R : ℝ) (x : ℂ) : ℂ :=
  (max 4 ((3 + 4 * (R - 3) * (‖x‖ - 3 / 4)) / max ‖x‖ (3 / 4)) : ℝ) • x

theorem continuous_stretch : Continuous (stretch R) := by
  have : Continuous fun x : ℂ =>
      (3 + 4 * (R - 3) * (‖x‖ - 3 / 4)) / max ‖x‖ (3 / 4) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x =>
      (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 3 / 4)).ne'
  exact (continuous_const.max this).smul continuous_id

theorem norm_stretch (hR : 32 ≤ R) (x : ℂ) :
    ‖stretch R x‖ = max (4 * ‖x‖) (3 + 4 * (R - 3) * (‖x‖ - 3 / 4)) := by
  rw [stretch, norm_smul, Real.norm_of_nonneg (le_max_of_le_left (by norm_num))]
  rcases le_total ‖x‖ (3 / 4) with h | h
  · rw [max_eq_right h]
    have h1 : 3 + 4 * (R - 3) * (‖x‖ - 3 / 4) ≤ 4 * ‖x‖ := by nlinarith
    rw [max_eq_left, max_eq_left h1]
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  · rw [max_eq_left h]
    have h1 : 4 * ‖x‖ ≤ 3 + 4 * (R - 3) * (‖x‖ - 3 / 4) := by nlinarith
    rw [max_eq_right, max_eq_right h1]
    · field_simp
    · rw [le_div_iff₀ (by linarith)]; exact h1

theorem stretch_eq_four_mul (hR : 32 ≤ R) {x : ℂ} (h : ‖x‖ ≤ 3 / 4) : stretch R x = 4 * x := by
  rw [stretch, max_eq_right h, max_eq_left, Complex.real_smul]
  · norm_num
  · rw [div_le_iff₀ (by norm_num)]
    nlinarith

theorem stretch_injective (hR : 32 ≤ R) : Function.Injective (stretch R) := by
  intro x y e
  have hn := congrArg norm e
  rw [norm_stretch hR, norm_stretch hR] at hn
  have hxy : ‖x‖ = ‖y‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine (ne_of_lt (max_lt_max (by linarith) ?_)) hn
      nlinarith
    · refine (ne_of_lt (max_lt_max (by linarith) ?_)) hn.symm
      nlinarith
  rw [stretch, stretch, hxy] at e
  exact smul_right_injective ℂ (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 4)).ne' e

theorem stretch_of_norm_eq_one (hR : 32 ≤ R) {x : ℂ} (h : ‖x‖ = 1) : stretch R x = R * x := by
  rw [stretch, h, max_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1), div_one,
    max_eq_right (by linarith), Complex.real_smul]
  push_cast
  ring

theorem exists_stretch_eq (hR : 32 ≤ R) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ∃ x : ClosedDisc, stretch R x = u := by
  have hle : ∀ x : ℂ, ‖x‖ ≤ 1 ↔ ‖stretch R x‖ ≤ R := fun x => by
    rw [norm_stretch hR, max_le_iff]
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨-, h⟩; nlinarith
  rcases eq_or_ne u 0 with rfl | h0
  · exact ⟨⟨0, by simp⟩, by simp [stretch]⟩
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      max (4 * t) (3 + 4 * (R - 3) * (t - 3 / 4)) = ‖u‖ := by
    refine intermediate_value_Icc zero_le_one (by fun_prop) ⟨?_, ?_⟩
    · rw [max_eq_left (by nlinarith), mul_zero]; exact norm_nonneg _
    · exact hu.trans (le_max_of_le_right (by linarith))
  have hn : ‖((t / ‖u‖ : ℝ) : ℂ) * u‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  have hs : ‖stretch R (((t / ‖u‖ : ℝ) : ℂ) * u)‖ = ‖u‖ := by rw [norm_stretch hR, hn, ht]
  refine ⟨⟨((t / ‖u‖ : ℝ) : ℂ) * u, mem_closedBall_zero_iff.2 ((hle _).2 (hs.trans_le hu))⟩, ?_⟩
  set k : ℝ := max 4 ((3 + 4 * (R - 3) * (‖((t / ‖u‖ : ℝ) : ℂ) * u‖ - 3 / 4)) /
    max ‖((t / ‖u‖ : ℝ) : ℂ) * u‖ (3 / 4))
  have hk : (0 : ℝ) ≤ k := le_max_of_le_left (by norm_num)
  show k • (((t / ‖u‖ : ℝ) : ℂ) * u) = u
  have hs' : ‖k • (((t / ‖u‖ : ℝ) : ℂ) * u)‖ = ‖u‖ := hs
  rw [norm_smul, Real.norm_of_nonneg hk, hn] at hs'
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_div, hs',
    div_self (norm_ne_zero_iff.2 h0), Complex.ofReal_one, one_mul]

/-- The two cores differ in the coordinate of the circle. -/
theorem disjoint_range_core {i k : Fin 2} (h : i ≠ k) (z w : Circle) : core i z ≠ core k w := by
  have hne : ∀ z w, firstCore z ≠ exchangeProduct (firstCore w) := fun z w e => by
    have := congrArg (fun p : Product => ((p.2 : Circle) : ℂ)) e
    simp [firstCore, exchangeProduct, Circle.coe_exp] at this
    norm_num at this
  fin_cases i <;> fin_cases k
  exacts [absurd rfl h, hne z w, (hne w z).symm, absurd rfl h]

/-- The cores avoid the discs about the puncture. -/
theorem core_fst_ne_torusDisc (hR : 32 ≤ R) (i : Fin 2) (z : Circle) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 2) : ((core i z).1 : Torus) ≠ torusDisc R w := by
  have hone : ∀ a : ℝ, |a| < 1 → Circle.exp (Real.pi * a) ≠ Circle.exp Real.pi := fun a ha e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have hk' : a = 1 + 2 * k := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    have k1 : -1 < k := by
      have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    have k2 : k < 0 := by
      have : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hlt := norm_endDisc_lt_one hR hw
  intro e
  fin_cases i
  · exact hone _ ((Complex.abs_re_le_norm _).trans_lt hlt) (congrArg Prod.fst e).symm
  · exact hone _ ((Complex.abs_im_le_norm _).trans_lt hlt) (congrArg Prod.snd e).symm

/-- A filling of the handle gives a filling inside the solid torus, by the product of the circle
and the torus less a disc, with the identity on the outer torus. -/
theorem Filling.exists_handleFilling (F : Filling) :
    ∃ (d : ℂ → Torus) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 10), r ≤ 1 / 20 ∧
      ContinuousOn d (closedBall 0 2) ∧ InjOn d (closedBall 0 2) ∧
      ∃ (j : tubeExterior (closedHandleTube hr hr') → Circle × ((d '' ball 0 1)ᶜ : Set Torus))
        (h : Fin 2 → SolidTorus → Circle × ((d '' ball 0 1)ᶜ : Set Torus)),
        IsDehnFillingBy (isTubeFamily_handleTube hr hr').boundaryTorus
          (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) j h ∧
        ∀ t : Torus, ∃ hm : SolidTorus.boundaryMap t ∈ tubeExterior (closedHandleTube hr hr'),
          (j ⟨_, hm⟩).1 = t.1 ∧ ((j ⟨_, hm⟩).2 : Torus) = d t.2 := by
  classical
  obtain ⟨ε, hε, heq⟩ := F.eq_endCoord
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ, 32 ≤ R ∧ 17 / ε ≤ R :=
    ⟨max 32 (17 / ε), le_max_left _ _, le_max_right _ _⟩
  have hsmall : ∀ w ∈ closedBall (0 : ℂ) 2, ‖endDisc R w‖ < ε := fun w hw => by
    refine (norm_endDisc_le (by linarith) hw).trans_lt ?_
    have := mem_closedBall_zero_iff.1 hw
    rw [div_le_iff₀ hε] at hRε
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hfar : ∀ w ∈ closedBall (0 : ℂ) 2, w ≠ 0 → ∀ ζ : Circle,
      ∃ hq : ((R : ℂ) / conj w, ζ) ∈ curvesᶜ,
        ((F.exterior ⟨_, hq⟩ : Product).1 : Torus) = torusDisc R w ∧
        (F.exterior ⟨_, hq⟩ : Product).2 = ζ := fun w hw h0 ζ => by
    have hw' := conj_mem_closedBall hw
    have h0' : conj w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 h0
    obtain ⟨hq, h', e⟩ := heq _ (endDisc_ne_zero (by linarith) hw' h0') ζ (hsmall _ hw')
    have hE := endCoord_endDisc (R := R) (by linarith) hw' h0'
    have hq' : ((R : ℂ) / conj w, ζ) ∈ curvesᶜ := hE ▸ hq
    refine ⟨hq', ?_⟩
    rw [show (⟨_, hq'⟩ : ↥curvesᶜ) = ⟨_, hq⟩ from Subtype.ext (by simp [hE]), e]
    exact ⟨rfl, rfl⟩
  set d := torusDisc R with hd
  set r := min F.radius (1 / 20) with hrdef
  have hr : 0 < r := lt_min F.radius_pos (by norm_num)
  have hr' : r ≤ 1 / 10 := (min_le_right _ _).trans (by norm_num)
  have hrad : ∀ x : ClosedDisc, (r : ℂ) * x ∈ closedBall (0 : ℂ) F.radius := fun x => by
    rw [mem_closedBall_zero_iff, norm_radius_mul hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 x.2)).trans (min_le_left _ _)
  have hT : ∀ i : Fin 2, ∀ p : SolidTorus,
      ‖(tube i (p.1, (r : ℂ) * p.2)).1‖ ≤ 2 := fun i p => by
    refine (norm_tube_fst_le i _).trans ?_
    rw [norm_radius_mul hr.le]
    nlinarith [mem_closedBall_zero_iff.1 p.2.2, norm_nonneg (p.2 : ℂ)]
  have hunplace : ∀ i : Fin 2, ∀ p : SolidTorus,
      (stretch R (closedHandleTube hr hr' i p).2, (closedHandleTube hr hr' i p).1) =
        tube i (p.1, (r : ℂ) * p.2) := fun i p => by
    show (stretch R (4⁻¹ * (tube i (p.1, (r : ℂ) * p.2)).1), _) = _
    rw [stretch_eq_four_mul hR]
    · exact Prod.ext (by ring) rfl
    · rw [norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [hT i p]
  set T := closedHandleTube hr hr'
  have hTf : IsTubeFamily T := isTubeFamily_handleTube hr hr'
  have hout : ∀ q ∈ tubeExterior T, ((stretch R q.2, q.1) : ℂ × Circle) ∈ curvesᶜ := fun q hq hc => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    refine hq (mem_iUnion.2 ⟨i, SolidTorus.core z, by simp [SolidTorus.openPart, SolidTorus.core],
      ?_⟩)
    have h2 := hunplace i (SolidTorus.core z)
    rw [show ((SolidTorus.core z).2 : ℂ) = 0 from rfl, mul_zero] at h2
    have e := h2.trans hz
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.2 (Subtype.ext (stretch_injective hR e.1))
  let E : tubeExterior T → Product := fun q => F.exterior ⟨_, hout q.1 q.2⟩
  have hE_inj : Function.Injective E := fun p q e => by
    have := congrArg Subtype.val (F.exterior.injective (Subtype.ext e))
    simp only [Prod.mk.injEq] at this
    exact Subtype.ext (Prod.ext this.2 (Subtype.ext (stretch_injective hR this.1)))
  -- the exterior avoids the disc
  have hdisc : ∀ (q : ↥curvesᶜ), ((F.exterior q : Product).1 : Torus) ∈ d '' ball 0 1 →
      R < ‖(q : ℂ × Circle).1‖ := fun q hq => by
    obtain ⟨w, hw, e⟩ := hq
    rw [mem_ball_zero_iff] at hw
    rcases eq_or_ne w 0 with rfl | h0
    · refine absurd e.symm ?_
      have : d 0 = 1 := by simp [hd, torusDisc, endDisc_zero, torusPoint]
      rw [this]
      exact (F.exterior q : Product).1.2
    obtain ⟨hq', e1, e2⟩ := hfar w (mem_closedBall_zero_iff.2 (by linarith)) h0
      (F.exterior q : Product).2
    have hqq : q = ⟨_, hq'⟩ := F.exterior.injective (Subtype.ext
      (Prod.ext (Subtype.ext (e.symm.trans e1.symm)) e2.symm))
    rw [hqq]
    show R < ‖(R : ℂ) / conj w‖
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      lt_div_iff₀ (norm_pos_iff.2 h0)]
    nlinarith
  have hEP : ∀ q, ((E q).1 : Torus) ∈ (d '' ball 0 1)ᶜ := fun q hm => by
    have h1 := hdisc _ hm
    have hle : ‖stretch R (q.1.2 : ℂ)‖ ≤ R := by
      rw [norm_stretch hR, max_le_iff]
      have := mem_closedBall_zero_iff.1 q.1.2.2
      constructor <;> nlinarith
    exact not_lt.2 hle h1
  -- the gluing on the punctured tubes
  have hglue : ∀ (i : Fin 2) (z w : Circle) (t : ℝ), 0 < t → t ≤ 1 →
      ∃ hm : tube i (z, (r : ℂ) * (t * w)) ∈ curvesᶜ,
        (F.exterior ⟨_, hm⟩ : Product) = F.solid i (w, (r : ℂ) * (t * z)) := fun i z w t h0 h1 => by
    obtain ⟨hm, e⟩ := F.gluing i z w (r * t) (mul_pos hr h0)
      ((mul_le_of_le_one_right hr.le h1).trans (min_le_left _ _))
    have e' : ∀ u : Circle, ((r * t : ℝ) : ℂ) * u = (r : ℂ) * (t * u) := fun u => by
      push_cast; ring
    simp only [e'] at e hm
    exact ⟨hm, e⟩
  have hsolid : ∀ (i : Fin 2) (p : SolidTorus),
      ((F.solid i (p.1, (r : ℂ) * p.2)).1 : Torus) ∈ (d '' ball 0 1)ᶜ := fun i p hm => by
    rcases eq_or_ne (p.2 : ℂ) 0 with h0 | h0
    · rw [h0, mul_zero] at hm
      obtain ⟨w, hw⟩ : F.solid i (p.1, 0) ∈ range (core i) := F.range_core i ▸ ⟨p.1, rfl⟩
      obtain ⟨v, hv, e⟩ := hm
      rw [← hw] at e
      exact core_fst_ne_torusDisc hR i w
        (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two) hv) e.symm
    · obtain ⟨hm', e⟩ := hglue i (Circle.exp (p.2 : ℂ).arg) p.1 ‖(p.2 : ℂ)‖ (norm_pos_iff.2 h0)
        (mem_closedBall_zero_iff.1 p.2.2)
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at e
      rw [← e] at hm
      have h1 := hdisc _ hm
      have := hT i (Circle.exp (p.2 : ℂ).arg, ⟨(‖(p.2 : ℂ)‖ : ℂ) * p.1,
        by simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2⟩)
      linarith
  let P := Circle × ((d '' ball 0 1)ᶜ : Set Torus)
  let j : tubeExterior T → P := fun q => ((E q).2, ⟨_, hEP q⟩)
  let h : Fin 2 → SolidTorus → P := fun i p =>
    ((F.solid i (p.1, (r : ℂ) * p.2)).2, ⟨_, hsolid i p⟩)
  have hval : ∀ {a b : Product}, (a.2 = b.2 ∧ (a.1 : Torus) = b.1) → a = b := fun hab =>
    Prod.ext (Subtype.ext hab.2) hab.1
  have hjh : ∀ {q : tubeExterior T} {i : Fin 2} {p : SolidTorus}, j q = h i p →
      E q = F.solid i (p.1, (r : ℂ) * p.2) := fun {q i p} e =>
    hval ⟨congrArg Prod.fst e, congrArg (fun x : P => (x.2 : Torus)) e⟩
  have hclosed : IsClosed (tubeExterior T) := by
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    obtain ⟨f, hf, hTi⟩ := hTf.isTube i
    rw [show T i = fun p : SolidTorus => f (p.1, p.2) from funext hTi, image_openPart_eq]
    exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have : CompactSpace (tubeExterior T) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have hEc : Continuous E := continuous_subtype_val.comp (F.exterior.continuous.comp
    (((continuous_stretch.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _))
  have hjc : Continuous j := (continuous_snd.comp hEc).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp hEc)).subtype_mk _)
  have hmul : ∀ p : SolidTorus, (p.1, (r : ℂ) * p.2) ∈ (univ : Set Circle) ×ˢ
      closedBall (0 : ℂ) F.radius := fun p => ⟨mem_univ _, hrad p.2⟩
  have hsc : ∀ i, Continuous fun p : SolidTorus => F.solid i (p.1, (r : ℂ) * p.2) := fun i =>
    (F.continuousOn_solid i).comp_continuous (by fun_prop) hmul
  have hhc : ∀ i, Continuous (h i) := fun i => (continuous_snd.comp (hsc i)).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp (hsc i))).subtype_mk _)
  have hjinj : Function.Injective j := fun p q e => hE_inj
    (hval ⟨congrArg Prod.fst e, congrArg (fun x : P => (x.2 : Torus)) e⟩)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hhinj : ∀ i, Function.Injective (h i) := fun i p q e => by
    have := F.injOn_solid i (hmul p) (hmul q)
      (hval ⟨congrArg Prod.fst e, congrArg (fun x : P => (x.2 : Torus)) e⟩)
    simp only [Prod.mk.injEq, mul_right_inj' hr0] at this
    exact Prod.ext this.1 (Subtype.ext this.2)
  -- a point of a solid torus off its core comes from the punctured tube
  have hback : ∀ (i : Fin 2) (p : SolidTorus), (p.2 : ℂ) ≠ 0 → ∃ (s : SolidTorus) (hm : _),
      F.solid i (p.1, (r : ℂ) * p.2) =
        (F.exterior ⟨(stretch R (T i s).2, (T i s).1), hm⟩ : Product) ∧
      ‖(s.2 : ℂ)‖ = ‖(p.2 : ℂ)‖ := fun i p h0 => by
    obtain ⟨hm, e⟩ := hglue i (Circle.exp (p.2 : ℂ).arg) p.1 ‖(p.2 : ℂ)‖ (norm_pos_iff.2 h0)
      (mem_closedBall_zero_iff.1 p.2.2)
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at e
    let s : SolidTorus := (Circle.exp (p.2 : ℂ).arg, ⟨(‖(p.2 : ℂ)‖ : ℂ) * p.1,
      by simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2⟩)
    refine ⟨s, hunplace i s ▸ hm, e.symm.trans ?_, by simp [s, Circle.norm_coe]⟩
    exact congrArg (fun q => (F.exterior q : Product)) (Subtype.ext (hunplace i s).symm)
  have hmemT : ∀ i (t : Torus), T i (SolidTorus.boundaryMap t) ∈ tubeExterior T := hTf.boundary_mem
  have hbd : ∀ i (t : Torus), j ⟨T i (SolidTorus.boundaryMap t), hmemT i t⟩ =
      h i (SolidTorus.boundaryMap (t.2, t.1)) := fun i t => by
    obtain ⟨hm, e⟩ := hglue i t.1 t.2 1 one_pos le_rfl
    simp only [Complex.ofReal_one, one_mul] at e hm
    have e2 : E ⟨_, hmemT i t⟩ = F.solid i (t.2, (r : ℂ) * (t.1 : Circle)) :=
      (congrArg (fun q => (F.exterior q : Product))
        (Subtype.ext (hunplace i (SolidTorus.boundaryMap t)))).trans e
    exact Prod.ext (congrArg Prod.snd e2) (Subtype.ext (congrArg (fun x : Product => (x.1 : Torus)) e2))
  refine ⟨d, r, hr, hr', min_le_right _ _, continuousOn_torusDisc hR, injOn_torusDisc hR, j, h,
    { isEmbedding := fun i => ?_
      isClosedEmbedding := hjc.isClosedEmbedding hjinj
      isClosedEmbedding_solidTorus := fun i => (hhc i).isClosedEmbedding (hhinj i)
      disjoint := ?_
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }, fun t => ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
    · exact ((hTf.isTube i).isEmbedding.continuous.comp
        SolidTorus.continuous_boundaryMap).subtype_mk _
    · exact SolidTorus.boundaryMap_injective
        ((hTf.isTube i).isEmbedding.injective (congrArg Subtype.val e))
  · intro i k hik
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    have e' : F.solid k (q.1, (r : ℂ) * q.2) = F.solid i (p.1, (r : ℂ) * p.2) :=
      hval ⟨congrArg Prod.fst e, congrArg (fun x : P => (x.2 : Torus)) e⟩
    have hcore : ∀ (i : Fin 2) (a : Circle), F.solid i (a, 0) ∈ cores := fun i a =>
      mem_iUnion.2 ⟨i, F.range_core i ▸ ⟨a, rfl⟩⟩
    rcases eq_or_ne (p.2 : ℂ) 0 with hp | hp <;> rcases eq_or_ne (q.2 : ℂ) 0 with hq | hq
    · rw [hp, hq, mul_zero] at e'
      obtain ⟨a, ha⟩ : F.solid k (q.1, 0) ∈ range (core k) := F.range_core k ▸ ⟨q.1, rfl⟩
      obtain ⟨b, hb⟩ : F.solid i (p.1, 0) ∈ range (core i) := F.range_core i ▸ ⟨p.1, rfl⟩
      exact disjoint_range_core hik b a (by rw [ha, hb, e'])
    · obtain ⟨s, hm, es, -⟩ := hback k q hq
      rw [hp, mul_zero, es] at e'
      exact (F.exterior _).2 (e' ▸ hcore i p.1)
    · obtain ⟨s, hm, es, -⟩ := hback i p hp
      rw [hq, mul_zero, es] at e'
      exact (F.exterior _).2 (e' ▸ hcore k q.1)
    · obtain ⟨s, hm, es, -⟩ := hback k q hq
      obtain ⟨s', hm', es', -⟩ := hback i p hp
      have := congrArg Subtype.val (F.exterior.injective (Subtype.ext (es.symm.trans (e'.trans es'))))
      simp only [Prod.mk.injEq] at this
      exact disjoint_left.1 (hTf.disjoint hik) ⟨s', rfl⟩ ⟨s, Prod.ext this.2
        (Subtype.ext (stretch_injective hR this.1))⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hc : ((x.2 : Torus)) = 1
    · refine absurd ⟨(0 : ℂ), mem_ball_self one_pos, ?_⟩ x.2.2
      simp [hd, torusDisc, endDisc_zero, torusPoint, hc]
    let X : Product := (⟨x.2, hc⟩, x.1)
    by_cases hX : X ∈ cores
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hX
      rw [← F.range_core i] at hi
      obtain ⟨a, ha⟩ := hi
      refine .inr (mem_iUnion.2 ⟨i, SolidTorus.core a, ?_⟩)
      have ha' : F.solid i (a, (r : ℂ) * ((0 : ℂ))) = X := by rw [mul_zero]; exact ha
      exact Prod.ext (congrArg Prod.snd ha') (Subtype.ext
        (congrArg (fun y : Product => (y.1 : Torus)) ha'))
    · set q := F.exterior.symm ⟨X, hX⟩
      have hqX : (F.exterior q : Product) = X := by simp [q]
      have hle : ‖(q : ℂ × Circle).1‖ ≤ R := by
        by_contra hlt
        have hlt' := not_le.1 hlt
        have hne : (q : ℂ × Circle).1 ≠ 0 := norm_pos_iff.1 (by linarith)
        set w := conj ((R : ℂ) / (q : ℂ × Circle).1)
        have hw : ‖w‖ < 1 := by
          simp only [w, Complex.norm_conj, norm_div, Complex.norm_real]
          rw [Real.norm_of_nonneg (by linarith), div_lt_one (by linarith)]
          exact hlt'
        have hw0 : w ≠ 0 := by
          simp [w, hne, show R ≠ 0 by linarith]
        obtain ⟨hm, e1, e2⟩ := hfar w (mem_closedBall_zero_iff.2 (by linarith)) hw0
          (q : ℂ × Circle).2
        have hqq : (⟨_, hm⟩ : ↥curvesᶜ) = q := Subtype.ext (Prod.ext (by
          simp only [w, Complex.conj_conj]
          field_simp [show (R : ℂ) ≠ 0 from Complex.ofReal_ne_zero.2 (by linarith)]) rfl)
        rw [hqq, hqX] at e1
        exact x.2.2 ⟨w, mem_ball_zero_iff.2 hw, e1.symm⟩
      obtain ⟨y, hy⟩ := exists_stretch_eq hR hle
      let p : SolidTorus := ((q : ℂ × Circle).2, y)
      have hqeq : ((stretch R (p.2 : ℂ), p.1) : ℂ × Circle) = (q : ℂ × Circle) := Prod.ext hy rfl
      by_cases hp : p ∈ tubeExterior T
      · refine .inl ⟨⟨p, hp⟩, ?_⟩
        have : E ⟨p, hp⟩ = X :=
          (congrArg (fun q => (F.exterior q : Product)) (Subtype.ext hqeq)).trans hqX
        exact Prod.ext (congrArg Prod.snd this) (Subtype.ext
          (congrArg (fun y : Product => (y.1 : Torus)) this))
      · simp only [tubeExterior, mem_compl_iff, not_not, mem_iUnion] at hp
        obtain ⟨i, s, hs, hsp⟩ := hp
        have hq' : tube i (s.1, (r : ℂ) * s.2) = (q : ℂ × Circle) := by
          rw [← hunplace i s, hsp, hqeq]
        have h0 : (s.2 : ℂ) ≠ 0 := fun h0 => q.2 (mem_iUnion.2 ⟨i, s.1, by
          rw [← hq', h0, mul_zero]; rfl⟩)
        obtain ⟨hm, e⟩ := hglue i s.1 (Circle.exp (s.2 : ℂ).arg) ‖(s.2 : ℂ)‖ (norm_pos_iff.2 h0)
          (mem_closedBall_zero_iff.1 s.2.2)
        have hexp : (‖(s.2 : ℂ)‖ : ℂ) * (Circle.exp (s.2 : ℂ).arg : ℂ) = s.2 := by
          rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
        simp only [hexp] at e hm
        rw [show (⟨_, hm⟩ : ↥curvesᶜ) = q from Subtype.ext hq', hqX] at e
        refine .inr (mem_iUnion.2 ⟨i, (Circle.exp (s.2 : ℂ).arg, ⟨(‖(s.2 : ℂ)‖ : ℂ) * s.1,
          by simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 s.2.2⟩), ?_⟩)
        exact Prod.ext (congrArg Prod.snd e.symm) (Subtype.ext
          (congrArg (fun y : Product => (y.1 : Torus)) e.symm))
  · ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, p, e⟩
      have e' := hjh e.symm
      have hp0 : (p.2 : ℂ) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at e'
        exact (F.exterior ⟨_, hout q.1 q.2⟩).2
          (show E q ∈ cores from e' ▸ mem_iUnion.2 ⟨i, F.range_core i ▸ ⟨p.1, rfl⟩⟩)
      obtain ⟨s, hm, es, hn⟩ := hback i p hp0
      have := congrArg Subtype.val (F.exterior.injective (Subtype.ext (e'.trans es)))
      simp only [Prod.mk.injEq] at this
      have hqs : (q : SolidTorus) = T i s :=
        Prod.ext this.2 (Subtype.ext (stretch_injective hR this.1))
      have hsn : ¬ ‖(s.2 : ℂ)‖ < 1 := fun hlt =>
        q.2 (mem_iUnion.2 ⟨i, s, hlt, hqs.symm⟩)
      have hp1 : ‖(p.2 : ℂ)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (hn ▸ not_lt.1 hsn)
      exact ⟨p, ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp1⟩), rfl⟩, e⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨_, hbd i (t.2, t.1)⟩, _, rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t.2, t.1), rfl⟩, (hbd i t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t.2, t.1), rfl⟩, hbd i (t.2, t.1)⟩
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_image, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨c, hc, e⟩
      have e2 : h i (SolidTorus.boundaryMap c) = h i (SolidTorus.boundaryMap (b, a)) :=
        e.trans (hbd i (a, b))
      have := SolidTorus.boundaryMap_injective (hhinj i e2)
      subst this
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hc
      exact ⟨a, by simp [torusCurve, hc]⟩
    · rintro ⟨u, hu⟩
      simp [torusCurve] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact ⟨(1, u), rfl, (hbd i (u, 1)).symm⟩
  · have hm : SolidTorus.boundaryMap t ∈ tubeExterior T := fun hc => by
      obtain ⟨i, s, -, e⟩ := mem_iUnion.1 hc
      have h1 := closedHandleTube_mem_openPart hr hr' i s
      rw [show closedHandleTube hr hr' i s = SolidTorus.boundaryMap t from e] at h1
      exact SolidTorus.boundaryMap_notMem_openPart t h1
    obtain ⟨hq, e1, e2⟩ := hfar (t.2 : ℂ) (mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe]))
      (Circle.coe_ne_zero _) t.1
    have : (⟨_, hout _ hm⟩ : ↥curvesᶜ) = ⟨_, hq⟩ := Subtype.ext (Prod.ext (by
      show stretch R (t.2 : ℂ) = R / conj (t.2 : ℂ)
      rw [stretch_of_norm_eq_one hR (Circle.norm_coe _), ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        div_inv_eq_mul]) rfl)
    exact ⟨hm, (congrArg (fun q => (F.exterior q : Product).2) this).trans e2,
      (congrArg (fun q => ((F.exterior q : Product).1 : Torus)) this).trans e1⟩

end Canon.SeifertHandle

end
