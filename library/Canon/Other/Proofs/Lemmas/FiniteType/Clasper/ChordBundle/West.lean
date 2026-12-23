import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ClaspMotion
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Shear
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport

/-!
# A tree of degree one realises the clasp of the first two slots

Three shears push the slot at `3` round the north of the leaf at `2` to the slot at `1` and leave
the rectangle of the leaf and its side where they are. Seen in these coordinates the turn of
the slot at `3` is homotopic to the clasp of the slot at `1` round the one at `2`: the end of the
push may be deformed through its stages, each turned and shrunk about `2` so that the moving
point starts at `1`.

## Main definitions

* `Canon.Clasper.ChordBundle.push`: the three shears.

## Main results

* `Canon.Clasper.ChordBundle.exists_realises_claspMotion`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Clasper.ChordBundle

open PlaneMotion (slotPoint claspMotion middle turn twist shearIm shearRe Homotopic
  IsHomotopyStep IsTracks MeetsInLines)

/-- Up, east of the leaf. -/
def upStep (x : ℝ) : ℝ := smoothTransition ((x - 207 / 100) * 10)

/-- West, north of the leaf. -/
def westStep (y : ℝ) : ℝ := -2 * smoothTransition ((y - 1 / 5) * 2)

/-- Down, west of the leaf. -/
def downStep (x : ℝ) : ℝ := -smoothTransition ((3 / 2 - x) * 4)

theorem contDiff_steps :
    ContDiff ℝ ∞ upStep ∧ ContDiff ℝ ∞ westStep ∧ ContDiff ℝ ∞ downStep :=
  ⟨smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const),
    contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)),
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)).neg⟩

/-- The push of the slot at `3` round the north of the leaf to the slot at `1`. -/
def push : PlaneMotion :=
  ((shearIm upStep contDiff_steps.1).trans (shearRe westStep contDiff_steps.2.1)).trans
    (shearIm downStep contDiff_steps.2.2)

/-- A stage of the push: the three shears in the amounts `a`, `b`, `c`, of which a later one is
positive only when the earlier ones are complete. -/
theorem push_toFun (z : ℝ) (v : ℂ) : ∃ a b c : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
    c ∈ Icc (0 : ℝ) 1 ∧ (b = 0 ∨ a = 1) ∧ (c = 0 ∨ b = 1) ∧
    (push.toFun z v).re = v.re + b * westStep (v.im + a * upStep v.re) ∧
    (push.toFun z v).im = v.im + a * upStep v.re +
      c * downStep (v.re + b * westStep (v.im + a * upStep v.re)) := by
  refine ⟨smoothTransition (2 * (2 * z)), smoothTransition (2 * (2 * z) - 1),
    smoothTransition (2 * z - 1), ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, ?_, ?_, ?_⟩
  · rcases le_total (2 * (2 * z)) 1 with h | h
    · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (smoothTransition.one_of_one_le h)
  · rcases le_total (2 * z) 1 with h | h
    · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (smoothTransition.one_of_one_le (by linarith))
  · simp [push, PlaneMotion.trans_toFun, shearIm, shearRe]
  · simp [push, PlaneMotion.trans_toFun, shearIm, shearRe]

/-- The push moves nothing near the axis of the leaf and below it. -/
theorem push_fixed (z : ℝ) {v : ℂ} (hx : v.re ∈ Icc (193 / 100 : ℝ) (207 / 100))
    (hy : v.im ≤ (7 / 100 : ℝ)) : push.toFun z v = v := by
  obtain ⟨a, b, c, -, -, -, -, -, hr, hi⟩ := push_toFun z v
  have hs : upStep v.re = 0 := by
    rw [upStep, smoothTransition.zero_of_nonpos (by linarith [hx.2])]
  have hw : westStep v.im = 0 := by
    rw [westStep, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hn : downStep v.re = 0 := by
    rw [downStep, smoothTransition.zero_of_nonpos (by linarith [hx.1]), neg_zero]
  simp [hs, hw, hn] at hr hi
  exact Complex.ext hr hi

/-- No point moves farther than `3`. -/
theorem norm_push_sub_le (z : ℝ) (v : ℂ) : ‖push.toFun z v - v‖ ≤ 3 := by
  obtain ⟨a, b, c, ⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, -, -, hr, hi⟩ := push_toFun z v
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hr, hi]
  simp only [upStep, westStep, downStep]
  set p := smoothTransition ((v.re - 207 / 100) * 10)
  set q := smoothTransition ((v.im + a * p - 1 / 5) * 2)
  set r := smoothTransition ((3 / 2 - (v.re + b * (-2 * q))) * 4)
  have hp : 0 ≤ p ∧ p ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hr' : 0 ≤ r ∧ r ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 : |v.re + b * (-2 * q) - v.re| ≤ 2 :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2 : |v.im + a * p + c * -r - v.im| ≤ 1 :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  linarith

/-- The stages of the slot at `3` keep at a distance between `1` and `√2` from `2`. -/
theorem push_slot (z : ℝ) : 1 ≤ ‖push.toFun z (slotPoint 2) - 2‖ ^ 2 ∧
    ‖push.toFun z (slotPoint 2) - 2‖ ^ 2 ≤ 2 := by
  obtain ⟨a, b, c, ⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, hab, hbc, hr, hi⟩ :=
    push_toFun z (slotPoint 2)
  have hs : upStep 3 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hw : westStep 1 = -2 := by
    rw [westStep, smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hn : downStep 1 = -1 := by
    rw [downStep, smoothTransition.one_of_one_le (by norm_num)]
  rw [slotPoint_two] at hr hi
  simp only [hs, zero_add] at hr hi
  rw [slotPoint_two, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat,
    Complex.im_ofNat, sub_zero, hr, hi]
  rcases hbc with rfl | rfl
  · rcases hab with rfl | rfl
    · constructor <;> nlinarith
    · norm_num [hw]
      constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 b1)]
  · obtain rfl : a = 1 := hab.resolve_left one_ne_zero
    norm_num [hw, hn]
    constructor <;> nlinarith [mul_nonneg c0 (sub_nonneg.2 c1)]

theorem push_slot_one : push.toFun 1 (slotPoint 2) = slotPoint 0 := by
  have hs : upStep 3 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hw : westStep 1 = -2 := by
    rw [westStep, smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hn : downStep 1 = -1 := by
    rw [downStep, smoothTransition.one_of_one_le (by norm_num)]
  apply Complex.ext <;>
    simp [push, PlaneMotion.trans_toFun, shearIm, shearRe, slotPoint] <;>
    norm_num [hn, hs, hw, smoothTransition.one_of_one_le]

/-- Off the small disc about `2` the push stays off it. -/
theorem lt_norm_push_sub (z : ℝ) {v : ℂ} (hv : 7 / 100 < ‖v - 2‖) :
    7 / 100 < ‖push.toFun z v - 2‖ := by
  by_contra! h
  have hfix : push.toFun z (push.toFun z v) = push.toFun z v := by
    have hr := (Complex.abs_re_le_norm _).trans h
    have hi := (Complex.abs_im_le_norm _).trans h
    simp [abs_le] at hr hi
    exact push_fixed z ⟨by linarith, by linarith⟩ (by linarith)
  rw [push.injective z hfix] at h
  linarith

/-- The image of the plan holds the disc of radius `6` about `2`. -/
theorem closedBall_subset_image : Metric.closedBall 2 6 ⊆ push.toFun 1 '' plan := by
  intro v hv
  refine ⟨push.invFun 1 v, ?_, push.right_inv 1 v⟩
  have h := norm_push_sub_le 1 (push.invFun 1 v)
  rw [push.right_inv] at h
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  rw [plan, Metric.mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (push.invFun 1 v) v 2,
    norm_sub_rev v (push.invFun 1 v)]

/-- The push does not move a point near the leaf or beside it. -/
theorem push_fixed_of_mem (z : ℝ) {v : ℂ} (hv : v ∈ planRect leafMaps (-5) 7 (-4) 4) :
    push.toFun z v = v := by
  obtain ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, -, hb⟩, rfl⟩ := hv
  refine push_fixed z ?_ ?_
  · show leafMaps 0 a ∈ _
    simp [leafMaps, placeX_eq.1 (a - 10) (by linarith)]
    constructor <;> linarith
  · show placeY b ≤ (7 / 100 : ℝ)
    have := (strictMono_placeMaps 1).monotone hb
    simp [placeMaps, placeY_eq.1 4 (by norm_num)] at this
    linarith

/-- The other points of a bundle or beside the leaf are within `3/100` of `2` or `6` away. -/
theorem other_point_dist {q : ℂ} (hq : q ∈ leafAxis leafMaps ∪ leafSide leafMaps) :
    q ∈ planRect leafMaps (-5) 7 (-4) 4 ∧ (‖q - 2‖ ≤ 3 / 100 ∨ 6 < ‖q - 2‖) := by
  rcases hq with ⟨a, ⟨ha, ha'⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩
  · refine ⟨⟨(a, 0), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩, .inl ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 0 (by norm_num)]
    rw [abs_le]; constructor <;> linarith
  · refine ⟨⟨(0, b), ⟨by norm_num, ⟨by linarith, by linarith⟩⟩, rfl⟩, .inr ?_⟩
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    simp [leafMaps, placeY_eq.2 b (by linarith)]
    rw [abs_of_neg (by linarith)]
    linarith

/-- The tracks in which the slot at `1` runs along `L`. -/
def slotTrack (L : ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  open Classical in if q = slotPoint 0 then L z else q

/-- A family of loops at the slot at `1` at distances between `3/100` and `6` from `2` gives
homotopic tracks. -/
theorem homotopic_slotTrack {S : Set ℂ}
    (hS : S ⊆ {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps))
    (hSC : S ⊆ push.toFun 1 '' plan) {L : ℝ → ℝ → ℂ}
    (hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => L x.1 x.2)
    (hends : ∀ t, ∀ z ∉ Ioo (0 : ℝ) 1, L t z = slotPoint 0)
    (hdist : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 3 / 100 < ‖L t z - 2‖ ∧ ‖L t z - 2‖ ≤ 6)
    {L₀ L₁ : ℝ → ℂ} (h₀ : ∀ z, L 0 z = L₀ z) (h₁ : ∀ z, L 1 z = L₁ z) :
    Homotopic (push.toFun 1 '' plan) S (slotTrack L₀) (slotTrack L₁) := by
  obtain rfl : L 0 = L₀ := funext h₀
  obtain rfl : L 1 = L₁ := funext h₁
  classical
  refine .single (IsHomotopyStep.of_family (Γ := fun t => slotTrack (L t)) (fun q _ => ?_)
    (fun t ht => ⟨fun q _ => ?_, fun q _ z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩)
    (fun _ _ => rfl) fun _ _ => rfl)
  · unfold slotTrack
    split_ifs
    exacts [hsm, contDiff_const]
  · unfold slotTrack
    split_ifs
    exacts [hsm.comp (f := fun z : ℝ => (t, z)) (contDiff_const.prodMk contDiff_id),
      contDiff_const]
  · unfold slotTrack
    split_ifs with h
    exacts [(hends t z hz).trans h.symm, rfl]
  · unfold slotTrack
    split_ifs
    exacts [closedBall_subset_image
      (by simpa [dist_eq_norm] using (hdist t ht z).2), hSC hq]
  · have key : ∀ r ∈ S, r ≠ slotPoint 0 → L t z ≠ r := fun r hr hne e' => by
      obtain ⟨h1, h2⟩ := hdist t ht z
      rcases (other_point_dist ((hS hr).resolve_left fun h => hne h)).2 with h | h <;>
        rw [← e'] at h <;> linarith
    unfold slotTrack at e
    split_ifs at e with h h'
    · exact h.trans h'.symm
    · exact absurd e (key q' hq' h')
    · exact absurd e.symm (key q hq h)
    · exact e

/-- The point at angle `2 π n σ` of the unit circle, `σ` the step at the time `z`. -/
def loopPoint (n : ℤ) (z : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * (n * smoothTransition z)) * Complex.I)

theorem contDiff_loopPoint (n : ℤ) : ContDiff ℝ ∞ (loopPoint n) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_const.mul smoothTransition.contDiff))).mul contDiff_const).cexp

theorem norm_loopPoint (n : ℤ) (z : ℝ) : ‖loopPoint n z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem loopPoint_ends (n : ℤ) {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : loopPoint n z = 1 := by
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · simp [loopPoint, smoothTransition.zero_of_nonpos h]
  · rw [loopPoint, smoothTransition.one_of_one_le h, mul_one,
      show (↑(2 * π * (n : ℝ)) : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]

theorem eastClasp_loopPoint (n : ℤ) (z : ℝ) :
    (eastClasp n).toFun z (slotPoint 2) = 2 + 1 / 4 + 3 / 4 * loopPoint n z := by
  rw [eastClasp_slot, loopPoint]
  generalize 2 * π * (↑n * smoothTransition z) = φ
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> norm_num

theorem norm_add_mul_loopPoint {n : ℤ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (z : ℝ) :
    r - p ≤ ‖(p : ℂ) + (r : ℂ) * loopPoint n z‖ ∧ ‖(p : ℂ) + (r : ℂ) * loopPoint n z‖ ≤ r + p := by
  have n1 : ‖(p : ℂ)‖ = p := by rw [Complex.norm_real, Real.norm_of_nonneg hp]
  have n2 : ‖(r : ℂ) * loopPoint n z‖ = r := by
    rw [norm_mul, norm_loopPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have h1 := norm_add_le (p : ℂ) ((r : ℂ) * loopPoint n z)
  have h2 := norm_sub_le ((p : ℂ) + (r : ℂ) * loopPoint n z) (p : ℂ)
  rw [add_sub_cancel_left] at h2
  constructor <;> linarith

theorem slotPoint_two_eq : slotPoint 2 = 2 + 1 := by
  rw [slotPoint_two]
  apply Complex.ext <;> simp; norm_num

theorem slotPoint_zero_eq : slotPoint 0 = 2 + -1 := by
  apply Complex.ext <;> simp [slotPoint]; norm_num

theorem norm_push_sub_two_le (t : ℝ) {v : ℂ} (hv : ‖v - 2‖ ≤ 3 / 2) :
    ‖push.toFun t v - 2‖ ≤ 9 / 2 := by
  linarith [norm_sub_le_norm_sub_add_norm_sub (push.toFun t v) v 2, norm_push_sub_le t v]

/-- The image of the circle of the turn may be centred. -/
theorem homotopic_centred {S : Set ℂ}
    (hS : S ⊆ {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps))
    (hSC : S ⊆ push.toFun 1 '' plan) (n : ℤ) :
    Homotopic (push.toFun 1 '' plan) S
      (slotTrack fun z => push.toFun 1 (2 + 1 / 4 + 3 / 4 * loopPoint n z))
      (slotTrack fun z => push.toFun 1 (2 + loopPoint n z)) := by
  refine homotopic_slotTrack hS hSC
    (L := fun t z => push.toFun 1 (2 + ((((1 - t) / 4 : ℝ) : ℂ) +
      ((3 / 4 + t / 4 : ℝ) : ℂ) * loopPoint n z)))
    ?_ (fun t z hz => ?_) (fun t ht z => ?_) (fun z => ?_) fun z => ?_
  · exact push.contDiff_toFun_comp le_rfl contDiff_const (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).div_const _)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_fst.div_const _))).mul
          ((contDiff_loopPoint n).comp contDiff_snd))))
  · rw [← push_slot_one, slotPoint_two_eq, loopPoint_ends n hz]
    congr 1
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := norm_add_mul_loopPoint (n := n) (p := (1 - t) / 4) (r := 3 / 4 + t / 4)
      (by linarith [ht.2]) (by linarith [ht.1]) z
    set w : ℂ := (((1 - t) / 4 : ℝ) : ℂ) + ((3 / 4 + t / 4 : ℝ) : ℂ) * loopPoint n z
    have hw : ‖2 + w - 2‖ = ‖w‖ := by rw [add_sub_cancel_left]
    have h := lt_norm_push_sub 1 (v := 2 + w) (by rw [hw]; linarith [ht.1, ht.2])
    have h' := norm_push_sub_two_le 1 (v := 2 + w) (by rw [hw]; linarith [ht.1, ht.2])
    constructor <;> linarith
  · congr 1
    push_cast
    ring
  · norm_num

/-- The push of the centred circle may be taken back through the stages of the push, turned and
shrunk about `2`. -/
theorem homotopic_stages {S : Set ℂ}
    (hS : S ⊆ {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps))
    (hSC : S ⊆ push.toFun 1 '' plan) (n : ℤ) :
    Homotopic (push.toFun 1 '' plan) S (slotTrack fun z => 2 - loopPoint n z)
      (slotTrack fun z => push.toFun 1 (2 + loopPoint n z)) := by
  set k : ℝ → ℂ := fun t => -1 / (push.toFun t (slotPoint 2) - 2) with hkdef
  have hk : ∀ t, push.toFun t (slotPoint 2) - 2 ≠ 0 ∧ 7 / 10 ≤ ‖k t‖ ∧ ‖k t‖ ≤ 1 := fun t => by
    obtain ⟨h1, h2⟩ := push_slot t
    have hkn : ‖k t‖ = 1 / ‖push.toFun t (slotPoint 2) - 2‖ := by simp [hkdef]
    set x := push.toFun t (slotPoint 2) - 2
    have h0 : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    have h3 : ‖x‖ ≤ 10 / 7 := by nlinarith [norm_nonneg x]
    refine ⟨fun h => by rw [h, norm_zero] at h0; linarith, ?_, ?_⟩ <;> rw [hkn]
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · exact (div_le_one (by linarith)).2 h0
  refine homotopic_slotTrack hS hSC
    (L := fun t z => 2 + (push.toFun t (2 + loopPoint n z) - 2) * k t)
    ?_ (fun t z hz => ?_) (fun t ht z => ?_) (fun z => ?_) fun z => ?_
  · have c1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => push.toFun x.1 (2 + loopPoint n x.2) :=
      push.contDiff_toFun_comp le_rfl contDiff_fst
        (contDiff_const.add ((contDiff_loopPoint n).comp contDiff_snd))
    have c2 : ContDiff ℝ ∞ fun t : ℝ => push.toFun t (slotPoint 2) :=
      push.contDiff_toFun_comp le_rfl contDiff_id contDiff_const
    have c3 : ContDiff ℝ ∞ k := by
      simp only [hkdef, div_eq_mul_inv]
      exact contDiff_const.mul ((c2.sub contDiff_const).inv fun t => (hk t).1)
    exact contDiff_const.add ((c1.sub contDiff_const).mul (c3.comp contDiff_fst))
  · rw [slotPoint_zero_eq, loopPoint_ends n hz, ← slotPoint_two_eq, hkdef]
    congr 1
    rw [mul_comm]
    exact div_mul_cancel₀ _ (hk t).1
  · have hv : ‖2 + loopPoint n z - 2‖ = 1 := by rw [add_sub_cancel_left, norm_loopPoint]
    have h := lt_norm_push_sub t (v := 2 + loopPoint n z) (by rw [hv]; norm_num)
    have h' := norm_push_sub_two_le t (v := 2 + loopPoint n z) (by rw [hv]; norm_num)
    obtain ⟨-, k1, k2⟩ := hk t
    rw [add_sub_cancel_left, norm_mul]
    constructor <;> nlinarith [norm_nonneg (k t)]
  · simp [hkdef, PlaneMotion.toFun_zero, slotPoint_two_eq]
    ring
  · simp [hkdef, push_slot_one, slotPoint_zero_eq]

/-- The unit circle through `1` may be shrunk to the circle of the clasp. -/
theorem homotopic_claspCircle {S : Set ℂ}
    (hS : S ⊆ {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps))
    (hSC : S ⊆ push.toFun 1 '' plan) (n : ℤ) :
    Homotopic (push.toFun 1 '' plan) S (slotTrack fun z => 2 - loopPoint n z)
      (slotTrack fun z => 7 / 4 - 3 / 4 * loopPoint n z) := by
  refine homotopic_slotTrack hS hSC
    (L := fun t z => 2 - (((t / 4 : ℝ) : ℂ) + ((1 - t / 4 : ℝ) : ℂ) * loopPoint n z))
    ?_ (fun t z hz => ?_) (fun t ht z => ?_) (fun z => ?_) fun z => ?_
  · exact contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_fst.div_const _))).mul
        ((contDiff_loopPoint n).comp contDiff_snd)))
  · rw [slotPoint_zero_eq, loopPoint_ends n hz]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := norm_add_mul_loopPoint (n := n) (p := t / 4) (r := 1 - t / 4)
      (by linarith [ht.1]) (by linarith [ht.2]) z
    rw [sub_sub_cancel_left, norm_neg]
    constructor <;> linarith [ht.1, ht.2]
  · simp
  · norm_num
    ring

/-- The turn of the slot at `3`, seen through the push, is homotopic to the clasp of the slot at
`1`. -/
theorem homotopic_pushed {n : ℤ} {F : PlaneMotion}
    (hF : ∀ z v, F.toFun z v = turn (middle 0 + ((1 / 4 : ℝ) : ℂ)) (1 / 8) (1 / 2) (5 / 8)
      (9 / 10) (n * smoothTransition z) v)
    {S : Set ℂ} (hS : S ⊆ {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps))
    (hSC : S ⊆ push.toFun 1 '' plan) (hFfix : ∀ q ∈ S, q ≠ slotPoint 0 → ∀ z, F.toFun z q = q) :
    Homotopic (push.toFun 1 '' plan) S ((eastClasp n).changeCoordinates push).tracks F.tracks := by
  have h₁ := homotopic_centred hS hSC n
  have h₂ := homotopic_stages hS hSC n
  have h₃ := homotopic_claspCircle hS hSC n
  refine ((Homotopic.of_eq h₁.left fun q hq => ?_).symm.trans h₁).trans
    ((h₂.symm.trans h₃).trans (.of_eq h₃.right fun q hq => ?_))
  · funext z
    unfold slotTrack
    split_ifs with h
    · subst h
      rw [PlaneMotion.tracks_changeCoordinates, PlaneMotion.mapTracks,
        show push.invFun 1 (slotPoint 0) = slotPoint 2 by rw [← push_slot_one, push.left_inv],
        PlaneMotion.tracks, eastClasp_loopPoint]
    · have hm := (hS hq).resolve_left fun h' => h h'
      have hp := push_fixed_of_mem 1 (other_point_dist hm).1
      rw [PlaneMotion.tracks_changeCoordinates, PlaneMotion.mapTracks, PlaneMotion.tracks,
        show push.invFun 1 q = q from push.injective 1 (by rw [push.right_inv, hp]),
        eastClasp_fixed n (hm.imp (fun h' => leafAxis_subset_planRect h') id) z, hp]
  · funext z
    unfold slotTrack
    split_ifs with h
    · subst h
      rw [PlaneMotion.tracks, hF, turn, smoothCutOff_eq_one (by norm_num) (by norm_num)
        (by rw [Complex.sq_norm, Complex.normSq_apply]; simp [slotPoint, middle]; norm_num)]
      simp only [mul_one, loopPoint]
      generalize 2 * π * (↑n * smoothTransition z) = φ
      apply Complex.ext <;> simp [slotPoint, middle] <;> norm_num <;> ring
    · exact (hFfix q hq h z).symm

theorem claspMotion_formula (F : PlaneMotion)
    (hF : F = claspMotion 0 ∨ F = (claspMotion 0).symm) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∀ z v, F.toFun z v =
      turn (middle 0 + ((1 / 4 : ℝ) : ℂ)) (1 / 8) (1 / 2) (5 / 8) (9 / 10)
        (n * smoothTransition z) v := by
  rcases hF with rfl | rfl
  · exact ⟨1, .inl rfl, fun _ _ => rfl⟩
  · refine ⟨-1, .inr rfl, fun z v => ?_⟩
    simp only [claspMotion, twist, PlaneMotion.symm_toFun, PlaneMotion.turn_turn,
      smoothTransition.one, smoothTransition_one_sub]
    congr 1
    push_cast
    ring

/-- For the clasp of the slot at `1` round the one at `2`, and for its inverse, a tree of degree
one with a bundle at the leaf over the slot at `2` realises it. -/
theorem exists_realises_claspMotion (F : PlaneMotion)
    (hF : F = claspMotion 0 ∨ F = (claspMotion 0).symm) :
    ∃ T v C, T.treeDegree = 1 ∧ Metric.closedBall 2 6 ⊆ C ∧
      Realises T v leafMaps C {slotPoint 0} F := by
  obtain ⟨n, hn, hform⟩ := claspMotion_formula F hF
  obtain ⟨T, v, hT, hdeg⟩ := (realises_tree hn).exists_changeCoordinates push contDiff_leafMaps
    strictMono_leafMaps rfl
    (fun a ha b hb => push_fixed_of_mem 1 ⟨(a, b), ⟨ha, abs_le.1 hb⟩, rfl⟩)
  rw [image_singleton, push_slot_one] at hT
  refine ⟨T, v, _, hdeg.trans (treeDegree_tree _), closedBall_subset_image, ?_⟩
  set c : ℂ := middle 0 + ((1 / 4 : ℝ) : ℂ) with hc
  have hdist : ∀ w : ℂ, ‖w - c‖ ^ 2 = (w.re - 7 / 4) ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hc, middle]
    ring
  have hfix : ∀ w ∈ planRect leafMaps (-3) 6 (-2) 2 ∪ leafSide leafMaps, ∀ z,
      F.toFun z w = w := fun w hw z => by
    rw [hform]
    refine PlaneMotion.turn_of_profile_eq_zero ?_ _
    rcases hw with ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩
    · refine smoothCutOff_eq_zero_of_le (by norm_num) ?_
      rw [hdist]
      simp [leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 b (by linarith [hb.1])]
      nlinarith [hb.1, hb.2]
    · refine smoothCutOff_eq_zero_of_ge (by norm_num) ?_
      rw [hdist]
      simp [leafMaps, placeY_eq.2 b (by linarith)]
      nlinarith
  have hsupp : F.SupportedIn (push.toFun 1 '' plan \ planRect leafMaps (-3) 6 (-2) 2) :=
    fun z w hw => by
      by_cases hr : w ∈ planRect leafMaps (-3) 6 (-2) 2
      · exact hfix w (.inl hr) z
      rw [hform]
      refine PlaneMotion.turn_of_profile_eq_zero (smoothCutOff_eq_zero_of_ge (by norm_num) ?_) _
      rw [hdist]
      by_contra hlt
      refine hw ⟨closedBall_subset_image ?_, hr⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp
      have h1 : |w.re - 2| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have h2 : |w.im| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      linarith
  refine hT.congr hsupp (fun w hw => hfix w (.inr hw) 1) (fun w hw => ?_) fun R hR Q hQ hfin => ?_
  · rw [mem_singleton_iff.1 hw, hform, smoothTransition.one, turn,
      smoothCutOff_eq_one (by norm_num) (by norm_num)
        (by rw [hdist]; simp [slotPoint]; norm_num), mul_one,
      show (↑(2 * π * ((n : ℝ) * 1)) : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul, add_sub_cancel]
  · have hS : {slotPoint 0} ∪ R ∪ Q ⊆
        {slotPoint 0} ∪ (leafAxis leafMaps ∪ leafSide leafMaps) := by
      rw [union_assoc]
      exact union_subset_union le_rfl (union_subset_union hR hQ)
    refine homotopic_pushed hform hS (fun q hq => ?_) fun q hq hne z => ?_
    · rcases hS hq with h | h
      · refine closedBall_subset_image ?_
        rw [mem_singleton_iff.1 h, Metric.mem_closedBall, dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp [slotPoint]; norm_num
      · refine ⟨q, interior_subset ?_, push_fixed_of_mem 1 (other_point_dist h).1⟩
        rcases h with ⟨a, ⟨ha, ha'⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩
        · refine mem_interior_plan ?_ ?_ <;>
            simp [leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 0 (by norm_num)]
          · rw [abs_le]
            constructor <;> linarith
          · norm_num
        · refine mem_interior_plan ?_ ?_ <;>
            simp [leafMaps, placeX_eq.1 (-10) (by norm_num),
              placeY_eq.2 b (by linarith : b ≤ -(5 / 2))]
          · norm_num
          · rw [abs_le]
            constructor <;> linarith
    · exact hfix q (((hS hq).resolve_left fun h => hne h).imp
        (fun h => leafAxis_subset_planRect h) id) z

end Canon.Clasper.ChordBundle
