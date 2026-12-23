import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Slide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.State

/-!
# One crossing of a slide

In a collar which is affine across the core of the upper band, the lower core is brought close
under one crossing, slid over the upper core, and raised above it. So the stage with some
crossings raised is Kirby equivalent to that with one more.

## Main definitions

* `SignedBand.Crossings.raisedStage`: the first `m` crossings are raised.

## Main results

* `LayerCollar.isKirbyEquivalent_raisedStage`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open LayerCrossing (phase archHeight bandParam)
open Real (smoothTransition)

namespace LayerCrossing

/-- One for `|p| ≤ 9 η`, zero for `10 η ≤ |p|`. -/
def nearBump (η p : ℝ) : ℝ := smoothTransition (10 - p / η) * smoothTransition (10 + p / η)

/-- The passage from time zero to one, over `|p| < η`. -/
def riseShift (η p : ℝ) : ℝ := smoothTransition ((p / η + 1) / 2)

/-- The height of the arch above its ends. -/
def archRise (η p : ℝ) : ℝ := η * (archHeight (bandParam (p / η)) + 1)

variable {η p : ℝ}

theorem contDiff_nearBump : ContDiff ℝ ∞ (nearBump η) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const η))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const η)))

theorem nearBump_mem : nearBump η p ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem nearBump_of_le (hη : 0 < η) (h : |p| ≤ 9 * η) : nearBump η p = 1 := by
  rw [abs_le] at h
  have h1 : p / η ≤ 9 := by rw [div_le_iff₀ hη]; linarith
  have h2 : -9 ≤ p / η := by rw [le_div_iff₀ hη]; linarith
  rw [nearBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem nearBump_of_ge (hη : 0 < η) (h : 10 * η ≤ |p|) : nearBump η p = 0 := by
  rcases le_abs.1 h with h | h
  · have : 10 ≤ p / η := by rw [le_div_iff₀ hη]; linarith
    rw [nearBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have : p / η ≤ -10 := by rw [div_le_iff₀ hη]; linarith
    rw [nearBump, Real.smoothTransition.zero_of_nonpos (x := 10 + p / η) (by linarith), mul_zero]

theorem contDiff_riseShift : ContDiff ℝ ∞ (riseShift η) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.div_const η).add contDiff_const).div_const 2)

theorem exists_riseShift_eq (hη : 0 < η) (h : η ≤ |p|) : ∃ m : ℤ, riseShift η p = m := by
  rcases le_abs.1 h with h | h
  · have : 1 ≤ p / η := by rw [le_div_iff₀ hη]; linarith
    exact ⟨1, by rw [riseShift, Real.smoothTransition.one_of_one_le (by linarith)]; simp⟩
  · have : p / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
    exact ⟨0, by rw [riseShift, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp⟩

theorem contDiff_archRise : ContDiff ℝ ∞ (archRise η) :=
  contDiff_const.mul (((contDiff_archHeight.comp contDiff_bandParam).comp
    (contDiff_id.div_const η)).add contDiff_const)

theorem archRise_mem (hη : 0 < η) : archRise η p ∈ Icc (0 : ℝ) (2 * η) := by
  have h := archHeight_mem (bandParam (p / η))
  constructor <;> rw [archRise] <;> nlinarith [h.1, h.2]

theorem archRise_of_ge (hη : 0 < η) (h : 3 * η ≤ |p|) : archRise η p = 0 := by
  have : archHeight (bandParam (p / η)) = -1 := by
    refine archHeight_of_out ?_
    rcases le_abs.1 h with h | h
    · have : 3 ≤ p / η := by rw [le_div_iff₀ hη]; linarith
      right
      rw [bandParam_of_ge (by linarith)]
      linarith
    · have : p / η ≤ -3 := by rw [div_le_iff₀ hη]; linarith
      left
      rw [bandParam_of_le (by linarith)]
      linarith
  rw [archRise, this]
  ring

theorem archRise_zero (η : ℝ) : archRise η 0 = 2 * η := by
  rw [archRise, zero_div, bandParam_of_le (by norm_num),
    archHeight_of_mid (by norm_num) (by norm_num)]
  ring

theorem exists_mem_image {T : ℝ → ℝ} (hc : Continuous T) (hi : Injective T) {r t : ℝ} (hr : 0 ≤ r) :
    t ∈ Ioo (min (T (-r)) (T r)) (max (T (-r)) (T r)) ↔ ∃ p, |p| < r ∧ T p = t := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := intermediate_value_uIcc hc.continuousOn (Ioo_subset_Icc_self h)
    rw [uIcc_of_le (by linarith)] at hp
    refine ⟨p, abs_lt.2 ⟨lt_of_le_of_ne hp.1 fun e => ?_, lt_of_le_of_ne hp.2 fun e => ?_⟩, rfl⟩
    · rw [← e] at h
      rcases min_choice (T (-r)) (T r) with h' | h' <;>
        rcases max_choice (T (-r)) (T r) with h'' | h'' <;> rw [h', h''] at h <;>
        linarith [h.1, h.2]
    · rw [e] at h
      rcases min_choice (T (-r)) (T r) with h' | h' <;>
        rcases max_choice (T (-r)) (T r) with h'' | h'' <;> rw [h', h''] at h <;>
        linarith [h.1, h.2]
  · rintro ⟨p, hp, rfl⟩
    rw [abs_lt] at hp
    rcases hc.strictMono_of_inj hi with hm | hm
    · exact ⟨(min_le_left _ _).trans_lt (hm hp.1), (hm hp.2).trans_le (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans_lt (hm hp.2), (hm hp.1).trans_le (le_max_left _ _)⟩

end LayerCrossing

open LayerCrossing

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {a b : SignedBand F}

namespace SignedBand.Crossings

variable (C : Crossings a b) {η : ℝ} (hη : 0 < η) (hη' : 11 * η ≤ 1)

/-- The upper band's start and framing at the share `w` of the way from those of the layered link
to those of the window at the crossing starting at `x`. -/
def windowAngle (_ : Crossings a b) (w t : ℝ) : ℝ :=
  (1 - w) * (-((b.sign : ℤ) : ℝ) * t) + w * phase (-((b.sign : ℤ) : ℝ) * t)

theorem windowAngle_add_one (w t : ℝ) :
    C.windowAngle w (t + 1) = C.windowAngle w t - ((b.sign : ℤ) : ℝ) := by
  rw [windowAngle, windowAngle, show -((b.sign : ℤ) : ℝ) * (t + 1) =
    -((b.sign : ℤ) : ℝ) * t + ((-(b.sign : ℤ) : ℤ) : ℝ) by push_cast; ring, phase_add_int]
  push_cast
  ring

theorem contDiff_windowAngle : ContDiff ℝ ∞ (uncurry C.windowAngle) :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul contDiff_snd)).add
    (contDiff_fst.mul (contDiff_phase.comp (contDiff_const.mul contDiff_snd)))

include hη in
/-- Shifted crossings are higher than the others near the core. -/
private theorem apart_of_sides {up : Fin C.num → Prop} [DecidablePred up] {H : Fin C.num → ℝ → ℝ}
    (h : ∀ l l' p, up l → ¬ up l' → |p| < η → H l' p < H l p) (l l' : Fin C.num) (p : ℝ) (m : ℤ)
    (hl : l ≠ l')
    (e : C.place l' + (b.sign : ℤ) * (if up l' then riseShift η p else 0) =
      C.place l + (b.sign : ℤ) * (if up l then riseShift η p else 0) + m) :
    H l p ≠ H l' p := by
  rcases lt_or_ge |p| η with hp | hp
  · split_ifs at e with h' h'' h''
    · exact absurd (C.place_injective l l' m (by linarith)) hl
    · exact (h l' l p h' h'' hp).ne
    · exact (h l l' p h'' h' hp).ne'
    · exact absurd (C.place_injective l l' m (by linarith)) hl
  · obtain ⟨k, hk⟩ := exists_riseShift_eq hη hp
    have hi : ∀ l, ∃ k : ℤ, (if up l then riseShift η p else 0) = k := fun l => by
      split_ifs
      exacts [⟨k, hk⟩, ⟨0, by simp⟩]
    obtain ⟨k₁, h₁⟩ := hi l
    obtain ⟨k₂, h₂⟩ := hi l'
    rw [h₁, h₂] at e
    exact absurd (C.place_injective l l' ((b.sign : ℤ) * (k₁ - k₂) + m) (by push_cast; linarith)) hl

/-- A stage with the crossings in `up` shifted, at heights `H`, the upper band at share `w` of the
way to the window at `x`. -/
def sidedStage (up : Fin C.num → Prop) [DecidablePred up] (H : Fin C.num → ℝ → ℝ) (x : ℝ) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (hH : ∀ l, ContDiff ℝ ∞ (H l))
    (hout : ∀ l p, 1 < |p| → H l p = -1) (hmem : ∀ l p, H l p ∈ Ico (-1 : ℝ) 1)
    (hzero : ∀ l, H l 0 ≠ 0) (hside : ∀ l l' p, up l → ¬ up l' → |p| < η → H l' p < H l p) :
    C.Stage where
  shift l p := if up l then riseShift η p else 0
  height := H
  contDiff_shift l := by
    split_ifs
    exacts [contDiff_riseShift, contDiff_const]
  contDiff_height := hH
  of_out l p hp := by
    refine ⟨hout l p hp, ?_⟩
    split_ifs
    exacts [exists_riseShift_eq hη (by linarith), ⟨0, by simp⟩]
  height_mem := hmem
  height_zero_ne := hzero
  apart := C.apart_of_sides hη hside
  offset := w * x
  angle := C.windowAngle w
  contDiff_angle := C.contDiff_windowAngle.comp (contDiff_const.prodMk contDiff_id)
  angle_add_one := C.windowAngle_add_one w
  size := 1 - w + w * η
  size_pos := by
    rcases hw.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [hw.2]

/-- The height of a crossing at the shares `s` of dipping, `r` of the arch and `q` of lifting. -/
def pathHeight (η s r q p : ℝ) : ℝ :=
  -1 + s * (1 - η) * nearBump η p + r * archRise η p + q * (1 + 9 * η) * nearBump η p

theorem pathHeight_out (hη : 0 < η) {s r q p : ℝ}
    (hp : 10 * η ≤ |p|) : pathHeight η s r q p = -1 := by
  rw [pathHeight, nearBump_of_ge hη hp, archRise_of_ge hη (by linarith)]
  ring

theorem pathHeight_mem (hη : 0 < η) (hη' : 11 * η ≤ 1) {s r q p : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hsq : s + q ≤ 1) (hrs : r ≤ s) : pathHeight η s r q p ∈ Ico (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := nearBump_mem (η := η) (p := p)
  obtain ⟨a0, a1⟩ := archRise_mem (η := η) (p := p) hη
  have e1 : 0 ≤ s * (1 - η) * nearBump η p := mul_nonneg (mul_nonneg hs (by linarith)) h0
  have e2 : 0 ≤ r * archRise η p := mul_nonneg hr a0
  have e3 : 0 ≤ q * (1 + 9 * η) * nearBump η p := mul_nonneg (mul_nonneg hq (by linarith)) h0
  have f1 : s * (1 - η) * nearBump η p ≤ s * (1 - η) :=
    mul_le_of_le_one_right (mul_nonneg hs (by linarith)) h1
  have f2 : r * archRise η p ≤ s * (2 * η) := mul_le_mul hrs a1 a0 hs
  have f3 : q * (1 + 9 * η) * nearBump η p ≤ q * (1 + 9 * η) :=
    mul_le_of_le_one_right (mul_nonneg hq (by linarith)) h1
  constructor <;> rw [pathHeight] <;> nlinarith

theorem pathHeight_mid (hη : 0 < η) {s r q p : ℝ} (hp : |p| ≤ 9 * η) :
    pathHeight η s r q p = -1 + s * (1 - η) + r * archRise η p + q * (1 + 9 * η) := by
  rw [pathHeight, nearBump_of_le hη hp, mul_one, mul_one]

theorem contDiff_pathHeight : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ =>
    pathHeight η x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  ((contDiff_const.add (((contDiff_fst.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_nearBump.comp contDiff_snd))).add
    (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).mul
      (contDiff_archRise.comp contDiff_snd))).add
    ((((contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).mul contDiff_const).mul
      (contDiff_nearBump.comp contDiff_snd))

/-- The crossing `j` at the shares `(s, r, q)`, those before it lifted, those after it low. -/
def stepHeight (η : ℝ) (j : ℕ) (s r q : ℝ) (l : Fin C.num) : ℝ → ℝ :=
  pathHeight η (if (l : ℕ) = j then s else 0) (if (l : ℕ) = j then r else 0)
    (if (l : ℕ) = j then q else if (l : ℕ) < j then 1 else 0)

variable (j : ℕ) {s r q : ℝ}

/-- A stage of the slide at crossing `j`. -/
def stepStage (up : ℕ) (x : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hsq : s + q ≤ 1) (hrs : r ≤ s)
    (hcase : up = j ∧ r = 0 ∧ q = 0 ∨ up = j + 1 ∧ s + q = 1 ∧ r = s) : C.Stage :=
  C.sidedStage hη hη' (fun l => (l : ℕ) < up) (C.stepHeight η j s r q) x hw
    (fun l => (contDiff_pathHeight (η := η)).comp ((contDiff_const (c :=
      ((if (l : ℕ) = j then s else 0, if (l : ℕ) = j then r else 0,
        if (l : ℕ) = j then q else if (l : ℕ) < j then 1 else 0) : ℝ × ℝ × ℝ))).prodMk contDiff_id))
    (fun l p hp => pathHeight_out hη (by linarith))
    (fun l p => by
      refine pathHeight_mem hη hη' ?_ ?_ ?_ ?_ ?_ <;> split_ifs <;> linarith)
    (fun l => by
      rw [stepHeight, pathHeight_mid hη (by simp; linarith), archRise_zero]
      rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> split_ifs <;> nlinarith)
    fun l l' p hl hl' hp => by
      obtain ⟨a0, a1⟩ := archRise_mem (η := η) (p := p) hη
      rw [stepHeight, stepHeight, pathHeight_mid hη (by linarith), pathHeight_mid hη (by linarith)]
      rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> split_ifs <;>
        first | (exfalso; omega) | nlinarith

/-- The stage with the first `m` crossings raised. -/
def raisedStage (m : ℕ) : C.Stage :=
  C.stepStage hη hη' m m 0 (w := 0) (s := 0) (r := 0) (q := 0) ⟨le_rfl, zero_le_one⟩ le_rfl le_rfl
    le_rfl (by norm_num) le_rfl (.inl ⟨rfl, rfl, rfl⟩)

end SignedBand.Crossings

namespace LayerCollar

variable [T2Space F] (c : LayerCollar F) (u v : List (SignedBand F))
  {C : SignedBand.Crossings a b} {η : ℝ} (hη : 0 < η) (hη' : 11 * η ≤ 1)

/-- Stages with equal shifts, heights and upper data have equal links. -/
theorem stageLink_congr {S S' : C.Stage} (h₁ : S.shift = S'.shift) (h₂ : S.height = S'.height)
    (h₃ : S.offset = S'.offset) (h₄ : S.angle = S'.angle) (h₅ : S.size = S'.size) :
    c.stageLink u v S = c.stageLink u v S' := by
  obtain ⟨⟩ := S; obtain ⟨⟩ := S'
  subst h₁ h₂ h₃ h₄ h₅
  rfl

/-- The curves of a crossing window: the chart round the upper core at the crossing at `x`. -/
private def windowChart (b : SignedBand F) (η : ℝ) (k : ℕ) (x : ℝ) (q : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  c.thickBand b ((k : ℝ) + 1) ((x + -((b.sign : ℤ) : ℝ) * q.1, η * q.2.re), η * q.2.im)

omit [T2Space F] in
private theorem fderiv_windowChart (k : ℕ) (x : ℝ) (q v : ℝ × ℂ) :
    fderiv ℝ (c.windowChart b η k x) q v =
      fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
        ((x + -((b.sign : ℤ) : ℝ) * q.1, η * q.2.re), η * q.2.im)
        ((-((b.sign : ℤ) : ℝ) * v.1, η * v.2.re), η * v.2.im) := by
  have hA : HasFDerivAt (fun q : ℝ × ℂ =>
      ((x + -((b.sign : ℤ) : ℝ) * q.1, η * q.2.re), η * q.2.im))
      ((((-((b.sign : ℤ) : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (η • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))).prod
          (η • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) q :=
    (((hasFDerivAt_fst.const_mul _).const_add x).prodMk
      ((Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_snd).const_mul η)).prodMk
        ((Complex.imCLM.hasFDerivAt.comp q hasFDerivAt_snd).const_mul η)
  have h := (((c.contDiff_thickBand b ((k : ℝ) + 1)).differentiable (by simp) _).hasFDerivAt.comp q hA).fderiv
  rw [show c.windowChart b η k x = c.thickBand b ((k : ℝ) + 1) ∘ fun q : ℝ × ℂ =>
    ((x + -((b.sign : ℤ) : ℝ) * q.1, η * q.2.re), η * q.2.im) from rfl, h]
  simp

/-- The position of the lower letter in the word. -/
private def lowIndex (u v : List (SignedBand F)) (a b : SignedBand F) :
    Fin (u ++ a :: b :: v).length := ⟨u.length, by simp⟩

/-- The position of the upper letter in the word. -/
private def highIndex (u v : List (SignedBand F)) (a b : SignedBand F) :
    Fin (u ++ a :: b :: v).length := ⟨u.length + 1, by simp⟩

variable (j : Fin C.num)

/-- The stage dipped under the core at crossing `j`. -/
private def dippedStage : C.Stage :=
  C.stepStage hη hη' (j : ℕ) (j : ℕ) (C.place j) (w := 1) (s := 1) (r := 0) (q := 0)
    ⟨zero_le_one, le_rfl⟩ zero_le_one le_rfl le_rfl (by norm_num) zero_le_one
    (.inl ⟨rfl, rfl, rfl⟩)

/-- The stage with the arch over the core at crossing `j`. -/
private def archedStage : C.Stage :=
  C.stepStage hη hη' (j : ℕ) ((j : ℕ) + 1) (C.place j) (w := 1) (s := 1) (r := 1) (q := 0)
    ⟨zero_le_one, le_rfl⟩ zero_le_one zero_le_one le_rfl (by norm_num) le_rfl
    (.inr ⟨rfl, by norm_num, rfl⟩)

omit [T2Space F] in
private theorem windowAngle_one (t : ℝ) :
    C.windowAngle 1 t = phase (-((b.sign : ℤ) : ℝ) * t) := by
  simp [SignedBand.Crossings.windowAngle]

omit [T2Space F] in
private theorem dipped_height {l : Fin C.num} {p : ℝ} (hp : |p| ≤ 9 * η) :
    (dippedStage hη hη' j).height l p =
      if (l : ℕ) = (j : ℕ) then -η else if (l : ℕ) < (j : ℕ) then 9 * η else -1 := by
  show C.stepHeight η j 1 0 0 l p = _
  rw [SignedBand.Crossings.stepHeight, SignedBand.Crossings.pathHeight_mid hη hp]
  split_ifs <;> ring

/-- The window of the crossing `j` in the dipped stage, in a collar affine across the core. -/
private def window {R : ℝ} (hR : 8 * η ≤ R)
    (hlin : ∀ x p y, |p| ≤ R → |y| ≤ R → c.thickBand b ((u.length : ℝ) + 1) ((x, p), y) =
      c.thickBand b ((u.length : ℝ) + 1) ((x, 0), 0) +
        fderiv ℝ (c.thickBand b ((u.length : ℝ) + 1)) ((x, 0), 0) ((0, p), y)) :
    CrossingWindow (c.stageLink u v (dippedStage hη hη' j)) (lowIndex u v a b)
      (highIndex u v a b) where
  chart := c.windowChart b η u.length (C.place j)
  start := min (C.time j (-(9 * η))) (C.time j (9 * η))
  stop := max (C.time j (-(9 * η))) (C.time j (9 * η))
  innerStart := min (C.time j (-(8 * η))) (C.time j (8 * η))
  innerStop := max (C.time j (-(8 * η))) (C.time j (8 * η))
  pos t := C.height t / η
  sense := -b.sign
  ne h := by simpa [lowIndex, highIndex] using congrArg Fin.val h
  contDiff_chart := (c.contDiff_thickBand b _).comp
    (((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))).prodMk
        (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)))
  periodic_chart t w := by
    simp only [windowChart]
    have h := c.thickBand_add_int b ((u.length : ℝ) + 1)
      ((C.place j + -((b.sign : ℤ) : ℝ) * t, η * w.re), η * w.im) (-(b.sign : ℤ))
    rw [← h]
    simp [mul_add, add_assoc]
  injective_mod x y h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (c.injective h)
    obtain ⟨h3, m, h4⟩ := b.isAnnularBand.injective_mod _ _ h1
    simp only [add_right_inj, mul_eq_mul_left_iff, hη.ne', or_false] at h2 h3
    simp only at h4
    refine ⟨Complex.ext h3 h2, -(b.sign : ℤ) * m, ?_⟩
    have hs : ((b.sign : ℤ) : ℝ) * ((b.sign : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    push_cast
    linear_combination -((b.sign : ℤ) : ℝ) * h4 - (y.1 - x.1) * hs
  injective_fderiv x v w h := by
    rw [c.fderiv_windowChart, c.fderiv_windowChart] at h
    simpa [Prod.ext_iff, Complex.ext_iff, hη.ne',
      and_assoc] using c.injective_fderiv_thickBand b _ _ h
  affine t w hw := by
    have hre : |η * w.re| ≤ R := by
      rw [abs_mul, abs_of_pos hη]
      nlinarith [Complex.abs_re_le_norm w]
    have him : |η * w.im| ≤ R := by
      rw [abs_mul, abs_of_pos hη]
      nlinarith [Complex.abs_im_le_norm w]
    rw [c.fderiv_windowChart]
    simp [windowChart, hlin _ _ _ hre him]
  start_lt := by
    rcases (C.contDiff_time j).continuous.strictMono_of_inj
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) with hm | hm
    · rw [min_eq_left (hm.monotone (by linarith)), min_eq_left (hm.monotone (by linarith))]
      exact hm (by linarith)
    · rw [min_eq_right (hm.antitone (by linarith)), min_eq_right (hm.antitone (by linarith))]
      exact hm (by linarith)
  inner_le := min_le_max
  lt_stop := by
    rcases (C.contDiff_time j).continuous.strictMono_of_inj
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) with hm | hm
    · rw [max_eq_right (hm.monotone (by linarith)), max_eq_right (hm.monotone (by linarith))]
      exact hm (by linarith)
    · rw [max_eq_left (hm.antitone (by linarith)), max_eq_left (hm.antitone (by linarith))]
      exact hm (by linarith)
  stop_lt := by
    by_contra h
    rw [not_lt] at h
    set T := C.time j
    obtain ⟨q, hq⟩ : ∃ q, T q = min (T (-(9 * η))) (T (9 * η)) := by
      rcases min_choice (T (-(9 * η))) (T (9 * η)) with e | e <;> exact ⟨_, e.symm⟩
    obtain ⟨p, -, hp⟩ := intermediate_value_uIcc (C.contDiff_time j).continuous.continuousOn
      (show T q + 1 ∈ uIcc (T (-(9 * η))) (T (9 * η)) from
        ⟨show min (T (-(9 * η))) (T (9 * η)) ≤ T q + 1 by rw [hq]; linarith, hq ▸ h⟩)
    have := (C.time_injective (l := j) (l' := j) (p := q) (p' := p) (n := 1)
      (by simpa using hp)).2.2
    norm_num at this
  contDiffOn_pos t ht := by
    obtain ⟨p, -, rfl⟩ := (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).1 ht
    have := C.contDiffAt_height j 0 p
    rw [Int.cast_zero, add_zero] at this
    exact (this.div_const η).contDiffWithinAt
  deriv_pos_ne_zero t ht := by
    obtain ⟨p, -, rfl⟩ := (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).1 ht
    have h := left_ne_zero_of_mul_eq_one (C.deriv_height_mul j 0 p)
    rw [Int.cast_zero, add_zero] at h
    rw [deriv_div_const]
    exact div_ne_zero h hη.ne'
  mem_inner t ht h7 := by
    obtain ⟨p, -, rfl⟩ := (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).1 ht
    have h := C.height_time j p 0
    rw [Int.cast_zero, add_zero] at h
    rw [h, abs_div, abs_of_pos hη, div_lt_iff₀ hη] at h7
    exact Ioo_subset_Icc_self ((exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).2
        ⟨p, by linarith, rfl⟩)
  surjOn y hy := by
    refine ⟨C.time j (η * y), (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).2
        ⟨η * y, ?_, rfl⟩, ?_⟩
    · rw [abs_mul, abs_of_pos hη]
      nlinarith [abs_le.2 hy]
    · have h := C.height_time j (η * y) 0
      rw [Int.cast_zero, add_zero] at h
      show C.height _ / η = y
      rw [h, mul_div_cancel_left₀ _ hη.ne']
  curve_lower t ht := by
    obtain ⟨p, hp, rfl⟩ := (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).1 ht
    have h := C.height_time j p 0
    rw [Int.cast_zero, add_zero] at h
    have he := C.patch_time (R := 1)
      (f := fun l p => c.thickBand b ((u.length : ℝ) + 1)
        ((C.place l + (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p),
          (dippedStage hη hη' j).height l p))
      (g := fun t => c.thickBand a u.length ((t, 0), 0)) j 0 (p := p) (by linarith)
    rw [Int.cast_zero, add_zero, dipped_height hη hη' j hp.le] at he
    show (c.stageLink u v _).curve _ _ = _
    simp only [stageLink, lowIndex, if_true]
    refine he.trans ?_
    simp [windowChart, h, dippedStage, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage, mul_div_cancel₀ _ hη.ne']
  framing_lower t ht := by
    obtain ⟨p, hp, rfl⟩ := (exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).1 ht
    have h := C.height_time j p 0
    rw [Int.cast_zero, add_zero] at h
    have he := C.patch_time (R := 1)
      (f := fun l p => fderiv ℝ (c.thickBand b ((u.length : ℝ) + 1))
        ((C.place l + (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p),
          (dippedStage hη hη' j).height l p) ((((b.sign : ℤ) : ℝ), 0), 0))
      (g := fun t => fderiv ℝ (c.thickBand a u.length) ((t, 0), 0) (C.levelTurn c 1 t))
      j 0 (p := p) (by linarith)
    rw [Int.cast_zero, add_zero, dipped_height hη hη' j hp.le] at he
    show (c.stageLink u v _).framing _ _ = _
    simp only [stageLink, lowIndex, if_true]
    refine he.trans ?_
    rw [c.fderiv_windowChart]
    simp [h, dippedStage, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage, mul_div_cancel₀ _ hη.ne']
  lower_close t x hx e := by
    have hre : |η * x.2.re| ≤ 8 * η := by
      rw [abs_mul, abs_of_pos hη]; nlinarith [Complex.abs_re_le_norm x.2]
    have him : |η * x.2.im| ≤ 8 * η := by
      rw [abs_mul, abs_of_pos hη]; nlinarith [Complex.abs_im_le_norm x.2]
    simp only [stageLink, lowIndex, if_true] at e
    rcases (dippedStage hη hη' j).lower_cases c u.length t with
      ⟨l, p, n, rfl, -, he, -⟩ | ⟨hout, he, -⟩
    · rw [he.self_of_nhds] at e
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (c.injective e)
      obtain ⟨h3, -⟩ := b.isAnnularBand.injective_mod _ _ h1
      simp only [C.height_time, add_right_inj] at h2 h3
      rw [h3, dipped_height hη hη' j (show |η * x.2.re| ≤ 9 * η by linarith)] at h2
      obtain rfl : l = j := by
        by_contra hl
        rw [if_neg fun h => hl (Fin.ext h)] at h2
        rw [← h2] at him
        split_ifs at him
        · rw [abs_of_pos (by positivity)] at him; linarith
        · norm_num at him; linarith
      refine ⟨n, ?_⟩
      rw [add_sub_cancel_right]
      exact (exists_mem_image (C.contDiff_time l).continuous
        (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)).2
          ⟨p, by rw [h3]; linarith, rfl⟩
    · rw [he.self_of_nhds] at e
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 (c.injective e)
      exact absurd ⟨_, ⟨trivial, abs_le.1 (show |η * x.2.re| ≤ 1 by linarith)⟩, h1.symm⟩ hout
  curve_upper t := by
    have hs : ((b.sign : ℤ) : ℝ) * (((b.sign : ℤ) : ℝ) * t) = t := by
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_mul]
    simp only [stageLink, highIndex, Nat.succ_ne_self, if_false, if_true]
    simp [windowChart, SignedBand.Crossings.Stage.upperCurve, dippedStage,
      SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage, hs, add_comm]
  framing_upper t := by
    have hs : ((b.sign : ℤ) : ℝ) * (((b.sign : ℤ) : ℝ) * t) = t := by
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_mul]
    simp only [stageLink, highIndex, Nat.succ_ne_self, if_false, if_true]
    rw [c.fderiv_windowChart]
    simp [SignedBand.Crossings.Stage.upperFraming, dippedStage, Complex.exp_re,
      Complex.exp_im, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage, windowAngle_one, hs, add_comm]
  others k hki hkj t x hx e := by
    have him : |η * x.2.im| ≤ 8 * η := by
      rw [abs_mul, abs_of_pos hη]; nlinarith [Complex.abs_im_le_norm x.2]
    have hk : (k : ℕ) ≠ u.length ∧ (k : ℕ) ≠ u.length + 1 :=
      ⟨fun h => hki (Fin.ext h), fun h => hkj (Fin.ext h)⟩
    simp only [stageLink, hk.1, hk.2, if_false] at e
    have h2 := (Prod.ext_iff.1 (c.injective e)).2
    simp only [add_zero] at h2
    obtain ⟨hlo, hhi⟩ := abs_le.1 him
    have : (u.length : ℝ) < ((k : ℕ) : ℝ) ∧ ((k : ℕ) : ℝ) < (u.length : ℝ) + 2 :=
      ⟨by linarith, by linarith⟩
    have hn : u.length < (k : ℕ) ∧ (k : ℕ) < u.length + 2 :=
      ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega

/-- Links with the same components are isotopic. -/
private theorem isIsotopic_of_eq {L L' : SpatialFramedLink}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (hc : ∀ i, L'.curve (e i) = L.curve i)
    (hf : ∀ i, L'.framing (e i) = L.framing i) : L.IsIsotopic L' :=
  ⟨e, SpatialFramedLink.isIsotopicVia_of_family (F := L) (G := L') e (H := fun i _ => L.curve i)
    (W := fun i _ => L.framing i) (fun i => (L.smooth i).comp contDiff_snd)
    (fun i => (L.isFraming i).smooth.comp contDiff_snd) (fun i _ => L.periodic i)
    (fun i _ => L.deriv_ne_zero i) (fun _ => L.eq_imp) (fun i _ => L.isFraming i)
    (fun _ => rfl) (fun _ => rfl) (fun i => (hc i).symm) fun i => (hf i).symm⟩

omit [T2Space F] in
private theorem arched_height {l : Fin C.num} {p : ℝ} :
    (archedStage hη hη' j).height l p = (dippedStage hη hη' j).height l p +
      if (l : ℕ) = (j : ℕ) then archRise η p else 0 := by
  show C.stepHeight η j 1 1 0 l p = C.stepHeight η j 1 0 0 l p + _
  simp only [SignedBand.Crossings.stepHeight, SignedBand.Crossings.pathHeight]
  split_ifs <;> ring

omit [T2Space F] in
private theorem arched_shift {l : Fin C.num} {p : ℝ} :
    (archedStage hη hη' j).shift l p = (dippedStage hη hη' j).shift l p +
      if (l : ℕ) = (j : ℕ) then riseShift η p else 0 := by
  show (if (l : ℕ) < (j : ℕ) + 1 then riseShift η p else 0) =
    (if (l : ℕ) < (j : ℕ) then riseShift η p else 0) + _
  split_ifs <;> first | (exfalso; omega) | ring

omit [T2Space F] in
/-- Away from the window the dipped and the arched stages agree. -/
private theorem arched_eq_dipped (k : ℕ) {l : Fin C.num} {p : ℝ}
    (h : l = j → 9 * η ≤ |p|) :
    c.thickBand b ((k : ℝ) + 1) ((C.place l + (b.sign : ℤ) * (archedStage hη hη' j).shift l p, p),
        (archedStage hη hη' j).height l p) =
      c.thickBand b ((k : ℝ) + 1) ((C.place l + (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p),
        (dippedStage hη hη' j).height l p) ∧
    fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
        ((C.place l + (b.sign : ℤ) * (archedStage hη hη' j).shift l p, p),
          (archedStage hη hη' j).height l p) =
      fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
        ((C.place l + (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p),
          (dippedStage hη hη' j).height l p) := by
  rw [arched_height hη hη' j, arched_shift hη hη' j]
  split_ifs with hl
  · have h' := h (Fin.ext hl)
    obtain ⟨m, hm⟩ := exists_riseShift_eq hη (show η ≤ |p| by linarith)
    rw [archRise_of_ge hη (by linarith), add_zero, hm, mul_add, ← add_assoc, ← Int.cast_mul]
    have h1 := c.thickBand_add_int b ((k : ℝ) + 1) ((C.place l +
      (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p), (dippedStage hη hη' j).height l p)
      ((b.sign : ℤ) * m)
    have h2 := c.fderiv_thickBand_add_int b ((k : ℝ) + 1) ((C.place l +
      (b.sign : ℤ) * (dippedStage hη hη' j).shift l p, p), (dippedStage hη hη' j).height l p)
      ((b.sign : ℤ) * m)
    simp only [Prod.mk_add_mk, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · simp only [add_zero, and_self]

/-- The arch in the window makes the stage with the arch over the core. -/
private theorem isIsotopic_arcLink_arched {R : ℝ} (hR : 8 * η ≤ R)
    (hlin : ∀ x p y, |p| ≤ R → |y| ≤ R → c.thickBand b ((u.length : ℝ) + 1) ((x, p), y) =
      c.thickBand b ((u.length : ℝ) + 1) ((x, 0), 0) +
        fderiv ℝ (c.thickBand b ((u.length : ℝ) + 1)) ((x, 0), 0) ((0, p), y)) :
    ((c.window u v hη hη' j hR hlin).arcLink (isArc_graph ⟨zero_le_one, le_rfl⟩)).IsIsotopic
      (c.stageLink u v (archedStage hη hη' j)) := by
  set W := c.window u v hη hη' j hR hlin with hW
  have hi : ((lowIndex u v a b : Fin _) : ℕ) = u.length := rfl
  have hmem : ∀ {t : ℝ}, t ∈ Ioo W.start W.stop ↔ ∃ p, |p| < 9 * η ∧ C.time j p = t :=
    exists_mem_image (C.contDiff_time j).continuous
      (fun p q h => (C.time_injective (n := 0) (by simpa using h.symm)).2.1) (by positivity)
  have hlow : ∀ t,
      (archedStage hη hη' j).lowerCurve c u.length t = W.arcCurve (graphCurve 1) t ∧
      (archedStage hη hη' j).lowerFraming c u.length t =
        W.arcFraming (graphCurve 1) (graphField 1) t := by
    intro t
    by_cases ht : ∃ n : ℤ, t - n ∈ Ioo W.start W.stop
    · obtain ⟨n, hn⟩ := ht
      obtain ⟨p, hp, hpt⟩ := hmem.1 hn
      obtain rfl : t = C.time j p + n := by rw [hpt]; ring
      have hσ : C.height (C.time j p) = p := by simpa using C.height_time j p 0
      have hpos : W.pos (C.time j p + n - n) = p / η := by
        show C.height _ / η = p / η
        rw [add_sub_cancel_right, hσ]
      constructor
      · rw [W.arcCurve_eq (isArc_graph ⟨zero_le_one, le_rfl⟩) hn,
          SignedBand.Crossings.Stage.lowerCurve, C.patch_time j n (by linarith : |p| ≤ 1), hpos,
          arched_shift hη hη' j, arched_height hη hη' j, dipped_height hη hη' j hp.le]
        simp [hW, window, windowChart, graphCurve, LayerCrossing.point, riseShift, archRise,
          dippedStage, SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage,
          mul_div_cancel₀ _ hη.ne']
        ring_nf
      · rw [W.arcFraming_eq (isArc_graph ⟨zero_le_one, le_rfl⟩) hn,
          SignedBand.Crossings.Stage.lowerFraming, C.patch_time j n (by linarith : |p| ≤ 1), hpos,
          arched_shift hη hη' j, arched_height hη hη' j, dipped_height hη hη' j hp.le]
        show _ = fderiv ℝ (c.windowChart b η u.length (C.place j)) _ _
        rw [c.fderiv_windowChart]
        simp [graphCurve, graphField, LayerCrossing.point, riseShift, archRise,
          dippedStage, SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage,
          mul_div_cancel₀ _ hη.ne']
        ring_nf
    · have hfar : ∀ l (n : ℤ) p, t = C.time l p + n → l = j → 9 * η ≤ |p| := fun l n p e hl => by
        subst hl
        exact not_lt.1 fun hp => ht ⟨n, hmem.2 ⟨p, hp, by rw [e]; ring⟩⟩
      have hout : ∀ n : ℤ, t - n ∉ Ioo W.start W.stop := not_exists.1 ht
      rw [W.arcCurve_eq_curve hout,
        show W.arcFraming (graphCurve 1) (graphField 1) t = (c.stageLink u v _).framing _ t from
          W.glue_eq_right fun n hn => hout n ⟨W.start_lt.trans_le hn.1, hn.2.trans_lt W.lt_stop⟩]
      simp only [stageLink, hi, if_true]
      rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | hd
      · obtain ⟨e1, e2⟩ := c.arched_eq_dipped hη hη' j u.length (hfar l n p rfl)
        simp only [SignedBand.Crossings.Stage.lowerCurve, SignedBand.Crossings.Stage.lowerFraming,
          C.patch_time l n hp, e1, e2, and_self]
      · constructor <;>
          simp only [SignedBand.Crossings.Stage.lowerCurve,
            SignedBand.Crossings.Stage.lowerFraming] <;>
          rw [C.patch_eq_right fun l n p => C.lt_abs_of_out hd l n p,
            C.patch_eq_right fun l n p => C.lt_abs_of_out hd l n p]
  refine isIsotopic_of_eq (L := W.arcLink _) (L' := c.stageLink u v (archedStage hη hη' j))
    (Equiv.refl _) (fun k => ?_) fun k => ?_
  · by_cases hk : k = lowIndex u v a b
    · subst hk
      erw [SpatialFramedLink.replace_curve_self]
      simp only [stageLink]
      erw [if_pos hi]
      exact funext fun t => (hlow t).1
    · refine Eq.trans ?_ (SpatialFramedLink.replace_curve_of_ne
          (W.fitsAt_arc (isArc_graph (m := 1) ⟨zero_le_one, le_rfl⟩)) hk).symm
      have hk' : (k : ℕ) ≠ u.length := fun h => hk (Fin.ext h)
      exact (if_neg hk').trans (if_neg hk').symm
  · by_cases hk : k = lowIndex u v a b
    · subst hk
      erw [SpatialFramedLink.replace_framing_self]
      simp only [stageLink]
      erw [if_pos hi]
      exact funext fun t => (hlow t).2
    · refine Eq.trans ?_ (SpatialFramedLink.replace_framing_of_ne
          (W.fitsAt_arc (isArc_graph (m := 1) ⟨zero_le_one, le_rfl⟩)) hk).symm
      have hk' : (k : ℕ) ≠ u.length := fun h => hk (Fin.ext h)
      exact (if_neg hk').trans (if_neg hk').symm

omit [T2Space F] in
/-- Smoothness of the height at a crossing along shares. -/
private theorem contDiff_stepHeight {s r q : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
    (hq : ContDiff ℝ ∞ q) (i : ℕ) (l : Fin C.num) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => C.stepHeight η i (s x.1) (r x.1) (q x.1) l x.2 := by
  have h : ∀ {f g : ℝ → ℝ} {P : Prop} [Decidable P], ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun y => if P then f y else g y := fun {f g P _} hf hg => by
    split_ifs <;> assumption
  exact SignedBand.Crossings.contDiff_pathHeight.comp
    ((((h hs contDiff_const).prodMk ((h hr contDiff_const).prodMk (h hq contDiff_const))).comp
      contDiff_fst).prodMk contDiff_snd)

/-- In a collar affine across the core one more crossing may be raised. -/
theorem isKirbyEquivalent_raisedStage {R : ℝ} (hR : 8 * η ≤ R)
    (hlin : ∀ x p y, |p| ≤ R → |y| ≤ R → c.thickBand b ((u.length : ℝ) + 1) ((x, p), y) =
      c.thickBand b ((u.length : ℝ) + 1) ((x, 0), 0) +
        fderiv ℝ (c.thickBand b ((u.length : ℝ) + 1)) ((x, 0), 0) ((0, p), y))
    {m : ℕ} (hm : m < C.num) :
    (c.stageLink u v (C.raisedStage hη hη' m)).IsKirbyEquivalent
      (c.stageLink u v (C.raisedStage hη hη' (m + 1))) := by
  set j : Fin C.num := ⟨m, hm⟩ with hj
  have S0 := fun u => Real.smoothTransition.nonneg u
  have S1 := fun u => Real.smoothTransition.le_one u
  have hS : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  set down : ℝ → C.Stage := fun w =>
    C.stepStage hη hη' m m (C.place j) (w := smoothTransition w) (s := smoothTransition w)
      (r := 0) (q := 0) ⟨S0 w, S1 w⟩ (S0 w) le_rfl le_rfl (by linarith [S1 w]) (S0 w)
      (.inl ⟨rfl, rfl, rfl⟩) with hdown
  set lift : ℝ → C.Stage := fun w =>
    C.stepStage hη hη' m (m + 1) (C.place j) (w := 1 - smoothTransition w)
      (s := 1 - smoothTransition w) (r := 1 - smoothTransition w) (q := smoothTransition w)
      ⟨by linarith [S1 w], by linarith [S0 w]⟩ (by linarith [S1 w]) (by linarith [S1 w]) (S0 w)
      (by linarith) le_rfl (.inr ⟨rfl, by ring, rfl⟩) with hlift
  have hang : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => C.windowAngle (f x.1) x.2 := fun f hf =>
    C.contDiff_windowAngle.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)
  have hshift : ∀ (k : ℕ) (l : Fin C.num),
      ContDiff ℝ ∞ fun x : ℝ × ℝ => if (l : ℕ) < k then riseShift η x.2 else 0 := fun k l => by
    split_ifs
    exacts [contDiff_riseShift.comp contDiff_snd, contDiff_const]
  have hA := c.isIsotopic_stageLink u v (S := down) (hshift m)
    (contDiff_stepHeight hS contDiff_const contDiff_const m) (hS.mul contDiff_const)
    (hang _ hS) ((contDiff_const.sub hS).add (hS.mul contDiff_const))
  have hB := c.isIsotopic_stageLink u v (S := lift) (hshift (m + 1))
    (contDiff_stepHeight (contDiff_const.sub hS) (contDiff_const.sub hS) hS m)
    ((contDiff_const.sub hS).mul contDiff_const) (hang _ (contDiff_const.sub hS))
    ((contDiff_const.sub (contDiff_const.sub hS)).add ((contDiff_const.sub hS).mul contDiff_const))
  have e0 : c.stageLink u v (down 0) = c.stageLink u v (C.raisedStage hη hη' m) := by
    apply stageLink_congr <;> simp [hdown, Real.smoothTransition.zero,
      SignedBand.Crossings.raisedStage,
      SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage]
  have e1 : c.stageLink u v (down 1) = c.stageLink u v (dippedStage hη hη' j) := by
    apply stageLink_congr <;> simp [hdown, hj, Real.smoothTransition.one, dippedStage,
      SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage]
  have e2 : c.stageLink u v (lift 0) = c.stageLink u v (archedStage hη hη' j) := by
    apply stageLink_congr <;> simp [hlift, hj, Real.smoothTransition.zero, archedStage,
      SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage]
  have e3 : c.stageLink u v (lift 1) = c.stageLink u v (C.raisedStage hη hη' (m + 1)) := by
    apply stageLink_congr <;> simp [hlift, Real.smoothTransition.one,
      SignedBand.Crossings.raisedStage,
      SignedBand.Crossings.stepStage, SignedBand.Crossings.sidedStage]
    funext l
    simp only [SignedBand.Crossings.stepHeight]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [e0, e1] at hA
  rw [e2, e3] at hB
  exact .trans _ _ _ (.rel _ _ (.inl hA.isIsotopicUnoriented))
    (.trans _ _ _ (c.window u v hη hη' j hR hlin).isKirbyEquivalent_archLink
      (.trans _ _ _
        (.rel _ _ (.inl (c.isIsotopic_arcLink_arched u v hη hη' j hR hlin).isIsotopicUnoriented))
        (.rel _ _ (.inl hB.isIsotopicUnoriented))))

end LayerCollar

end Canon
