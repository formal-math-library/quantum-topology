import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelImages
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.RoundLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightLink

/-!
# A small circle about a side is a meridian

On a top level the small circle about a side, drawn in polar coordinates, bounds a small disc that
the model knot crosses once along the time. So beside every straight link over the rest of the
level it is a meridian of the knot.

## Main results

* `Canon.PretzelTwoThree.exists_isMeridianExtension_union_sideLift`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.FourPuncturedSphere (ellipsePoint)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

/-- A point of straight coordinates depends only on the point of the level and the time. -/
lemma straightPoint_eq_of_levelPoint_eq {x y : ℝ × ℝ} (h : levelPoint x = levelPoint y) (θ : ℝ) :
    straightPoint n (x.1, x.2, θ) = straightPoint n (y.1, y.2, θ) := by
  obtain ⟨k, l, rfl⟩ := levelPoint_eq_iff.1 h
  exact Eq.trans (by simp) (straightPoint_add_int (y.1, y.2, θ) k l)

/-- On the top levels the images of the outer points are on the knot. -/
lemma straightPoint_straightTarget_mem {i : Fin 3} (hi : i ≠ 1) {θ : ℝ}
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (22 / 100)) :
    straightPoint n ((polarAngles (straightTarget i)).1, (polarAngles (straightTarget i)).2, θ) ∈
      (modelKnot n).1.image := by
  have hθ' : θ ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨hθ.1, by linarith [hθ.2]⟩
  have key : ∀ s, s ∈ Ico (0 : ℝ) 1 →
      modelCurve n s = torusPoint (longAngle n s, shortAngle s, knotRadius s) := fun s hs => by
    simp only [modelCurve, modelPoint, Int.fract_eq_self.2 hs, torusPoint, modelVector]
    rfl
  rw [image_modelKnot]
  fin_cases i
  · rw [show straightTarget _ = ((0 : ℝ), (-3 : ℝ)) from rfl,
      straightPoint_eq_of_levelPoint_eq (x := polarAngles (0, -3)) polarTorus_neg_three]
    refine ⟨1 - θ, ?_⟩
    rw [key _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, straightPoint, levelShear_top hθ.2]
    have hR : knotRadius (1 - θ) = knotRadius θ := by
      rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]
    have hU : longAngle n (1 - θ) = 1 / 4 + ((1 + n : ℤ) : ℝ) := by
      simp only [longAngle, hR, chordShift_knotRadius hθ', capShare]
      rw [step_of_ge (by norm_num) (by linarith [hθ.2]),
        step_of_ge (by norm_num) (by linarith [hθ.2]),
        step_of_ge (by norm_num) (by linarith [hθ.2])]
      push_cast; ring
    have hW : shortAngle (1 - θ) = 3 / 4 + ((2 : ℤ) : ℝ) := by
      simp only [shortAngle, capShare]
      rw [step_of_ge (by norm_num) (by linarith [hθ.2]),
        step_of_ge (by norm_num) (by linarith [hθ.2]),
        step_of_ge (by norm_num) (by linarith [hθ.2])]
      push_cast; ring
    rw [hR, hU, hW, ← torusPoint_add_int ((1 / 4 : ℝ), (3 / 4 : ℝ), knotRadius θ) (1 + n) 2]
    simp
  · simp at hi
  · rw [show straightTarget _ = ((0 : ℝ), (1 : ℝ)) from rfl,
      straightPoint_eq_of_levelPoint_eq (x := polarAngles (0, 1)) polarTorus_one]
    refine ⟨θ, ?_⟩
    rw [key _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, straightPoint, levelShear_top hθ.2]
    have h := (levelShear_moving (n := n) hθ').symm.trans (levelShear_top hθ.2 _)
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]

/-- The square round the image of an outer point misses the cut. -/
lemma sideSquare_slit {i : Fin 3} (hi : i ≠ 1) {p : ℝ × ℝ}
    (hp : |p.2 - (straightTarget i).2| < 1 / 5) :
    Complex.equivRealProdCLM.symm p ∈ Complex.slitPlane := by
  refine .inr ?_
  obtain ⟨a, b⟩ := abs_lt.1 hp
  fin_cases i
  · simp [straightTarget] at a b ⊢; intro h; linarith
  · simp at hi
  · simp [straightTarget] at a b ⊢; intro h; linarith

/-- The polar angles of the first two coordinates and the third one as the time. -/
def polarTime (q : E) : ℝ × ℝ × ℝ :=
  ((polarAngles (q 0, q 1)).1, (polarAngles (q 0, q 1)).2, q 2)

/-- The point of space at polar angles and a time. -/
def polarSpace (n : ℤ) (q : E) : E := straightPoint n (polarTime q)

lemma contDiffAt_polarSpace {q : E}
    (h : Complex.equivRealProdCLM.symm (q 0, q 1) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (polarSpace n) q := by
  let π₂ : E →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)
  have h' : ContDiffAt ℝ ∞ (fun q => polarAngles (π₂ q)) q :=
    (contDiffAt_polarAngles h).comp q π₂.contDiff.contDiffAt
  exact contDiff_straightPoint.contDiffAt.comp q (f := polarTime)
    (h'.fst.prodMk (h'.snd.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt))

lemma fderiv_polarSpace {q : E}
    (h : Complex.equivRealProdCLM.symm (q 0, q 1) ∈ Complex.slitPlane) (v : E) :
    fderiv ℝ (polarSpace n) q v = fderiv ℝ (straightPoint n) (polarTime q)
      ((fderiv ℝ polarAngles (q 0, q 1) (v 0, v 1)).1,
        (fderiv ℝ polarAngles (q 0, q 1) (v 0, v 1)).2, v 2) := by
  let π₂ : E →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)
  have h' : HasFDerivAt (fun q => polarAngles (π₂ q)) _ q :=
    ((contDiffAt_polarAngles h).differentiableAt (by simp)).hasFDerivAt.comp (g := polarAngles)
      (f := fun q => π₂ q) q π₂.hasFDerivAt
  have hg : HasFDerivAt polarTime _ q :=
    h'.fst.prodMk (h'.snd.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)
  rw [show polarSpace n = straightPoint n ∘ polarTime from rfl,
    fderiv_comp q (contDiff_straightPoint.differentiable (by simp) _) hg.differentiableAt,
    hg.fderiv]
  rfl

/-- Beside a straight link over the rest of the level a small circle about a side is a meridian. -/
theorem exists_isMeridianExtension_union_sideLift {i : Fin 3} (hi : i ≠ 1)
    {X : Set (ℝ × ℝ × ℝ)} (hX : IsStraightSet n X) {θ : ℝ}
    (hθ : θ ∈ Icc (16 / 100 : ℝ) (20 / 100))
    (hoff : ∀ x ∈ X, ∀ p : ℝ × ℝ, |p.1 - (straightTarget i).1| < 1 / 5 →
      |p.2 - (straightTarget i).2| < 1 / 5 → levelPoint (x.1, x.2.1) ≠ polarTorus p)
    {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      straightClass n R A X = SkeinModule.mk _ R A L ∧
      straightClass n R A (X ∪ range (levelCurve θ (sideLift i))) = SkeinModule.mk _ R A U := by
  obtain ⟨hXt, L, hL⟩ := hX
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve (θ := θ) (isLevelLoop_sideLift hi)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n) hk ha
  set t₀ := straightTarget i with ht₀
  -- the chart
  set Φ : E → E := polarSpace n
  set W : Set E := {q | |q 0 - t₀.1| < 1 / 5 ∧ |q 1 - t₀.2| < 1 / 5 ∧ |q 2 - θ| < 1 / 100}
  have hc : ∀ (j : Fin 3) (c : ℝ), Continuous fun q : E => |q j - c| := fun j c =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs
  have hWo : IsOpen W := (isOpen_lt (hc 0 _) continuous_const).inter
    ((isOpen_lt (hc 1 _) continuous_const).inter (isOpen_lt (hc 2 _) continuous_const))
  have htime : ∀ q ∈ W, q 2 ∈ Icc (3 / 20 : ℝ) (22 / 100) := fun q hq => by
    obtain ⟨a, b⟩ := abs_lt.1 hq.2.2
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have htime' : ∀ q ∈ W, q 2 ∈ Icc (3 / 20 : ℝ) (9 / 20) := fun q hq =>
    ⟨(htime q hq).1, (htime q hq).2.trans (by norm_num)⟩
  have hslit : ∀ q ∈ W, Complex.equivRealProdCLM.symm (q 0, q 1) ∈ Complex.slitPlane :=
    fun q hq => sideSquare_slit hi hq.2.1
  have hne : ∀ q ∈ W, (q 0, q 1) ≠ ((0 : ℝ), (0 : ℝ)) := fun q hq e =>
    Complex.slitPlane_ne_zero (hslit q hq) (by rw [e]; exact map_zero _)
  have hfd := fun q (hq : q ∈ W) => fderiv_polarSpace (n := n) (hslit q hq)
  set q₀ : E := !₂[t₀.1, t₀.2, θ]
  have hpt : ∀ z : ℂ, (q₀ + Skein.horizontalVec z) 0 = t₀.1 + z.re ∧
      (q₀ + Skein.horizontalVec z) 1 = t₀.2 + z.im ∧ (q₀ + Skein.horizontalVec z) 2 = θ :=
    fun z => by simp [q₀, Skein.horizontalVec]
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 / 10 → q₀ + Skein.horizontalVec z ∈ W := fun z hz => by
    obtain ⟨e0, e1, e2⟩ := hpt z
    simp only [W, Set.mem_ofPred_eq, e0, e1, e2, add_sub_cancel_left, sub_self, abs_zero]
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith),
      (Complex.abs_im_le_norm z).trans_lt (by linarith), by norm_num⟩
  have hoffW : ∀ p ∈ L.image, ∀ q ∈ W, toSphereThree (Φ q) ≠ p.1 := fun p hp q hq e => by
    refine hL.ne hXt (y := polarTime q) (htime' q hq) ?_ hp e
    rintro ⟨k, l, h⟩
    refine hoff _ h (q 0, q 1) hq.1 hq.2.1 (levelPoint_eq_iff.2 ⟨k, l, ?_⟩)
    simp [polarTime, Prod.ext_iff]
  have hd : Disjoint L.image ν.image := by
    refine Knot.IsSpaceBand.disjoint hν fun t p hp e => ?_
    have hb := ellipsePoint_bounds t₀ (r := 1 / 10) (by norm_num) t
    refine hL.ne hXt (hk.time_mem t) ?_ hp e
    rintro ⟨k, l, h⟩
    refine hoff _ h (ellipsePoint t₀ (1 / 10, 0) (0, 1 / 10) t) ?_ ?_
      (levelPoint_eq_iff.2 ⟨k, l, ?_⟩)
    · exact abs_lt.2 ⟨by nlinarith [hb.1], by nlinarith [hb.1]⟩
    · exact abs_lt.2 ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    · simp [levelCurve, sideLift, Prod.ext_iff, ← ht₀]
  refine Exists.elim ((modelKnot n).exists_isMeridianExtension_union_chartCircle (Φ := Φ) hWo
    (fun q hq => (contDiffAt_polarSpace (hslit q hq)).contDiffWithinAt) ?_ ?_ (q₀ := q₀)
    (r := 1 / 10) (by norm_num) hmem ?_ hoffW ?_ hd) fun U ⟨hU, hiso⟩ => ?_
  · intro q hq q' hq' e
    obtain ⟨hz, k, l, hk', hl'⟩ := eq_of_straightPoint_eq (htime' q hq) (htime' q' hq') e
    have h := eq_of_polarTorus_eq (hne q hq) (hne q' hq')
      (levelPoint_eq_iff.2 ⟨k, l, Prod.ext hk' hl'⟩)
    rw [Prod.mk.injEq] at h
    ext j
    fin_cases j
    exacts [h.1, h.2, hz]
  · intro q hq
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd q hq] at hv
    have h := fderiv_straightPoint_eq_zero (htime' q hq) hv
    simp only [Prod.mk_eq_zero] at h
    have h' := injective_fderiv_polarAngles (hslit q hq)
      ((Prod.ext h.1 h.2.1 : fderiv ℝ polarAngles (q 0, q 1) (v 0, v 1) = 0).trans
        (map_zero _).symm)
    rw [Prod.mk_eq_zero] at h'
    ext j
    fin_cases j
    exacts [h'.1, h'.2, h.2.2]
  · intro q hq
    have hp : Skein.horizontalPart (q - q₀) = 0 ↔ (q 0, q 1) = t₀ := by
      simp [Skein.horizontalPart_apply, Complex.ext_iff, q₀, sub_eq_zero, Prod.ext_iff]
    rw [hp]
    refine ⟨fun hm => by_contra fun hne' =>
      straightPoint_notMem (n := n) (c := fun _ : ℝ => polarTime q)
      (fun _ => ?_) (t := 0) (htime' q hq) hm, fun e => ?_⟩
    · refine levelPoint_mem_levelTorus.1 (polarTorus_mem (mem_polarPlane.2 ⟨hne q hq, ?_, ?_⟩))
      all_goals
        intro e
        refine hne' (e.trans ?_)
        obtain ⟨a, b⟩ := abs_lt.1 hq.2.1
        rw [Prod.mk.injEq] at e
        fin_cases i <;> simp [ht₀, straightTarget] at a b hi ⊢ <;> linarith [e.2]
    · simp only [Φ, polarSpace, polarTime, e]
      exact straightPoint_straightTarget_mem hi (htime q hq)
  · rw [hν.image_support]
    refine congrArg range (funext fun t => ?_)
    set w := ((1 / 10 : ℝ) : ℂ) * Skein.unitLoop t
    obtain ⟨e0, e1, e2⟩ := hpt w
    have hq : q₀ + Skein.horizontalVec w ∈ W :=
      hmem w (by simp [w, Skein.norm_unitLoop])
    have hp : ((q₀ + Skein.horizontalVec w) 0, (q₀ + Skein.horizontalVec w) 1) =
        ellipsePoint t₀ (1 / 10, 0) (0, 1 / 10) t := by
      rw [e0, e1]
      refine Prod.ext ?_ ?_ <;>
        simp only [w, ellipsePoint, Skein.unitLoop_eq, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    have he : polarTime (q₀ + Skein.horizontalVec w) = levelCurve θ (sideLift i) t := by
      simp only [polarTime, hp, e2]
      rfl
    rw [hfd _ hq, show Φ (q₀ + Skein.horizontalVec w) = straightPoint n (polarTime _) from rfl, he,
      straightField]
    simp only [Skein.vertical, PiLp.single_apply, Fin.reduceEq, if_true, if_false, map_zero,
      Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero]
  · exact ⟨L, U, hU, straightClass_eq hL A,
      (straightClass_eq (hL.union hν.isStraightLink hd) A).trans
        (SkeinModule.mk_eq_mk_of_isIsotopic hiso)⟩

end Canon.PretzelTwoThree

end
