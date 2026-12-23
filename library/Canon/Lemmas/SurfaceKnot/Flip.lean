/-
Changing the side on which a leg passes one sheet of a column.
-/
import Canon.Lemmas.SurfaceKnot.Frame
import Canon.Lemmas.SurfaceKnot.LegHomotopy
import Canon.Lemmas.SurfaceKnot.Window

/-!
# Flipping one sheet

A leg runs up a column from a foot, passing every higher sheet on a chosen side.  If its side at
one sheet is changed from the negative to the positive one, its colour is acted on by the colour
of the leg that starts on that sheet: the two legs differ by a meridian of the sheet.

## Main definitions

* `SurfaceKnot.Family.Column.IsFoot`: a point from which legs run up the column.
* `SurfaceKnot.Family.Column.footLeg`: these legs.

## Main results

* `SurfaceKnot.Family.Column.IsSmall.isLeg_footLeg`: they are legs.
* `SurfaceKnot.Family.Column.IsSmall.colour_flip_stub`: the change of colour at one sheet, behind
  any start.
* `SurfaceKnot.Family.Column.IsSmall.colour_flip`: the same from a foot.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

/-- At the vertical direction the vector product is horizontal. -/
theorem cross₄_up (a b : E4) : cross₄ a b up = -lift (cross₃ (proj a) (proj b)) 0 := by
  ext i
  fin_cases i <;>
    simp [cross₄, cross₃, up, lift, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      cross_apply] <;> ring

/-- A concatenation runs along a curve if its parts do. -/
theorem trans_eq_curve {x y z : E4} {a b c : ℝ} (G : C(ℝ, E4)) {P : Path x y} {Q : Path y z}
    {p : Path a b} {q : Path b c} (hP : ∀ s, P s = G (p s)) (hQ : ∀ s, Q s = G (q s)) (s : I) :
    P.trans Q s = G (p.trans q s) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A)

/-- Where the projection is an immersion the vertical is transverse to the surface. -/
theorem isTransverse_up {t : ℝ} {a : M} (h : e.IsImmersedAt t a) :
    LinearIndependent ℝ ![A.tangent (e.toFun t) a 0, A.tangent (e.toFun t) a 1, up] := by
  have hn := (e.isImmersedAt_iff t a).1 h
  set T := fun i => A.tangent (e.toFun t) a i
  have hd : det₄ (T 0) (T 1) up (cross₄ (T 0) (T 1) up) ≠ 0 := by
    rw [← inner_cross₄, inner_self_ne_zero, cross₄_up, neg_ne_zero]
    intro h0
    refine hn ?_
    have h1 := congrArg proj h0
    rw [proj_lift, map_zero] at h1
    exact h1
  have := (linearIndependent_of_det₄_ne_zero hd).comp Fin.castSucc (Fin.castSucc_injective 3)
  convert this using 1
  funext i
  fin_cases i <;> rfl

namespace Column

variable {e} {t : ℝ} {ι : Type*} (C : e.Column t ι)

/-- A point from which legs run up a column: one below it or one of its points. -/
def IsFoot (a : M) : Prop :=
  e.shadow t a = C.base ∧ (C.StartsAt t a ∨ ∃ i, C.point i = a)

theorem isFoot_point (i : ι) : C.IsFoot (C.point i) := ⟨C.shadow_point i, Or.inr ⟨i, rfl⟩⟩

variable {C}

/-- The higher points over a foot are points of the column. -/
theorem IsFoot.complete {a : M} (ha : C.IsFoot a) (hlev : ∀ d, e.level t d < C.top) {d : M}
    (hd : e.shadow t d = C.base) (hl : e.level t a < e.level t d) : ∃ i, C.point i = d := by
  refine C.complete d hd ⟨?_, (hlev d).le⟩
  rcases ha.2 with ⟨-, h2⟩ | ⟨i, rfl⟩
  · by_contra hb
    refine h2 (e.level t d) ⟨hl, le_of_not_ge hb⟩ ⟨d, ?_⟩
    rw [ha.1, ← hd]
    exact (lift_proj_lastCoord _).symm
  · exact ((C.bottom_lt i).trans hl).le

variable [Fintype ι] {δ ρ R β : ℝ}

omit [Fintype ι] in
/-- The higher sheets are well above a foot. -/
theorem IsFoot.gap {a : M} (ha : C.IsFoot a) (hδ : C.IsSeparated δ) {i : ι}
    (hi : e.level t a < C.height₀ i) : e.level t a + 4 * δ ≤ C.height₀ i := by
  rcases ha.2 with ⟨h1, -⟩ | ⟨k, rfl⟩
  · linarith [(hδ.2.2 i).1]
  · have hne : k ≠ i := fun h => by subst h; exact lt_irrefl _ hi
    have := hδ.2.1 k i hne
    rw [abs_sub_comm, abs_of_pos (by unfold height₀ at hi ⊢; linarith)] at this
    unfold height₀ at this hi ⊢
    linarith

variable (C)

/-- The vertical of a column shifted near the heights of its sheets by multiples of their
normals. -/
def shiftPoint (δ : ℝ) (lam : ι → ℝ) : C(ℝ, E4) :=
  ⟨fun h => lift (C.base + bumpShift δ C.height₀ (fun i => lam i • C.dir i) h) h,
    continuous_lift.comp ((continuous_const.add
      (continuous_bumpShift δ continuous_const continuous_const continuous_id)).prodMk
        continuous_id)⟩

omit [Fintype ι] in
/-- The plane through a point of a column spanned by the vertical and the normal. -/
def windowPoint (j : ι) : C(ℝ × ℝ, E4) :=
  ⟨fun z => lift (C.base - z.2 • C.dir j) (C.height₀ j + z.1), by fun_prop⟩

/-- The shifts from a foot towards given sides of the higher sheets. -/
def footShift (β : ℝ) (ς : ι → Bool) (a : M) (i : ι) : ℝ :=
  if e.level t a < C.height₀ i then sideSign (ς i) * β else 0

/-- The leg from a foot that passes the higher sheets on given sides. -/
def footLeg (a : M) (R δ β : ℝ) (ς : ι → Bool) : C(I, E4) :=
  e.frameLeg t a R δ C.height₀ fun i => C.footShift β ς a i • C.dir i

/-- From below the column these are the reference legs. -/
theorem footLeg_eq_refMap {a : M} (ha : ∀ i, e.level t a < C.height₀ i) (ς : ι → Bool) :
    C.footLeg a R δ β ς = C.refMap a R δ β ς := by
  rw [footLeg, refMap]
  congr 1
  funext i
  rw [footShift, if_pos (ha i), refShift]

/-- Only the shifts of the sheets near a height matter there. -/
theorem shiftPoint_congr (hδ : 0 < δ) {lam lam' : ι → ℝ} {h : ℝ}
    (hh : ∀ i, |h - C.height₀ i| < δ → lam i = lam' i) :
    C.shiftPoint δ lam h = C.shiftPoint δ lam' h := by
  have : bumpShift δ C.height₀ (fun i => lam i • C.dir i) h =
      bumpShift δ C.height₀ (fun i => lam' i • C.dir i) h := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge |h - C.height₀ i| δ with hi | hi
    · simp only [hh i hi]
    · rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hi)), zero_smul, zero_smul]
  show lift _ h = lift _ h
  rw [this]

/-- Without shifts the vertical is straight. -/
theorem shiftPoint_eq_lift (hδ : 0 < δ) {lam : ι → ℝ} {h : ℝ}
    (hh : ∀ i, |h - C.height₀ i| < δ → lam i = 0) :
    C.shiftPoint δ lam h = lift C.base h := by
  rw [C.shiftPoint_congr hδ (lam' := 0) hh]
  simp [shiftPoint, bumpShift]

/-- Near one height the shifted vertical runs in the plane of the window. -/
theorem shiftPoint_window (hδ : C.IsSeparated δ) (lam : ι → ℝ) (j : ι) {p : ℝ} (hp : |p| ≤ δ) :
    C.shiftPoint δ lam (C.height₀ j + p) =
      C.windowPoint j (p, -(max 0 (1 - |p| / δ) * lam j)) := by
  have hb : bumpShift δ C.height₀ (fun i => lam i • C.dir i) (C.height₀ j + p) =
      max 0 (1 - |p| / δ) • lam j • C.dir j := by
    rw [bumpShift_of_forall hδ.1 (j := j) fun i hi => ?_, add_sub_cancel_left]
    have h1 := hδ.2.1 j i (Ne.symm hi)
    have h2 := abs_sub_le (C.height₀ j) (C.height₀ j + p) (C.height₀ i)
    rw [show C.height₀ j - (C.height₀ j + p) = -p by ring, abs_neg] at h2
    linarith [hδ.1]
  show lift _ _ = lift _ _
  rw [hb, smul_smul, neg_smul, sub_neg_eq_add]

variable {C}

/-- A shifted vertical misses the surface away from the unshifted points. -/
theorem IsSmall.notMem_shift (hS : C.IsSmall δ ρ) {lam : ι → ℝ}
    (hlam : ∀ i, |lam i| * ‖C.dir i‖ < ρ) {h : ℝ} (hh : h ≤ C.top)
    (hcomp : ∀ d, e.shadow t d = C.base → e.level t d = h → ∃ i, C.point i = d)
    (hne : ∀ i, lam i = 0 → C.height₀ i ≠ h) : C.shiftPoint δ lam h ∉ e.surface t := by
  classical
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  intro hm
  have straight : (∀ i, |h - C.height₀ i| < δ → lam i = 0) →
      ∃ i, C.height₀ i = h := fun h0 => by
    rw [C.shiftPoint_eq_lift hδ h0] at hm
    obtain ⟨d, hd⟩ := hm
    obtain ⟨i, hi⟩ := hcomp d (by rw [Family.shadow, hd, proj_lift])
      (by rw [Family.level, hd, lastCoord_lift])
    exact ⟨i, by rw [height₀, hi, Family.level, hd, lastCoord_lift]⟩
  rcases lt_or_ge h C.bottom with hb | hb
  · have hfar : ∀ i, ¬ |h - C.height₀ i| < δ := fun i hi => by
      linarith [(hends i).1, (abs_lt.1 hi).1]
    obtain ⟨i, hi⟩ := straight fun i hi => absurd hi (hfar i)
    linarith [(hends i).1]
  by_cases hex : ∃ i, lam i = 0 ∧ |h - C.height₀ i| < δ
  · obtain ⟨i, hi0, hi⟩ := hex
    have honly : ∀ k, |h - C.height₀ k| < δ → k = i := fun k hk => by
      by_contra hki
      have h1 := hsep i k (Ne.symm hki)
      have h2 := abs_sub_le (C.height₀ i) h (C.height₀ k)
      rw [abs_sub_comm (C.height₀ i) h] at h2
      linarith
    obtain ⟨k, hk⟩ := straight fun k hk => honly k hk ▸ hi0
    obtain rfl := honly k (by rw [hk, sub_self, abs_zero]; exact hδ)
    exact hne k hi0 hk
  push Not at hex
  set μ : ι → ℝ := fun i => if lam i = 0 then ρ / (2 * (‖C.dir i‖ + 1)) else lam i with hμdef
  have hρ := hS.pos
  have hμ : ∀ i, μ i ≠ 0 ∧ |μ i| * ‖C.dir i‖ < ρ := fun i => by
    simp only [hμdef]
    split_ifs with hi
    · have : 0 < ρ / (2 * (‖C.dir i‖ + 1)) := by positivity
      refine ⟨this.ne', ?_⟩
      rw [abs_of_pos this, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (C.dir i)]
    · exact ⟨hi, hlam i⟩
  have heq : C.shiftPoint δ lam h = C.shiftPoint δ μ h := by
    refine C.shiftPoint_congr hδ fun i hi => ?_
    rw [hμdef]
    exact (if_neg fun h0 => (hex i h0).not_gt hi).symm
  rw [heq] at hm
  have hnorm : ∀ i, ‖μ i • C.dir i‖ < ρ := fun i => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (hμ i).2
  refine hS.notMem t C.base (fun i => μ i • C.dir i) C.height₀ (fun i => decide (0 ≤ μ i)) δ hδ
    le_rfl (by simpa using hρ) (by simpa using hρ) hnorm (fun i => by simpa using hρ)
    (fun i _ => hS.level_near t C.base i _ _ (by simpa using hρ) (by simpa using hρ) (hnorm i)
      (by simpa using hρ)) (fun i => ?_) h ⟨hb, hh⟩ hm
  have hs : sideSign (decide (0 ≤ μ i)) • (μ i • C.dir i) = |μ i| • C.dir i := by
    rcases le_or_gt 0 (μ i) with hp | hn
    · rw [decide_eq_true hp, sideSign, if_pos rfl, one_smul, abs_of_nonneg hp]
    · rw [decide_eq_false hn.not_ge, abs_of_neg hn, neg_smul]
      simp [sideSign]
  have h0 : (C.sheet i).side (t, C.base) = 0 := C.shadow_point i ▸ (C.sheet i).side_self
  have hdir : 0 < ‖C.dir i‖ := norm_pos_iff.2 ((e.isImmersedAt_iff t _).1 (C.immersed i))
  have hpos : 0 < |μ i| := abs_pos.2 (hμ i).1
  rw [hs, h0]
  unfold InCone
  rw [norm_smul, Real.norm_of_nonneg hpos.le, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hrate := C.rate_pos i
  exact ⟨by nlinarith [mul_pos hpos (mul_pos hdir hdir)], by
    rw [mul_zero, neg_zero]; positivity⟩

/-- The window meets the surface only in the point of the sheet. -/
theorem IsSmall.windowPoint_notMem (hS : C.IsSmall δ ρ) (hlev : ∀ d, e.level t d < C.top)
    (hβ : 0 < β) (j : ι) (hβρ : β * ‖C.dir j‖ < ρ) {z : ℝ × ℝ}
    (hz : |z.1| / δ + |z.2| / β ≤ 1) (hz0 : z ≠ 0) : C.windowPoint j z ∉ e.surface t := by
  classical
  obtain ⟨p, q⟩ := z
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  have hq : |q| / β ≤ 1 - |p| / δ := by linarith
  have hq0 : (0 : ℝ) ≤ |q| / β := by positivity
  have hp : |p| ≤ δ := (div_le_one hδ).1 (by linarith)
  set m := max 0 (1 - |p| / δ) with hmdef
  have hm : m = 1 - |p| / δ := max_eq_right (by linarith)
  set lam : ι → ℝ := Pi.single j (-(q / m)) with hlamdef
  have hmq : -(m * lam j) = q := by
    rw [hlamdef, Pi.single_eq_same]
    rcases (show 0 ≤ m from le_max_left _ _).eq_or_lt with hm0 | hmp
    · have : |q| / β = 0 := le_antisymm (by rw [← hm, ← hm0] at hq; exact hq) hq0
      rw [div_eq_zero_iff, or_iff_left hβ.ne', abs_eq_zero] at this
      simp [this]
    · rw [mul_neg, neg_neg, mul_div_cancel₀ q hmp.ne']
  have key := C.shiftPoint_window hS.separated lam j hp
  rw [hmq] at key
  rw [← key]
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  refine hS.notMem_shift (fun i => ?_) (by linarith [(hends j).2]) (fun d hd hl =>
    C.complete d hd ⟨by linarith [(hends j).1], (hlev d).le⟩) fun i hi => ?_
  · rcases eq_or_ne i j with rfl | hij
    · rw [hlamdef, Pi.single_eq_same, abs_neg, abs_div]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hβρ
      rcases (show 0 ≤ m from le_max_left _ _).eq_or_lt with hm0 | hmp
      · rw [← hm0]; simp [hβ.le]
      · rw [abs_of_pos hmp, div_le_iff₀ hmp, hm, mul_comm, ← div_le_iff₀ hβ]
        exact hq
    · simp [hlamdef, Pi.single_eq_of_ne hij, hS.pos]
  · intro hh
    rcases eq_or_ne i j with rfl | hij
    · have hp0 : p = 0 := by linarith
      have hq' : q = 0 := by rw [← hmq, hi, mul_zero, neg_zero]
      exact hz0 (by rw [hp0, hq', Prod.mk_zero_zero])
    · have h1 := hsep i j hij
      rw [hh, add_sub_cancel_left] at h1
      linarith

/-- A shifted vertical from a foot, run through with any parameter that leaves the foot at once,
is a leg homotopic to the evenly run one. -/
theorem IsSmall.joined_shift (hS : C.IsSmall δ ρ) (htop : C.top = R + 1)
    (hR : ∀ d, e.level t d ≤ R) {a : M} (ha : C.IsFoot a) {lam : ι → ℝ}
    (hlam : ∀ i, |lam i| * ‖C.dir i‖ < ρ) (hup : ∀ i, e.level t a < C.height₀ i → lam i ≠ 0)
    (hdown : ∀ i, ¬ e.level t a < C.height₀ i → lam i = 0) (φ : C(I, ℝ))
    (h0 : φ 0 = e.level t a) (h1 : φ 1 = R + 1)
    (hφ : ∀ s, s ≠ 0 → φ s ∈ Ioc (e.level t a) (R + 1)) :
    ∃ (h : IsLeg (e.surface t) R ((C.shiftPoint δ lam).comp φ))
      (h' : IsLeg (e.surface t) R (e.frameLeg t a R δ C.height₀ fun i => lam i • C.dir i)),
      Joined (⟨_, h⟩ : Leg (e.surface t) R) ⟨_, h'⟩ := by
  have hδ := hS.separated.1
  have hlev : ∀ d, e.level t d < C.top := fun d => by linarith [hR d]
  have hla : e.level t a < R + 1 := by linarith [hR a]
  let ψ : C(I × I, ℝ) :=
    ⟨fun z => (1 - (z.1 : ℝ)) * φ z.2 + (z.1 : ℝ) * e.detourHeight t a R z.2, by
      unfold detourHeight; fun_prop⟩
  have hψ : ∀ r s, s ≠ 0 → ψ (r, s) ∈ Ioc (e.level t a) (R + 1) := fun r s hs => by
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
    exact (convex_Ioc _ _) (hφ s hs) (by
      unfold detourHeight
      constructor <;> nlinarith [s.2.2]) (by linarith [r.2.2]) r.2.1 (by ring)
  have hleg : ∀ r, IsLeg (e.surface t) R ((C.shiftPoint δ lam).comp (ψ.curry r)) := fun r => by
    refine ⟨⟨a, ?_⟩, ?_, fun s hs => hS.notMem_shift hlam ?_ (fun d hd hl => ?_) fun i hi => ?_⟩
    · show e.toFun t a = C.shiftPoint δ lam (ψ (r, 0))
      have e0 : ψ (r, 0) = e.level t a := by simp [ψ, h0, detourHeight]; ring
      rw [e0, C.shiftPoint_eq_lift hδ fun i hi => hdown i fun hlt => by
        linarith [ha.gap hS.separated hlt, (abs_lt.1 hi).1], ← ha.1]
      exact (lift_proj_lastCoord _).symm
    · show R < lastCoord (C.shiftPoint δ lam (ψ (r, 1)))
      have e1 : ψ (r, 1) = R + 1 := by simp [ψ, h1, detourHeight]; ring
      rw [e1, shiftPoint, ContinuousMap.coe_mk, lastCoord_lift]
      linarith
    · exact htop ▸ (hψ r s hs).2
    · exact ha.complete hlev hd (hl ▸ (hψ r s hs).1)
    · intro hh
      exact hup i (hh ▸ (hψ r s hs).1) hi
  have e0 : (C.shiftPoint δ lam).comp (ψ.curry 0) = (C.shiftPoint δ lam).comp φ := by
    ext1 s; simp [ψ]
  have e1 : (C.shiftPoint δ lam).comp (ψ.curry 1) =
      e.frameLeg t a R δ C.height₀ fun i => lam i • C.dir i := by
    refine ContinuousMap.ext fun s => ?_
    show lift _ _ = lift _ _
    simp [ψ, ha.1]
  exact ⟨e0 ▸ hleg 0, e1 ▸ hleg 1, ⟨{
    toFun := fun r => ⟨_, hleg r⟩
    continuous_toFun :=
      ((ContinuousMap.continuous_postcomp _).comp ψ.curry.continuous).subtype_mk _
    source' := Subtype.ext e0
    target' := Subtype.ext e1 }⟩⟩

theorem abs_footShift_lt (hS : C.IsSmall δ ρ) (hβ : 0 < β) (hβρ : ∀ i, β * ‖C.dir i‖ < ρ)
    (ς : ι → Bool) (a : M) (i : ι) : |C.footShift β ς a i| * ‖C.dir i‖ < ρ := by
  rw [footShift]
  split_ifs
  · rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hβ]; exact hβρ i
  · simpa using hS.pos

omit [Fintype ι] in
theorem footShift_ne_zero (hβ : 0 < β) (ς : ι → Bool) {a : M} {i : ι}
    (hi : e.level t a < C.height₀ i) : C.footShift β ς a i ≠ 0 := by
  rw [footShift, if_pos hi]
  cases ς i <;> simp [sideSign, hβ.ne']

/-- The legs from a foot are legs. -/
theorem IsSmall.isLeg_footLeg (hS : C.IsSmall δ ρ) (htop : C.top = R + 1)
    (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β) (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) {a : M}
    (ha : C.IsFoot a) (ς : ι → Bool) : IsLeg (e.surface t) R (C.footLeg a R δ β ς) := by
  obtain ⟨-, h, -⟩ := hS.joined_shift htop hR ha (lam := C.footShift β ς a)
    (abs_footShift_lt hS hβ hβρ ς a) (fun i hi => footShift_ne_zero hβ ς hi)
    (fun i hi => if_neg hi) ⟨e.detourHeight t a R, by unfold detourHeight; fun_prop⟩
    (by simp [detourHeight]) (by simp [detourHeight]) fun s hs => by
      have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
      have := hR a
      simp only [ContinuousMap.coe_mk, detourHeight]
      constructor <;> nlinarith [s.2.2]
  exact h

/-- A leg from a sheet along the shifted vertical. -/
theorem IsSmall.colour_from_sheet {X : Type*} [Quandle X] (hS : C.IsSmall δ ρ)
    (htop : C.top = R + 1) (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β)
    (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) (K : e.Colouring t R X) (ς : ι → Bool) {j : ι}
    {εm : ℝ} (hεpos : 0 < εm) (hεδ : εm ≤ δ / 2) {y z : E4}
    {σ₀ : Path (e.toFun t (C.point j)) y} {τ : Path y z}
    (hσ : ∀ s : I, σ₀ s = C.shiftPoint δ (C.footShift β ς (C.point j))
      (C.height₀ j + s * εm))
    (hτ : ∀ s : I, τ s = C.shiftPoint δ (C.footShift β ς (C.point j))
      ((1 - (s : ℝ)) * (C.height₀ j + εm) + s * (R + 1)))
    (hl : IsLeg (e.surface t) R (σ₀.trans τ).toContinuousMap) :
    K.toFun ⟨_, hl⟩ =
      K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ (C.isFoot_point j) ς⟩ := by
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  have hupj := (hends j).2
  rw [htop] at hupj
  set ℓ := C.height₀ j with hℓ
  let hin : Path ℓ (R + 1) := (Path.segment ℓ (ℓ + εm)).trans (Path.segment (ℓ + εm) (R + 1))
  obtain ⟨h', _, hjn⟩ := hS.joined_shift htop hR (C.isFoot_point j)
    (lam := C.footShift β ς (C.point j)) (abs_footShift_lt hS hβ hβρ _ _)
    (fun i hi => footShift_ne_zero hβ _ hi) (fun i hi => if_neg hi) hin.toContinuousMap
    hin.source hin.target (fun s hs => by
      simp only [hin, Path.coe_toContinuousMap, Path.trans_apply, Path.segment_apply,
        AffineMap.lineMap_apply_ring]
      have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
      have := s.2.2
      show _ ∈ Ioc ℓ _
      split_ifs <;> constructor <;> nlinarith)
  have heq : (σ₀.trans τ).toContinuousMap =
      (C.shiftPoint δ (C.footShift β ς (C.point j))).comp hin.toContinuousMap := by
    refine ContinuousMap.ext fun u => trans_eq_curve
      (C.shiftPoint δ (C.footShift β ς (C.point j))) (p := Path.segment ℓ (ℓ + εm))
      (q := Path.segment (ℓ + εm) (R + 1)) (fun s => ?_) (fun s => ?_) u
    · rw [hσ, Path.segment_apply, AffineMap.lineMap_apply_ring, hℓ]
      congr 1
      ring
    · rw [hτ, Path.segment_apply, AffineMap.lineMap_apply_ring]
  rw [show (⟨_, hl⟩ : Leg (e.surface t) R) = ⟨_, h'⟩ from Subtype.ext heq]
  exact K.joined _ _ hjn

omit [Fintype ι] in
/-- A sheet within reach of a height from just below another one on is that one or higher. -/
theorem IsSeparated.height₀_le (hδ : C.IsSeparated δ) {i j : ι} {h : ℝ}
    (hh : C.height₀ j - δ ≤ h) (hi : |h - C.height₀ i| < δ) (hij : i ≠ j) :
    C.height₀ j + 4 * δ ≤ C.height₀ i := by
  have h1 := hδ.2.1 i j hij
  rcases le_abs.1 h1 with h1 | h1
  · linarith
  · linarith [(abs_lt.1 hi).2, hδ.1]

open Classical in
/-- **Flipping a sheet behind any start.**  A leg reaches the vertical of the column just below
the sheet of `C.point j` and runs up it, passing the higher sheets on given sides.  Passing this
sheet on its positive side, not its negative one, acts on the colour by that of the leg from the
sheet. -/
theorem IsSmall.colour_flip_stub {X : Type*} [Quandle X] (hS : C.IsSmall δ ρ)
    (htop : C.top = R + 1) (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β)
    (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) (K : e.Colouring t R X) (ς : ι → Bool) {j : ι} :
    ∀ {p₀ q : E4} (stub : Path p₀ (lift C.base (C.height₀ j - δ))), p₀ ∈ e.surface t →
    (∀ s, s ≠ 0 → stub s ∉ e.surface t) →
    ∀ {P Q : Path (lift C.base (C.height₀ j - δ)) q},
    (∀ s : I, P s = C.shiftPoint δ (Function.update (C.footShift β ς (C.point j)) j β)
      ((1 - (s : ℝ)) * (C.height₀ j - δ) + s * (R + 1))) →
    (∀ s : I, Q s = C.shiftPoint δ (Function.update (C.footShift β ς (C.point j)) j (-β))
      ((1 - (s : ℝ)) * (C.height₀ j - δ) + s * (R + 1))) →
    ∀ (hPl : IsLeg (e.surface t) R (stub.trans P).toContinuousMap)
      (hQl : IsLeg (e.surface t) R (stub.trans Q).toContinuousMap),
    K.toFun ⟨_, hPl⟩ =
      K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ (C.isFoot_point j) ς⟩ ◃
        K.toFun ⟨_, hQl⟩ := by
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  have hlev : ∀ d, e.level t d < C.top := fun d => by linarith [hR d]
  obtain ⟨hlowj, hupj⟩ := hends j
  rw [htop] at hupj
  have hsmallδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (min δ β / 2) :=
    Ioc_mem_nhdsGT (half_pos (lt_min hδ hβ))
  obtain ⟨εm, hrule, hεpos, hεle⟩ :=
    ((K.meridian_rule (C.point j) up (e.isTransverse_up (C.immersed j))).and hsmallδ).exists
  have hεδ : εm ≤ δ / 2 := hεle.trans (by linarith [min_le_left δ β])
  have hεβ : εm ≤ β / 2 := hεle.trans (by linarith [min_le_right δ β])
  set ℓ := C.height₀ j with hℓ
  set μ := C.footShift β ς (C.point j) with hμdef
  intro p₀ q stub hp₀ hstub P Q hP hQ hPl hQl
  have hμj : μ j = 0 := if_neg (lt_irrefl _)
  set G₀ := C.shiftPoint δ μ with hG₀
  set w := C.windowPoint j with hwdef
  set c := e.toFun t (C.point j) with hcdef
  have hc : c = lift C.base ℓ := by rw [← C.shadow_point j]; exact (lift_proj_lastCoord _).symm
  have hwG : ∀ p : ℝ, |p| ≤ δ → w (p, 0) = G₀ (ℓ + p) := fun p hp => by
    rw [hG₀, C.shiftPoint_window hS.separated _ j hp, hμj, mul_zero, neg_zero]
  have hwc : ∀ z : ℝ × ℝ, w z = c + (z.1 • up + z.2 • -lift (C.dir j) 0) := fun z => by
    rw [hc]
    ext i
    fin_cases i <;> simp [hwdef, windowPoint, lift, up, hℓ] <;> ring
  have hX1 : w (εm, 0) = c + εm • up := by simp [hwc]
  have hG₀off : ∀ h ∈ Ioc ℓ (R + 1), G₀ h ∉ e.surface t := fun h hh =>
    hS.notMem_shift (abs_footShift_lt hS hβ hβρ ς _) (htop ▸ hh.2)
      (fun d hd hl => (C.isFoot_point j).complete hlev hd (hl ▸ hh.1)) fun i hi hih =>
        footShift_ne_zero hβ ς (show ℓ < C.height₀ i from hih ▸ hh.1) hi
  set D := diamond δ β
  have hD : Convex ℝ D := convex_diamond hδ hβ
  have hwD : ∀ z ∈ D, z ≠ 0 → w z ∉ e.surface t :=
    fun z hz hz0 => hS.windowPoint_notMem hlev hβ j (hβρ j) hz hz0
  let Xlo := lift C.base (ℓ - δ)
  let Xhi := G₀ (ℓ + δ)
  let Y := w (-εm, 0)
  have hlo : w (-δ, 0) = Xlo := by simp [hwdef, windowPoint, Xlo, hℓ, sub_eq_add_neg]
  have hhi : w (δ, 0) = Xhi := hwG _ (by rw [abs_of_pos hδ])
  let bl := bulgePath δ β εm
  have hbl := bulgePath_spec hδ hβ hεpos hεδ
  let graph := graphPath δ β
  have hgr : ∀ k : ℝ, |k| = 1 → ∀ s, graph k s ∈ D ∧ 0 ≤ k * (graph k s).2 ∧ graph k s ≠ 0 :=
    fun k hk => graphPath_spec hδ hβ hk
  let arc := arcPath εm
  have harc : ∀ k : ℝ, |k| = 1 → ∀ s, arc k s ∈ D ∧ 0 ≤ k * (arc k s).2 ∧ arc k s ≠ 0 :=
    fun k hk => arcPath_spec hδ hβ hεpos hεδ hεβ hk
  let α₀ : Path Xlo (c + εm • up) := windowPath w bl hlo hX1
  let sp : Path (c + εm • up) Xhi := windowPath w (Path.segment (εm, (0 : ℝ)) (δ, 0)) hX1 hhi
  let sm : Path Xlo Y := windowPath w (Path.segment (-δ, (0 : ℝ)) (-εm, 0)) hlo rfl
  let upArc : Path (c + εm • up) Y :=
    windowPath w (arc 1) (by rw [one_mul]; exact hX1) (by simp [Y])
  let loArc : Path Y (c + εm • up) :=
    windowPath w (arc (-1)) (by simp [Y]) (by simpa using hX1)
  let Ap : Path Xlo Xhi := windowPath w (graph 1) hlo hhi
  let Am : Path Xlo Xhi := windowPath w (graph (-1)) hlo hhi
  let tail : Path Xhi (G₀ (R + 1)) := curvePath G₀ (ℓ + δ) (R + 1) rfl rfl
  let Bt : Path (c + εm • up) (G₀ (R + 1)) := curvePath G₀ (ℓ + εm) (R + 1)
    (by rw [← hX1, hwG _ (by rw [abs_of_pos hεpos]; linarith)]) rfl
  -- off the surface
  have onW : ∀ {z₀ z₁ : ℝ × ℝ} {x y : E4} (p : Path z₀ z₁) (hx : w z₀ = x) (hy : w z₁ = y)
      {k : ℝ}, (∀ s, p s ∈ D ∧ 0 ≤ k * (p s).2 ∧ p s ≠ 0) →
      ∀ s, windowPath w p hx hy s ∉ e.surface t := fun p hx hy k hp s => by
    rw [windowPath_apply]; exact hwD _ (hp s).1 (hp s).2.2
  have hspD : ∀ k : ℝ, ∀ s, Path.segment (εm, (0 : ℝ)) (δ, 0) s ∈ D ∧
      0 ≤ k * (Path.segment (εm, (0 : ℝ)) (δ, 0) s).2 ∧
      Path.segment (εm, (0 : ℝ)) (δ, 0) s ≠ 0 := fun k s => by
    obtain ⟨h1, h2, h3⟩ := segment_axis_spec (β := β) hδ hβ (p₀ := εm) (p₁ := δ) (by rw [abs_of_pos hεpos]; linarith)
      (by rw [abs_of_pos hδ]) (mul_pos hεpos hδ) s
    exact ⟨h1, by rw [h2, mul_zero], h3⟩
  have hsmD : ∀ k : ℝ, ∀ s, Path.segment (-δ, (0 : ℝ)) (-εm, 0) s ∈ D ∧
      0 ≤ k * (Path.segment (-δ, (0 : ℝ)) (-εm, 0) s).2 ∧
      Path.segment (-δ, (0 : ℝ)) (-εm, 0) s ≠ 0 := fun k s => by
    obtain ⟨h1, h2, h3⟩ := segment_axis_spec (β := β) hδ hβ (p₀ := -δ) (p₁ := -εm) (by rw [abs_neg, abs_of_pos hδ])
      (by rw [abs_neg, abs_of_pos hεpos]; linarith) (by rw [neg_mul_neg]; exact mul_pos hδ hεpos) s
    exact ⟨h1, by rw [h2, mul_zero], h3⟩
  have nα₀ : ∀ s, α₀ s ∉ e.surface t := onW bl _ _ hbl
  have nsp : ∀ s, sp s ∉ e.surface t := onW _ _ _ (hspD 1)
  have nsm : ∀ s, sm s ∉ e.surface t := onW _ _ _ (hsmD 1)
  have nup : ∀ s, upArc s ∉ e.surface t := onW _ _ _ (harc 1 abs_one)
  have nlo : ∀ s, loArc s ∉ e.surface t := onW _ _ _ (harc (-1) (by simp))
  have nAp : ∀ s, Ap s ∉ e.surface t := onW _ _ _ (hgr 1 abs_one)
  have nAm : ∀ s, Am s ∉ e.surface t := onW _ _ _ (hgr (-1) (by simp))
  have hcur : ∀ h₀ h₁ : ℝ, ℓ < h₀ → ℓ < h₁ → h₀ ≤ R + 1 → h₁ ≤ R + 1 → ∀ s : I,
      (1 - (s : ℝ)) * h₀ + (s : ℝ) * h₁ ∈ Ioc ℓ (R + 1) := fun h₀ h₁ a1 a2 b1 b2 s =>
    convex_Ioc _ _ ⟨a1, b1⟩ ⟨a2, b2⟩ (by linarith [s.2.2]) s.2.1 (by ring)
  have ntail : ∀ s, tail s ∉ e.surface t := fun s => by
    exact hG₀off _ (hcur (ℓ + δ) (R + 1) (by linarith) (by linarith) (by linarith) le_rfl s)
  have nBt : ∀ s, Bt s ∉ e.surface t := fun s => by
    exact hG₀off _ (hcur (ℓ + εm) (R + 1) (by linarith) (by linarith) (by linarith) le_rfl s)
  have hhigh : R < lastCoord (G₀ (R + 1)) := by
    show R < lastCoord (lift _ _)
    rw [lastCoord_lift]; linarith
  have hmer : e.meridian t (C.point j) up εm = upArc.trans loArc := by
    refine Path.ext (funext fun s => ?_)
    rw [Path.trans_apply]
    show circleLoop _ _ _ _ s = _
    rw [circleLoop_apply, meridianPartner, cross₄_up]
    have hn : cross₃ (proj (A.tangent (e.toFun t) (C.point j) 0))
        (proj (A.tangent (e.toFun t) (C.point j) 1)) = C.dir j := rfl
    rw [hn]
    split_ifs with hs
    · simp only [upArc, windowPath_apply, hwc, arc, arcPath, Path.coe_mk_mk, one_mul]
      rw [smul_add, smul_smul, smul_smul, mul_assoc 2 Real.pi, mul_left_comm 2 Real.pi]
    · simp only [loArc, windowPath_apply, hwc, arc, arcPath, Path.coe_mk_mk]
      rw [show Real.pi * (2 * (s : ℝ) - 1) = 2 * Real.pi * s - Real.pi by ring,
        Real.cos_sub_pi, Real.sin_sub_pi, smul_add, smul_smul, smul_smul]
      congr 1
      simp
  have nmer : ∀ s, e.meridian t (C.point j) up εm s ∉ e.surface t := by
    rw [hmer]; exact trans_notMem nup nlo
  -- the two homotopies
  have hspT : (offPath (sp.trans tail) (trans_notMem nsp ntail)).Homotopic (offPath Bt nBt) := by
    refine homotopic_of_curve G₀ (convex_Ioc ℓ (R + 1)) hG₀off
      ((Path.segment (ℓ + εm) (ℓ + δ)).trans (Path.segment (ℓ + δ) (R + 1)))
      (Path.segment (ℓ + εm) (R + 1)) (fun s => ?_) (fun s => ?_)
      (trans_eq_curve G₀ (fun s => ?_) fun s => ?_) (fun s => ?_) _ _
    · rw [Path.trans_apply]
      split_ifs <;>
        · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
          exact hcur _ _ (by linarith) (by linarith) (by linarith) (by linarith) _
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
      exact hcur _ _ (by linarith) (by linarith) (by linarith) le_rfl _
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
      show w (Path.segment (εm, (0 : ℝ)) (δ, 0) s) = _
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      rw [hwG _ (abs_le.2 ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩)]
      congr 1
      ring
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]; rfl
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]; rfl
  have hv : ((0 : ℝ), β) ∈ D := by simpa using tip_mem_diamond (δ := δ) hβ abs_one
  have hv' : ((0 : ℝ), -β) ∈ D := by
    simpa using tip_mem_diamond (δ := δ) hβ (k := -1) (by simp)
  have hupperA : (offPath (α₀.trans sp) (trans_notMem nα₀ nsp)).Homotopic (offPath Ap nAp) := by
    refine homotopic_of_half w hD hv (ς := 1) (by simpa using hβ) hwD
      (bl.trans (Path.segment (εm, (0 : ℝ)) (δ, 0))) (graph 1) (fun s => ?_) (hgr 1 abs_one)
      (fun s => ?_) (fun s => rfl) _ _
    · rw [Path.trans_apply]
      split_ifs
      exacts [hbl _, hspD 1 _]
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
  have hupperB : (offPath (α₀.trans upArc) (trans_notMem nα₀ nup)).Homotopic (offPath sm nsm) := by
    refine homotopic_of_half w hD hv (ς := 1) (by simpa using hβ) hwD
      ((bl.trans ((arc 1).cast (by simp) rfl)).cast rfl (by simp))
      (Path.segment (-δ, (0 : ℝ)) (-εm, 0)) (fun s => ?_) (hsmD 1) (fun s => ?_) (fun s => rfl) _ _
    · rw [Path.cast_coe, Path.trans_apply]
      split_ifs
      exacts [hbl _, harc 1 abs_one _]
    · rw [Path.cast_coe, Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
  have hlowerA : (offPath (sm.trans (loArc.trans sp))
      (trans_notMem nsm (trans_notMem nlo nsp))).Homotopic (offPath Am nAm) := by
    refine homotopic_of_half w hD hv' (ς := -1) (by simpa using hβ) hwD
      ((Path.segment (-δ, (0 : ℝ)) (-εm, 0)).trans
        (((arc (-1)).cast (by simp) (by simp)).trans (Path.segment (εm, (0 : ℝ)) (δ, 0))))
      (graph (-1)) (fun s => ?_) (hgr (-1) (by simp)) (fun s => ?_) (fun s => rfl) _ _
    · rw [Path.trans_apply]
      split_ifs
      · exact hsmD (-1) _
      · rw [Path.trans_apply]
        split_ifs
        exacts [harc (-1) (by simp) _, hspD (-1) _]
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
  have hom₁ : (offPath (α₀.trans Bt) (trans_notMem nα₀ nBt)).Homotopic
      (offPath (Ap.trans tail) (trans_notMem nAp ntail)) := by
    rw [offPath_trans α₀ Bt nα₀ nBt, offPath_trans Ap tail nAp ntail]
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.2 hspT, ← Path.Homotopic.Quotient.eq.2 hupperA,
      offPath_trans sp tail nsp ntail, offPath_trans α₀ sp nα₀ nsp, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hom₂ : (offPath (α₀.trans ((e.meridian t (C.point j) up εm).trans Bt))
      (trans_notMem nα₀ (trans_notMem nmer nBt))).Homotopic
      (offPath (Am.trans tail) (trans_notMem nAm ntail)) := by
    rw [offPath_trans α₀ _ nα₀ (trans_notMem nmer nBt), offPath_trans _ Bt nmer nBt,
      offPath_trans Am tail nAm ntail]
    refine Path.Homotopic.Quotient.eq.1 ?_
    have split : ∀ (γ : Path (c + εm • up) (c + εm • up)), γ = upArc.trans loArc →
        ∀ hγ : ∀ s, γ s ∉ e.surface t, offPath γ hγ = (offPath upArc nup).trans (offPath loArc nlo) := by
      rintro _ rfl _
      exact offPath_trans upArc loArc nup nlo
    rw [split _ hmer nmer]
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [← Path.Homotopic.Quotient.eq.2 hspT, ← Path.Homotopic.Quotient.eq.2 hlowerA, offPath_trans sp tail nsp ntail,
      offPath_trans sm _ nsm (trans_notMem nlo nsp), offPath_trans loArc sp nlo nsp]
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [← Path.Homotopic.Quotient.eq.2 hupperB, offPath_trans α₀ upArc nα₀ nup]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  -- the edges and the shifted verticals
  have hedge : ∀ k k' : ℝ, |k| = 1 → k' = -k → ∀ {q : E4}
      {P : Path Xlo q}, (∀ s : I, P s = C.shiftPoint δ (Function.update μ j (k * β))
        ((1 - (s : ℝ)) * (ℓ - δ) + s * (R + 1))) →
      ∀ (hq : G₀ (R + 1) = q) (hPoff : ∀ s, P s ∉ e.surface t)
        (hE : ∀ s, ((windowPath w (graph k') hlo hhi).trans tail).cast rfl hq.symm s ∉
          e.surface t),
        (offPath P hPoff).Homotopic
          (offPath (((windowPath w (graph k') hlo hhi).trans tail).cast rfl hq.symm) hE) := by
    intro k k' hk hk' q P hP hq hPoff hE
    subst hk'
    have hI : ∀ x y : ℝ, x ∈ Icc (ℓ - δ) (R + 1) → y ∈ Icc (ℓ - δ) (R + 1) → ∀ s : I,
        (1 - (s : ℝ)) * x + (s : ℝ) * y ∈ Icc (ℓ - δ) (R + 1) := fun x y hx hy s =>
      convex_Icc _ _ hx hy (by linarith [s.2.2]) s.2.1 (by ring)
    refine homotopic_of_curve (C.shiftPoint δ (Function.update μ j (k * β)))
      (convex_Icc (ℓ - δ) (R + 1)) (fun h hh => hS.notMem_shift (fun i => ?_) (htop ▸ hh.2)
        (fun d hd hl => C.complete d hd ⟨by linarith [hh.1], (hlev d).le⟩) fun i hi hih => ?_)
      (Path.segment (ℓ - δ) (R + 1))
      ((Path.segment (ℓ - δ) (ℓ + δ)).trans (Path.segment (ℓ + δ) (R + 1)))
      (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) hPoff hE
    · rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, abs_mul, hk, one_mul, abs_of_pos hβ]; exact hβρ _
      · rw [Function.update_of_ne hij]; exact abs_footShift_lt hS hβ hβρ ς _ i
    · rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self] at hi
        simp [hβ.ne', show k ≠ 0 from fun h => by simp [h] at hk] at hi
      · rw [Function.update_of_ne hij] at hi
        have := hS.separated.height₀_le hh.1 (by rwa [hih, sub_self, abs_zero]) hij
        exact footShift_ne_zero hβ ς (show ℓ < C.height₀ i by linarith) hi
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
      exact hI _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ _
    · rw [Path.trans_apply]
      split_ifs <;>
        · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
          exact hI _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ _
    · rw [hP, Path.segment_apply, AffineMap.lineMap_apply_ring]
    · rw [Path.cast_coe]
      refine trans_eq_curve _ (fun s => ?_) (fun s => ?_) s
      · rw [Path.segment_apply, AffineMap.lineMap_apply_ring, windowPath_apply]
        have hs : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
        have hp : |(2 * (s : ℝ) - 1) * δ| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_of_le_one_left hδ.le hs
        rw [show (1 - (s : ℝ)) * (ℓ - δ) + s * (ℓ + δ) = ℓ + (2 * (s : ℝ) - 1) * δ by ring,
          C.shiftPoint_window hS.separated _ j hp, Function.update_self, abs_mul,
          abs_of_pos hδ, mul_div_assoc, div_self hδ.ne', mul_one, max_eq_right (by linarith)]
        show w _ = w _
        simp only [graph, graphPath, Path.coe_mk_mk]
        congr 1
        refine Prod.ext rfl ?_
        ring
      · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
        refine C.shiftPoint_congr hδ fun i hi => ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [abs_of_nonneg (by nlinarith [s.2.1, s.2.2])] at hi
          nlinarith [s.2.1, s.2.2]
        · rw [Function.update_of_ne hij]
  -- the three legs of the meridian rule
  have hc0 : c ∈ e.surface t := ⟨_, rfl⟩
  have hsegc : ∀ s : I, Path.segment c (c + εm • up) s = w ((s : ℝ) * εm, 0) := fun s => by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, hwc]
    simp only [zero_smul, add_zero]
    module
  have hsegw : ∀ s : I, ((s : ℝ) * εm, (0 : ℝ)) ∈ D ∧ |(s : ℝ) * εm| ≤ δ := fun s => by
    have h1 : |(s : ℝ) * εm| ≤ δ := by
      rw [abs_of_nonneg (mul_nonneg s.2.1 hεpos.le)]; nlinarith [s.2.2]
    exact ⟨axis_mem_diamond hδ h1, h1⟩
  have nseg : ∀ s, s ≠ 0 → Path.segment c (c + εm • up) s ∉ e.surface t := fun s hs => by
    rw [hsegc]
    refine hwD _ (hsegw s).1 fun h => hs (Subtype.ext ?_)
    exact (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_right hεpos.ne'
  have hq : G₀ (R + 1) = q := by
    rw [← P.target, hP, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, hG₀]
    refine C.shiftPoint_congr hδ fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · linarith [(abs_lt.1 hi).2]
    · rw [Function.update_of_ne hij]
  subst hq
  obtain ⟨-, -, -, nP⟩ := hPl.trans_parts
  obtain ⟨-, -, -, nQ⟩ := hQl.trans_parts
  have nstub₀ : ∀ s, s ≠ 0 → stub.trans α₀ s ∉ e.surface t :=
    fun s hs => trans_notMem_of_ne_zero hstub nα₀ hs
  have h := hrule (stub.trans α₀) Bt (IsLeg.of_parts hp₀ hhigh nstub₀ nBt)
    (IsLeg.of_parts hp₀ hhigh nstub₀ (trans_notMem nmer nBt))
    (IsLeg.of_parts hc0 hhigh nseg nBt)
  have e1 := K.joined _ _ (((Leg.joined_trans_assoc (IsLeg.of_parts hp₀ hhigh nstub₀ nBt)
      (IsLeg.of_parts hp₀ hhigh hstub (trans_notMem nα₀ nBt))).trans
    (Leg.joined_trans_of_homotopic stub hp₀ hhigh hstub _ _ hom₁)).trans
    (Leg.joined_trans_of_homotopic stub hp₀ hhigh hstub (trans_notMem nAp ntail) nQ
      (hedge (-1) 1 (by simp) (by simp) (P := Q) (fun s => by rw [hQ, neg_one_mul]) rfl nQ
        (trans_notMem nAp ntail)).symm))
  have e2 := K.joined _ _
    (((Leg.joined_trans_assoc (IsLeg.of_parts hp₀ hhigh nstub₀ (trans_notMem nmer nBt))
      (IsLeg.of_parts hp₀ hhigh hstub (trans_notMem nα₀ (trans_notMem nmer nBt)))).trans
    (Leg.joined_trans_of_homotopic stub hp₀ hhigh hstub _ _ hom₂)).trans
    (Leg.joined_trans_of_homotopic stub hp₀ hhigh hstub (trans_notMem nAm ntail) nP
      (hedge 1 (-1) abs_one rfl (P := P) (fun s => by rw [hP, one_mul]) rfl nP
        (trans_notMem nAm ntail)).symm))
  rw [e1, e2] at h
  rw [hS.colour_from_sheet htop hR hβ hβρ K ς hεpos hεδ
      (fun s => (hsegc s).trans (hwG _ (hsegw s).2)) (fun s => rfl)] at h
  exact h

open Classical in
/-- **Flipping a sheet.**  Passing the sheet of `C.point j` on its positive side, not its negative
one, acts on the colour of a leg from a foot by the colour of the leg from that sheet. -/
theorem IsSmall.colour_flip {X : Type*} [Quandle X] (hS : C.IsSmall δ ρ) (htop : C.top = R + 1)
    (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β) (hβρ : ∀ i, β * ‖C.dir i‖ < ρ)
    (K : e.Colouring t R X) {a : M} (ha : C.IsFoot a) (ς : ι → Bool) {j : ι}
    (hj : e.level t a < C.height₀ j) :
    K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha (Function.update ς j true)⟩ =
      K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ (C.isFoot_point j) ς⟩ ◃
        K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha (Function.update ς j false)⟩ := by
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  have hgap := ha.gap hS.separated hj
  obtain ⟨hlowj, hupj⟩ := hends j
  rw [htop] at hupj
  set ℓ := C.height₀ j with hℓ
  set lam := C.footShift β ς a with hlamdef
  have hfs : ∀ b, C.footShift β (Function.update ς j b) a =
      Function.update lam j (sideSign b * β) := fun b => by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · rw [footShift, if_pos hj, Function.update_self, Function.update_self]
    · simp [footShift, hlamdef, hij]
  let stub : Path (e.toFun t a) (lift C.base (ℓ - δ)) :=
    curvePath (C.shiftPoint δ (Function.update lam j 0)) (e.level t a) (ℓ - δ) (by
      rw [C.shiftPoint_eq_lift hδ fun i hi => ?_, ← ha.1]
      · exact lift_proj_lastCoord _
      · rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
        · rw [Function.update_of_ne hij, hlamdef, footShift, if_neg fun hlt => ?_]
          linarith [ha.gap hS.separated hlt, (abs_lt.1 hi).1]) (by
      refine C.shiftPoint_eq_lift hδ fun i hi => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
      · linarith [hS.separated.height₀_le le_rfl hi hij, (abs_lt.1 hi).1])
  set μ := C.footShift β ς (C.point j) with hμdef
  have hend : ∀ x : ℝ, C.shiftPoint δ (Function.update μ j x) (R + 1) = lift C.base (R + 1) :=
    fun x => C.shiftPoint_eq_lift hδ fun i hi => by linarith [(hends i).2, (abs_lt.1 hi).2]
  have hbeg : ∀ x : ℝ, C.shiftPoint δ (Function.update μ j x) (ℓ - δ) = lift C.base (ℓ - δ) :=
    fun x => C.shiftPoint_eq_lift hδ fun i hi => by
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ] at hi; exact absurd hi (lt_irrefl _)
      · linarith [hS.separated.height₀_le le_rfl hi hij, (abs_lt.1 hi).1]
  let pass : ℝ → Path (lift C.base (ℓ - δ)) (lift C.base (R + 1)) := fun x =>
    curvePath (C.shiftPoint δ (Function.update μ j x)) (ℓ - δ) (R + 1) (hbeg x) (hend x)
  let hts : Path (e.level t a) (R + 1) :=
    (Path.segment (e.level t a) (ℓ - δ)).trans (Path.segment (ℓ - δ) (R + 1))
  have key : ∀ b, ∃ h : IsLeg (e.surface t) R (stub.trans (pass (sideSign b * β))).toContinuousMap,
      K.toFun ⟨_, h⟩ =
        K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha (Function.update ς j b)⟩ := by
    intro b
    obtain ⟨h', _, hjn⟩ := hS.joined_shift htop hR ha
      (lam := C.footShift β (Function.update ς j b) a) (abs_footShift_lt hS hβ hβρ _ a)
      (fun i hi => footShift_ne_zero hβ _ hi) (fun i hi => if_neg hi) hts.toContinuousMap
      hts.source hts.target (fun s hs => by
        simp only [hts, Path.coe_toContinuousMap, Path.trans_apply, Path.segment_apply,
          AffineMap.lineMap_apply_ring]
        have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
        have := s.2.2
        split_ifs <;> constructor <;> nlinarith)
    have heq : (stub.trans (pass (sideSign b * β))).toContinuousMap =
        (C.shiftPoint δ (C.footShift β (Function.update ς j b) a)).comp hts.toContinuousMap := by
      refine ContinuousMap.ext fun u => trans_eq_curve
        (C.shiftPoint δ (C.footShift β (Function.update ς j b) a))
        (p := Path.segment (e.level t a) (ℓ - δ)) (q := Path.segment (ℓ - δ) (R + 1))
        (fun s => ?_) (fun s => ?_) u <;>
        rw [Path.segment_apply, AffineMap.lineMap_apply_ring, hfs] <;>
        refine C.shiftPoint_congr hδ fun i hi => ?_ <;>
        rcases eq_or_ne i j with rfl | hij
      · rw [abs_of_neg (by nlinarith [s.2.1, s.2.2])] at hi
        nlinarith [s.2.1, s.2.2]
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      · rw [Function.update_self, Function.update_self]
      · have := hS.separated.height₀_le (i := i) (j := j) (by nlinarith [s.2.1, s.2.2]) hi hij
        rw [Function.update_of_ne hij, Function.update_of_ne hij, hμdef, hlamdef, footShift, footShift,
          if_pos (show e.level t a < C.height₀ i by linarith),
          if_pos (show e.level t (C.point j) < C.height₀ i by
            show C.height₀ j < _; linarith)]
    exact ⟨heq ▸ h', (congrArg K.toFun (Subtype.ext heq)).trans (K.joined _ _ hjn)⟩
  obtain ⟨hPl, hP⟩ := key true
  obtain ⟨hQl, hQ⟩ := key false
  obtain ⟨hp₀, -, hstub, -⟩ := hPl.trans_parts
  rw [← hP, ← hQ]
  exact hS.colour_flip_stub htop hR hβ hβρ K ς stub hp₀ hstub
    (fun s => by simp [pass, curvePath, sideSign]; rfl)
    (fun s => by simp [pass, curvePath, sideSign]; rfl) hPl hQl

end Column

end Family

end SurfaceKnot
