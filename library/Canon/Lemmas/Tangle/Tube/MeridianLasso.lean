/-
The meridian loop of a string of a string link is a lasso around the end point of the string.
-/
import Canon.Lemmas.Tangle.Tube.Lasso
import Canon.Lemmas.Tangle.WallLoop
import Canon.Lemmas.Tangle.RectAnnulus

/-!
# Meridian loops and lassos

In the top face of the box of a string link, the meridian loop of the `j`-th string runs from
the base point along the front edge, around a rectangle that contains the initial point of the
string, and back.  This file shows that it is homotopic, in the complement of the string link,
to the lasso around that point conjugated by any path in the front half of the face, and that
the same holds for the copy of the meridian loop in the bottom face.  If the lasso in the top
face is the lasso in the bottom face conjugated by a parallel of the string, as the tube lemma
asserts, this gives the relation between the meridian loops in the two faces and the longitude
loop of the string.

## Main definitions

* `TangleB.frontHalf`: the part in front of the plane `y = 0` of a horizontal section of the box.
* `TangleB.IsStringLink.meridianLoopBottom`: the copy of the meridian loop in the bottom face,
  based at the midpoint of the front edge of that face.

## Main results

* `TangleB.IsStringLink.rectLoop_homotopic_conj`: the rectangle loop of the `j`-th string in the
  top or in the bottom face is homotopic to `a · ℓ · a⁻¹` for every path `a` in the front half
  of the face and every loop `ℓ` that stays near the end point of the string, off a small
  rectangle around it, and turns once around it in the negative sense.
* `TangleB.IsStringLink.meridianLoop_homotopic_lasso`,
  `TangleB.IsStringLink.meridianLoopBottom_homotopic_lasso`: the case of the lassos in the two
  faces.
* `TangleB.IsStringLink.meridianLoop_trans_longitudeLoop_homotopic`: if the lasso in the top
  face is the lasso in the bottom face conjugated by a parallel, then the meridian loop
  followed by the longitude loop and the front edge is homotopic to the longitude loop and the
  front edge followed by the meridian loop of the bottom face.
* `TangleB.IsStringLink.exists_meridianLoop_eq`,
  `TangleB.IsStringLink.exists_meridianLoopBottom_eq`, `TangleB.exists_wallLoop_eq`: the
  rectangle loops as concatenations of the straight paths between their corners.
-/

open Set unitInterval
open scoped Real

noncomputable section

namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X] {x y z w : X}

/-- Classes of paths cancel on the left: `γ⁻¹ · (γ · δ) = δ`. -/
theorem Quotient.symm_trans_cancel_left (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : γ.symm.trans (γ.trans δ) = δ := by
  rw [← Quotient.trans_assoc, Quotient.symm_trans, Quotient.refl_trans]

/-- If a loop `m` is the conjugate by a path `s` of a loop `ρ`, and `ρ` is the conjugate by a
path `β` of a loop `ℓ`, then `m` is the conjugate of `ℓ` by every path homotopic to `s · β`. -/
theorem conj_of_conj {m : Path x x} {s : Path x y} {ρ : Path y y} {β : Path y z} {ℓ : Path z z}
    {a : Path x z} (h1 : m.Homotopic ((s.trans ρ).trans s.symm))
    (h2 : ρ.Homotopic ((β.trans ℓ).trans β.symm)) (h3 : a.Homotopic (s.trans β)) :
    m.Homotopic ((a.trans ℓ).trans a.symm) := by
  have h3' : a.symm.Homotopic (β.symm.trans s.symm) := by
    have h := h3.symm₂
    rwa [Path.trans_symm] at h
  rw [← Path.Homotopic.Quotient.eq] at h1 h2 h3 h3' ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1 h2 h3 h3' ⊢
  rw [h1, h2, h3', h3]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Let a loop `m` at `x` be the conjugate of a loop `ℓ` by a path `a`, let `ℓ` be the conjugate
of a loop `ℓ'` by a path `c`, and let a loop `m'` at `w` be the conjugate of `ℓ'` by a path `b`.
Then for every path `f` from `x` to `w`, the loop `m` followed by the path
`(a · c · b⁻¹ · f⁻¹) · f` is homotopic to this path followed by the loop `m'`. -/
theorem trans_comm_of_conj {m : Path x x} {a : Path x y} {ℓ : Path y y} {c : Path y z}
    {ℓ' : Path z z} {b : Path w z} {f : Path x w} {m' : Path w w}
    (h1 : m.Homotopic ((a.trans ℓ).trans a.symm))
    (h2 : ℓ.Homotopic (c.trans (ℓ'.trans c.symm)))
    (h3 : m'.Homotopic ((b.trans ℓ').trans b.symm)) :
    (m.trans ((a.trans (c.trans (b.symm.trans f.symm))).trans f)).Homotopic
      (((a.trans (c.trans (b.symm.trans f.symm))).trans f).trans m') := by
  rw [← Path.Homotopic.Quotient.eq] at h1 h2 h3 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  simp only [Path.Homotopic.Quotient.trans_assoc, Quotient.symm_trans_cancel_left,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

end Path.Homotopic

namespace TangleB

/-- The point at the time `1 - t` of the segment from `x` to `y` is the point at the time `t` of
the segment from `y` to `x`. -/
theorem segPoint_one_sub (x y : ℝ × ℝ × ℝ) (t : ℝ) : segPoint x y (1 - t) = segPoint y x t := by
  unfold segPoint
  ext <;> simp only <;> ring

/-- The straight path from `x` to `y`, reversed, is the straight path from `y` to `x`. -/
theorem segPath_symm {S : Set (ℝ × ℝ × ℝ)} (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ S) :
    (segPath x y h).symm =
      segPath y x (fun t => by rw [← segPoint_one_sub]; exact h (σ t)) :=
  Path.ext (funext fun t => Subtype.ext (segPoint_one_sub x y t))

/-- The points of a circle of radius `r` around the vertical line over `(b, 0)` lie between
every rectangle with half sides at most `r / 2` and every rectangle with half sides at least
`r` around that line. -/
theorem facePoint_mem_rectAnnulus {b r a₁ b₁ a₂ b₂ z : ℝ} (hr : 0 < r) (ha₁ : a₁ ≤ r / 2)
    (hb₁ : b₁ ≤ r / 2) (ha : r ≤ a₂) (hb : r ≤ b₂) (θ : ℝ) :
    facePoint b r z θ ∈ rectAnnulus b a₁ b₁ a₂ b₂ {z} := by
  have hs := Real.sin_sq_add_cos_sq (2 * π * θ)
  have hs1 : |Real.sin (2 * π * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hc1 : |Real.cos (2 * π * θ)| ≤ 1 := Real.abs_cos_le_one _
  refine ⟨?_, ?_, ?_, rfl⟩
  · change |b - r * Real.sin (2 * π * θ) - b| ≤ a₂
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hr]
    nlinarith
  · change |-(r * Real.cos (2 * π * θ))| ≤ b₂
    rw [abs_neg, abs_mul, abs_of_pos hr]
    nlinarith
  · change a₁ < |b - r * Real.sin (2 * π * θ) - b| ∨ b₁ < |-(r * Real.cos (2 * π * θ))|
    rw [sub_sub_cancel_left, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hr]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : |Real.sin (2 * π * θ)| ≤ 1 / 2 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have h2' : |Real.cos (2 * π * θ)| ≤ 1 / 2 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have e1 : Real.sin (2 * π * θ) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (2 * π * θ))]
    have e2 : Real.cos (2 * π * θ) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos (2 * π * θ))]
    linarith

/-- Along the circle of radius `r` around the vertical line over `(b, 0)`, which starts in front
of the line and runs clockwise when seen from above, a continuous logarithm of the horizontal
position relative to the line changes by `-2 π i`. -/
theorem logChange_planePhase_facePoint {b r : ℝ} (hr : 0 < r) (z : ℝ) :
    Complex.logChange (fun t : I => planePhase b (facePoint b r z t)) = -(2 * π * Complex.I) := by
  have hc : Continuous fun t : I => -(2 * (π : ℂ) * ((t : ℝ) : ℂ)) * Complex.I := by
    fun_prop
  have e : (fun t : I => planePhase b (facePoint b r z t)) =
      fun t : I => (-(r : ℂ) * Complex.I) *
        Complex.exp (-(2 * (π : ℂ) * ((t : ℝ) : ℂ)) * Complex.I) := by
    funext t
    have h : -(2 * (π : ℂ) * ((t : ℝ) : ℂ)) * Complex.I =
        ((-(2 * π * (t : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    apply Complex.ext
    · simp [planePhase, facePoint]
      ring
    · simp [planePhase, facePoint]
      ring
  have hr0 : -(r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne')) Complex.I_ne_zero
  have hcm := Complex.logChange_const_mul hr0
    (γ := fun t : I => Complex.exp (-(2 * (π : ℂ) * ((t : ℝ) : ℂ)) * Complex.I))
    (Complex.continuous_exp.comp hc) (fun s => Complex.exp_ne_zero _)
  rw [e, hcm, Complex.logChange_exp hc]
  simp

section FrontHalf

variable {a c : ℕ}

/-- The part in front of the plane `y = 0` of the horizontal section at the height `z` of the
box of a tangle. -/
def frontHalf (T : TangleB a c) (z : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) ∧ q.2.2 = z ∧
    q.2.1 < 0}

/-- The front half of a horizontal section of the box is convex. -/
theorem convex_frontHalf (T : TangleB a c) (z : ℝ) : Convex ℝ (T.frontHalf z) := by
  intro x hx y hy s t hs ht hst
  refine ⟨((convex_Icc (0 : ℝ) T.width).prod ((convex_Icc (-1 : ℝ) 1).prod
    (convex_Icc (0 : ℝ) T.height))) hx.1 hy.1 hs ht hst, ?_, ?_⟩
  · change s * x.2.2 + t * y.2.2 = z
    rw [hx.2.1, hy.2.1, ← add_mul, hst, one_mul]
  · change s * x.2.1 + t * y.2.1 < 0
    have h1 : s * x.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hx.2.2.le
    have h2 : t * y.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy.2.2.le
    by_contra hcon
    push Not at hcon
    have e1 : s * x.2.1 = 0 := by linarith
    have e2 : t * y.2.1 = 0 := by linarith
    have hs0 : s = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact h
      · exact absurd h hx.2.2.ne
    have ht0 : t = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact h
      · exact absurd h hy.2.2.ne
    rw [hs0, ht0] at hst
    norm_num at hst

/-- The front halves of the top and of the bottom face of the box of a tangle lie in the
complement. -/
theorem frontHalf_subset_complement (T : TangleB a c) {z : ℝ} (hz : z = 0 ∨ z = T.height) :
    T.frontHalf z ⊆ T.complement := fun q hq =>
  T.mem_complement_of_face hq.1 (Or.inr ⟨by rw [hq.2.1]; exact hz, hq.2.2.ne⟩)

/-- The midpoint of the front edge at a height of the box lies in the front half of the section
at that height. -/
theorem frontPoint_mem_frontHalf (T : TangleB a c) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) T.height) :
    ((T.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈ T.frontHalf z :=
  ⟨(T.frontPoint z hz).2.1, rfl, by norm_num⟩

/-- The loop around the walls of the box at the height `z`, as the concatenation of the
straight paths between its corners. -/
theorem exists_wallLoop_eq (T : TangleB a c) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) T.height) :
    ∃ (h₁ : ∀ t : I, segPoint (T.width / 2, -1, z) (0, -1, z) t ∈ T.complement)
      (h₂ : ∀ t : I, segPoint (0, -1, z) (0, 1, z) t ∈ T.complement)
      (h₃ : ∀ t : I, segPoint (0, 1, z) (T.width, 1, z) t ∈ T.complement)
      (h₄ : ∀ t : I, segPoint (T.width, 1, z) (T.width, -1, z) t ∈ T.complement)
      (h₅ : ∀ t : I, segPoint (T.width, -1, z) (T.width / 2, -1, z) t ∈ T.complement),
      T.wallLoop z hz = (segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
        ((segPath _ _ h₄).trans (segPath _ _ h₅)))) :=
  ⟨_, _, _, _, _, rfl⟩

end FrontHalf

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The points in front of an end point of a string link, in the top or in the bottom face, lie
in the front half of the face. -/
theorem frontPoint_mem_frontHalf (hL : L.IsStringLink p) (j : Fin n) {d z : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hz : z = 0 ∨ z = L.height) :
    ((p j, -d, z) : ℝ × ℝ × ℝ) ∈ L.frontHalf z :=
  ⟨(hL.frontPoint_mem_complement j hd hd1 hz).1, rfl, neg_lt_zero.2 hd⟩

/-- In the top and in the bottom face of the box of a string link, the region between a
rectangle around the end point of the `j`-th string and the rectangle with the half sides
`gap p j` and `1` around it lies in the complement. -/
theorem rectAnnulus_subset_complement (hL : L.IsStringLink p) (j : Fin n) {ρ z : ℝ} (hρ : 0 ≤ ρ)
    (hz : z = 0 ∨ z = L.height) :
    rectAnnulus (p j) ρ ρ (gap p j) 1 {z} ⊆ L.complement := by
  rintro q ⟨h1, h2, h3, h4⟩
  have hg := gap_pos hL.point_injective hL.point_mem j
  have hgl := hL.gap_lt_left j
  have hgr := hL.gap_lt_right j
  have hw : L.width = 1 := hL.1
  have h4' : q.2.2 = z := h4
  rw [abs_le] at h1 h2
  refine hL.mem_complement_face ⟨⟨by linarith, by rw [hw]; linarith⟩, ⟨h2.1, h2.2⟩, ?_⟩
    (by rw [h4']; exact hz) ?_
  · rw [h4']
    rcases hz with rfl | rfl
    · exact ⟨le_refl _, L.height_pos.le⟩
    · exact ⟨L.height_pos.le, le_refl _⟩
  · by_cases hy : q.2.1 = 0
    · right
      intro l hl
      by_cases hlj : l = j
      · subst hlj
        rw [hl, hy, sub_self, abs_zero] at h3
        rcases h3 with h | h <;> linarith
      · have h := gap_le p j (x := p l) (Or.inr (Or.inr ⟨l, hlj, rfl⟩))
        rw [← hl] at h
        have : |q.1 - p j| ≤ gap p j := abs_le.2 h1
        linarith [abs_nonneg (q.1 - p j)]
    · exact Or.inl hy

/-- **The rectangle loop is a lasso.**  Let `z` be the height of the top or of the bottom face
of the box of a string link, and consider the loop in that face which runs from the midpoint
`(width / 2, -1, z)` of the front edge along this edge to the left of the end point `p j` of the
`j`-th string, to the back on the left of the point, to the right behind it, to the front on
its right, and back along the front edge.  Let `a` be a path in the front half of the face from
the midpoint to the point `(p j, -d, z)` in front of the end point, and `ℓ` a loop at that point
which stays between the rectangle with the half sides `ρ` and the rectangle with the half sides
`gap p j` and `1` around the end point, and along which a continuous logarithm of the horizontal
position relative to the end point changes by `-2 π i`.  Then the rectangle loop is homotopic in
the complement to the loop `a · ℓ · a⁻¹`. -/
theorem rectLoop_homotopic_conj (hL : L.IsStringLink p) (j : Fin n) {z d ρ : ℝ}
    (hz : z = 0 ∨ z = L.height) (hρ : 0 < ρ) (hρd : ρ < d) (hd : d ≤ 1) (hρg : ρ < gap p j)
    (hOA : ∀ t : I, segPoint (L.width / 2, -1, z) (p j - gap p j, -1, z) t ∈ L.complement)
    (hAB : ∀ t : I, segPoint (p j - gap p j, -1, z) (p j - gap p j, 1 / 2, z) t ∈ L.complement)
    (hBC : ∀ t : I,
      segPoint (p j - gap p j, 1 / 2, z) (p j + gap p j, 1 / 2, z) t ∈ L.complement)
    (hCD : ∀ t : I, segPoint (p j + gap p j, 1 / 2, z) (p j + gap p j, -1, z) t ∈ L.complement)
    (hDO : ∀ t : I, segPoint (p j + gap p j, -1, z) (L.width / 2, -1, z) t ∈ L.complement)
    (hO : ((L.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈ L.complement)
    (hP : ((p j, -d, z) : ℝ × ℝ × ℝ) ∈ L.complement)
    (a : Path (⟨(L.width / 2, -1, z), hO⟩ : L.complement) ⟨(p j, -d, z), hP⟩)
    (ha : ∀ t, (a t).1 ∈ L.frontHalf z)
    (ℓ : Path (⟨(p j, -d, z), hP⟩ : L.complement) ⟨(p j, -d, z), hP⟩)
    (hℓ : ∀ t, (ℓ t).1 ∈ rectAnnulus (p j) ρ ρ (gap p j) 1 {z})
    (hw : Complex.pathLogChange (fun q : L.complement => planePhase (p j) q) ℓ =
      -(2 * π * Complex.I)) :
    ((segPath _ _ hOA).trans ((segPath _ _ hAB).trans ((segPath _ _ hBC).trans
      ((segPath _ _ hCD).trans (segPath _ _ hDO))))).Homotopic ((a.trans ℓ).trans a.symm) := by
  have hg := gap_pos hL.point_injective hL.point_mem j
  have hgl := hL.gap_lt_left j
  have hgr := hL.gap_lt_right j
  have hw1 : L.width = 1 := hL.1
  have hp := hL.point_mem j
  have hg2 : gap p j < 1 / 2 := by
    have h := gap_le p j (x := 0) (Or.inl rfl)
    rw [zero_sub, abs_neg, abs_of_pos hp.1] at h
    linarith [hp.2]
  have hd0 : 0 < d := hρ.trans hρd
  -- the front half of the face: a convex subset of the complement
  have hK := L.convex_frontHalf z
  have hKS := L.frontHalf_subset_complement hz
  have hzmem : z ∈ Icc (0 : ℝ) L.height := by
    rcases hz with rfl | rfl
    · exact ⟨le_refl _, L.height_pos.le⟩
    · exact ⟨L.height_pos.le, le_refl _⟩
  have hOK : ((L.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈ L.frontHalf z := L.frontPoint_mem_frontHalf hzmem
  have hAK : ((p j - gap p j, -1, z) : ℝ × ℝ × ℝ) ∈ L.frontHalf z :=
    ⟨⟨⟨by simp only; linarith, by simp only; rw [hw1]; linarith⟩, ⟨le_refl _, by norm_num⟩,
      hzmem⟩, rfl, by norm_num⟩
  have hDK : ((p j + gap p j, -1, z) : ℝ × ℝ × ℝ) ∈ L.frontHalf z :=
    ⟨⟨⟨by simp only; linarith, by simp only; rw [hw1]; linarith⟩, ⟨le_refl _, by norm_num⟩,
      hzmem⟩, rfl, by norm_num⟩
  have hPK : ((p j, -d, z) : ℝ × ℝ × ℝ) ∈ L.frontHalf z := hL.frontPoint_mem_frontHalf j hd0 hd hz
  -- the auxiliary segments
  have hDA : ∀ t : I, segPoint (p j + gap p j, -1, z) (p j - gap p j, -1, z) t ∈ L.complement :=
    fun t => hKS (segPoint_mem_of_convex hK hDK hAK t)
  have hAP : ∀ t : I, segPoint (p j - gap p j, -1, z) (p j, -d, z) t ∈ L.complement :=
    fun t => hKS (segPoint_mem_of_convex hK hAK hPK t)
  -- the region between the rectangles
  have hRS := hL.rectAnnulus_subset_complement j hρ.le hz
  have hφ : Continuous fun q : L.complement => planePhase (p j) q :=
    (continuous_planePhase (p j)).comp continuous_subtype_val
  have hne : ∀ q : ℝ × ℝ × ℝ, q ∈ rectAnnulus (p j) ρ ρ (gap p j) 1 {z} →
      planePhase (p j) q ≠ 0 := fun q hq =>
    planePhase_ne_zero_of_mem_rectAnnulus hρ.le hρ.le hq
  have hAr : |(p j - gap p j) - p j| ≤ gap p j := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hg]
  have hDr : |(p j + gap p j) - p j| ≤ gap p j := by
    rw [add_sub_cancel_left, abs_of_pos hg]
  have hone : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hAB' : ∀ t : I, segPoint (p j - gap p j, -1, z) (p j - gap p j, 1 / 2, z) t ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z) ⟨hAr, hone, rfl⟩ ⟨hAr, hhalf, rfl⟩
      (Or.inr (Or.inr (Or.inl ⟨by simp only; linarith, by simp only; linarith⟩)))
  have hBC' : ∀ t : I, segPoint (p j - gap p j, 1 / 2, z) (p j + gap p j, 1 / 2, z) t ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z) ⟨hAr, hhalf, rfl⟩ ⟨hDr, hhalf, rfl⟩
      (Or.inr (Or.inl ⟨by simp only; linarith, by simp only; linarith⟩))
  have hCD' : ∀ t : I, segPoint (p j + gap p j, 1 / 2, z) (p j + gap p j, -1, z) t ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z) ⟨hDr, hhalf, rfl⟩ ⟨hDr, hone, rfl⟩
      (Or.inr (Or.inr (Or.inr ⟨by simp only; linarith, by simp only; linarith⟩)))
  have hDA' : ∀ t : I, segPoint (p j + gap p j, -1, z) (p j - gap p j, -1, z) t ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z) ⟨hDr, hone, rfl⟩ ⟨hAr, hone, rfl⟩
      (Or.inl ⟨by simp only; linarith, by simp only; linarith⟩)
  have hAP' : ∀ t : I, segPoint (p j - gap p j, -1, z) (p j, -d, z) t ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z) ⟨hAr, hone, rfl⟩
      ⟨by simp only; rw [sub_self, abs_zero]; exact hg.le,
        by simp only; rw [abs_neg, abs_of_pos hd0]; exact hd, rfl⟩
      (Or.inl ⟨by simp only; linarith, by simp only; linarith⟩)
  -- the three homotopies
  have h1 : ((segPath _ _ hOA).trans ((segPath _ _ hAB).trans ((segPath _ _ hBC).trans
      ((segPath _ _ hCD).trans (segPath _ _ hDO))))).Homotopic
      (((segPath _ _ hOA).trans ((segPath _ _ hAB).trans ((segPath _ _ hBC).trans
        ((segPath _ _ hCD).trans (segPath _ _ hDA))))).trans (segPath _ _ hOA).symm) := by
    have hDO' : (segPath _ _ hDO).Homotopic ((segPath _ _ hDA).trans (segPath _ _ hOA).symm) :=
      homotopic_of_mem_convex hK hKS _ _
        (fun t => segPoint_mem_of_convex hK hDK hOK t)
        (trans_mem (s := Subtype.val ⁻¹' L.frontHalf z)
          (fun t => segPoint_mem_of_convex hK hDK hAK t)
          (fun t => segPoint_mem_of_convex hK hOK hAK (σ t)))
    rw [← Path.Homotopic.Quotient.eq] at hDO' ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hDO' ⊢
    rw [hDO']
    simp only [Path.Homotopic.Quotient.trans_assoc]
  have h2 : ((segPath _ _ hAB).trans ((segPath _ _ hBC).trans
      ((segPath _ _ hCD).trans (segPath _ _ hDA)))).Homotopic
      (((segPath _ _ hAP).trans ℓ).trans (segPath _ _ hAP).symm) := by
    refine homotopic_of_mem_rectAnnulus _ _ (p j) hρ hρ hρg (by linarith)
      (convex_singleton z) hRS ?_ ?_ ?_
    · exact trans_mem (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z})
        hAB' (trans_mem hBC' (trans_mem hCD' hDA'))
    · exact trans_mem (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z})
        (trans_mem hAP' hℓ) (fun t => hAP' (σ t))
    · change Complex.pathLogChange (fun q : L.complement => planePhase (p j) q) _ =
        Complex.pathLogChange (fun q : L.complement => planePhase (p j) q) _
      -- the rectangle
      have hrect := rectLogChange_of_lt_of_lt (φ := planePhase (p j)) (b := p j)
        (z := z) (o := p j - gap p j) (u := p j - gap p j) (v := p j + gap p j)
        (fun q _ => rfl) (by linarith) (by linarith)
      unfold rectLogChange at hrect
      have hdeg : Complex.logChange (fun s : I => planePhase (p j)
          (segPoint (p j - gap p j, -1, z) (p j - gap p j, -1, z) s)) = 0 := by
        simp only [segPoint_self]
        exact Complex.logChange_const (hne _ ⟨hAr, hone,
          Or.inr (by change ρ < |(-1 : ℝ)|; rw [abs_neg, abs_one]; linarith), rfl⟩)
      rw [hdeg, zero_add] at hrect
      have hCDA : ∀ t, planePhase (p j) (((segPath _ _ hCD).trans (segPath _ _ hDA)) t).1 ≠ 0 :=
        fun t => hne _ (trans_mem
          (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z}) hCD' hDA' t)
      have hBCDA : ∀ t, planePhase (p j) (((segPath _ _ hBC).trans
          ((segPath _ _ hCD).trans (segPath _ _ hDA))) t).1 ≠ 0 :=
        fun t => hne _ (trans_mem
          (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z}) hBC'
            (trans_mem hCD' hDA') t)
      rw [Complex.pathLogChange_trans_of_ne hφ _ _ (fun t => hne _ (hAB' t)) hBCDA,
        Complex.pathLogChange_trans_of_ne hφ _ _ (fun t => hne _ (hBC' t)) hCDA,
        Complex.pathLogChange_trans_of_ne hφ _ _ (fun t => hne _ (hCD' t))
          (fun t => hne _ (hDA' t))]
      -- the lasso
      have hAPℓ : ∀ t, planePhase (p j) (((segPath _ _ hAP).trans ℓ) t).1 ≠ 0 :=
        fun t => hne _ (trans_mem
          (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z}) hAP' hℓ t)
      rw [Complex.pathLogChange_trans_of_ne hφ _ _ hAPℓ (fun t => hne _ (hAP' (σ t))),
        Complex.pathLogChange_trans_of_ne hφ _ _ (fun t => hne _ (hAP' t))
          (fun t => hne _ (hℓ t)),
        Complex.pathLogChange_symm_of_ne hφ _ (fun t => hne _ (hAP' t)), hw]
      rw [add_neg_cancel_comm]
      exact hrect
  have h3 : a.Homotopic ((segPath _ _ hOA).trans (segPath _ _ hAP)) :=
    homotopic_of_mem_convex hK hKS _ _ ha
      (trans_mem (s := Subtype.val ⁻¹' L.frontHalf z)
        (fun t => segPoint_mem_of_convex hK hOK hAK t)
        (fun t => segPoint_mem_of_convex hK hAK hPK t))
  exact Path.Homotopic.conj_of_conj h1 h2 h3

/-- The lasso of radius `r` at the distance `d` stays between every rectangle around the end
point whose half sides are less than `d` and at most `r / 2`, and the rectangle with the half
sides `gap p j` and `1`. -/
theorem lasso_mem_rectAnnulus (hL : L.IsStringLink p) (j : Fin n) {d r z ρ : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j) (hz : z = 0 ∨ z = L.height) (hρd : ρ < d)
    (hρr : ρ ≤ r / 2) (t : I) :
    (hL.lasso j hd hd1 hr hrg hz t).1 ∈ rectAnnulus (p j) ρ ρ (gap p j) 1 {z} := by
  have hg := gap_pos hL.point_injective hL.point_mem j
  have hr1 := hL.le_one_of_lt_gap j hrg
  have hstem : ∀ s : I, segPoint (p j, -d, z) (p j, -r, z) s ∈
      rectAnnulus (p j) ρ ρ (gap p j) 1 {z} :=
    segPoint_mem_rectAnnulus (convex_singleton z)
      ⟨by simp only; rw [sub_self, abs_zero]; exact hg.le,
        by simp only; rw [abs_neg, abs_of_pos hd]; exact hd1, rfl⟩
      ⟨by simp only; rw [sub_self, abs_zero]; exact hg.le,
        by simp only; rw [abs_neg, abs_of_pos hr]; exact hr1, rfl⟩
      (Or.inl ⟨by simp only; linarith, by simp only; linarith⟩)
  unfold lasso
  exact trans_mem (s := Subtype.val ⁻¹' rectAnnulus (p j) ρ ρ (gap p j) 1 {z}) hstem
    (trans_mem (fun θ => facePoint_mem_rectAnnulus hr hρr hρr hrg.le hr1 θ)
      (fun s => hstem (σ s))) t

/-- Along a lasso around the end point of the `j`-th string, a continuous logarithm of the
horizontal position relative to that point changes by `-2 π i`. -/
theorem pathLogChange_planePhase_lasso (hL : L.IsStringLink p) (j : Fin n) {d r z : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j) (hz : z = 0 ∨ z = L.height) :
    Complex.pathLogChange (fun q : L.complement => planePhase (p j) q)
      (hL.lasso j hd hd1 hr hrg hz) = -(2 * π * Complex.I) := by
  have hφ : Continuous fun q : L.complement => planePhase (p j) q :=
    (continuous_planePhase (p j)).comp continuous_subtype_val
  have hne : ∀ q : L.complement, q.1.2.2 = z → planePhase (p j) q ≠ 0 := fun q hq =>
    hL.planePhase_ne_zero_of_mem_complement_face j q.2 (by rw [hq]; exact hz)
  have hzs : ∀ s, (hL.faceStem j hd hd1 hr (hL.le_one_of_lt_gap j hrg) hz s).1.2.2 = z :=
    fun s => segPoint_height rfl rfl s
  have hzc : ∀ s, (hL.faceCircle j hr hrg hz s).1.2.2 = z := fun s => rfl
  have hzs' : ∀ s, ((hL.faceStem j hd hd1 hr (hL.le_one_of_lt_gap j hrg) hz).symm s).1.2.2 = z :=
    fun s => hzs (σ s)
  have hc : Complex.pathLogChange (fun q : L.complement => planePhase (p j) q)
      (hL.faceCircle j hr hrg hz) = -(2 * π * Complex.I) :=
    logChange_planePhase_facePoint hr z
  unfold lasso
  rw [Complex.pathLogChange_trans_of_ne hφ _ _ (fun s => hne _ (hzs s))
      (fun s => hne _ (trans_mem (s := {q : L.complement | q.1.2.2 = z}) hzc hzs' s)),
    Complex.pathLogChange_trans_of_ne hφ _ _ (fun s => hne _ (hzc s)) (fun s => hne _ (hzs' s)),
    Complex.pathLogChange_symm_of_ne hφ _ (fun s => hne _ (hzs s)), hc]
  ring

/-- **The rectangle loop is the lasso.**  In the top or in the bottom face of the box of a
string link, the rectangle loop around the end point of the `j`-th string is homotopic in the
complement to the lasso around that point conjugated by any path `a` in the front half of the
face from the midpoint of the front edge to the base point of the lasso. -/
theorem rectLoop_homotopic_lasso (hL : L.IsStringLink p) (j : Fin n) {z d r : ℝ}
    (hz : z = 0 ∨ z = L.height) (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j)
    (hOA : ∀ t : I, segPoint (L.width / 2, -1, z) (p j - gap p j, -1, z) t ∈ L.complement)
    (hAB : ∀ t : I, segPoint (p j - gap p j, -1, z) (p j - gap p j, 1 / 2, z) t ∈ L.complement)
    (hBC : ∀ t : I,
      segPoint (p j - gap p j, 1 / 2, z) (p j + gap p j, 1 / 2, z) t ∈ L.complement)
    (hCD : ∀ t : I, segPoint (p j + gap p j, 1 / 2, z) (p j + gap p j, -1, z) t ∈ L.complement)
    (hDO : ∀ t : I, segPoint (p j + gap p j, -1, z) (L.width / 2, -1, z) t ∈ L.complement)
    (hO : ((L.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈ L.complement)
    (a : Path (⟨(L.width / 2, -1, z), hO⟩ : L.complement)
      ⟨(p j, -d, z), hL.frontPoint_mem_complement j hd hd1 hz⟩)
    (ha : ∀ t, (a t).1 ∈ L.frontHalf z) :
    ((segPath _ _ hOA).trans ((segPath _ _ hAB).trans ((segPath _ _ hBC).trans
      ((segPath _ _ hCD).trans (segPath _ _ hDO))))).Homotopic
      ((a.trans (hL.lasso j hd hd1 hr hrg hz)).trans a.symm) := by
  have hm : 0 < min r d := lt_min hr hd
  exact hL.rectLoop_homotopic_conj j hz (half_pos hm)
    ((half_lt_self hm).trans_le (min_le_right r d)) hd1
    (((half_lt_self hm).trans_le (min_le_left r d)).trans hrg) hOA hAB hBC hCD hDO hO _ a ha _
    (hL.lasso_mem_rectAnnulus j hd hd1 hr hrg hz
      ((half_lt_self hm).trans_le (min_le_right r d)) (by have := min_le_left r d; linarith))
    (hL.pathLogChange_planePhase_lasso j hd hd1 hr hrg hz)

/-- **The meridian loop is a lasso.**  The meridian loop of the `j`-th string of a string link
is homotopic in the complement to the lasso around the initial point of the string in the top
face, conjugated by any path `a` in the front half of the top face from the base point to the
base point of the lasso. -/
theorem meridianLoop_homotopic_lasso (hL : L.IsStringLink p) (j : Fin n) {d r : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j)
    (a : Path L.basePoint
      ⟨(p j, -d, L.height), hL.frontPoint_mem_complement j hd hd1 (Or.inr rfl)⟩)
    (ha : ∀ t, (a t).1 ∈ L.frontHalf L.height) :
    (hL.meridianLoop j).Homotopic
      ((a.trans (hL.lasso j hd hd1 hr hrg (Or.inr rfl))).trans a.symm) := by
  unfold meridianLoop
  exact hL.rectLoop_homotopic_lasso j (Or.inr rfl) hd hd1 hr hrg _ _ _ _ _ L.basePoint.2 a ha

/-- A segment in the top or in the bottom face of the box of a string link that is parallel to
the `x`-axis off the plane `y = 0`, or parallel to the `y`-axis over a point that is not an end
point, lies in the complement. -/
theorem segPoint_mem_complement_face (hL : L.IsStringLink p) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hy : y ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height)) {z : ℝ}
    (hz : z = 0 ∨ z = L.height) (hxz : x.2.2 = z) (hyz : y.2.2 = z)
    (hne : (x.2.1 = y.2.1 ∧ x.2.1 ≠ 0) ∨ (x.1 = y.1 ∧ ∀ l, x.1 ≠ p l)) (t : I) :
    segPoint x y t ∈ L.complement := by
  refine hL.mem_complement_face (segPoint_mem_box hx hy t.2) ?_ ?_
  · rw [segPoint_height hxz hyz]
    exact hz
  · rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      change (1 - (t : ℝ)) * x.2.1 + t * y.2.1 ≠ 0
      rw [← h1]
      intro h
      apply h2
      linarith
    · right
      intro l
      change (1 - (t : ℝ)) * x.1 + t * y.1 ≠ p l
      rw [← h1]
      intro h
      apply h2 l
      linarith

/-- The loop in the bottom face of the box of a string link that runs once around the end point
of the `i`-th string: the copy in the bottom face of the meridian loop of the string.  It runs
from the midpoint of the front edge of the bottom face along this edge to the left of `p i`, to
the back on the left of the point, to the right behind it, to the front on its right, and back
along the front edge. -/
def meridianLoopBottom (hL : L.IsStringLink p) (i : Fin n) :
    Path (L.frontPoint 0 ⟨le_refl _, L.height_pos.le⟩)
      (L.frontPoint 0 ⟨le_refl _, L.height_pos.le⟩) :=
  have hg := gap_pos hL.point_injective hL.point_mem i
  have h1 := hL.gap_lt_left i
  have h2 := hL.gap_lt_right i
  have hw : L.width = 1 := hL.1
  have hh := L.height_pos
  have hO : ((L.width / 2, -1, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, le_refl _, hh.le⟩
  have hA : ((p i - gap p i, -1, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨le_refl _, by norm_num⟩, le_refl _, hh.le⟩
  have hB : ((p i - gap p i, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨by norm_num, by norm_num⟩, le_refl _, hh.le⟩
  have hC : ((p i + gap p i, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨by norm_num, by norm_num⟩, le_refl _, hh.le⟩
  have hD : ((p i + gap p i, -1, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨le_refl _, by norm_num⟩, le_refl _, hh.le⟩
  (segPath (L.width / 2, -1, 0) (p i - gap p i, -1, 0)
      (hL.segPoint_mem_complement_face hO hA (Or.inl rfl) rfl rfl
        (Or.inl ⟨rfl, by norm_num⟩))).trans <|
    (segPath (p i - gap p i, -1, 0) (p i - gap p i, 1 / 2, 0)
      (hL.segPoint_mem_complement_face hA hB (Or.inl rfl) rfl rfl
        (Or.inr ⟨rfl, hL.sub_gap_ne i⟩))).trans <|
    (segPath (p i - gap p i, 1 / 2, 0) (p i + gap p i, 1 / 2, 0)
      (hL.segPoint_mem_complement_face hB hC (Or.inl rfl) rfl rfl
        (Or.inl ⟨rfl, by norm_num⟩))).trans <|
    (segPath (p i + gap p i, 1 / 2, 0) (p i + gap p i, -1, 0)
      (hL.segPoint_mem_complement_face hC hD (Or.inl rfl) rfl rfl
        (Or.inr ⟨rfl, hL.add_gap_ne i⟩))).trans
    (segPath (p i + gap p i, -1, 0) (L.width / 2, -1, 0)
      (hL.segPoint_mem_complement_face hD hO (Or.inl rfl) rfl rfl (Or.inl ⟨rfl, by norm_num⟩)))

/-- **The meridian loop of the bottom face is a lasso.**  The copy of the meridian loop of the
`j`-th string in the bottom face is homotopic in the complement to the lasso around the end
point of the string in the bottom face, conjugated by any path `a` in the front half of the
bottom face from the midpoint of the front edge to the base point of the lasso. -/
theorem meridianLoopBottom_homotopic_lasso (hL : L.IsStringLink p) (j : Fin n) {d r : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j)
    (a : Path (L.frontPoint 0 ⟨le_refl _, L.height_pos.le⟩)
      ⟨(p j, -d, 0), hL.frontPoint_mem_complement j hd hd1 (Or.inl rfl)⟩)
    (ha : ∀ t, (a t).1 ∈ L.frontHalf 0) :
    (hL.meridianLoopBottom j).Homotopic
      ((a.trans (hL.lasso j hd hd1 hr hrg (Or.inl rfl))).trans a.symm) := by
  unfold meridianLoopBottom
  exact hL.rectLoop_homotopic_lasso j (Or.inl rfl) hd hd1 hr hrg _ _ _ _ _
    (L.frontPoint 0 ⟨le_refl _, L.height_pos.le⟩).2 a ha

/-- Along the copy of the meridian loop of the `l`-th string in the bottom face, a continuous
logarithm of the horizontal position relative to the end point of the `i`-th string changes by
`-2 π i` if `l = i`, and does not change otherwise. -/
theorem pathLogChange_planePhase_meridianLoopBottom (hL : L.IsStringLink p) (i l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => planePhase (p i) q)
      (hL.meridianLoopBottom l) = if l = i then -(2 * π * Complex.I) else 0 := by
  unfold meridianLoopBottom
  exact hL.pathLogChange_rectLoop_of_face (continuous_planePhase (p i)) i l (Or.inl rfl)
    (fun _ _ => rfl) _ _ _ _ _

/-- The meridian loop of the `j`-th string, as the concatenation of the straight paths between
its corners. -/
theorem exists_meridianLoop_eq (hL : L.IsStringLink p) (j : Fin n) :
    ∃ (h₁ : ∀ t : I, segPoint (L.width / 2, -1, L.height) (p j - gap p j, -1, L.height) t ∈
        L.complement)
      (h₂ : ∀ t : I, segPoint (p j - gap p j, -1, L.height) (p j - gap p j, 1 / 2, L.height) t ∈
        L.complement)
      (h₃ : ∀ t : I, segPoint (p j - gap p j, 1 / 2, L.height) (p j + gap p j, 1 / 2, L.height)
        t ∈ L.complement)
      (h₄ : ∀ t : I, segPoint (p j + gap p j, 1 / 2, L.height) (p j + gap p j, -1, L.height) t ∈
        L.complement)
      (h₅ : ∀ t : I, segPoint (p j + gap p j, -1, L.height) (L.width / 2, -1, L.height) t ∈
        L.complement),
      hL.meridianLoop j = (segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
        ((segPath _ _ h₄).trans (segPath _ _ h₅)))) :=
  ⟨_, _, _, _, _, rfl⟩

/-- The copy of the meridian loop of the `j`-th string in the bottom face, as the concatenation
of the straight paths between its corners. -/
theorem exists_meridianLoopBottom_eq (hL : L.IsStringLink p) (j : Fin n) :
    ∃ (h₁ : ∀ t : I, segPoint (L.width / 2, -1, 0) (p j - gap p j, -1, 0) t ∈ L.complement)
      (h₂ : ∀ t : I, segPoint (p j - gap p j, -1, 0) (p j - gap p j, 1 / 2, 0) t ∈ L.complement)
      (h₃ : ∀ t : I, segPoint (p j - gap p j, 1 / 2, 0) (p j + gap p j, 1 / 2, 0) t ∈
        L.complement)
      (h₄ : ∀ t : I, segPoint (p j + gap p j, 1 / 2, 0) (p j + gap p j, -1, 0) t ∈ L.complement)
      (h₅ : ∀ t : I, segPoint (p j + gap p j, -1, 0) (L.width / 2, -1, 0) t ∈ L.complement),
      hL.meridianLoopBottom j = (segPath _ _ h₁).trans ((segPath _ _ h₂).trans
        ((segPath _ _ h₃).trans ((segPath _ _ h₄).trans (segPath _ _ h₅)))) :=
  ⟨_, _, _, _, _, rfl⟩

variable {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- The longitude loop of a parallel in its pieces: the segment in the top face from the base
point to the initial point of the parallel, the parallel, the segment in the bottom face from
the midpoint of the front edge to the end point of the parallel, backwards, and the front edge,
backwards. -/
theorem longitudeLoop_eq (hL : L.IsStringLink p) (hc : L.IsParallel p j d c)
    (ha : ∀ t : I, segPoint (L.width / 2, -1, L.height) (p j, -d, L.height) t ∈ L.complement)
    (hb : ∀ t : I, segPoint (L.width / 2, -1, 0) (p j, -d, 0) t ∈ L.complement) :
    hL.longitudeLoop hc = (segPath (L.width / 2, -1, L.height) (p j, -d, L.height) ha).trans
      (hc.path.trans
        ((segPath (L.width / 2, -1, 0) (p j, -d, 0) hb).symm.trans L.frontEdge.symm)) := by
  have he : L.frontEdge.symm = segPath (L.width / 2, -1, 0) (L.width / 2, -1, L.height) _ :=
    segPath_symm _ _ _
  rw [he, segPath_symm _ _ hb]
  rfl

/-- **The meridian loops of the two faces and the longitude loop.**  Suppose that the lasso
around the initial point of the `j`-th string in the top face is homotopic to the lasso around
its end point in the bottom face conjugated by a parallel of the string.  Then the meridian loop
of the string, followed by the longitude loop of the parallel and the front edge, is homotopic
in the complement to the longitude loop and the front edge followed by the copy of the meridian
loop in the bottom face. -/
theorem meridianLoop_trans_longitudeLoop_homotopic (hL : L.IsStringLink p)
    (hc : L.IsParallel p j d c) {r : ℝ} (hr : 0 < r) (hrg : r < gap p j)
    (htube : (hL.lasso j hc.1 hc.2.1 hr hrg (Or.inr rfl)).Homotopic
      (hc.path.trans ((hL.lasso j hc.1 hc.2.1 hr hrg (Or.inl rfl)).trans hc.path.symm))) :
    ((hL.meridianLoop j).trans ((hL.longitudeLoop hc).trans L.frontEdge)).Homotopic
      (((hL.longitudeLoop hc).trans L.frontEdge).trans (hL.meridianLoopBottom j)) := by
  have hd := hc.1
  have hd1 := hc.2.1
  have ha : ∀ t : I, segPoint (L.width / 2, -1, L.height) (p j, -d, L.height) t ∈
      L.frontHalf L.height :=
    segPoint_mem_of_convex (L.convex_frontHalf _)
      (L.frontPoint_mem_frontHalf ⟨L.height_pos.le, le_refl _⟩)
      (hL.frontPoint_mem_frontHalf j hd hd1 (Or.inr rfl))
  have hb : ∀ t : I, segPoint (L.width / 2, -1, 0) (p j, -d, 0) t ∈ L.frontHalf 0 :=
    segPoint_mem_of_convex (L.convex_frontHalf _)
      (L.frontPoint_mem_frontHalf ⟨le_refl _, L.height_pos.le⟩)
      (hL.frontPoint_mem_frontHalf j hd hd1 (Or.inl rfl))
  have hSt := L.frontHalf_subset_complement (z := L.height) (Or.inr rfl)
  have hSb := L.frontHalf_subset_complement (z := 0) (Or.inl rfl)
  rw [hL.longitudeLoop_eq hc (fun t => hSt (ha t)) (fun t => hSb (hb t))]
  exact Path.Homotopic.trans_comm_of_conj
    (hL.meridianLoop_homotopic_lasso j hd hd1 hr hrg (segPath _ _ fun t => hSt (ha t)) ha)
    htube
    (hL.meridianLoopBottom_homotopic_lasso j hd hd1 hr hrg (segPath _ _ fun t => hSb (hb t)) hb)

end IsStringLink

end TangleB

end
