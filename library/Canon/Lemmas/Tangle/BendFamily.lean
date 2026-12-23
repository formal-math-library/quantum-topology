/-
Bending a collared family of tangles: the strip between the bottom line and the top line of the
box is bent around a point to the right of the box, so that all end points come to lie on the
bottom face.
-/
import Canon.Lemmas.Tangle.BendMap
import Canon.Lemmas.Tangle.ClosureGeometry
import Canon.Lemmas.Tangle.Events
import Canon.Tangle.Isotopy

/-!
# The bent family of a collared family of tangles

A map `ψ` of the plane of the diagram acts on space by `(x, y, z) ↦ (ψ (x, z).1, y, ψ (x, z).2)`.
When `ψ` is smooth, injective and of invertible derivative on the rectangle under the box of a
tangle and carries the open rectangle and the two end lines into those of a second box, the
images of the components form a tangle in the second box (`TangleB.planarImage`).

For a collared family of tangles between the heights `0` and `1` whose end points stand at
integer places, the bend `TangleB.bendMap` gives a family with all end points at the places
`1, …, 2 N` of the bottom line which is collared there (`TangleB.exists_bent_family`).
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Vertical pieces of a curve -/

/-- On an interval on which a regular smooth curve stays on one vertical line, the derivative of
the height is either positive throughout or negative throughout. -/
theorem Curve.deriv_height_sign_of_vertical {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1)
    (hy : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = (γ s₀).2.1) (hd : ∀ t ∈ Icc s₀ s₁, deriv γ t ≠ 0) :
    (∀ t ∈ Icc s₀ s₁, 0 < (deriv γ t).2.2) ∨ ∀ t ∈ Icc s₀ s₁, (deriv γ t).2.2 < 0 := by
  have hdiff : ∀ t, DifferentiableAt ℝ γ t := fun t => (hγ.differentiable (by simp)) t
  have hne : ∀ t ∈ Icc s₀ s₁, (deriv γ t).2.2 ≠ 0 := by
    intro t ht h0
    have hu : UniqueDiffWithinAt ℝ (Icc s₀ s₁) t := uniqueDiffOn_Icc hs t ht
    have h1 : (deriv γ t).1 = 0 := by
      rw [Curve.deriv_fst (hdiff t)]
      have hd1 : DifferentiableAt ℝ (fun s => (γ s).1) t := (hdiff t).fst
      rw [← hd1.derivWithin hu, derivWithin_congr (f := fun _ => (γ s₀).1) hx (hx t ht)]
      exact (hasDerivWithinAt_const t (Icc s₀ s₁) _).derivWithin hu
    have h2 : (deriv γ t).2.1 = 0 := by
      rw [Curve.deriv_snd_fst (hdiff t)]
      have hd1 : DifferentiableAt ℝ (fun s => (γ s).2.1) t := (hdiff t).snd.fst
      rw [← hd1.derivWithin hu, derivWithin_congr (f := fun _ => (γ s₀).2.1) hy (hy t ht)]
      exact (hasDerivWithinAt_const t (Icc s₀ s₁) _).derivWithin hu
    exact hd t ht (Prod.ext h1 (Prod.ext h2 h0))
  have hcont : Continuous fun t => (deriv γ t).2.2 :=
    (hγ.continuous_deriv (by simp)).snd.snd
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := And.intro (not_forall₂.1 hcon.1) (not_forall₂.1 hcon.2)
  have h₁' : (deriv γ t₁).2.2 ≤ 0 := not_lt.1 h₁
  have h₂' : 0 ≤ (deriv γ t₂).2.2 := not_lt.1 h₂
  have hmem : (0 : ℝ) ∈ uIcc (deriv γ t₁).2.2 (deriv γ t₂).2.2 := mem_uIcc.2 (Or.inl ⟨h₁', h₂'⟩)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (f := fun t => (deriv γ t).2.2)
    hcont.continuousOn hmem
  exact hne r (uIcc_subset_Icc ht₁ ht₂ hr) hr0

/-- The height function of a smooth curve in space has the height of the velocity as its
derivative. -/
theorem Curve.hasDerivAt_height_coord {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s).2.2) (deriv γ t).2.2 t :=
  ((hγ.differentiable (by simp)) t).hasDerivAt.snd.snd

/-- A regular smooth curve that stays on one vertical line over an interval and ends higher than
it starts there rises all along the interval. -/
theorem Curve.vertical_of_lt {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1)
    (hy : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = (γ s₀).2.1) (hd : ∀ t ∈ Icc s₀ s₁, deriv γ t ≠ 0)
    (hz : (γ s₀).2.2 < (γ s₁).2.2) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    0 < (deriv γ t).2.2 ∧ (γ s₀).2.2 ≤ (γ t).2.2 ∧ (γ t).2.2 ≤ (γ s₁).2.2 := by
  have hcont : ContinuousOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
    hγ.continuous.snd.snd.continuousOn
  have e : ∀ s, deriv (fun s => (γ s).2.2) s = (deriv γ s).2.2 := fun s =>
    (Curve.hasDerivAt_height_coord hγ s).deriv
  rcases Curve.deriv_height_sign_of_vertical hγ hs hx hy hd with h | h
  · have hmono : StrictMonoOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁) hcont fun s hs' => by
        rw [e]
        exact h s (interior_subset hs')
    exact ⟨h t ht, hmono.monotoneOn (left_mem_Icc.2 hs.le) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.2 hs.le) ht.2⟩
  · have hanti : StrictAntiOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc s₀ s₁) hcont fun s hs' => by
        rw [e]
        exact h s (interior_subset hs')
    exact absurd (hanti (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs) (not_lt.2 hz.le)

/-- A regular smooth curve that stays on one vertical line over an interval and ends lower than
it starts there falls all along the interval. -/
theorem Curve.vertical_of_gt {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1)
    (hy : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = (γ s₀).2.1) (hd : ∀ t ∈ Icc s₀ s₁, deriv γ t ≠ 0)
    (hz : (γ s₁).2.2 < (γ s₀).2.2) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    (deriv γ t).2.2 < 0 ∧ (γ s₁).2.2 ≤ (γ t).2.2 ∧ (γ t).2.2 ≤ (γ s₀).2.2 := by
  have hcont : ContinuousOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
    hγ.continuous.snd.snd.continuousOn
  have e : ∀ s, deriv (fun s => (γ s).2.2) s = (deriv γ s).2.2 := fun s =>
    (Curve.hasDerivAt_height_coord hγ s).deriv
  rcases Curve.deriv_height_sign_of_vertical hγ hs hx hy hd with h | h
  · have hmono : StrictMonoOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁) hcont fun s hs' => by
        rw [e]
        exact h s (interior_subset hs')
    exact absurd (hmono (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs) (not_lt.2 hz.le)
  · have hanti : StrictAntiOn (fun s => (γ s).2.2) (Icc s₀ s₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc s₀ s₁) hcont fun s hs' => by
        rw [e]
        exact h s (interior_subset hs')
    exact ⟨h t ht, hanti.antitoneOn ht (right_mem_Icc.2 hs.le) ht.2,
      hanti.antitoneOn (left_mem_Icc.2 hs.le) ht ht.1⟩

/-! ### The image of a tangle under a map of the plane of the diagram -/

/-- The map of space that applies the map `ψ` of the plane to the coordinates `(x, z)` and keeps
the coordinate `y`. -/
def planarMap (ψ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((ψ (proj p)).1, p.2.1, (ψ (proj p)).2)

/-- The projection to the plane of the diagram is smooth. -/
theorem contDiff_proj : ContDiff ℝ ∞ proj :=
  contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

/-- The map of space induced by a smooth map of the plane is smooth. -/
theorem contDiff_planarMap {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (planarMap ψ) :=
  (contDiff_fst.comp (hψ.comp contDiff_proj)).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp (hψ.comp contDiff_proj)))

/-- A linear map of the plane whose values at the two basis vectors have a nonzero determinant
has trivial kernel. -/
theorem eq_zero_of_det2_ne_zero (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (h : det2 (L (1, 0)) (L (0, 1)) ≠ 0) {w : ℝ × ℝ} (hw : L w = 0) : w = 0 := by
  have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : w.1 • L (1, 0) + w.2 • L (0, 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← e, hw]
  have h1 : w.1 * (L (1, 0)).1 + w.2 * (L (0, 1)).1 = 0 := by
    simpa using congrArg Prod.fst hL
  have h2 : w.1 * (L (1, 0)).2 + w.2 * (L (0, 1)).2 = 0 := by
    simpa using congrArg Prod.snd hL
  have d1 : w.1 * det2 (L (1, 0)) (L (0, 1)) = 0 := by
    simp only [det2]
    linear_combination (L (0, 1)).2 * h1 - (L (0, 1)).1 * h2
  have d2 : w.2 * det2 (L (1, 0)) (L (0, 1)) = 0 := by
    simp only [det2]
    linear_combination (L (1, 0)).1 * h2 - (L (1, 0)).2 * h1
  exact Prod.ext ((mul_eq_zero.1 d1).resolve_right h) ((mul_eq_zero.1 d2).resolve_right h)

/-- The velocity of the image of a curve under the map of space induced by a smooth map of the
plane. -/
theorem hasDerivAt_planarMap_comp {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => planarMap ψ (γ s))
      ((fderiv ℝ ψ (proj (γ t)) (proj v)).1, v.2.1, (fderiv ℝ ψ (proj (γ t)) (proj v)).2) t := by
  have hpr : HasDerivAt (fun s => proj (γ s)) (proj v) t := hγ.fst.prodMk hγ.snd.snd
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (proj (γ t))) (proj (γ t)) :=
    ((hψ.differentiable (by simp)) _).hasFDerivAt
  have hc : HasDerivAt (fun s => ψ (proj (γ s))) (fderiv ℝ ψ (proj (γ t)) (proj v)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => proj (γ s)) t hψd hpr
  exact hc.fst.prodMk (hγ.snd.fst.prodMk hc.snd)

/-- The image of a regular curve under the map of space induced by a smooth map of the plane is
regular where the derivative of the map of the plane is invertible. -/
theorem deriv_planarMap_comp_ne_zero {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hdet : det2 (fderiv ℝ ψ (proj (γ t)) (1, 0)) (fderiv ℝ ψ (proj (γ t)) (0, 1)) ≠ 0)
    (hd : deriv γ t ≠ 0) : deriv (fun s => planarMap ψ (γ s)) t ≠ 0 := by
  rw [(hasDerivAt_planarMap_comp hψ hγ.hasDerivAt).deriv]
  intro h0
  have h1 : (fderiv ℝ ψ (proj (γ t)) (proj (deriv γ t))).1 = 0 := congrArg Prod.fst h0
  have h2 : (deriv γ t).2.1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h0
  have h3 : (fderiv ℝ ψ (proj (γ t)) (proj (deriv γ t))).2 = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
  have h4 : proj (deriv γ t) = 0 := eq_zero_of_det2_ne_zero _ hdet (Prod.ext h1 h3)
  have h5 : (deriv γ t).1 = 0 := congrArg Prod.fst h4
  have h6 : (deriv γ t).2.2 = 0 := congrArg Prod.snd h4
  exact hd (Prod.ext h5 (Prod.ext h2 h6))

/-- The points of the closed box lie over the closed rectangle in the plane of the diagram. -/
theorem proj_mem_of_mem_closedBox {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ closedBox w h) :
    proj p ∈ Icc (0 : ℝ) w ×ˢ Icc (0 : ℝ) h := by
  rw [mem_closedBox] at hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩

/-- The map of space induced by a map of the plane is injective over a set on which the map of
the plane is injective. -/
theorem planarMap_injOn {ψ : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} (hψ : InjOn ψ s)
    {p q : ℝ × ℝ × ℝ} (hp : proj p ∈ s) (hq : proj q ∈ s) (h : planarMap ψ p = planarMap ψ q) :
    p = q := by
  have a1 : (planarMap ψ p).1 = (planarMap ψ q).1 := by rw [h]
  have a2 : (planarMap ψ p).2.2 = (planarMap ψ q).2.2 := by rw [h]
  have a3 : (planarMap ψ p).2.1 = (planarMap ψ q).2.1 := by rw [h]
  have h2 : proj p = proj q := hψ hp hq (Prod.ext a1 a2)
  have b1 : (proj p).1 = (proj q).1 := by rw [h2]
  have b2 : (proj p).2 = (proj q).2 := by rw [h2]
  exact Prod.ext b1 (Prod.ext a3 b2)

/-- The image of a tangle under the map of space induced by a map `ψ` of the plane of the
diagram, in a box of width `w` and height `h`: the map `ψ` is smooth, injective and of invertible
derivative on the closed rectangle under the box of the tangle, and carries the open rectangle
into the open rectangle under the new box and the two end lines into the two new end lines. -/
def planarImage (T : TangleB a c) (ψ : ℝ × ℝ → ℝ × ℝ) (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (hψ : ContDiff ℝ ∞ ψ) (hinj : InjOn ψ (Icc 0 T.width ×ˢ Icc 0 T.height))
    (hdet : ∀ p ∈ Icc 0 T.width ×ˢ Icc 0 T.height,
      det2 (fderiv ℝ ψ p (1, 0)) (fderiv ℝ ψ p (0, 1)) ≠ 0)
    (hopen : ∀ p ∈ Ioo 0 T.width ×ˢ Ioo 0 T.height, ψ p ∈ Ioo 0 w ×ˢ Ioo 0 h)
    (hend : ∀ x ∈ Ioo 0 T.width, ∀ z, z = 0 ∨ z = T.height →
      (ψ (x, z)).1 ∈ Ioo 0 w ∧ ((ψ (x, z)).2 = 0 ∨ (ψ (x, z)).2 = h)) : TangleB a c where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  arc i t := planarMap ψ (T.arc i t)
  circle j t := planarMap ψ (T.circle j t)
  arc_contDiff i := (contDiff_planarMap hψ).comp (T.arc_contDiff i)
  circle_contDiff j := (contDiff_planarMap hψ).comp (T.circle_contDiff j)
  circle_periodic j t := by
    change planarMap ψ (T.circle j (t + 1)) = planarMap ψ (T.circle j t)
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht :=
    deriv_planarMap_comp_ne_zero hψ (((T.arc_contDiff i).differentiable (by simp)) t)
      (hdet _ (proj_mem_of_mem_closedBox (T.arc_mem_closedBox i ht))) (T.arc_deriv_ne_zero i t ht)
  circle_deriv_ne_zero j t :=
    deriv_planarMap_comp_ne_zero hψ (((T.circle_contDiff j).differentiable (by simp)) t)
      (hdet _ (proj_mem_of_mem_closedBox (T.circle_mem_closedBox j t)))
      (T.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' heq :=
    T.arc_injective i i' t ht t' ht'
      (planarMap_injOn hinj (proj_mem_of_mem_closedBox (T.arc_mem_closedBox i ht))
        (proj_mem_of_mem_closedBox (T.arc_mem_closedBox i' ht')) heq)
  circle_injective j j' t ht t' ht' heq :=
    T.circle_injective j j' t ht t' ht'
      (planarMap_injOn hinj (proj_mem_of_mem_closedBox (T.circle_mem_closedBox j t))
        (proj_mem_of_mem_closedBox (T.circle_mem_closedBox j' t')) heq)
  arc_ne_circle i j t ht t' heq :=
    T.arc_ne_circle i j t ht t'
      (planarMap_injOn hinj (proj_mem_of_mem_closedBox (T.arc_mem_closedBox i ht))
        (proj_mem_of_mem_closedBox (T.circle_mem_closedBox j t')) heq)
  arc_mem_openBox i t ht := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.arc_mem_openBox i t ht
    obtain ⟨k1, k2⟩ := hopen (proj (T.arc i t)) ⟨⟨h1, h2⟩, ⟨h5, h6⟩⟩
    exact ⟨k1.1, k1.2, h3, h4, k2.1, k2.2⟩
  circle_mem_openBox j t := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.circle_mem_openBox j t
    obtain ⟨k1, k2⟩ := hopen (proj (T.circle j t)) ⟨⟨h1, h2⟩, ⟨h5, h6⟩⟩
    exact ⟨k1.1, k1.2, h3, h4, k2.1, k2.2⟩
  arc_zero_mem i := by
    obtain ⟨h1, h2, h3, h4⟩ := T.arc_zero_mem i
    obtain ⟨k1, k2⟩ := hend _ ⟨h1, h2⟩ _ h4
    exact ⟨k1.1, k1.2, h3, k2⟩
  arc_one_mem i := by
    obtain ⟨h1, h2, h3, h4⟩ := T.arc_one_mem i
    obtain ⟨k1, k2⟩ := hend _ ⟨h1, h2⟩ _ h4
    exact ⟨k1.1, k1.2, h3, k2⟩

/-! ### The bend in space -/

/-- Up to the height `1 / 3` the bend of space is the map `(x, y, z) ↦ (f x, y, z)`. -/
theorem planarMap_bendMap_of_le (f : ℝ → ℝ) (C : ℝ) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1 / 3) :
    planarMap (bendMap f C) p = (f p.1, p.2.1, p.2.2) := by
  have h := bendMap_of_le f C (p := proj p) hp
  unfold planarMap
  rw [h]
  rfl

/-- From the height `2 / 3` on the bend of space is the map
`(x, y, z) ↦ (f (2 * C - x), y, 1 - z)`. -/
theorem planarMap_bendMap_of_ge (f : ℝ → ℝ) (C : ℝ) {p : ℝ × ℝ × ℝ} (hp : 2 / 3 ≤ p.2.2) :
    planarMap (bendMap f C) p = (f (2 * C - p.1), p.2.1, 1 - p.2.2) := by
  have h := bendMap_of_ge f C (p := proj p) hp
  unfold planarMap
  rw [h]
  rfl

/-- A point to the left of the centre line whose image under the bend of space lies at most at
the height `ζ` lies itself at most at the height `ζ` or at least at the height `1 - ζ`. -/
theorem height_of_planarMap_bendMap_le (f : ℝ → ℝ) {C ζ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.1 ≤ C)
    (h : (planarMap (bendMap f C) p).2.2 ≤ ζ) : p.2.2 ≤ ζ ∨ 1 - ζ ≤ p.2.2 := by
  have h1 : Curve.smoothHump p.2.2 ≤ (bendMap f C (proj p)).2 :=
    smoothHump_le_bendMap_snd f (p := proj p) hp
  have h2 : min p.2.2 (1 - p.2.2) ≤ ζ := (min_le_smoothHump p.2.2).trans (h1.trans h)
  rcases min_le_iff.1 h2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by linarith)

/-- The image under the bend of space of a point to the left of the centre line lies at least as
high as the smaller of the numbers `z` and `1 - z`, where `z` is the height of the point. -/
theorem min_le_planarMap_bendMap (f : ℝ → ℝ) {C : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.1 ≤ C) :
    min p.2.2 (1 - p.2.2) ≤ (planarMap (bendMap f C) p).2.2 :=
  (min_le_smoothHump p.2.2).trans (smoothHump_le_bendMap_snd f (p := proj p) hp)

/-- Where a smooth curve runs below the height `1 / 3`, its image under the bend of space rises
at the same rate as the curve. -/
theorem deriv_planarMap_bendMap_of_lt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C : ℝ)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : (γ t).2.2 < 1 / 3) :
    (deriv (fun s => planarMap (bendMap f C) (γ s)) t).2.2 = (deriv γ t).2.2 := by
  have hβ : ContDiff ℝ ∞ fun s => planarMap (bendMap f C) (γ s) :=
    (contDiff_planarMap (contDiff_bendMap hf C)).comp hγ
  rw [Curve.deriv_snd_snd ((hβ.differentiable (by simp)) t),
    ← (Curve.hasDerivAt_height_coord hγ t).deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hev : ∀ᶠ s in 𝓝 t, (γ s).2.2 < 1 / 3 :=
    (hγ.continuous.snd.snd.continuousAt (x := t)).eventually (Iio_mem_nhds ht)
  filter_upwards [hev] with s hs
  rw [planarMap_bendMap_of_le f C hs.le]

/-- Where a smooth curve runs above the height `2 / 3`, its image under the bend of space falls
at the rate at which the curve rises. -/
theorem deriv_planarMap_bendMap_of_gt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C : ℝ)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : 2 / 3 < (γ t).2.2) :
    (deriv (fun s => planarMap (bendMap f C) (γ s)) t).2.2 = -(deriv γ t).2.2 := by
  have hβ : ContDiff ℝ ∞ fun s => planarMap (bendMap f C) (γ s) :=
    (contDiff_planarMap (contDiff_bendMap hf C)).comp hγ
  rw [Curve.deriv_snd_snd ((hβ.differentiable (by simp)) t),
    ← ((Curve.hasDerivAt_height_coord hγ t).const_sub 1).deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hev : ∀ᶠ s in 𝓝 t, 2 / 3 < (γ s).2.2 :=
    (hγ.continuous.snd.snd.continuousAt (x := t)).eventually (Ioi_mem_nhds ht)
  filter_upwards [hev] with s hs
  rw [planarMap_bendMap_of_ge f C hs.le]

/-! ### Collar pieces under the bend -/

/-- The image under the bend of space of a vertical piece of a curve that starts on the bottom
line or on the top line and reaches the middle region: as long as the image stays below the
height `ζ'` it runs on the vertical line through the image of the starting point and rises. -/
theorem bent_collar_start {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C : ℝ) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {s₀ s₁ ζ ζ' : ℝ} (hs : s₀ < s₁) (hζ : 0 < ζ) (hζ' : ζ' < ζ)
    (hζ'3 : ζ' < 1 / 3) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1 ∧ (γ t).2.1 = 0)
    (hd : ∀ t ∈ Icc s₀ s₁, deriv γ t ≠ 0) (hC : ∀ t ∈ Icc s₀ s₁, (γ t).1 ≤ C)
    (h0 : (γ s₀).2.2 = 0 ∨ (γ s₀).2.2 = 1) (h1 : ζ ≤ (γ s₁).2.2 ∧ (γ s₁).2.2 ≤ 1 - ζ)
    {t : ℝ} (ht : t ∈ Icc s₀ s₁) (hY : (planarMap (bendMap f C) (γ t)).2.2 ≤ ζ') :
    (planarMap (bendMap f C) (γ t)).1 = (planarMap (bendMap f C) (γ s₀)).1 ∧
      (planarMap (bendMap f C) (γ t)).2.1 = 0 ∧
      0 < (deriv (fun s => planarMap (bendMap f C) (γ s)) t).2.2 := by
  have hx' : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1 := fun t ht => (hx t ht).1
  have hy' : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = (γ s₀).2.1 := fun t ht => by
    rw [(hx t ht).2, (hx s₀ (left_mem_Icc.2 hs.le)).2]
  have hphase := height_of_planarMap_bendMap_le f (hC t ht) hY
  rcases h0 with h0 | h0
  · obtain ⟨hpos, -, hle⟩ :=
      Curve.vertical_of_lt hγ hs hx' hy' hd (by rw [h0]; linarith [h1.1]) ht
    have hz : (γ t).2.2 ≤ ζ' := by
      rcases hphase with h | h
      · exact h
      · linarith [h1.2]
    have hz3 : (γ t).2.2 < 1 / 3 := by linarith
    rw [planarMap_bendMap_of_le f C hz3.le,
      planarMap_bendMap_of_le f C (p := γ s₀) (by rw [h0]; norm_num),
      deriv_planarMap_bendMap_of_lt hf C hγ hz3]
    exact ⟨by rw [hx' t ht], (hx t ht).2, hpos⟩
  · obtain ⟨hneg, hge, -⟩ :=
      Curve.vertical_of_gt hγ hs hx' hy' hd (by rw [h0]; linarith [h1.2]) ht
    have hz : 1 - ζ' ≤ (γ t).2.2 := by
      rcases hphase with h | h
      · linarith [h1.1]
      · exact h
    have hz3 : 2 / 3 < (γ t).2.2 := by linarith
    rw [planarMap_bendMap_of_ge f C hz3.le,
      planarMap_bendMap_of_ge f C (p := γ s₀) (by rw [h0]; norm_num),
      deriv_planarMap_bendMap_of_gt hf C hγ hz3]
    exact ⟨by rw [hx' t ht], (hx t ht).2, by linarith⟩

/-- The image under the bend of space of a vertical piece of a curve that comes from the middle
region and ends on the bottom line or on the top line: as long as the image stays below the
height `ζ'` it runs on the vertical line through the image of the end point and falls. -/
theorem bent_collar_end {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C : ℝ) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {s₀ s₁ ζ ζ' : ℝ} (hs : s₀ < s₁) (hζ : 0 < ζ) (hζ' : ζ' < ζ)
    (hζ'3 : ζ' < 1 / 3) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₁).1 ∧ (γ t).2.1 = 0)
    (hd : ∀ t ∈ Icc s₀ s₁, deriv γ t ≠ 0) (hC : ∀ t ∈ Icc s₀ s₁, (γ t).1 ≤ C)
    (h1 : (γ s₁).2.2 = 0 ∨ (γ s₁).2.2 = 1) (h0 : ζ ≤ (γ s₀).2.2 ∧ (γ s₀).2.2 ≤ 1 - ζ)
    {t : ℝ} (ht : t ∈ Icc s₀ s₁) (hY : (planarMap (bendMap f C) (γ t)).2.2 ≤ ζ') :
    (planarMap (bendMap f C) (γ t)).1 = (planarMap (bendMap f C) (γ s₁)).1 ∧
      (planarMap (bendMap f C) (γ t)).2.1 = 0 ∧
      (deriv (fun s => planarMap (bendMap f C) (γ s)) t).2.2 < 0 := by
  have hx' : ∀ t ∈ Icc s₀ s₁, (γ t).1 = (γ s₀).1 := fun t ht => by
    rw [(hx t ht).1, (hx s₀ (left_mem_Icc.2 hs.le)).1]
  have hy' : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = (γ s₀).2.1 := fun t ht => by
    rw [(hx t ht).2, (hx s₀ (left_mem_Icc.2 hs.le)).2]
  have hphase := height_of_planarMap_bendMap_le f (hC t ht) hY
  rcases h1 with h1 | h1
  · obtain ⟨hneg, -, hle⟩ :=
      Curve.vertical_of_gt hγ hs hx' hy' hd (by rw [h1]; linarith [h0.1]) ht
    have hz : (γ t).2.2 ≤ ζ' := by
      rcases hphase with h | h
      · exact h
      · linarith [h0.2]
    have hz3 : (γ t).2.2 < 1 / 3 := by linarith
    rw [planarMap_bendMap_of_le f C hz3.le,
      planarMap_bendMap_of_le f C (p := γ s₁) (by rw [h1]; norm_num),
      deriv_planarMap_bendMap_of_lt hf C hγ hz3]
    exact ⟨by rw [(hx t ht).1], (hx t ht).2, hneg⟩
  · obtain ⟨hpos, hge, -⟩ :=
      Curve.vertical_of_lt hγ hs hx' hy' hd (by rw [h1]; linarith [h0.2]) ht
    have hz : 1 - ζ' ≤ (γ t).2.2 := by
      rcases hphase with h | h
      · linarith [h0.1]
      · exact h
    have hz3 : 2 / 3 < (γ t).2.2 := by linarith
    rw [planarMap_bendMap_of_ge f C hz3.le,
      planarMap_bendMap_of_ge f C (p := γ s₁) (by rw [h1]; norm_num),
      deriv_planarMap_bendMap_of_gt hf C hγ hz3]
    exact ⟨by rw [(hx t ht).1], (hx t ht).2, by linarith⟩

/-! ### The bent family -/

variable {N l : ℕ}

/-- **Bending a collared family.** Let `G` be a smooth family of tangles with fixed end points
in a box of height `1`, collared near the top and bottom faces, whose end points are the places
`1, …, 2 n` of the bottom line and the places `1, …, 2 m` of the top line, with `n + m = N` arcs.
Then there are a map `ψ` of the plane of the diagram and a smooth family `B` with fixed end
points such that `B u` is the image of `G u` under `(x, y, z) ↦ (ψ (x, z).1, y, ψ (x, z).2)` and
is collared at the bottom face with all its end points there.  The map `ψ` is smooth, injective
and orientation preserving on the rectangle under the box; it carries the bottom line and the
top line into the line of height `0`, the first increasingly, the second decreasingly and to the
right of the first. -/
theorem exists_bent_family {n m : ℕ} {G : ℝ → TangleB N l} (hN : n + m = N)
    (hG : IsSmoothFamily G) (hE : HasFixedEnds G) {η ζ : ℝ} (hcol : IsCollared G η ζ)
    (hh : (G 0).height = 1)
    (hends : range (G 0).endPoint =
      (fun j : ℕ => ((j : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∪
        (fun j : ℕ => ((j : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m)) :
    ∃ (ψ : ℝ × ℝ → ℝ × ℝ) (B : ℝ → TangleB N l) (ζ' : ℝ),
      ContDiff ℝ ∞ ψ ∧
      InjOn ψ (Icc 0 (G 0).width ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc 0 (G 0).width ×ˢ Icc (0 : ℝ) 1,
        0 < det2 (fderiv ℝ ψ p (1, 0)) (fderiv ℝ ψ p (0, 1))) ∧
      (∀ x ∈ Ioo 0 (G 0).width, (ψ (x, 0)).2 = 0) ∧
      (∀ x ∈ Ioo 0 (G 0).width, (ψ (x, 1)).2 = 0) ∧
      StrictMonoOn (fun x => (ψ (x, 0)).1) (Ioo 0 (G 0).width) ∧
      StrictAntiOn (fun x => (ψ (x, 1)).1) (Ioo 0 (G 0).width) ∧
      (∀ x ∈ Ioo 0 (G 0).width, ∀ x' ∈ Ioo 0 (G 0).width, (ψ (x, 0)).1 < (ψ (x', 1)).1) ∧
      IsSmoothFamily B ∧ HasFixedEnds B ∧ (∀ u, (B u).IsBottomCollared η ζ') ∧
      (∀ u i t, (B u).arc i t = ((ψ (proj ((G u).arc i t))).1, ((G u).arc i t).2.1,
        (ψ (proj ((G u).arc i t))).2)) ∧
      ∀ u j t, (B u).circle j t = ((ψ (proj ((G u).circle j t))).1, ((G u).circle j t).2.1,
        (ψ (proj ((G u).circle j t))).2) := by
  obtain ⟨hη0, hη1, hζ0, hcs, hce, hmid, hcirc⟩ := hcol
  have hw : ∀ u, (G u).width = (G 0).width := hG.1
  have hht : ∀ u, (G u).height = 1 := fun u => (hG.2.1 u).trans hh
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hNr : (n : ℝ) + m = N := by exact_mod_cast hN
  -- the centre line of the bend lies to the right of the box
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (G 0).width + N + 1 := ⟨_, rfl⟩
  have hWpos : 0 < (G 0).width := (G 0).width_pos
  have hCW : (G 0).width < C := by linarith
  have hd : (0 : ℝ) ≤ 2 * C - 2 * N - 1 := by linarith
  -- the shift that closes the gap between the bottom line and the bent top line
  obtain ⟨f, hf, hf1, hf2⟩ := exists_isIncrDiffeo_shift (2 * (n : ℝ)) hd
  have hf2' : ∀ x, 2 * C - 2 * m ≤ x → f x = x - (2 * C - 2 * N - 1) := fun x hx =>
    hf2 x (by linarith)
  have hf0 : f 0 = 0 := hf1 0 (by positivity)
  have hf2C : f (2 * C) = 2 * N + 1 := by
    rw [hf2' _ (by linarith)]
    ring
  have hmono := hf.strictMono
  have hψ : ContDiff ℝ ∞ (bendMap f C) := contDiff_bendMap hf.contDiff C
  have hinj : InjOn (bendMap f C) (Icc 0 (G 0).width ×ˢ Icc (0 : ℝ) 1) :=
    (injOn_bendMap hmono.injective C).mono fun p hp => lt_of_le_of_lt hp.1.2 hCW
  have hdet : ∀ p ∈ Icc 0 (G 0).width ×ˢ Icc (0 : ℝ) 1,
      0 < det2 (fderiv ℝ (bendMap f C) p (1, 0)) (fderiv ℝ (bendMap f C) p (0, 1)) :=
    fun p hp => det2_fderiv_bendMap_pos hf (lt_of_le_of_lt hp.1.2 hCW)
  -- the open rectangle goes into the new open rectangle
  have hopen : ∀ p ∈ Ioo 0 (G 0).width ×ˢ Ioo (0 : ℝ) 1,
      bendMap f C p ∈ Ioo 0 (2 * (N : ℝ) + 1) ×ˢ Ioo 0 (C + 1) := by
    rintro p ⟨⟨hx0, hxW⟩, ⟨hz0, hz1⟩⟩
    have hpC : p.1 ≤ C := by linarith
    obtain ⟨hX1, hX2⟩ := bend_abscissa_mem (p := p) hpC
    have hY1 := smoothHump_le_bendMap_snd f (p := p) hpC
    have hY2 := bendMap_snd_le f (p := p) hpC
    have hρ := Curve.smoothHump_pos hz0 hz1
    have h1 := hmono (show (0 : ℝ) <
      C - (C - p.1) * Real.cos (Real.pi * Curve.smoothStep p.2) by linarith)
    have h2 := hmono (show
      C - (C - p.1) * Real.cos (Real.pi * Curve.smoothStep p.2) < 2 * C by linarith)
    rw [hf0] at h1
    rw [hf2C] at h2
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  -- the two end lines go into the new bottom line
  have hend : ∀ x ∈ Ioo 0 (G 0).width, ∀ z : ℝ, z = 0 ∨ z = 1 →
      (bendMap f C (x, z)).1 ∈ Ioo 0 (2 * (N : ℝ) + 1) ∧
        ((bendMap f C (x, z)).2 = 0 ∨ (bendMap f C (x, z)).2 = C + 1) := by
    rintro x ⟨hx0, hxW⟩ z (rfl | rfl)
    · rw [bendMap_of_le f C (p := (x, 0)) (by norm_num)]
      have h1 := hmono hx0
      have h2 := hmono (show x < 2 * C by linarith)
      rw [hf0] at h1
      rw [hf2C] at h2
      exact ⟨⟨h1, h2⟩, Or.inl rfl⟩
    · rw [bendMap_of_ge f C (p := (x, 1)) (by norm_num)]
      have h1 := hmono (show (0 : ℝ) < 2 * C - x by linarith)
      have h2 := hmono (show 2 * C - x < 2 * C by linarith)
      rw [hf0] at h1
      rw [hf2C] at h2
      exact ⟨⟨h1, h2⟩, Or.inl (by norm_num)⟩
  -- the bent family
  let B : ℝ → TangleB N l := fun u =>
    (G u).planarImage (bendMap f C) (2 * N + 1) (C + 1) (by positivity) (by linarith) hψ
      (by rw [hw u, hht u]; exact hinj)
      (by rw [hw u, hht u]; exact fun p hp => (hdet p hp).ne')
      (by rw [hw u, hht u]; exact hopen) (by rw [hw u, hht u]; exact hend)
  -- the height of the new collar
  obtain ⟨ζ', hζ'def⟩ : ∃ ζ' : ℝ, ζ' = min ζ (1 / 3) / 2 := ⟨_, rfl⟩
  have hmin : 0 < min ζ (1 / 3) := lt_min hζ0 (by norm_num)
  have hζ'0 : 0 < ζ' := by rw [hζ'def]; linarith
  have hζ'1 : ζ' < ζ := by rw [hζ'def]; linarith [min_le_left ζ (1 / 3)]
  have hζ'2 : ζ' < 1 / 3 := by rw [hζ'def]; linarith [min_le_right ζ (1 / 3)]
  -- all points of the family lie to the left of the centre line
  have hxC : ∀ u i t, t ∈ Icc (0 : ℝ) 1 → ((G u).arc i t).1 ≤ C := by
    intro u i t ht
    have h := mem_closedBox.1 ((G u).arc_mem_closedBox i ht)
    rw [hw u] at h
    linarith [h.2.1]
  have hxC' : ∀ u j t, ((G u).circle j t).1 ≤ C := by
    intro u j t
    have h := mem_closedBox.1 ((G u).circle_mem_closedBox j t)
    rw [hw u] at h
    linarith [h.2.1]
  -- the end points of the bent tangles
  have hendpt : ∀ (i : Fin N) (e : ℝ), e = 0 ∨ e = 1 → ∀ u, ∃ p : ℕ, p < 2 * N ∧
      planarMap (bendMap f C) ((G u).arc i e) = ((p : ℝ) + 1, 0, 0) := by
    intro i e he u
    have h1 : (G u).arc i e = (G 0).arc i e := by
      rcases he with rfl | rfl
      · exact (hE u i).1
      · exact (hE u i).2
    have h2 : (G 0).arc i e ∈ range (G 0).endPoint := by
      rcases he with rfl | rfl
      · exact ⟨(i, false), by simp [endPoint]⟩
      · exact ⟨(i, true), by simp [endPoint]⟩
    rw [hends] at h2
    rw [h1]
    rcases h2 with ⟨j, ⟨hj1, hj2⟩, hj⟩ | ⟨j, ⟨hj1, hj2⟩, hj⟩
    · have hj' : (G 0).arc i e = ((j : ℝ), 0, 0) := hj.symm
      rw [hj']
      refine ⟨j - 1, by omega, ?_⟩
      have hjn : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj2
      rw [planarMap_bendMap_of_le f C (by norm_num)]
      show (f (j : ℝ), (0 : ℝ), (0 : ℝ)) = _
      rw [hf1 _ hjn, Nat.cast_sub hj1]
      simp
    · have hj' : (G 0).arc i e = ((j : ℝ), 0, 1) := hj.symm
      rw [hj']
      refine ⟨2 * N - j, by omega, ?_⟩
      have hjm : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj2
      rw [planarMap_bendMap_of_ge f C (by norm_num)]
      show (f (2 * C - (j : ℝ)), (0 : ℝ), (1 : ℝ) - 1) = _
      rw [hf2' _ (by linarith), Nat.cast_sub (by omega)]
      push_cast
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · show 2 * C - (j : ℝ) - (2 * C - 2 * N - 1) = 2 * (N : ℝ) - j + 1
        ring
      · show (1 : ℝ) - 1 = 0
        ring
  -- the bent tangles are collared at the bottom face
  have hcollar : ∀ u, (B u).IsBottomCollared η ζ' := by
    intro u
    refine ⟨hη0, hη1, hζ'0, le_refl _, fun i => ?_, fun i t ht => ?_, fun j t => ?_,
      fun i t ht hY => ?_, fun i t ht hY => ?_⟩
    · obtain ⟨p, hp, e0⟩ := hendpt i 0 (Or.inl rfl) u
      obtain ⟨q, hq, e1⟩ := hendpt i 1 (Or.inr rfl) u
      exact ⟨p, q, hp, hq, e0, e1⟩
    · have hz := hmid u i t ht
      rw [hht u] at hz
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h3 := min_le_planarMap_bendMap f (hxC u i t ht01)
      have h4 : ζ ≤ min ((G u).arc i t).2.2 (1 - ((G u).arc i t).2.2) :=
        le_min hz.1 (by linarith [hz.2])
      show ζ' ≤ (planarMap (bendMap f C) ((G u).arc i t)).2.2
      linarith
    · have hz := hcirc u j t
      rw [hht u] at hz
      have h3 := min_le_planarMap_bendMap f (hxC' u j t)
      have h4 : ζ ≤ min ((G u).circle j t).2.2 (1 - ((G u).circle j t).2.2) :=
        le_min hz.1 (by linarith [hz.2])
      show ζ' ≤ (planarMap (bendMap f C) ((G u).circle j t)).2.2
      linarith
    · have ht01 : ∀ s ∈ Icc (0 : ℝ) η, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨hs.1, by linarith [hs.2]⟩
      have h0 : ((G u).arc i 0).2.2 = 0 ∨ ((G u).arc i 0).2.2 = 1 := by
        have h := ((G u).arc_zero_mem i).2.2.2
        rwa [hht u] at h
      have h1 := hmid u i η ⟨le_refl _, by linarith⟩
      rw [hht u] at h1
      exact bent_collar_start hf.contDiff C ((G u).arc_contDiff i) hη0 hζ0 hζ'1 hζ'2
        (hcs u i) (fun s hs => (G u).arc_deriv_ne_zero i s (ht01 s hs))
        (fun s hs => hxC u i s (ht01 s hs)) h0 h1 ht hY
    · have ht01 : ∀ s ∈ Icc (1 - η) (1 : ℝ), s ∈ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨by linarith [hs.1], hs.2⟩
      have h0 : ((G u).arc i 1).2.2 = 0 ∨ ((G u).arc i 1).2.2 = 1 := by
        have h := ((G u).arc_one_mem i).2.2.2
        rwa [hht u] at h
      have h1 := hmid u i (1 - η) ⟨by linarith, le_refl _⟩
      rw [hht u] at h1
      exact bent_collar_end hf.contDiff C ((G u).arc_contDiff i) (by linarith) hζ0 hζ'1 hζ'2
        (hce u i) (fun s hs => (G u).arc_deriv_ne_zero i s (ht01 s hs))
        (fun s hs => hxC u i s (ht01 s hs)) h0 h1 ht hY
  refine ⟨bendMap f C, B, ζ', hψ, hinj, hdet, fun x _ => ?_, fun x _ => ?_, ?_, ?_, ?_,
    ⟨fun _ => rfl, fun _ => rfl, fun i => (contDiff_planarMap hψ).comp (hG.2.2.1 i),
      fun j => (contDiff_planarMap hψ).comp (hG.2.2.2 j)⟩,
    fun s i => ⟨congrArg (planarMap (bendMap f C)) (hE s i).1,
      congrArg (planarMap (bendMap f C)) (hE s i).2⟩,
    hcollar, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [bendMap_of_le f C (p := (x, 0)) (by norm_num)]
  · rw [bendMap_of_ge f C (p := (x, 1)) (by norm_num)]
    norm_num
  · intro x _ y _ hxy
    show (bendMap f C (x, 0)).1 < (bendMap f C (y, 0)).1
    rw [bendMap_of_le f C (p := (x, 0)) (by norm_num),
      bendMap_of_le f C (p := (y, 0)) (by norm_num)]
    exact hmono hxy
  · intro x _ y _ hxy
    show (bendMap f C (y, 1)).1 < (bendMap f C (x, 1)).1
    rw [bendMap_of_ge f C (p := (x, 1)) (by norm_num),
      bendMap_of_ge f C (p := (y, 1)) (by norm_num)]
    exact hmono (by linarith)
  · intro x hx x' hx'
    rw [bendMap_of_le f C (p := (x, 0)) (by norm_num),
      bendMap_of_ge f C (p := (x', 1)) (by norm_num)]
    exact hmono (by linarith [hx.2, hx'.2])

end TangleB
