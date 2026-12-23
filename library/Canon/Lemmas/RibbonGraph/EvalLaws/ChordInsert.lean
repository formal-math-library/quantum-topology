/-
Inserting a mark on a chord of a square, from the figure of the diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutOfArc
import Canon.Lemmas.RibbonGraph.EvalLaws.Rotate
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark

/-!
# Marks on chords

A diagram has a chord of a square when the square, placed in the open cube off the coupons,
meets the ribbons exactly along the chord between a point of its bottom base and a point of
its top base, with the framing on the front side. This is a property of the figure of the
diagram. It is what remains of a mark after its erasure, and conversely a mark can be put on
every chord.

* `RibbonGraphB.Diagram.HasChord`: the diagram has the chord of a square as a piece of ribbon.
* `RibbonGraphB.Diagram.HasChord.exists_isErasure`: a diagram with a chord is the erasure of a
  mark with that square.
* `RibbonGraphB.Diagram.HasChord.congr`: the property passes to a diagram with the same ribbons
  on the square.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The ends of a chord. -/
theorem chord_level (x₀ x₁ : ℝ) (top : Bool) :
    chord x₀ x₁ (level top) = (if top then x₁ else x₀, level top) := by
  cases top <;> simp [chord, level]

/-- A chord is run at constant velocity. -/
theorem hasDerivAt_chord (x₀ x₁ u : ℝ) : HasDerivAt (chord x₀ x₁) (x₁ - x₀, 1) u := by
  have h1 : HasDerivAt (fun q : ℝ => x₀ + q * (x₁ - x₀)) (x₁ - x₀) u := by
    simpa using ((hasDerivAt_id u).mul_const (x₁ - x₀)).const_add x₀
  exact h1.prodMk (hasDerivAt_id u)

/-- The chord `chord x₀ x₁` is a continuous path. -/
theorem continuous_chord (x₀ x₁ : ℝ) : Continuous (chord x₀ x₁) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_chord x₀ x₁ u).continuousAt

/-- The chord `chord x₀ x₁` is an injective path. -/
theorem chord_injective (x₀ x₁ : ℝ) : Function.Injective (chord x₀ x₁) := fun _ _ h =>
  congrArg Prod.snd h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The diagram `D` has the chord of the square `κ` from the point `(x₀, 0)` of its bottom base
to the point `(x₁, 1)` of its top base as a piece of a ribbon of colour `X`, directed upwards
through the square if `up = true` and downwards otherwise.

The square is the restriction to the unit square of the smooth map `κ`, an injective immersion
along which the height grows from the bottom base to the top base; it lies in the open cube and
does not meet the coupons of `D`. The points of the ribbons of `D` on the square are the points
of the chord, and there the framing vectors are on the front side of the square. At the two
ends of the chord the ribbon has colour `X`, and its direction is tangent to the square and
crosses the base, upwards or downwards according to `up`. -/
structure HasChord (D : Diagram A B) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ x₁ : ℝ) (X : C) (up : Bool) :
    Prop where
  contDiff : ContDiff ℝ ∞ κ
  upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2
  immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)
  injOn : InjOn κ unitSquare
  mem_openCube : ∀ q ∈ unitSquare, κ q ∈ openCube
  ne_plaque : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, κ q ≠ D.plaque c q'
  mem₀ : x₀ ∈ Ioo (0 : ℝ) 1
  mem₁ : x₁ ∈ Ioo (0 : ℝ) 1
  meets : ∀ z ∈ D.figure.1, ∀ q ∈ unitSquare, z.1 = κ q → q ∈ chord x₀ x₁ '' Icc 0 1
  chord_mem : ∀ q ∈ Icc (0 : ℝ) 1, ∃ z ∈ D.figure.1, z.1 = κ (chord x₀ x₁ q)
  front : ∀ z ∈ D.figure.1, ∀ q ∈ Icc (0 : ℝ) 1, z.1 = κ (chord x₀ x₁ q) →
    0 < det3 (fderiv ℝ κ (chord x₀ x₁ q) (1, 0)) (fderiv ℝ κ (chord x₀ x₁ q) (0, 1)) z.2.2.1
  foot : ∀ z ∈ D.figure.1, ∀ top : Bool, z.1 = κ (chord x₀ x₁ (level top)) →
    z.2.2.2 = X ∧ ∃ a : ℝ, ∃ b > 0, z.2.1 =
      a • fderiv ℝ κ (chord x₀ x₁ (level top)) (1, 0) +
        (b * outward up) • fderiv ℝ κ (chord x₀ x₁ (level top)) (0, 1)

/-- The point of a ribbon with given positive multiples of its direction and of its framing
vector is an element of the figure of the diagram. -/
theorem mem_figure_fst (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (D.strand r s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + c • deriv (D.strand r) s, D.colouring.ribbon r) ∈ D.figure.1 :=
  ⟨r, s, hs, 1, one_pos, 1, one_pos, c, rfl⟩

namespace HasChord

variable {D : Diagram A B} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x₀ x₁ : ℝ} {X : C} {up : Bool}

/-- The points of the chord are points of the unit square. -/
theorem chord_mem_unitSquare (h : D.HasChord κ x₀ x₁ X up) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    chord x₀ x₁ q ∈ unitSquare :=
  Cut.chord_mem_unitSquare h.mem₀ h.mem₁ hq

/-- A point of a ribbon on the square is a point of the chord. -/
theorem exists_chord_eq (h : D.HasChord κ x₀ x₁ X up) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (e : D.strand r s = κ q) :
    ∃ u ∈ Icc (0 : ℝ) 1, q = chord x₀ x₁ u := by
  obtain ⟨u, hu, rfl⟩ := h.meets _ (D.mem_figure_fst r hs 0) q hq e
  exact ⟨u, hu, rfl⟩

/-- An annulus of a diagram with a chord has a point off the square. -/
theorem exists_strand_not_mem (h : D.HasChord κ x₀ x₁ X up) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : ∃ s, D.strand r s ∉ κ '' unitSquare := by
  by_contra hcon
  push Not at hcon
  have hc : ContinuousOn (fun u => κ (chord x₀ x₁ u)) (Icc 0 1) :=
    (h.contDiff.continuous.comp (continuous_chord x₀ x₁)).continuousOn
  have hci : InjOn (fun u => κ (chord x₀ x₁ u)) (Icc 0 1) := fun u hu u' hu' e =>
    chord_injective x₀ x₁ (h.injOn (h.chord_mem_unitSquare hu) (h.chord_mem_unitSquare hu') e)
  refine not_range_subset_image_Icc hc hci (D.strand_contDiff r).continuous
    (D.annular_periodic r hr).1 (fun s s' e => D.exists_int_of_strand_eq hr e) ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨q, hq, e⟩ := hcon s
  obtain ⟨n, hn⟩ := exists_fract_eq s
  have e' : D.strand r (s + n) = κ q := by rw [D.strand_add_intCast hr, e]
  obtain ⟨u, hu, rfl⟩ := h.exists_chord_eq ⟨hn.1, hn.2.le⟩ hq e'
  exact ⟨u, hu, e⟩

/-- The coefficients of a vector of the plane of a square along the two partial derivatives
are determined. -/
theorem coeff_eq_of_smul_add_eq (h : D.HasChord κ x₀ x₁ X up) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    {a b a' b' : ℝ} (e : a • fderiv ℝ κ q (1, 0) + b • fderiv ℝ κ q (0, 1) =
      a' • fderiv ℝ κ q (1, 0) + b' • fderiv ℝ κ q (0, 1)) : a = a' ∧ b = b' := by
  have h1 : fderiv ℝ κ q (a, b) = fderiv ℝ κ q (a', b') := by
    rw [fderiv_apply_eq_add q (a, b), fderiv_apply_eq_add q (a', b')]
    exact e
  have h2 := h.immersion q hq h1
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- A cut along a chord of a diagram in which no annulus starts on the square: its square is
the given one, its arc is the chord, and the object of the coupon that it inserts is the colour
of the ribbon, or its dual if the ribbon is directed downwards through the square. -/
theorem exists_cut_of_seam (h : D.HasChord κ x₀ x₁ X up)
    (hseam : ∀ r, D.graph.annular r = true → D.strand r 0 ∉ κ '' unitSquare) :
    ∃ x : D.Cut, x.square = κ ∧ x.xbot = x₀ ∧ x.xtop = x₁ ∧ x.IsChord ∧
      x.obj = if up then X else Xᘁ := by
  have hmemfig : ∀ (r : Fin D.graph.ribbons) {s : ℝ} (_ : s ∈ Icc (0 : ℝ) 1) (c : ℝ),
      (D.strand r s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + c • deriv (D.strand r) s, D.colouring.ribbon r) ∈
          D.figure.1 := fun r s hs c => D.mem_figure_fst r hs c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hθ0 : chord x₀ x₁ 0 = (x₀, 0) := by simpa [level] using chord_level x₀ x₁ false
  have hθ1 : chord x₀ x₁ 1 = (x₁, 1) := by simpa [level] using chord_level x₀ x₁ true
  -- the ends of the chord
  have htan : ∀ (top : Bool) (r : Fin D.graph.ribbons), ∀ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = κ (chord x₀ x₁ (level top)) →
      D.colouring.ribbon r = X ∧
      (∃ a : ℝ, ∃ b > 0, deriv (D.strand r) s =
        a • fderiv ℝ κ (chord x₀ x₁ (level top)) (1, 0) +
          (b * (outward up * outward (D.graph.dir r))) •
            fderiv ℝ κ (chord x₀ x₁ (level top)) (0, 1)) ∧
      0 < det3 (fderiv ℝ κ (chord x₀ x₁ (level top)) (1, 0))
        (fderiv ℝ κ (chord x₀ x₁ (level top)) (0, 1)) (D.framing r s) := by
    intro top r s hs e
    obtain ⟨hX, a, b, hb, hz⟩ := h.foot _ (hmemfig r hs 0) top e
    have hfr := h.front _ (hmemfig r hs 0) (level top) (level_mem_Icc top) e
    refine ⟨hX, ⟨outward (D.graph.dir r) * a, b, hb, ?_⟩, by simpa using hfr⟩
    have hoo : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
      cases D.graph.dir r <;> simp [outward]
    have e2 : deriv (D.strand r) s = outward (D.graph.dir r) •
        (((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s) := by
      rw [smul_smul, one_mul, hoo, one_smul]
    have hz' : ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s =
        a • fderiv ℝ κ (chord x₀ x₁ (level top)) (1, 0) +
          (b * outward up) • fderiv ℝ κ (chord x₀ x₁ (level top)) (0, 1) := hz
    rw [e2, hz', smul_add, smul_smul, smul_smul]
    congr 2
    ring
  obtain ⟨x, hx1, hx2, hx3⟩ := D.exists_cut_of_arc h.contDiff h.upward h.immersion h.injOn
    h.mem_openCube h.ne_plaque (θ := chord x₀ x₁) h.mem₀ h.mem₁
    (continuous_chord x₀ x₁).continuousOn (chord_injective x₀ x₁).injOn
    (fun u hu => h.chord_mem_unitSquare hu) hθ0 hθ1
    (hasDerivAt_chord x₀ x₁ 0).hasDerivWithinAt (v₀ := (x₁ - x₀, 1)) one_pos
    (hasDerivAt_chord x₀ x₁ 1).hasDerivWithinAt (v₁ := (x₁ - x₀, 1)) one_pos
    (by
      intro q hq
      constructor
      · rintro ⟨r, s, hs, e⟩
        exact h.meets _ (hmemfig r hs 0) q hq e
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨z, hz, e⟩ := h.chord_mem u hu
        obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
        exact ⟨r, s, hs, e⟩)
    hseam
    (by
      intro q hq r s hs e
      have key : ∀ top : Bool, q = chord x₀ x₁ (level top) →
          (∃ a b : ℝ, b ≠ 0 ∧ deriv (D.strand r) s =
            a • fderiv ℝ κ q (1, 0) + b • fderiv ℝ κ q (0, 1)) ∧
          0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (D.framing r s) := by
        rintro top rfl
        obtain ⟨-, ⟨a, b, hb, hd⟩, hfr⟩ := htan top r s hs e
        refine ⟨⟨a, _, ?_, hd⟩, hfr⟩
        refine mul_ne_zero hb.ne' (mul_ne_zero ?_ ?_)
        · cases up <;> simp [outward]
        · cases D.graph.dir r <;> simp [outward]
      rcases hq with rfl | rfl
      · exact key false (by rw [← hθ0]; simp [level])
      · exact key true (by rw [← hθ1]; simp [level]))
  have hbot : x.xbot = x₀ := by
    unfold Cut.xbot
    rcases hx3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> simp [h3, h4, h5]
  have htop : x.xtop = x₁ := by
    unfold Cut.xtop
    rcases hx3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> simp [h3, h4, h5]
  have hIcc : ∀ s ∈ Icc x.lo x.hi, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1, x.lo_pos], by linarith [hs.2, x.hi_lt_one]⟩
  have hpt : ∀ s ∈ Icc x.lo x.hi, ∀ q ∈ unitSquare, x.square q = D.strand x.r s →
      ∃ u ∈ Icc (0 : ℝ) 1, q = chord x₀ x₁ u := by
    intro s hs q hq e
    rw [hx1] at e
    obtain ⟨u, hu, rfl⟩ := h.meets _ (hmemfig x.r (hIcc s hs) 0) q hq e.symm
    exact ⟨u, hu, rfl⟩
  have hchord : x.IsChord := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hbot, htop, hx1]
      exact hx2
    · intro s hs q hq e
      obtain ⟨u, hu, rfl⟩ := hpt s hs q hq e
      rw [hx1] at e ⊢
      have key : ∀ c : ℝ, 0 < det3 (fderiv ℝ κ (chord x₀ x₁ u) (1, 0))
          (fderiv ℝ κ (chord x₀ x₁ u) (0, 1)) (D.framing x.r s) +
          c * det3 (fderiv ℝ κ (chord x₀ x₁ u) (1, 0)) (fderiv ℝ κ (chord x₀ x₁ u) (0, 1))
            (deriv (D.strand x.r) s) := by
        intro c
        have := h.front _ (hmemfig x.r (hIcc s hs) c) u hu e.symm
        simpa [det3_add_right, det3_smul_right] using this
      by_contra hG
      have := key (-(det3 (fderiv ℝ κ (chord x₀ x₁ u) (1, 0))
        (fderiv ℝ κ (chord x₀ x₁ u) (0, 1)) (D.framing x.r s) + 1) /
        det3 (fderiv ℝ κ (chord x₀ x₁ u) (1, 0)) (fderiv ℝ κ (chord x₀ x₁ u) (0, 1))
          (deriv (D.strand x.r) s))
      rw [div_mul_cancel₀ _ hG] at this
      linarith
    · intro s hs q hq e
      obtain ⟨u, hu, rfl⟩ := hpt s hs q hq e
      rw [hx1] at e ⊢
      have := h.front _ (hmemfig x.r (hIcc s hs) 0) u hu e.symm
      simpa using this
  refine ⟨x, hx1, hbot, htop, hchord, ?_⟩
  · -- the object of the new coupon
    have hobj : x.obj = if up then X else Xᘁ := by
      -- the parameter of the bottom end of the chord, and the velocity of the ribbon there
      obtain ⟨tb, htb, hpb, a', b', hb', hdb⟩ : ∃ tb ∈ Icc (0 : ℝ) 1,
          D.strand x.r tb = κ (chord x₀ x₁ (level false)) ∧ ∃ a' : ℝ, ∃ b' > 0,
            deriv (D.strand x.r) tb = a' • fderiv ℝ κ (chord x₀ x₁ (level false)) (1, 0) +
              (b' * outward x.up) • fderiv ℝ κ (chord x₀ x₁ (level false)) (0, 1) := by
        have hc0 : chord x₀ x₁ (level false) = (x₀, 0) := by simpa [level] using hθ0
        rw [hc0]
        rcases hx3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
        · refine ⟨x.lo, hIcc _ (left_mem_Icc.2 x.lo_lt_hi.le), ?_, ?_⟩
          · have := x.square_entry
            rw [hx1, h3, h4] at this
            simpa [level] using this.symm
          · have := x.tangent_lo
            rw [hx1, h4] at this
            simpa [level, h3] using this
        · refine ⟨x.hi, hIcc _ (right_mem_Icc.2 x.lo_lt_hi.le), ?_, ?_⟩
          · have := x.square_exit
            rw [hx1, h3, h5] at this
            simpa [level] using this.symm
          · have := x.tangent_hi
            rw [hx1, h5] at this
            simpa [level, h3] using this
      obtain ⟨hX, ⟨a, b, hb, hd⟩, -⟩ := htan false x.r tb htb hpb
      have hcoef := (h.coeff_eq_of_smul_add_eq (h.chord_mem_unitSquare (level_mem_Icc false))
        (hdb.symm.trans hd)).2
      have hdir : (D.graph.dir x.r == x.up) = up := by
        revert hcoef
        cases x.up <;> cases D.graph.dir x.r <;> cases up <;> simp [outward] <;>
          intro hcoef <;> linarith
      show (if (D.graph.dir x.r == x.up) then D.colouring.ribbon x.r
        else (D.colouring.ribbon x.r)ᘁ) = _
      rw [hdir, hX]
    exact hobj

/-- A mark on a chord of a diagram in which no annulus starts on the square. -/
theorem exists_isErasure_of_seam (h : D.HasChord κ x₀ x₁ X up)
    (hseam : ∀ r, D.graph.annular r = true → D.strand r 0 ∉ κ '' unitSquare) :
    ∃ (W : Diagram A B) (c : Fin W.graph.coupons), W.IsErasure c x₀ x₁ D ∧
      unitSquare.domRestrict (W.plaque c) = unitSquare.domRestrict κ ∧
      Arrow.mk (W.colouring.coupon c) = Arrow.mk (𝟙 (if up then X else Xᘁ)) := by
  obtain ⟨x, hx1, hbot, htop, hchord, hobj⟩ := h.exists_cut_of_seam hseam
  have her := x.isErasure_diagram hchord
  rw [hbot, htop] at her
  refine ⟨x.diagram, x.coupon, her, ?_, ?_⟩
  · rw [x.plaque_coupon, hx1]
  · rw [x.arrow_coupon, hobj]

/-- Having a chord of a square depends only on the ribbons on the square, as long as no coupon
meets the square. -/
theorem congr {A' B' : Boundary C} {D' : Diagram A' B'} (h : D.HasChord κ x₀ x₁ X up)
    (hpl : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, κ q ≠ D'.plaque c q')
    (hfig : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ κ '' unitSquare →
      (z ∈ D'.figure.1 ↔ z ∈ D.figure.1)) : D'.HasChord κ x₀ x₁ X up where
  contDiff := h.contDiff
  upward := h.upward
  immersion := h.immersion
  injOn := h.injOn
  mem_openCube := h.mem_openCube
  ne_plaque := hpl
  mem₀ := h.mem₀
  mem₁ := h.mem₁
  meets z hz q hq e := h.meets z ((hfig z ⟨q, hq, e.symm⟩).1 hz) q hq e
  chord_mem q hq := by
    obtain ⟨z, hz, e⟩ := h.chord_mem q hq
    exact ⟨z, (hfig z ⟨_, h.chord_mem_unitSquare hq, e.symm⟩).2 hz, e⟩
  front z hz q hq e :=
    h.front z ((hfig z ⟨_, h.chord_mem_unitSquare hq, e.symm⟩).1 hz) q hq e
  foot z hz top e :=
    h.foot z ((hfig z ⟨_, h.chord_mem_unitSquare (level_mem_Icc top), e.symm⟩).1 hz) top e

/-- Having a chord of a square depends only on the figure of the diagram. -/
theorem of_figure_eq {A' B' : Boundary C} {D' : Diagram A' B'} (h : D.HasChord κ x₀ x₁ X up)
    (hfig : D'.figure = D.figure) : D'.HasChord κ x₀ x₁ X up := by
  refine h.congr (fun q hq c q' hq' e => ?_) fun z _ => by rw [hfig]
  have h1 : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∈
      D.figure.2 := by
    rw [← hfig]
    exact ⟨c, rfl⟩
  obtain ⟨c₀, hc₀⟩ := h1
  have h2 := congrFun (congrArg Prod.fst hc₀) ⟨q', hq'⟩
  exact h.ne_plaque q hq c₀ q' hq' (e.trans h2.symm)

/-- **A mark on a chord.** A diagram that has a chord of a square is a diagram with a mark
erased: the mark has that square, its feet are the ends of the chord, and it is coloured by the
identity of the colour of the ribbon, or of its dual if the ribbon is directed downwards
through the square. -/
theorem exists_isErasure (h : D.HasChord κ x₀ x₁ X up) :
    ∃ (W : Diagram A B) (c : Fin W.graph.coupons), W.IsErasure c x₀ x₁ D ∧
      unitSquare.domRestrict (W.plaque c) = unitSquare.domRestrict κ ∧
      Arrow.mk (W.colouring.coupon c) = Arrow.mk (𝟙 (if up then X else Xᘁ)) := by
  classical
  -- move the starting points of the annuli off the square
  let t : Fin D.graph.ribbons → ℝ := fun r =>
    if hr : D.graph.annular r = true then (h.exists_strand_not_mem hr).choose else 0
  have ht : ∀ r, D.graph.annular r = false → t r = 0 := fun r hr => by
    simp [t, hr]
  have hfig : (D.rotate t ht).figure = D.figure := D.figure_rotate t ht
  obtain ⟨W, c, her, hpl, harr⟩ := (h.of_figure_eq hfig).exists_isErasure_of_seam (by
    intro r hr
    have hr' : D.graph.annular r = true := hr
    show D.strand r (0 + t r) ∉ κ '' unitSquare
    have : t r = (h.exists_strand_not_mem hr').choose := by simp [t, hr']
    rw [zero_add, this]
    exact (h.exists_strand_not_mem hr').choose_spec)
  refine ⟨W, c, ⟨her.mark, ?_, ?_, ?_, ?_⟩, hpl, harr⟩
  · rw [← hfig]
    exact her.coupons
  · rw [← hfig]
    exact her.ribbons
  · rw [← hfig]
    exact her.chord_mem
  · rw [← hfig]
    exact her.front

end HasChord

end Diagram

end RibbonGraphB

end
