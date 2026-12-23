/-
Cuts of a ribbon diagram: the data for inserting a coupon on a ribbon, and the pieces into which
the cut divides the ribbons.
-/
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# Cuts of a ribbon diagram

A cut of a ribbon diagram `D` is a square in the cube that meets `D` in one arc of a ribbon,
which crosses the square from one base to the other. It is the place of a coupon with one ribbon
attached to each base: the ribbon is divided at the arc, and the two ends are attached to the
two bases of the square.

This file holds the data and the pieces of ribbons that the cut leaves. The diagram with the
coupon is assembled in `Canon.Lemmas.RibbonGraph.EvalLaws.InsertCoupon`.

## Main definitions

* `RibbonGraphB.Diagram.Cut`: cuts of a diagram.
* `RibbonGraphB.Diagram.Cut.entry`, `exit`: the points of the bases of the square at which the
  ribbon enters and leaves it.
* `RibbonGraphB.Diagram.Cut.curve`, `frame`: the pieces of the ribbons. The ribbon `x.r` of the
  cut gives two pieces, the one before the arc and the one after it; if it is an annulus they
  are joined where they meet, half way round from the arc.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-! ### Parameters of an annulus outside `[0, 1]` -/

/-- Two parameters of ribbons with the same point: the ribbons are equal, and the parameters
are equal, or differ by an integer on an annulus. Parameters of a ribbon that is not an annulus
are taken in `[0, 1]`. -/
theorem eq_of_strand_eq_strand (D : Diagram A B) {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : D.graph.annular r = false → s ∈ Icc (0 : ℝ) 1)
    (hs' : D.graph.annular r' = false → s' ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s = D.strand r' s') :
    r = r' ∧ (D.graph.annular r = false → s = s') ∧
      (D.graph.annular r = true → ∃ n : ℤ, s' = s + n) := by
  have red : ∀ (ρ : Fin D.graph.ribbons) (σ : ℝ), (D.graph.annular ρ = false → σ ∈ Icc (0 : ℝ) 1) →
      ∃ n : ℤ, σ + n ∈ Icc (0 : ℝ) 1 ∧ D.strand ρ (σ + n) = D.strand ρ σ ∧
        (D.graph.annular ρ = false → n = 0) := by
    intro ρ σ hσ
    cases hρ : D.graph.annular ρ
    · exact ⟨0, by simpa using hσ hρ, by simp, fun _ => rfl⟩
    · obtain ⟨n, hn⟩ := exists_fract_eq σ
      exact ⟨n, ⟨hn.1, hn.2.le⟩, D.strand_add_intCast hρ σ n, fun h => by simp at h⟩
  obtain ⟨n, hn, hn', hn0⟩ := red r s hs
  obtain ⟨m, hm, hm', hm0⟩ := red r' s' hs'
  have h2 := D.strand_injective r r' (s + n) (s' + m) hn hm (by rw [hn', hm', h])
  obtain ⟨hrr, h3⟩ := h2
  subst hrr
  refine ⟨rfl, fun hr => ?_, fun hr => ?_⟩
  · rcases h3 with h3 | ⟨h3, -⟩
    · rw [hn0 hr, hm0 hr] at h3
      simpa using h3
    · rw [hr] at h3
      exact absurd h3 (by simp)
  · rcases h3 with h3 | ⟨-, h3⟩
    · exact ⟨n - m, by push_cast; linarith⟩
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h4 | h4
      · exact ⟨n - m - 1, by push_cast; linarith⟩
      · exact ⟨n - m + 1, by push_cast; linarith⟩

/-- The velocity and the framing vector of a ribbon are linearly independent, also at the
parameters of an annulus outside `[0, 1]`. -/
theorem framing_independent' (D : Diagram A B) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : D.graph.annular r = false → s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (D.strand r) s, D.framing r s] := by
  cases hr : D.graph.annular r
  · exact D.framing_independent r s (hs hr)
  · obtain ⟨n, hn⟩ := exists_fract_eq s
    have := D.framing_independent r (s + n) ⟨hn.1, hn.2.le⟩
    rwa [D.deriv_strand_add_intCast hr, D.framing_add_intCast hr] at this

/-- An annulus lies in the open cube. -/
theorem strand_mem_openCube_of_annular (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) : D.strand r s ∈ openCube := by
  obtain ⟨n, hn⟩ := exists_fract_eq s
  have := D.strand_mem_openCube r (s + n) ⟨hn.1, hn.2.le⟩ fun e he => by
    have := he.1
    rw [hr] at this
    exact absurd this (by simp)
  rwa [D.strand_add_intCast hr] at this

/-- An annulus does not meet the coupons. -/
theorem strand_ne_plaque_of_annular (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) (c : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : D.strand r s ≠ D.plaque c q := by
  intro h
  obtain ⟨n, hn⟩ := exists_fract_eq s
  rw [← D.strand_add_intCast hr s n] at h
  obtain ⟨e, top, hmem, -, -⟩ := D.strand_plaque r c (s + n) q ⟨hn.1, hn.2.le⟩ hq h
  exact D.graph.annular_not_leg r e c top hr hmem

/-! ### Cuts -/

/-- A cut of the ribbon diagram `D`: a square in the cube that meets the diagram in one arc of
a ribbon, which crosses the square from one base to the other.

The square is the restriction to the unit square of the smooth map `square`, an injective
immersion along which the height grows from the bottom base to the top base, as for the square
of a coupon; it lies in the open cube and does not meet the coupons of `D`. It meets the ribbons
of `D` exactly in the arc of the ribbon `r` with parameters in `[lo, hi]`, where
`0 < lo < hi < 1`. The arc enters the square at the point `xin` of one base and leaves it at the
point `xout` of the other base: it leads from the bottom base to the top base if `up = true`,
and from the top base to the bottom base otherwise. At its two ends the ribbon is tangent to the
square and crosses the base, and its framing is on the front side of the square. -/
structure Cut (D : Diagram A B) where
  /-- The ribbon that is cut. -/
  r : Fin D.graph.ribbons
  /-- The parameter at which the ribbon enters the square. -/
  lo : ℝ
  /-- The parameter at which the ribbon leaves the square. -/
  hi : ℝ
  /-- Whether the ribbon crosses the square from the bottom base to the top base. -/
  up : Bool
  /-- The square. -/
  square : ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The first coordinate of the point of a base at which the ribbon enters the square. -/
  xin : ℝ
  /-- The first coordinate of the point of a base at which the ribbon leaves the square. -/
  xout : ℝ
  lo_pos : 0 < lo
  lo_lt_hi : lo < hi
  hi_lt_one : hi < 1
  square_contDiff : ContDiff ℝ ∞ square
  square_upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ square q (0, 1)).2.2
  square_immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ square q)
  square_injOn : InjOn square unitSquare
  square_mem_openCube : ∀ q ∈ unitSquare, square q ∈ openCube
  square_ne_plaque : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, square q ≠ D.plaque c q'
  xin_mem : xin ∈ Ioo (0 : ℝ) 1
  xout_mem : xout ∈ Ioo (0 : ℝ) 1
  square_entry : square (xin, level (!up)) = D.strand r lo
  square_exit : square (xout, level up) = D.strand r hi
  arc_subset : ∀ t ∈ Icc lo hi, D.strand r t ∈ square '' unitSquare
  meets : ∀ q ∈ unitSquare, ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s = square q →
    r' = r ∧ s ∈ Icc lo hi
  tangent_lo : ∃ a : ℝ, ∃ b > 0, deriv (D.strand r) lo =
    a • fderiv ℝ square (xin, level (!up)) (1, 0) +
      (b * outward up) • fderiv ℝ square (xin, level (!up)) (0, 1)
  tangent_hi : ∃ a : ℝ, ∃ b > 0, deriv (D.strand r) hi =
    a • fderiv ℝ square (xout, level up) (1, 0) +
      (b * outward up) • fderiv ℝ square (xout, level up) (0, 1)
  front_lo : 0 < det3 (fderiv ℝ square (xin, level (!up)) (1, 0))
    (fderiv ℝ square (xin, level (!up)) (0, 1)) (D.framing r lo)
  front_hi : 0 < det3 (fderiv ℝ square (xout, level up) (1, 0))
    (fderiv ℝ square (xout, level up) (0, 1)) (D.framing r hi)

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- The point of the unit square at which the ribbon enters the square of a cut. -/
def entry : ℝ × ℝ := (x.xin, level (!x.up))

/-- The point of the unit square at which the ribbon leaves the square of a cut. -/
def exit : ℝ × ℝ := (x.xout, level x.up)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem level_mem_Icc (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

theorem entry_mem : x.entry ∈ unitSquare :=
  ⟨⟨x.xin_mem.1.le, x.xin_mem.2.le⟩, level_mem_Icc _⟩

theorem exit_mem : x.exit ∈ unitSquare :=
  ⟨⟨x.xout_mem.1.le, x.xout_mem.2.le⟩, level_mem_Icc _⟩

/-- The pieces of ribbons left by a cut: one for every ribbon, which for the ribbon of the cut
is the piece before the arc, and one more, the piece after the arc. -/
abbrev Piece (D : Diagram A B) : Type := Fin D.graph.ribbons ⊕ Unit

/-- The coupons after a cut: those of the diagram and the new one, `none`. -/
abbrev Coupon (D : Diagram A B) : Type := Option (Fin D.graph.coupons)

/-- The parameter at which the piece before the arc starts: the base of the ribbon, or for an
annulus the parameter half way round from the arc, one turn earlier. -/
def base : ℝ :=
  if D.graph.annular x.r = true then (x.hi + x.lo - 1) / 2 else 0

/-- The parameter at which the piece after the arc ends: the top base of the ribbon, or for an
annulus the parameter half way round from the arc. -/
def apex : ℝ :=
  if D.graph.annular x.r = true then (x.hi + x.lo + 1) / 2 else 1

/-- The ribbon of which a piece is a part. -/
def rib : Piece D → Fin D.graph.ribbons
  | Sum.inl r' => r'
  | Sum.inr _ => x.r

/-- The parameter of the ribbon at which a piece starts. -/
def start : Piece D → ℝ
  | Sum.inl r' => if r' = x.r then x.base else 0
  | Sum.inr _ => x.hi

/-- The length of a piece in the parameter of its ribbon. -/
def speed : Piece D → ℝ
  | Sum.inl r' => if r' = x.r then x.lo - x.base else 1
  | Sum.inr _ => x.apex - x.hi

/-- The parameter of the ribbon at the parameter `u` of a piece. -/
def param (p : Piece D) (u : ℝ) : ℝ :=
  x.start p + u * x.speed p

/-- The core curve of a piece. -/
def curve (p : Piece D) (u : ℝ) : ℝ × ℝ × ℝ :=
  D.strand (x.rib p) (x.param p u)

/-- The framing of a piece. -/
def frame (p : Piece D) (u : ℝ) : ℝ × ℝ × ℝ :=
  D.framing (x.rib p) (x.param p u)

/-- The direction of a piece. -/
def dir (p : Piece D) : Bool :=
  D.graph.dir (x.rib p)

/-- The colour of a piece. -/
def col (p : Piece D) : C :=
  D.colouring.ribbon (x.rib p)

/-- The piece before the arc. -/
abbrev fore : Piece D := Sum.inl x.r

/-- The piece after the arc. -/
abbrev aft (_ : D.Cut) : Piece D := Sum.inr ()

theorem start_inl (r' : Fin D.graph.ribbons) :
    x.start (Sum.inl r') = if r' = x.r then x.base else 0 := rfl

theorem start_inr (u : Unit) : x.start (Sum.inr u) = x.hi := rfl

theorem speed_inl (r' : Fin D.graph.ribbons) :
    x.speed (Sum.inl r') = if r' = x.r then x.lo - x.base else 1 := rfl

theorem speed_inr (u : Unit) : x.speed (Sum.inr u) = x.apex - x.hi := rfl

theorem base_lt_lo : x.base < x.lo := by
  unfold base
  split_ifs
  · linarith [x.hi_lt_one, x.lo_pos]
  · exact x.lo_pos

theorem hi_lt_apex : x.hi < x.apex := by
  unfold apex
  split_ifs
  · linarith [x.lo_pos, x.hi_lt_one]
  · exact x.hi_lt_one

theorem speed_pos (p : Piece D) : 0 < x.speed p := by
  rcases p with r' | _
  · rw [speed_inl]
    split_ifs
    · linarith [x.base_lt_lo]
    · exact one_pos
  · rw [speed_inr]
    linarith [x.hi_lt_apex]

theorem base_of_annular (h : D.graph.annular x.r = true) : x.base = (x.hi + x.lo - 1) / 2 := by
  simp [base, h]

theorem apex_of_annular (h : D.graph.annular x.r = true) : x.apex = (x.hi + x.lo + 1) / 2 := by
  simp [apex, h]

theorem base_of_not_annular (h : D.graph.annular x.r = false) : x.base = 0 := by
  simp [base, h]

theorem apex_of_not_annular (h : D.graph.annular x.r = false) : x.apex = 1 := by
  simp [apex, h]

theorem apex_eq_base_add_one (h : D.graph.annular x.r = true) : x.apex = x.base + 1 := by
  rw [x.apex_of_annular h, x.base_of_annular h]
  ring

@[simp] theorem rib_inl (r' : Fin D.graph.ribbons) : x.rib (Sum.inl r') = r' := rfl

@[simp] theorem rib_inr (u : Unit) : x.rib (Sum.inr u) = x.r := rfl

theorem param_inl_of_ne {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (u : ℝ) :
    x.param (Sum.inl r') u = u := by
  simp [param, start_inl, speed_inl, h]

theorem param_fore (u : ℝ) : x.param x.fore u = x.base + u * (x.lo - x.base) := by
  simp [param, start_inl, speed_inl]

theorem param_aft (u : ℝ) : x.param x.aft u = x.hi + u * (x.apex - x.hi) := by
  simp [param, start_inr, speed_inr]

theorem param_fore_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    x.param x.fore u ∈ Icc x.base x.lo := by
  rw [param_fore]
  have := x.base_lt_lo
  constructor
  · nlinarith [hu.1]
  · nlinarith [hu.2]

theorem param_aft_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    x.param x.aft u ∈ Icc x.hi x.apex := by
  rw [param_aft]
  have := x.hi_lt_apex
  constructor
  · nlinarith [hu.1]
  · nlinarith [hu.2]

/-- The parameters of a piece of a ribbon that is not an annulus lie in `[0, 1]`. -/
theorem param_mem (p : Piece D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : D.graph.annular (x.rib p) = false) : x.param p u ∈ Icc (0 : ℝ) 1 := by
  rcases p with r' | _
  · by_cases hr : r' = x.r
    · subst hr
      have h1 := x.param_fore_mem hu
      rw [x.base_of_not_annular h] at h1
      exact ⟨h1.1, h1.2.trans (x.lo_lt_hi.le.trans x.hi_lt_one.le)⟩
    · rwa [x.param_inl_of_ne hr]
  · have h1 := x.param_aft_mem hu
    rw [x.apex_of_not_annular h] at h1
    exact ⟨x.lo_pos.le.trans (x.lo_lt_hi.le.trans h1.1), h1.2⟩

theorem param_injective (p : Piece D) : Function.Injective (x.param p) := by
  intro u u' h
  unfold param at h
  have := x.speed_pos p
  have h2 : (u - u') * x.speed p = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

theorem contDiff_param (p : Piece D) : ContDiff ℝ ∞ (x.param p) := by
  unfold param
  fun_prop

theorem hasDerivAt_param (p : Piece D) (u : ℝ) : HasDerivAt (x.param p) (x.speed p) u := by
  unfold param
  simpa using ((hasDerivAt_id u).mul_const (x.speed p)).const_add (x.start p)

theorem curve_contDiff (p : Piece D) : ContDiff ℝ ∞ (x.curve p) :=
  (D.strand_contDiff _).comp (x.contDiff_param p)

theorem frame_contDiff (p : Piece D) : ContDiff ℝ ∞ (x.frame p) :=
  (D.framing_contDiff _).comp (x.contDiff_param p)

theorem deriv_curve (p : Piece D) (u : ℝ) :
    deriv (x.curve p) u = x.speed p • deriv (D.strand (x.rib p)) (x.param p u) := by
  have h1 : HasDerivAt (D.strand (x.rib p)) (deriv (D.strand (x.rib p)) (x.param p u))
      (x.param p u) := (((D.strand_contDiff _).differentiable (by simp)) _).hasDerivAt
  exact (h1.scomp u (x.hasDerivAt_param p u)).deriv

theorem independent (p : Piece D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (x.curve p) u, x.frame p u] := by
  rw [x.deriv_curve]
  exact Diagram.Reparam.linearIndependent_smul_left
    (D.framing_independent' fun h => x.param_mem p hu h) (x.speed_pos p).ne'

/-! ### The ends of the pieces -/

/-- A piece that starts or ends where its ribbon does is attached to a coupon as the ribbon
is. -/
theorem isLegAt_curve {p : Piece D} {e : Bool} (hp : x.param p (level e) = level e)
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {top : Bool} {x₀ : ℝ}
    (h : IsLegAt (D.strand (x.rib p)) (D.framing (x.rib p)) κ e top x₀) :
    IsLegAt (x.curve p) (x.frame p) κ e top x₀ := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by rw [curve, hp, h1], ⟨x.speed p * a, x.speed p * b, mul_pos (x.speed_pos p) hb, ?_⟩,
    by rw [frame, hp]; exact h3⟩
  rw [x.deriv_curve, hp, smul_comm, h2, smul_add, smul_smul, smul_smul, mul_assoc]

/-- A piece that starts or ends where its ribbon does ends vertically as the ribbon does. -/
theorem isVerticalEnd_curve {p : Piece D} {e : Bool} (hp : x.param p (level e) = level e)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, x.param p u ∈ Icc (0 : ℝ) 1) {top : Bool} {p₀ v : ℝ × ℝ}
    (h : IsVerticalEnd (D.strand (x.rib p)) (D.framing (x.rib p)) e top p₀ v) :
    IsVerticalEnd (x.curve p) (x.frame p) e top p₀ v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [curve, hp, h1], by rw [frame, hp, h2], ?_⟩
  have ht : Tendsto (x.param p) (𝓝[Icc (0 : ℝ) 1] (level e)) (𝓝[Icc (0 : ℝ) 1] (level e)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := ((x.contDiff_param p).continuous.continuousAt (x := level e)).tendsto
      rw [hp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using hmem u hu
  filter_upwards [ht.eventually h3] with u hu
  simp only [curve, frame, hp]
  exact hu

/-! ### The matching of the pieces -/

/-- The joined bases of the pieces: the two bases of an annulus other than the ribbon of the
cut, and, if the ribbon of the cut is an annulus, the start of the piece before the arc and the
end of the piece after it. -/
def mate : Piece D × Bool → Piece D × Bool
  | (Sum.inl r', e) =>
    if r' = x.r then
      if D.graph.annular x.r = true ∧ e = false then (Sum.inr (), true) else (Sum.inl r', e)
    else if D.graph.annular r' = true then (Sum.inl r', !e) else (Sum.inl r', e)
  | (Sum.inr _, e) =>
    if D.graph.annular x.r = true ∧ e = true then (Sum.inl x.r, false) else (Sum.inr (), e)

theorem mate_inl_of_ne {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (e : Bool) :
    x.mate (Sum.inl r', e) =
      if D.graph.annular r' = true then (Sum.inl r', !e) else (Sum.inl r', e) := by
  simp [mate, h]

theorem mate_fore_true : x.mate (x.fore, true) = (x.fore, true) := by
  simp [mate]

theorem mate_fore_false : x.mate (x.fore, false) =
    if D.graph.annular x.r = true then (x.aft, true) else (x.fore, false) := by
  simp [mate]

theorem mate_aft_false : x.mate (x.aft, false) = (x.aft, false) := by
  simp [mate]

theorem mate_aft_true : x.mate (x.aft, true) =
    if D.graph.annular x.r = true then (x.fore, false) else (x.aft, true) := by
  simp [mate]

theorem mate_mate (z : Piece D × Bool) : x.mate (x.mate z) = z := by
  obtain ⟨r' | u, e⟩ := z
  · by_cases hr : r' = x.r
    · subst hr
      cases e
      · rw [mate_fore_false]
        split_ifs with ha
        · rw [mate_aft_true, if_pos ha]
        · rw [mate_fore_false, if_neg ha]
      · rw [mate_fore_true, mate_fore_true]
    · rw [x.mate_inl_of_ne hr]
      split_ifs with ha
      · rw [x.mate_inl_of_ne hr, if_pos ha, Bool.not_not]
      · rw [x.mate_inl_of_ne hr, if_neg ha]
  · cases e
    · rw [mate_aft_false, mate_aft_false]
    · rw [mate_aft_true]
      split_ifs with ha
      · rw [mate_fore_false, if_pos ha]
      · rw [mate_aft_true, if_neg ha]

/-- The matching of the pieces of ribbons left by a cut. -/
def matching : Matching (Piece D) where
  mate := x.mate
  mate_mate := x.mate_mate

theorem mate_col (z : Piece D × Bool) : x.col (x.mate z).1 = x.col z.1 := by
  obtain ⟨r' | u, e⟩ := z
  · by_cases hr : r' = x.r
    · subst hr
      cases e
      · rw [mate_fore_false]
        split_ifs <;> rfl
      · rw [mate_fore_true]
    · rw [x.mate_inl_of_ne hr]
      split_ifs <;> rfl
  · cases e
    · rw [mate_aft_false]
    · rw [mate_aft_true]
      split_ifs <;> rfl

theorem mate_dir (z : Piece D × Bool) (hz : x.mate z ≠ z) :
    (x.dir (x.mate z).1 == !(x.mate z).2) = (x.dir z.1 == z.2) := by
  obtain ⟨r' | u, e⟩ := z
  · by_cases hr : r' = x.r
    · subst hr
      cases e
      · rw [mate_fore_false] at hz ⊢
        split_ifs with ha
        · rfl
        · rw [if_neg ha] at hz
          exact absurd rfl hz
      · rw [mate_fore_true] at hz
        exact absurd rfl hz
    · rw [x.mate_inl_of_ne hr] at hz ⊢
      split_ifs with ha
      · simp
      · rw [if_neg ha] at hz
        exact absurd rfl hz
  · cases e
    · rw [mate_aft_false] at hz
      exact absurd rfl hz
    · rw [mate_aft_true] at hz ⊢
      split_ifs with ha
      · rfl
      · rw [if_neg ha] at hz
        exact absurd rfl hz

/-- Joined bases fit together at every parameter: the pieces are parts of one periodic curve,
run at the same speed, so that beyond a joined base a piece is continued by the piece that is
joined to it. -/
theorem trav_one_add {E : Type*} (g : Fin D.graph.ribbons → ℝ → E)
    (hg : ∀ r', D.graph.annular r' = true → Function.Periodic (g r') 1) (z : Piece D × Bool)
    (hz : x.matching.mate (Chain.turn z) ≠ Chain.turn z) (t : ℝ) :
    trav (fun p u => g (x.rib p) (x.param p u)) z (1 + t) =
      trav (fun p u => g (x.rib p) (x.param p u)) (x.matching.mate (Chain.turn z)) t := by
  obtain ⟨r' | u, e⟩ := z
  · by_cases hr : r' = x.r
    · subst hr
      cases e
      · -- the end of the piece before the arc is attached to the new coupon
        exact absurd x.mate_fore_true hz
      · have hm : x.mate (x.fore, false) ≠ (x.fore, false) := hz
        rw [mate_fore_false] at hm
        by_cases ha : D.graph.annular x.r = true
        · have hm' : x.matching.mate (Chain.turn (x.fore, true)) = (x.aft, true) := by
            show x.mate (x.fore, false) = _
            rw [mate_fore_false, if_pos ha]
          rw [hm']
          simp only [trav, if_true, rib_inl, rib_inr, param_fore, param_aft]
          have h1 : x.hi + (1 - t) * (x.apex - x.hi) =
              x.base + (1 - (1 + t)) * (x.lo - x.base) + 1 := by
            rw [x.apex_of_annular ha, x.base_of_annular ha]
            ring
          rw [h1, hg _ ha]
        · rw [if_neg ha] at hm
          exact absurd rfl hm
    · have hm : x.mate (Sum.inl r', !e) ≠ (Sum.inl r', !e) := hz
      rw [x.mate_inl_of_ne hr] at hm
      by_cases ha : D.graph.annular r' = true
      · have hm' : x.matching.mate (Chain.turn (Sum.inl r', e)) = (Sum.inl r', e) := by
          show x.mate (Sum.inl r', !e) = _
          rw [x.mate_inl_of_ne hr, if_pos ha, Bool.not_not]
        rw [hm']
        simp only [trav, rib_inl, x.param_inl_of_ne hr]
        cases e
        · simp only [Bool.false_eq_true, if_false]
          rw [add_comm]
          exact hg _ ha t
        · simp only [if_true]
          have h1 : 1 - t = 1 - (1 + t) + 1 := by ring
          rw [h1, hg _ ha]
      · rw [if_neg ha] at hm
        exact absurd rfl hm
  · cases e
    · have hm : x.mate (x.aft, true) ≠ (x.aft, true) := hz
      rw [mate_aft_true] at hm
      by_cases ha : D.graph.annular x.r = true
      · have hm' : x.matching.mate (Chain.turn (Sum.inr u, false)) = (x.fore, false) := by
          show x.mate (x.aft, true) = _
          rw [mate_aft_true, if_pos ha]
        rw [hm']
        simp only [trav, Bool.false_eq_true, if_false, rib_inl, rib_inr, param_fore]
        have h1 : x.param (Sum.inr u) (1 + t) = x.base + t * (x.lo - x.base) + 1 := by
          show x.param x.aft (1 + t) = _
          rw [param_aft, x.apex_of_annular ha, x.base_of_annular ha]
          ring
        rw [h1, hg _ ha]
      · rw [if_neg ha] at hm
        exact absurd rfl hm
    · exact absurd x.mate_aft_false hz

/-- Joined bases fit together: the pieces are parts of one periodic curve, run at the same
speed. -/
theorem fits {E : Type*} (g : Fin D.graph.ribbons → ℝ → E)
    (hg : ∀ r', D.graph.annular r' = true → Function.Periodic (g r') 1) :
    x.matching.Fits fun p u => g (x.rib p) (x.param p u) :=
  fun z hz => Filter.Eventually.of_forall (x.trav_one_add g hg z hz)

theorem fits_curve : x.matching.Fits x.curve :=
  x.fits D.strand fun r' h => (D.annular_periodic r' h).1

theorem fits_frame : x.matching.Fits x.frame :=
  x.fits D.framing fun r' h => (D.annular_periodic r' h).2

/-! ### Points on two pieces -/

theorem eq_zero_of_param_fore {u : ℝ} (h : x.param x.fore u = x.base) : u = 0 := by
  rw [param_fore] at h
  have := x.base_lt_lo
  have h2 : u * (x.lo - x.base) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · linarith

theorem eq_one_of_param_fore {u : ℝ} (h : x.param x.fore u = x.lo) : u = 1 := by
  rw [param_fore] at h
  have := x.base_lt_lo
  have h2 : (u - 1) * (x.lo - x.base) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

theorem eq_zero_of_param_aft {u : ℝ} (h : x.param x.aft u = x.hi) : u = 0 := by
  rw [param_aft] at h
  have := x.hi_lt_apex
  have h2 : u * (x.apex - x.hi) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · linarith

theorem eq_one_of_param_aft {u : ℝ} (h : x.param x.aft u = x.apex) : u = 1 := by
  rw [param_aft] at h
  have := x.hi_lt_apex
  have h2 : (u - 1) * (x.apex - x.hi) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-- Two pieces meet only where they are joined. -/
theorem curve_injective (p p' : Piece D) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : x.curve p s = x.curve p' s') :
    (p = p' ∧ s = s') ∨ ∃ e e', s = level e ∧ s' = level e' ∧ x.mate (p, e) = (p', e') ∧
      (p, e) ≠ (p', e') := by
  obtain ⟨hrib, hna, han⟩ := D.eq_of_strand_eq_strand (fun h' => x.param_mem p hs h')
    (fun h' => x.param_mem p' hs' h') h
  have int_zero : ∀ n : ℤ, (-1 : ℝ) < n → (n : ℝ) < 1 → n = 0 := by
    intro n h1 h2
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  rcases p with r₁ | u₁ <;> rcases p' with r₂ | u₂
  · simp only [rib_inl] at hrib hna han
    subst hrib
    by_cases hr : r₁ = x.r
    · subst hr
      refine Or.inl ⟨rfl, x.param_injective x.fore ?_⟩
      cases ha : D.graph.annular x.r
      · exact hna ha
      · obtain ⟨n, hn⟩ := han ha
        have h1 := x.param_fore_mem hs
        have h2 := x.param_fore_mem hs'
        have hb := x.base_of_annular ha
        have hn0 : n = 0 := int_zero n (by linarith [h1.2, h2.1, x.lo_lt_hi])
          (by linarith [h1.1, h2.2, x.lo_lt_hi])
        rw [hn0] at hn
        simpa using hn.symm
    · rw [x.param_inl_of_ne hr, x.param_inl_of_ne hr] at hna han
      cases ha : D.graph.annular r₁
      · exact Or.inl ⟨rfl, hna ha⟩
      · obtain ⟨n, hn⟩ := han ha
        have hn1 : (-1 : ℤ) ≤ n := by
          have : (-1 : ℝ) ≤ n := by linarith [hs.2, hs'.1]
          exact_mod_cast this
        have hn2 : n ≤ 1 := by
          have : (n : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
          exact_mod_cast this
        have hn3 : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        rcases hn3 with rfl | rfl | rfl
        · refine Or.inr ⟨true, false, ?_, ?_, ?_, ?_⟩
          · push_cast at hn
            simp only [level, if_true]
            linarith [hs.2, hs'.1]
          · push_cast at hn
            simp only [level, Bool.false_eq_true, if_false]
            linarith [hs.2, hs'.1]
          · rw [x.mate_inl_of_ne hr, if_pos ha]
            rfl
          · simp
        · exact Or.inl ⟨rfl, by simpa using hn.symm⟩
        · refine Or.inr ⟨false, true, ?_, ?_, ?_, ?_⟩
          · push_cast at hn
            simp only [level, Bool.false_eq_true, if_false]
            linarith [hs.1, hs'.2]
          · push_cast at hn
            simp only [level, if_true]
            linarith [hs.1, hs'.2]
          · rw [x.mate_inl_of_ne hr, if_pos ha]
            rfl
          · simp
  · simp only [rib_inl, rib_inr] at hrib hna han
    subst hrib
    have h1 := x.param_fore_mem hs
    have h2 := x.param_aft_mem (u := s') hs'
    cases ha : D.graph.annular x.r
    · have h3 : x.param x.fore s = x.param x.aft s' := hna ha
      linarith [h1.2, h2.1, x.lo_lt_hi]
    · obtain ⟨n, hn⟩ := han ha
      have hn' : x.param x.aft s' = x.param x.fore s + n := hn
      have hab := x.apex_eq_base_add_one ha
      have hn1 : n = 1 := by
        have h3 : (0 : ℝ) < n := by linarith [h1.2, h2.1, x.lo_lt_hi]
        have h4 : (n : ℝ) ≤ 1 := by linarith [h1.1, h2.2]
        have h3' : (0 : ℤ) < n := by exact_mod_cast h3
        have h4' : n ≤ 1 := by exact_mod_cast h4
        omega
      rw [hn1] at hn'
      push_cast at hn'
      have e1 : s = 0 := x.eq_zero_of_param_fore (by linarith [h1.1, h2.2])
      have e2 : s' = 1 := x.eq_one_of_param_aft (by linarith [h1.1, h2.2])
      refine Or.inr ⟨false, true, by simp [level, e1], by simp [level, e2], ?_, by simp⟩
      rw [mate_fore_false, if_pos ha]
  · simp only [rib_inl, rib_inr] at hrib hna han
    subst hrib
    have h1 := x.param_aft_mem (u := s) hs
    have h2 := x.param_fore_mem hs'
    cases ha : D.graph.annular (x.rib (Sum.inr u₁))
    · have h3 : x.param x.aft s = x.param x.fore s' := hna ha
      linarith [h1.1, h2.2, x.lo_lt_hi]
    · obtain ⟨n, hn⟩ := han ha
      have hn' : x.param x.fore s' = x.param x.aft s + n := hn
      have hab := x.apex_eq_base_add_one ha
      have hn1 : n = -1 := by
        have h3 : (n : ℝ) < 0 := by linarith [h1.1, h2.2, x.lo_lt_hi]
        have h4 : (-1 : ℝ) ≤ n := by linarith [h1.2, h2.1]
        have h3' : n < 0 := by exact_mod_cast h3
        have h4' : (-1 : ℤ) ≤ n := by exact_mod_cast h4
        omega
      rw [hn1] at hn'
      push_cast at hn'
      have e1 : s = 1 := x.eq_one_of_param_aft (by linarith [h1.2, h2.1])
      have e2 : s' = 0 := x.eq_zero_of_param_fore (by linarith [h1.2, h2.1])
      refine Or.inr ⟨true, false, by simp [level, e1], by simp [level, e2], ?_, by simp⟩
      have h5 : x.mate (Sum.inr u₁, true) = x.mate (x.aft, true) := rfl
      have ha' : D.graph.annular x.r = true := ha
      rw [h5, mate_aft_true, if_pos ha']
  · refine Or.inl ⟨rfl, x.param_injective x.aft ?_⟩
    have h1 := x.param_aft_mem (u := s) hs
    have h2 := x.param_aft_mem (u := s') hs'
    cases ha : D.graph.annular x.r
    · exact hna ha
    · obtain ⟨n, hn⟩ := han ha
      have hn' : x.param x.aft s' = x.param x.aft s + n := hn
      have hb := x.apex_of_annular ha
      have hn0 : n = 0 := int_zero n (by linarith [h1.2, h2.1, x.lo_lt_hi])
        (by linarith [h1.1, h2.2, x.lo_lt_hi])
      rw [hn0] at hn'
      simpa using hn'.symm

/-- A piece meets the square of the cut only at the two ends of the arc: the end of the piece
before the arc and the start of the piece after it. -/
theorem curve_eq_square {p : Piece D} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (h : x.curve p u = x.square q) :
    (p = x.fore ∧ u = 1 ∧ q = x.entry) ∨ (p = x.aft ∧ u = 0 ∧ q = x.exit) := by
  -- the parameter, up to an integer, lies on the arc
  have key : x.rib p = x.r ∧ ∃ n : ℤ, x.param p u + n ∈ Icc x.lo x.hi ∧
      (D.graph.annular x.r = false → n = 0) := by
    cases ha : D.graph.annular (x.rib p)
    · have h1 := x.meets q hq (x.rib p) (x.param p u) (x.param_mem p hu ha) h
      exact ⟨h1.1, 0, by simpa using h1.2, fun _ => rfl⟩
    · obtain ⟨n, hn⟩ := exists_fract_eq (x.param p u)
      have h1 := x.meets q hq (x.rib p) (x.param p u + n) ⟨hn.1, hn.2.le⟩
        (by rw [D.strand_add_intCast ha]; exact h)
      refine ⟨h1.1, n, h1.2, fun h2 => ?_⟩
      rw [h1.1] at ha
      rw [ha] at h2
      exact absurd h2 (by simp)
  obtain ⟨hrib, n, hn, hn0⟩ := key
  rcases p with r' | u'
  · simp only [rib_inl] at hrib
    subst hrib
    have h1 := x.param_fore_mem hu
    have hn0' : n = 0 := by
      cases ha : D.graph.annular x.r
      · exact hn0 ha
      · have hab := x.apex_eq_base_add_one ha
        have h3 : (-1 : ℝ) < n := by linarith [hn.1, h1.2]
        have h4 : (n : ℝ) < 1 := by linarith [hn.2, h1.1, x.hi_lt_apex]
        have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
        have h4' : n < 1 := by exact_mod_cast h4
        omega
    rw [hn0'] at hn
    simp only [Int.cast_zero, add_zero] at hn
    have hlo : x.param x.fore u = x.lo := le_antisymm h1.2 hn.1
    have hu1 : u = 1 := x.eq_one_of_param_fore hlo
    refine Or.inl ⟨rfl, hu1, x.square_injOn hq x.entry_mem ?_⟩
    rw [← h, entry, x.square_entry, curve, hlo]
    rfl
  · have h1 := x.param_aft_mem (u := u) hu
    have hn' : x.param x.aft u + n ∈ Icc x.lo x.hi := hn
    have hn0' : n = 0 := by
      cases ha : D.graph.annular x.r
      · exact hn0 ha
      · have hab := x.apex_eq_base_add_one ha
        have h3 : (-1 : ℝ) < n := by linarith [hn'.1, h1.2, x.base_lt_lo]
        have h4 : (n : ℝ) < 1 := by linarith [hn'.2, h1.1]
        have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
        have h4' : n < 1 := by exact_mod_cast h4
        omega
    rw [hn0'] at hn'
    simp only [Int.cast_zero, add_zero] at hn'
    have hhi : x.param x.aft u = x.hi := le_antisymm hn'.2 h1.1
    have hu0 : u = 0 := x.eq_zero_of_param_aft hhi
    refine Or.inr ⟨rfl, hu0, x.square_injOn hq x.exit_mem ?_⟩
    rw [← h, exit, x.square_exit]
    show D.strand x.r (x.param x.aft u) = _
    rw [hhi]

end Cut

end Diagram

end RibbonGraphB

end
