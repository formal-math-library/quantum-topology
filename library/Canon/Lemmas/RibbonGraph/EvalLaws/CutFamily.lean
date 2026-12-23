/-
Smooth families of cuts: the diagrams with a coupon inserted form a smooth family.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark
import Canon.Lemmas.RibbonGraph.MergeFamily

/-!
# Smooth families of cuts

A smooth family of cuts of the diagrams of a smooth family cuts one ribbon at two parameters
that do not depend on the time, along squares that depend smoothly on the time. The diagrams
with a coupon inserted at these cuts then form a smooth family again, on one ribbon graph: the
pieces of ribbons and their joins are the same at all times.

## Main definitions

* `RibbonGraphB.Diagram.Family.Cuts`: smooth families of cuts.
* `RibbonGraphB.Diagram.Family.Cuts.family`: the family of the diagrams with a coupon inserted.

## Main statements

* `RibbonGraphB.Diagram.Family.Cuts.family_diagram`: the diagram of that family at a time is
  the diagram with a coupon inserted at the cut of that time.
* `RibbonGraphB.Diagram.Family.Cuts.numCircles_family_lt`: it has fewer annuli if an annulus
  is cut.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B}

/-- The cut `x`, with the data that it is known to have in place of its own. -/
def copy (x : D.Cut) (r : Fin D.graph.ribbons) (lo hi : ℝ) (up : Bool)
    (square : ℝ × ℝ → ℝ × ℝ × ℝ) (xin xout : ℝ)
    (h : x.r = r ∧ x.lo = lo ∧ x.hi = hi ∧ x.up = up ∧ x.square = square ∧ x.xin = xin ∧
      x.xout = xout) : D.Cut where
  r := r
  lo := lo
  hi := hi
  up := up
  square := square
  xin := xin
  xout := xout
  lo_pos := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.lo_pos
  lo_lt_hi := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.lo_lt_hi
  hi_lt_one := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.hi_lt_one
  square_contDiff := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_contDiff
  square_upward := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_upward
  square_immersion := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_immersion
  square_injOn := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_injOn
  square_mem_openCube := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_mem_openCube
  square_ne_plaque := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_ne_plaque
  xin_mem := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.xin_mem
  xout_mem := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.xout_mem
  square_entry := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_entry
  square_exit := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.square_exit
  arc_subset := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.arc_subset
  meets := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.meets
  tangent_lo := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.tangent_lo
  tangent_hi := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.tangent_hi
  front_lo := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.front_lo
  front_hi := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact x.front_hi

/-- The copy of a cut with the data that it is known to have is the cut itself. -/
theorem copy_eq (x : D.Cut) (r : Fin D.graph.ribbons) (lo hi : ℝ) (up : Bool)
    (square : ℝ × ℝ → ℝ × ℝ × ℝ) (xin xout : ℝ)
    (h : x.r = r ∧ x.lo = lo ∧ x.hi = hi ∧ x.up = up ∧ x.square = square ∧ x.xin = xin ∧
      x.xout = xout) : x.copy r lo hi up square xin xout h = x := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

end Cut

namespace Family

variable {I : Set ℝ}

/-- **A smooth family of cuts** of the diagrams of a smooth family: a ribbon, two parameters
`lo < hi` and two points `xin`, `xout` of the bases of the unit square, none of which depends on
the time, and a map `square` of the time and the point of the plane, smooth on `I × ℝ²`, such
that at every time of `I` the square of that time is the square of a cut of the diagram of that
time, which the ribbon enters at the parameter `lo` and the point `xin` and leaves at the
parameter `hi` and the point `xout`, upwards at all times or downwards at all times. -/
structure Cuts (F : Family A B I) where
  /-- The ribbon that is cut. -/
  r : Fin F.graph.ribbons
  /-- The parameter at which the ribbon enters the squares. -/
  lo : ℝ
  /-- The parameter at which the ribbon leaves the squares. -/
  hi : ℝ
  /-- Whether the ribbon crosses the squares from the bottom base to the top base. -/
  up : Bool
  /-- The squares, as a map of the time and the point of the plane. -/
  square : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The first coordinate of the points at which the ribbon enters the squares. -/
  xin : ℝ
  /-- The first coordinate of the points at which the ribbon leaves the squares. -/
  xout : ℝ
  square_contDiffOn : ContDiffOn ℝ ∞ square (I ×ˢ univ)
  exists_cut : ∀ t (ht : t ∈ I), ∃ x : (F.diagram t ht).Cut, x.r = r ∧ x.lo = lo ∧ x.hi = hi ∧
    x.up = up ∧ x.square = (fun q => square (t, q)) ∧ x.xin = xin ∧ x.xout = xout

namespace Cuts

variable {F : Family A B I} (K : F.Cuts)

/-- The cut of a family of cuts at a time. -/
def cutAt (t : ℝ) (ht : t ∈ I) : (F.diagram t ht).Cut :=
  (K.exists_cut t ht).choose.copy K.r K.lo K.hi K.up (fun q => K.square (t, q)) K.xin K.xout
    (K.exists_cut t ht).choose_spec

/-- The squares of the coupons of the diagrams with a coupon inserted, as maps of the time and
the point of the plane. -/
def plaque : Option (Fin F.graph.coupons) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | some c => F.plaque c
  | none => K.square

variable {t₁ : ℝ} (ht₁ : t₁ ∈ I)

/-- The pieces of ribbons and the coupons left by the cut at the time `t`, as an assembly whose
pieces, joins and colours are literally those of the cut at the time `t₁`. -/
def assembly (t : ℝ) (ht : t ∈ I) :
    Assembly A B (Cut.Piece (F.diagram t₁ ht₁)) (Cut.Coupon (F.diagram t₁ ht₁)) :=
  Assembly.copy (K.cutAt t ht).assembly (K.cutAt t₁ ht₁).matching (K.cutAt t₁ ht₁).dir
    (K.cutAt t₁ ht₁).col (K.cutAt t₁ ht₁).legs (K.cutAt t₁ ht₁).arrow
    (fun p u => F.strand ((K.cutAt t₁ ht₁).rib p) (t, (K.cutAt t₁ ht₁).param p u))
    (fun p u => F.framing ((K.cutAt t₁ ht₁).rib p) (t, (K.cutAt t₁ ht₁).param p u))
    (fun c q => K.plaque c (t, q)) (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Matching.eq_of_mate_eq (funext fun z => ?_)
        rcases z with ⟨r' | u, e⟩ <;> rfl
      · funext p
        rcases p with r' | u <;> rfl
      · funext p
        rcases p with r' | u <;> rfl
      · funext c top
        rcases c with _ | c <;> rfl
      · funext c
        rcases c with _ | c <;> rfl
      · funext p u
        rcases p with r' | u' <;> rfl
      · funext p u
        rcases p with r' | u' <;> rfl
      · funext c
        rcases c with _ | c <;> rfl)

/-- The assembly of a family of cuts at the time `t` is the assembly of its cut at the time `t`. -/
theorem assembly_eq (t : ℝ) (ht : t ∈ I) : K.assembly ht₁ t ht = (K.cutAt t ht).assembly :=
  Assembly.copy_eq _ _ _ _ _ _ _ _ _ _

/-- The diagram of the assembly at the time `t` is the diagram with a coupon inserted at the cut
of the time `t`. -/
theorem diagram_assembly (t : ℝ) (ht : t ∈ I) :
    (K.assembly ht₁ t ht).diagram = (K.cutAt t ht).diagram := by
  rw [assembly_eq]
  rfl

/-- The squares of the coupons of the diagrams with a coupon inserted are smooth on the product of
the set of times and the plane. -/
theorem plaque_contDiffOn (c : Option (Fin F.graph.coupons)) :
    ContDiffOn ℝ ∞ (K.plaque c) (I ×ˢ univ) := by
  rcases c with _ | c
  · exact K.square_contDiffOn
  · exact F.plaque_contDiffOn c

/-- The curves of the pieces left by the cut at the time `t₁`, taken on the diagrams of all
times, are smooth in the time and the parameter together; so are their framings. -/
theorem contDiffOn_piece {g : Fin F.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ r, ContDiffOn ℝ ∞ (g r) (I ×ˢ univ)) (p : Cut.Piece (F.diagram t₁ ht₁)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => g ((K.cutAt t₁ ht₁).rib p)
      (z.1, (K.cutAt t₁ ht₁).param p z.2)) (I ×ˢ univ) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1, (K.cutAt t₁ ht₁).param p z.2)) :=
    contDiff_fst.prodMk (((K.cutAt t₁ ht₁).contDiff_param p).comp contDiff_snd)
  exact (hg _).comp h1.contDiffOn fun z hz => ⟨hz.1, mem_univ _⟩

/-- **The diagrams with a coupon inserted at the cuts of a smooth family of cuts form a smooth
family**, on the ribbon graph of the diagram with a coupon inserted at the cut of a time `t₁`:
its ribbons are the chains of the pieces left by that cut, whose curves are taken on the
diagrams of all times. -/
def family : Family A B I where
  graph := (K.cutAt t₁ ht₁).diagram.graph
  colouring := (K.cutAt t₁ ht₁).diagram.colouring
  strand ρ z := (K.cutAt t₁ ht₁).matching.merged
    (fun p u => F.strand ((K.cutAt t₁ ht₁).rib p) (z.1, (K.cutAt t₁ ht₁).param p u))
    ((K.cutAt t₁ ht₁).assembly.chain ρ) z.2
  framing ρ z := (K.cutAt t₁ ht₁).matching.merged
    (fun p u => F.framing ((K.cutAt t₁ ht₁).rib p) (z.1, (K.cutAt t₁ ht₁).param p u))
    ((K.cutAt t₁ ht₁).assembly.chain ρ) z.2
  plaque c z := K.plaque ((Finite.equivFin (Cut.Coupon (F.diagram t₁ ht₁))).symm c) z
  strand_contDiffOn _ := Matching.contDiffOn_merged_family
    (fun τ hτ => (K.cutAt t₁ ht₁).trav_one_add (fun r s => F.strand r (τ, s))
      fun r' h => ((F.diagram τ hτ).annular_periodic r' h).1)
    (K.contDiffOn_piece ht₁ F.strand_contDiffOn) _
  framing_contDiffOn _ := Matching.contDiffOn_merged_family
    (fun τ hτ => (K.cutAt t₁ ht₁).trav_one_add (fun r s => F.framing r (τ, s))
      fun r' h => ((F.diagram τ hτ).annular_periodic r' h).2)
    (K.contDiffOn_piece ht₁ F.framing_contDiffOn) _
  plaque_contDiffOn _ := K.plaque_contDiffOn _
  exists_diagram t ht := ⟨(K.assembly ht₁ t ht).diagram, rfl⟩

/-- The diagram of the family of the diagrams with a coupon inserted, at a time, is the diagram
with a coupon inserted at the cut of that time. -/
theorem family_diagram (t : ℝ) (ht : t ∈ I) :
    (K.family ht₁).diagram t ht = (K.cutAt t ht).diagram :=
  ((K.family ht₁).eq_diagram ht ((congrArg shape (K.diagram_assembly ht₁ t ht)).symm.trans
    rfl)).symm

/-- If an annulus is cut, the diagrams with a coupon inserted have fewer annuli. -/
theorem numCircles_family_lt (h : F.graph.annular K.r = true) :
    (K.family ht₁).graph.numCircles < F.graph.numCircles :=
  (K.cutAt t₁ ht₁).numCircles_diagram_lt h

/-- At a time at which the arc of the cut is a chord of its square, the diagram of the family
is the diagram with a coupon inserted, with that coupon erased. -/
theorem exists_isErasure (t : ℝ) (ht : t ∈ I) (h : (K.cutAt t ht).IsChord) :
    ∃ c x₀ x₁, ((K.family ht₁).diagram t ht).IsErasure c x₀ x₁ (F.diagram t ht) := by
  rw [family_diagram]
  exact ⟨_, _, _, (K.cutAt t ht).isErasure_diagram h⟩

end Cuts

end Family

end Diagram

end RibbonGraphB
