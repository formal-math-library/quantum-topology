/-
Open sets generated from basics by gluing along collars.
-/
import Canon.Lemmas.Topology.Conical.Generation.Slice
import Canon.Lemmas.Topology.Conical.Generation.EuclideanGluing

/-!
# Open sets glued from basics

The open sets of a singular manifold that are obtained from the images of its charts by gluings
along embedded cylinders and increasing sequential unions.  Disjoint unions are the gluings along
the empty cylinder.

## Main definitions

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics X U`: the smallest class of sets with
  these closure properties.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.isOpen`, `.union`.
-/

open Set Filter OpenPartialHomeomorph

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

variable (X : ConicallySmoothStratifiedSpace)

/-- A set of points of a singular manifold *is glued from basics* when it is obtained from the
empty set and the images of charts by gluings along collars and unions of increasing sequences: a
gluing is given by a function to `[-1, 1]` and a collar, an open embedding of a cylinder onto its
part over `(-1, 1)` in which the function is the standard map of the line to `(-1, 1)`. -/
inductive IsGluedFromBasics : Set X.carrier → Prop
  | chart {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts) :
      IsGluedFromBasics (range φ.map)
  | empty : IsGluedFromBasics ∅
  | glue {U : Set X.carrier} (hU : IsOpen U) (f : X.carrier → ℝ) (hf : ContinuousOn f U)
      (hf' : MapsTo f U (Icc (-1) 1)) (X₀ : ConicallySmoothStratifiedSpace)
      (κ : ℝ × X₀.carrier → X.carrier) (hκ : IsOpenCylinderEmbedding κ)
      (hrange : range κ = U ∩ f ⁻¹' Ioo (-1) 1)
      (hval : ∀ t x, f (κ (t, x)) = univUnitBall t) :
      IsGluedFromBasics (U ∩ f ⁻¹' Ico (-1) 1) → IsGluedFromBasics (U ∩ f ⁻¹' Ioc (-1) 1) →
      IsGluedFromBasics (U ∩ f ⁻¹' Ioo (-1) 1) → IsGluedFromBasics U
  | sequential (U : ℕ → Set X.carrier) (hU : Monotone U) :
      (∀ j, IsGluedFromBasics (U j)) → IsGluedFromBasics (⋃ j, U j)

namespace IsGluedFromBasics

variable {X}

theorem isOpen {U : Set X.carrier} (h : X.IsGluedFromBasics U) : IsOpen U := by
  induction h with
  | chart hφ => exact (X.str.isOpenEmbedding_map hφ).isOpen_range
  | empty => exact isOpen_empty
  | glue hU => exact hU
  | sequential _ _ _ h => exact isOpen_iUnion h

/-- A disjoint union is the gluing along the empty cylinder. -/
theorem union {U V : Set X.carrier} (hU : X.IsGluedFromBasics U) (hV : X.IsGluedFromBasics V)
    (hd : Disjoint U V) : X.IsGluedFromBasics (U ∪ V) := by
  classical
  have hκ : IsOpenEmbedding (fun z : ℝ × PEmpty => (z.2.elim : X.carrier)) :=
    .of_continuous_injective_isOpenMap (continuous_of_discreteTopology)
      (fun z => z.2.elim) fun s _ => by rw [eq_empty_of_isEmpty s, image_empty]; exact isOpen_empty
  let f : X.carrier → ℝ := fun x => if x ∈ U then -1 else 1
  have hfU : EqOn f (fun _ => -1) U := fun x hx => if_pos hx
  have hfV : EqOn f (fun _ => 1) V := fun x hx => if_neg fun h => disjoint_left.1 hd h hx
  refine .glue (hU.isOpen.union hV.isOpen) f
    ((continuousOn_const.congr hfU).union_of_isOpen (continuousOn_const.congr hfV) hU.isOpen
      hV.isOpen) (fun x hx => ?_) _ _
    (isOpenCylinderEmbedding_slice (fun h : PEmpty => h.elim) hκ) ?_ (fun _ x => x.elim) ?_ ?_ ?_
  · rcases hx with hx | hx
    · simp [hfU hx]
    · simp [hfV hx]
  · refine (eq_empty_of_forall_notMem fun x hx => hx.elim fun z _ => (z.2 : PEmpty).elim).trans
      (eq_empty_of_forall_notMem ?_).symm
    rintro x ⟨hx | hx, hfx⟩
    · simp [hfU hx] at hfx
    · simp [hfV hx] at hfx
  · convert hU using 1
    ext x
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · exact hx
      · simp [hfV hx] at hfx
    · exact fun hx => ⟨.inl hx, by simp [hfU hx]⟩
  · convert hV using 1
    ext x
    constructor
    · rintro ⟨hx | hx, hfx⟩
      · simp [hfU hx] at hfx
      · exact hx
    · exact fun hx => ⟨.inr hx, by simp [hfV hx]⟩
  · convert IsGluedFromBasics.empty (X := X)
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨hx | hx, hfx⟩
    · simp [hfU hx] at hfx
    · simp [hfV hx] at hfx

end IsGluedFromBasics

end Topology.ConicallySmoothStratifiedSpace
