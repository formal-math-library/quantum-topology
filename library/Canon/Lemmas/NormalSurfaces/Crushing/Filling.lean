/-
Spaces filled in from a core by handles and balls.
-/
import Canon.Lemmas.Topology.BallCuts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Fillings

A filling presents a space as a core, handles and regions.  A handle is a ball which meets the
core in a strip; the rest of its sphere consists of two end discs, whose circles lie on the strip.
The regions close up what is left: each meets the core and the handles in its rim, which is
connected, and contains end discs only of the handles.

## Main definitions

* `NormalSurfaces.Filling`: the data.
* `NormalSurfaces.Filling.body`, `NormalSurfaces.Filling.rim`, `NormalSurfaces.Filling.horizontal`,
  `NormalSurfaces.Filling.circle`.
* `NormalSurfaces.IsConeOn`: a set which is a cone on a part of it.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology

namespace NormalSurfaces

/-- A space made of a core, handles and regions. -/
structure Filling (X : Type*) [TopologicalSpace X] (ι κ : Type*) where
  /-- The core. -/
  core : Set X
  /-- The strips in which the handles meet the core. -/
  strip : ι → Set X
  /-- The handles. -/
  handle : ι → Set X
  /-- The two end discs of a handle. -/
  endDisc : ι → Bool → Set X
  /-- The regions. -/
  region : κ → Set X
  /-- The core is compact. -/
  isCompact_core : IsCompact core
  /-- A handle is a ball, its sphere the strip and the two end discs. -/
  handle_ball : ∀ i, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (handle i)
    (strip i ∪ endDisc i false ∪ endDisc i true)
  /-- A handle meets the core in its strip. -/
  handle_inter_core : ∀ i, handle i ∩ core = strip i
  /-- The handles are disjoint. -/
  disjoint_handle : Pairwise fun i j => Disjoint (handle i) (handle j)
  /-- The end discs belong to their handle. -/
  endDisc_subset : ∀ i b, endDisc i b ⊆ handle i
  /-- An end disc is a disc with its circle on the strip. -/
  endDisc_disc : ∀ i b, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (endDisc i b) (strip i)
  /-- The two end discs of a handle are disjoint. -/
  disjoint_endDisc : ∀ i, Disjoint (endDisc i false) (endDisc i true)
  /-- A region meets a handle only in end discs. -/
  handle_inter_region : ∀ i k, handle i ∩ region k ⊆ endDisc i false ∪ endDisc i true
  /-- The end discs lie in regions. -/
  endDisc_subset_region : ∀ i b, endDisc i b ⊆ ⋃ k, region k
  /-- The regions are closed. -/
  isClosed_region : ∀ k, IsClosed (region k)
  /-- The regions are disjoint. -/
  disjoint_region : Pairwise fun k l => Disjoint (region k) (region l)
  /-- The rim of a region is connected. -/
  isConnected_rim : ∀ k, IsConnected (region k ∩ (core ∪ ⋃ i, handle i))
  /-- Core, handles and regions cover. -/
  cover : (core ∪ ⋃ i, handle i) ∪ ⋃ k, region k = univ

namespace Filling

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} (F : Filling X ι κ)

/-- The core with the handles. -/
def body : Set X := F.core ∪ ⋃ i, F.handle i

/-- The rim of a region. -/
def rim (k : κ) : Set X := F.region k ∩ F.body

/-- The part of the core on regions. -/
def horizontal : Set X := F.core ∩ ⋃ k, F.region k

/-- The circle of an end disc. -/
def circle (i : ι) (b : Bool) : Set X := F.endDisc i b ∩ F.strip i

/-- The strip of a handle lies in it. -/
theorem strip_subset_handle (i : ι) : F.strip i ⊆ F.handle i :=
  F.handle_inter_core i ▸ inter_subset_left

/-- The strip of a handle lies in the core. -/
theorem strip_subset_core (i : ι) : F.strip i ⊆ F.core :=
  F.handle_inter_core i ▸ inter_subset_right

/-- An end disc meets the core in its circle. -/
theorem endDisc_inter_core (i : ι) (b : Bool) : F.endDisc i b ∩ F.core = F.circle i b :=
  Subset.antisymm (fun _ hz =>
      ⟨hz.1, (F.handle_inter_core i).subset ⟨F.endDisc_subset i b hz.1, hz.2⟩⟩)
    fun _ hz => ⟨hz.1, F.strip_subset_core i hz.2⟩

/-- The circles of a handle are the part of its strip on regions. -/
theorem strip_inter_horizontal (i : ι) :
    F.strip i ∩ F.horizontal = F.circle i false ∪ F.circle i true := by
  ext z
  constructor
  · rintro ⟨hs, -, hr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    exact (F.handle_inter_region i k ⟨F.strip_subset_handle i hs, hk⟩).imp
      (fun h => ⟨h, hs⟩) fun h => ⟨h, hs⟩
  · rintro (⟨he, hs⟩ | ⟨he, hs⟩) <;>
      exact ⟨hs, F.strip_subset_core i hs, F.endDisc_subset_region i _ he⟩

/-- The two circles of a handle are apart. -/
theorem disjoint_circle (i : ι) : Disjoint (F.circle i false) (F.circle i true) :=
  (F.disjoint_endDisc i).mono inter_subset_left inter_subset_left

/-- The part of the body on regions. -/
theorem body_inter_iUnion_region :
    F.body ∩ ⋃ k, F.region k = F.horizontal ∪ ⋃ p : ι × Bool, F.endDisc p.1 p.2 := by
  ext z
  constructor
  · rintro ⟨hc | hh, hr⟩
    · exact .inl ⟨hc, hr⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hh
      obtain ⟨k, hk⟩ := mem_iUnion.1 hr
      rcases F.handle_inter_region i k ⟨hi, hk⟩ with h | h
      · exact .inr (mem_iUnion.2 ⟨(i, false), h⟩)
      · exact .inr (mem_iUnion.2 ⟨(i, true), h⟩)
  · rintro (⟨hc, hr⟩ | h)
    · exact ⟨.inl hc, hr⟩
    · obtain ⟨⟨i, b⟩, h⟩ := mem_iUnion.1 h
      exact ⟨.inr (mem_iUnion.2 ⟨i, F.endDisc_subset i b h⟩), F.endDisc_subset_region i b h⟩

end Filling

/-- `A` is a cone on its part `R`: an image of `R` times the interval which keeps the bottom and
identifies the top alone. -/
def IsConeOn {X : Type*} [TopologicalSpace X] (A R : Set X) : Prop :=
  ∃ Q : R × unitInterval → X, Continuous Q ∧ range Q = A ∧ (∀ a, Q (a, 0) = a) ∧
    (∀ a b, Q (a, 1) = Q (b, 1)) ∧ ∀ p p', Q p = Q p' → p = p' ∨ p.2 = 1 ∧ p'.2 = 1

end NormalSurfaces
