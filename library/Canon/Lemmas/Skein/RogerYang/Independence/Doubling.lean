/-
Tubular bands around the loops and discs around the arcs of a crossingless link.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Mathlib.Analysis.Complex.Basic

/-!
# Doublings of crossingless links

A doubling of a crossingless link consists of a tubular band of each loop and of an embedded plane
around each arc that holds no other puncture than the ends of the arc, all with disjoint closures.
The boundary circles make up its doubled system: two parallel copies of each loop and one loop
around each arc.

## Main definitions

* `Skein.RogerYang.ArcDetermined.IsDoubling V k w A e`: the bands `A` and the discs `e`.
* `Skein.RogerYang.ArcDetermined.doubledSet A e`: the doubled system.
-/

open scoped Manifold ContDiff Topology
open Set Topology

noncomputable section

namespace Skein.RogerYang.ArcDetermined

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {p q : ℕ}

/-- The closed pieces of a doubling: the bands and the closed discs. -/
def closedPiece (A : Fin p → ℝ × ℝ → Sbar) (e : Fin q → ℂ → Sbar) : Fin p ⊕ Fin q → Set Sbar :=
  Sum.elim (fun i => A i '' (univ ×ˢ Icc (-1) 1)) fun j => closure (range (e j))

/-- The bands `A` are tubular around the cores of the loops `k` and the planes `e` hold the cores
of the arcs `w`, without puncture apart from their ends; the closed pieces are disjoint. -/
structure IsDoubling (V : Set Sbar) (k : Fin p → ℝ × ℝ → Sbar × ℝ)
    (w : Fin q → ℝ × ℝ → Sbar × ℝ) (A : Fin p → ℝ × ℝ → Sbar) (e : Fin q → ℂ → Sbar) :
    Prop where
  band_contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (A i)
  band_periodic : ∀ i s t, A i (s + 1, t) = A i (s, t)
  band_mfderiv : ∀ i s t, |t| ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (A i) (s, t))
  band_inj : ∀ i s t s' t', |t| ≤ 1 → |t'| ≤ 1 → A i (s, t) = A i (s', t') →
    t = t' ∧ ∃ m : ℤ, s' = s + m
  band_not_mem : ∀ i s t, |t| ≤ 1 → A i (s, t) ∉ V
  band_core : ∀ i s, A i (s, 0) = (k i (s, 0)).1
  disc_isOpenEmbedding : ∀ j, IsOpenEmbedding (e j)
  disc_contMDiff : ∀ j, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e j)
  disc_mfderiv : ∀ j z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e j) z)
  disc_core : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (w j (t, 0)).1 ∈ range (e j)
  disc_inter : ∀ j, range (e j) ∩ V ⊆
    {Straighten.endPoint (w j) false, Straighten.endPoint (w j) true}
  pairwise : Pairwise fun a b => Disjoint (closedPiece A e a) (closedPiece A e b)

/-- The doubled system: both boundary circles of each band and the boundary of each disc. -/
def doubledSet (A : Fin p → ℝ × ℝ → Sbar) (e : Fin q → ℂ → Sbar) : Set Sbar :=
  (⋃ i, A i '' (univ ×ˢ {-1, 1})) ∪ ⋃ j, frontier (range (e j))

end Skein.RogerYang.ArcDetermined
