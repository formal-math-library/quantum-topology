/-
Bookkeeping for the moves on families of sheets.
-/
import Canon.Lemmas.TopologicalFour.Tower.CoreGrope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bookkeeping for the moves

The moves on a family of sheets are described by how often the cores of two sheets meet and by
capped tori, whose caps leave the core of a torus on opposite sides.

## Main definitions

* `TopologicalFour.CorePlumbing.meet Q i j`: the number of double points between two sheets.
* `TopologicalFour.Sheet.withTube`: a sheet with another tube on the same surface.
* `TopologicalFour.Retubing D`: new tubes on the surfaces of a family, unchanged near the boundary.
* `TopologicalFour.CappedTorus M`: a torus with a cap on each of two curves crossing once.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace TopologicalFour

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The number of double points of the cores at which a point of the sheet `i` lies on the sheet
`j`: for `i = j` each double point counts twice. -/
def CorePlumbing.meet {ι : Type*} {D : ι → Sheet M}
    (Q : CorePlumbing D) (i j : ι) : ℕ :=
  Nat.card {p : Fin Q.count × Bool // Q.sheet p.1 p.2 = i ∧ Q.sheet p.1 (!p.2) = j}

theorem CorePlumbing.meet_comm {ι : Type*} {D : ι → Sheet M}
    (Q : CorePlumbing D) (i j : ι) : Q.meet i j = Q.meet j i :=
  Nat.card_congr ((Equiv.prodCongr (Equiv.refl _)
    ⟨not, not, Bool.not_not, Bool.not_not⟩).subtypeEquiv fun p => by
      cases h : p.2 <;> simp [h, and_comm])

/-- A sheet with another immersed tube on the same surface. -/
def Sheet.withTube (P : Sheet M) (t : P.carrier × EuclideanSpace ℝ (Fin 2) → M)
    (ht : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (ht' : ∀ p, Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) t p)) : Sheet M :=
  { P with tube := t, contMDiff_tube := ht, injective_mfderiv_tube := ht' }

variable (M) in
/-- A torus with discs leaving its core on opposite sides along two curves which cross once. -/
structure CappedTorus where
  /-- The torus. -/
  torus : Sheet M
  /-- It is a torus. -/
  surface : Nonempty (Surface.CompactOriented torus.carrier 1 0)
  /-- Coordinates on the torus. -/
  coord : Circle × Circle → torus.carrier
  /-- The coordinates are bijective. -/
  bijective_coord : Function.Bijective coord
  /-- The coordinates are smooth. -/
  contMDiff_coord : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡∂ 2) ∞ coord
  /-- The coordinates are regular. -/
  injective_mfderiv_coord : ∀ p,
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡∂ 2) coord p)
  /-- The caps. -/
  cap : Bool → FramedPiece M
  /-- The caps are discs. -/
  genus_cap : ∀ b, (cap b).genus = 0
  /-- The caps leave the torus on opposite sides along the standard annuli about the axes. -/
  isLeftVia_cap : ∀ b, torus.IsLeftVia
    (fun p => coord (if b then (Circle.exp (Real.arctan p.2), p.1)
      else (p.1, Circle.exp (Real.arctan p.2))))
    (if b then -1 else 1) (cap b)

/-- The axes of a capped torus: the curves of its two caps. -/
def CappedTorus.curve (T : CappedTorus M) (b : Bool) (θ : Circle) : T.torus.carrier :=
  T.coord (if b then (1, θ) else (θ, 1))

/-- The sheets of a capped torus, `none` for the torus. -/
def CappedTorus.sheets (T : CappedTorus M) : Option Bool → Sheet M
  | none => T.torus
  | some b => (T.cap b).toSheet

/-- The interior points of the sheet `i` whose images are not boundary points of other sheets. -/
def freeInterior {ι : Type*} (D : ι → Sheet M) (i : ι) : Set (D i).carrier :=
  {s ∈ (𝓡∂ 2).interior (D i).carrier | ∀ v, ∀ u ∈ (𝓡∂ 2).boundary (D v).carrier,
    (D v).core u ≠ (D i).core s}

/-- The sheet `i` meets itself as often positively as negatively: for some orientation of its
surface as many of its self-intersections have orientation preserving first discs as not. -/
def CorePlumbing.IsBalanced {ι : Type*} {D : ι → Sheet M} (Q : CorePlumbing D) (i : ι) : Prop :=
  ∃ o : Manifold.Orientation (𝓡∂ 2) (D i).carrier,
    Nat.card {k // Q.sheet k true = i ∧ ∃ h : Q.sheet k false = i,
      (Manifold.Orientation.ofModel (𝓡 2)
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation).PreservesAt o
          (fun a => (h ▸ Q.chart k false a : (D i).carrier)) 0} =
    Nat.card {k // Q.sheet k true = i ∧ ∃ h : Q.sheet k false = i,
      ¬(Manifold.Orientation.ofModel (𝓡 2)
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation).PreservesAt o
          (fun a => (h ▸ Q.chart k false a : (D i).carrier)) 0}

/-- New tubes on the surfaces of a family of sheets, equal to the old ones outside a compact set
of interior points and taking interior points to interior points. -/
structure Retubing {ι : Type*} (D : ι → Sheet M) where
  /-- The new tubes. -/
  tube : ∀ i, (D i).carrier × EuclideanSpace ℝ (Fin 2) → M
  /-- The new tubes are smooth. -/
  contMDiff_tube : ∀ i, ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (tube i)
  /-- The new tubes are immersions. -/
  injective_mfderiv_tube : ∀ i p,
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) (tube i) p)
  /-- Near the boundary and where other sheets are attached nothing changes. -/
  exists_isCompact : ∀ i, ∃ K : Set (D i).carrier, IsCompact K ∧
    K ⊆ freeInterior D i ∧ (∀ p, p.1 ∉ K → tube i p = (D i).tube p) ∧
    (∀ p, p.1 ∈ K → tube i p ∈ (𝓡∂ 4).interior M) ∧
    ∀ s ∈ K, ∀ v, ∀ u ∈ (𝓡∂ 2).boundary (D v).carrier, tube i (s, 0) ≠ (D v).core u

/-- The sheets with their new tubes. -/
def Retubing.sheet {ι : Type*} {D : ι → Sheet M} (R : Retubing D) (i : ι) : Sheet M :=
  (D i).withTube (R.tube i) (R.contMDiff_tube i) (R.injective_mfderiv_tube i)

end TopologicalFour
