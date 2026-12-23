/-
Maps from the thickened once-punctured torus to an oriented three-manifold that are given in the
coordinates of its covering by `ℝ³`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingDescent

/-!
# Maps of the thickened punctured torus given in `ℝ³`

The thickened once-punctured torus is covered by the points of `ℝ³` whose first two coordinates
are off the integer lattice: the point `(x, y, t)` lies over the point of the punctured torus
under `(x, y)`, at the height `t`.  A map `G` from `ℝ³` to a manifold `M` which takes the same
value at two such points that differ by a lattice vector of the plane gives a map of the
thickened punctured torus to `M`.  This file proves that the map is smooth, injective and
orientation-preserving as soon as `G` is smooth and orientation-preserving at these points and
takes the same value at two of them only if they differ by a lattice vector of the plane.

Unlike `Skein.TwicePuncturedDisc.plumbingMap`, the target is any oriented three-manifold and the
map need not respect the fibres.

## Main definitions

* `Skein.Punctured.spaceDescent G`: the map of the thickened punctured torus.
* `Skein.Punctured.IsSpaceDescentData o G`: the conditions on `G`.

## Main results

* `Skein.Punctured.IsSpaceDescentData.spaceDescent_proj`,
  `Skein.Punctured.IsSpaceDescentData.spaceDescent_verticalBand`: the value of the map at the point
  under a point of the plane, and on a vertical band.
* `Skein.Punctured.IsSpaceDescentData.contMDiff`,
  `Skein.Punctured.IsSpaceDescentData.injective`,
  `Skein.Punctured.IsSpaceDescentData.preserves`: the map is smooth, injective and
  orientation-preserving.
* `Skein.Punctured.IsSpaceDescentData.range_eq`: its range.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Punctured

open Skein.TwicePuncturedDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map from the thickened punctured torus to `M` given in the coordinates of `ℝ³` by `G`: the
point at the height `t` over the point `x` of the punctured torus goes to `G (q₁, q₂, t)`, for the
chosen point `q` of the plane over `x`.  When `G` is invariant under the lattice of the plane this
does not depend on the choice of `q`. -/
def spaceDescent (G : EuclideanSpace ℝ (Fin 3) → M) (x : Surface.puncturedTorus × ℝ) : M :=
  G (spaceLift planeLift x)

/-- The conditions on a map `G : ℝ³ → M` under which it descends to an orientation-preserving
embedding of the thickened punctured torus in the oriented manifold `M`: at the points whose
first two coordinates are off the lattice, `G` is smooth and preserves orientation; it takes the
same value at two points with the same third coordinate whose first two coordinates differ by a
lattice vector; and two points off the lattice at which it takes the same value are of this
kind. -/
structure IsSpaceDescentData (o : Manifold.Orientation I M)
    (G : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  contMDiffAt : ∀ p : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∉ lattice →
    ContMDiffAt (𝓡 3) I ∞ G p
  preservesAt : ∀ p : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∉ lattice →
    (Manifold.Orientation.euclidean 3).PreservesAt o G p
  eq_of_sub_mem : ∀ p p' : EuclideanSpace ℝ (Fin 3), ((p' 0, p' 1) : ℝ × ℝ) ∉ lattice →
    ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice → p 2 = p' 2 → G p = G p'
  sub_mem_of_eq : ∀ p p' : EuclideanSpace ℝ (Fin 3), ((p 0, p 1) : ℝ × ℝ) ∉ lattice →
    ((p' 0, p' 1) : ℝ × ℝ) ∉ lattice → G p = G p' →
    ((p 0 - p' 0, p 1 - p' 1) : ℝ × ℝ) ∈ lattice ∧ p 2 = p' 2

variable {o : Manifold.Orientation I M} {G : EuclideanSpace ℝ (Fin 3) → M}

namespace IsSpaceDescentData

/-- The map of the thickened punctured torus does not depend on the choice of the points of the
plane: for every choice `σ` of a point off the lattice over each point of the punctured torus it
is `G` after the lift to `ℝ³` along `σ`. -/
theorem spaceDescent_eq (h : IsSpaceDescentData o G) {σ : Surface.puncturedTorus → ℝ × ℝ}
    (hσ : ∀ x, σ x ∉ lattice ∧ proj (σ x) = x) : spaceDescent G = G ∘ spaceLift σ := by
  funext x
  have hmem : planeLift x.1 - σ x.1 ∈ lattice :=
    (proj_eq_proj_iff (planeLift_notMem _) (hσ _).1).1 (by rw [proj_planeLift, (hσ _).2])
  refine h.eq_of_sub_mem _ _ ?_ ?_ ?_
  · simpa [spaceLift] using (hσ x.1).1
  · have e : planeLift x.1 - σ x.1 =
        ((planeLift x.1).1 - (σ x.1).1, (planeLift x.1).2 - (σ x.1).2) := rfl
    rw [e] at hmem
    simpa [spaceLift] using hmem
  · simp [spaceLift]

/-- The value of the map of the thickened punctured torus at the point under a point `q` of the
plane off the lattice. -/
theorem spaceDescent_proj (h : IsSpaceDescentData o G) {q : ℝ × ℝ} (hq : q ∉ lattice) (t : ℝ) :
    spaceDescent G (proj q, t) = G !₂[q.1, q.2, t] := by
  have hmem : planeLift (proj q) - q ∈ lattice :=
    (proj_eq_proj_iff (planeLift_notMem _) hq).1 (proj_planeLift _)
  refine h.eq_of_sub_mem _ _ ?_ ?_ ?_
  · simpa using hq
  · have e : planeLift (proj q) - q =
        ((planeLift (proj q)).1 - q.1, (planeLift (proj q)).2 - q.2) := rfl
    rw [e] at hmem
    simpa [spaceLift] using hmem
  · simp [spaceLift]

/-- The image of a point of the vertical band over the curve of the punctured torus under the
curve `c` of the plane, at the heights `z`. -/
theorem spaceDescent_verticalBand (h : IsSpaceDescentData o G) {c : ℝ → ℝ × ℝ}
    (hc : ∀ s, c s ∉ lattice) (z : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    spaceDescent G (verticalBand (fun s => proj (c s)) z r p) =
      G !₂[(c p.1).1, (c p.1).2, z p.1 + r * p.2] :=
  h.spaceDescent_proj (hc p.1) _

/-- The map of the thickened punctured torus is injective. -/
theorem injective (h : IsSpaceDescentData o G) : Function.Injective (spaceDescent G) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ hxx
  have hx0 : ((spaceLift planeLift (x, t) 0, spaceLift planeLift (x, t) 1) : ℝ × ℝ) ∉ lattice := by
    simpa [spaceLift] using planeLift_notMem x
  have hx0' : ((spaceLift planeLift (x', t') 0, spaceLift planeLift (x', t') 1) : ℝ × ℝ) ∉
      lattice := by
    simpa [spaceLift] using planeLift_notMem x'
  obtain ⟨hmem, ht⟩ := h.sub_mem_of_eq _ _ hx0 hx0' hxx
  have hmem' : planeLift x - planeLift x' ∈ lattice := by
    have e : planeLift x - planeLift x' =
        ((planeLift x).1 - (planeLift x').1, (planeLift x).2 - (planeLift x').2) := rfl
    rw [e]
    simpa [spaceLift] using hmem
  have hx : x = x' := by
    rw [← proj_planeLift x, ← proj_planeLift x']
    exact (proj_eq_proj_iff (planeLift_notMem x) (planeLift_notMem x')).2 hmem'
  have ht' : t = t' := by simpa [spaceLift] using ht
  rw [hx, ht']

/-- The range of the map of the thickened punctured torus is the image under `G` of the points
whose first two coordinates are off the lattice. -/
theorem range_eq (h : IsSpaceDescentData o G) :
    range (spaceDescent G) = G '' {p | ((p 0, p 1) : ℝ × ℝ) ∉ lattice} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨spaceLift planeLift x, by simpa [spaceLift] using planeLift_notMem x.1, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(proj (p 0, p 1), p 2), ?_⟩
    rw [h.spaceDescent_proj hp]
    congr 1
    ext i
    fin_cases i <;> simp

/-- **The map of the thickened punctured torus is smooth.** -/
theorem contMDiff (h : IsSpaceDescentData o G) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (spaceDescent G) := by
  intro x
  obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x.1
  have hp : ((spaceLift σ x 0, spaceLift σ x 1) : ℝ × ℝ) ∉ lattice := by
    simpa [spaceLift] using (hσ x.1).1
  rw [h.spaceDescent_eq hσ]
  exact (h.contMDiffAt _ hp).comp x (contMDiffAt_spaceLift hσx)

/-- **The map of the thickened punctured torus preserves orientation**, from the thickened
punctured torus with the orientation restricted from the standard orientation of the torus. -/
theorem preserves (h : IsSpaceDescentData o G) :
    (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)).Preserves
      o (spaceDescent G) := by
  intro x
  obtain ⟨σ, hσ, hσx⟩ := exists_section_proj x.1
  have hp : ((spaceLift σ x 0, spaceLift σ x 1) : ℝ × ℝ) ∉ lattice := by
    simpa [spaceLift] using (hσ x.1).1
  rw [h.spaceDescent_eq hσ]
  exact Manifold.Orientation.PreservesAt.comp (h.preservesAt _ hp)
    (preservesAt_spaceLift hσ hσx) ((h.contMDiffAt _ hp).mdifferentiableAt (by simp))
    ((contMDiffAt_spaceLift hσx).mdifferentiableAt (by simp))

end IsSpaceDescentData

end Skein.Punctured
