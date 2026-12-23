import Canon.Lemmas.Links3.Geometry.RegularFlipCircuit
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.FlipLabels
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.QuadrupleChoice
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.RegularFlip
import Canon.Published3.PointConfiguration.Flip
import Canon.Published3.ThreeDIndex.CellTriangulation

/-!
# Steps between triangulations of the canonical cells

The steps in the proof of the invariance of the 3D index change the triangulation of one polyhedron
of the canonical decomposition, together with its translates, when the heights that produce it cross
a wall.  The two triangulations of this polyhedron are related by an official flip, one that is
supported on a regular subdivision of the polyhedron, like the edges of its secondary polytope.

## Main results

* `Published3.Links.QuadrupleTriangulation.exists_isCellStep_iff`: what a step changes.
* `Published3.Links.QuadrupleTriangulation.exists_isFlip`: a step is an official flip in one
  polyhedron.
-/

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open SpineCalculus SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Pointwise

namespace Published3.Links.QuadrupleTriangulation

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}

/-- The simplices of a family of quadruples in the Klein model are its tetrahedra. -/
theorem coe_quadruplePoints (R : Finset (Fin 4 → CuspSite hΓ g)) :
    ((↑) '' (quadruplePoints R : Set (Finset (Fin 3 → ℝ))) : Set (Set (Fin 3 → ℝ))) =
      Set.image kleinPoint '' tetrahedra R := by
  rw [quadruplePoints, tetrahedra, Finset.coe_image, image_image, image_image]
  refine image_congr fun t _ => ?_
  rw [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp, ← range_comp]
  rfl

/-- Families of quadruples with the same simplices in the Klein model have the same tetrahedra. -/
theorem quadruplePoints_eq_iff {R R' : Finset (Fin 4 → CuspSite hΓ g)} :
    quadruplePoints R = quadruplePoints R' ↔ tetrahedra R = tetrahedra R' := by
  rw [← kleinPoint_injective.image_injective.image_injective.eq_iff, ← coe_quadruplePoints,
    ← coe_quadruplePoints, Finset.coe_injective.image_injective.eq_iff, Finset.coe_inj]

/-- A change of the simplices of a cell across a wall is a flip supported on a regular subdivision
of the cell. -/
theorem eq_or_isRegularStep_iff {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {R R' : Finset (Fin 4 → CuspSite hΓ g)} :
    quadruplePoints R' = quadruplePoints R ∨ Regular.IsRegularStep (cellConfiguration h hk hx)
        (quadruplePoints R) (quadruplePoints R') ↔
      tetrahedra R' = tetrahedra R ∨
        RegularFlip.IsRegularFlip (kleinPoint '' cellPoints (hΓ := hΓ) h hk x)
          (Set.image kleinPoint '' tetrahedra R) (Set.image kleinPoint '' tetrahedra R') := by
  rw [quadruplePoints_eq_iff]
  refine or_congr_right' fun hne => ?_
  rw [WallFlip.isRegularStep_iff fun e => hne (quadruplePoints_eq_iff.1 e.symm),
    coe_cellConfiguration, coe_quadruplePoints, coe_quadruplePoints]

variable {R : Space → Finset (Fin 4 → CuspSite hΓ g)}
  {τ τ' : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))}

/-- **The steps between choices of quadruples** exchange the triangulation of one polyhedron by a
flip that is supported on a regular subdivision, or not at all. -/
theorem exists_isCellStep_iff (hg : S.IsEqualVolumeSystem g) (hR : IsQuadrupleChoice h hk R)
    (hτ : Describes h hk R τ) :
    (∃ R', IsQuadrupleChoice h hk R' ∧ Describes h hk R' τ' ∧ SpineCalculus.IsCellStep h hk R R') ↔
      IsCellTriangulation S g τ' ∧ ∃ P, S.IsCanonicalCell g P ∧
        (τ' P = τ P ∨ RegularFlip.IsRegularFlip (kleinPoint '' P) (Set.image kleinPoint '' τ P)
          (Set.image kleinPoint '' τ' P)) ∧
        ∀ P', S.IsCanonicalCell g P' → (∀ f ∈ deckMapsAtInfinity S, f '' P ≠ P') →
          τ' P' = τ P' := by
  have hcell := isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg
  constructor
  · rintro ⟨R', hR', hτ', x, hx, hoff, hstep⟩
    refine ⟨((isQuadrupleChoice_iff hg hτ').1 hR').1, _, (hcell _).2 ⟨x, hx, rfl⟩, ?_,
      fun P' hP' hne => ?_⟩
    · rw [hτ x hx, hτ' x hx]
      exact (eq_or_isRegularStep_iff hx).1 hstep
    · obtain ⟨y, hy, rfl⟩ := (hcell P').1 hP'
      rw [hτ y hy, hτ' y hy, hoff y hy fun γ e =>
        hne _ ((mem_deckMapsAtInfinity_iff S).2 ⟨γ.1, γ.2, rfl⟩) (by rw [← cellPoints_rep, e])]
  · rintro ⟨H, P, hP, hstep, hoff⟩
    obtain ⟨x, hx, rfl⟩ := (hcell P).1 hP
    obtain ⟨r, hr, e⟩ := exists_isQuadrupleTriangulation hx (H _ hP).1
    obtain ⟨R', hR', rfl, hR'off⟩ := hR.exists_update hx hr
    refine ⟨R', hR', fun y hy => ?_, x, hx, hR'off, (eq_or_isRegularStep_iff hx).2 ?_⟩
    · by_cases h' : ∃ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x = y
      · obtain ⟨γ, rfl⟩ := h'
        rw [hR'.smul γ x hx, tetrahedra_smul, ← e, cellPoints_rep]
        exact (H _ hP).2 _ ((mem_deckMapsAtInfinity_iff S).2 ⟨γ.1, γ.2, rfl⟩)
      · rw [hR'off y hy (not_exists.1 h'), ← hτ y hy]
        refine hoff _ ((hcell _).2 ⟨y, hy, rfl⟩) fun f hf e => h' ?_
        obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
        rw [← cellPoints_rep ⟨γ, hγ⟩] at e
        exact ⟨⟨γ, hγ⟩, eq_of_cellPoints_eq (isVertex_rep _ _ hx) e⟩
    · rwa [← hτ x hx, ← e]

/-- **The steps between choices of quadruples** are official flips in one polyhedron, or change no
triangulation: the triangulations of a polyhedron are related by a flip, and those of the polyhedra
that are not translates of it stay. -/
theorem exists_isFlip (hg : S.IsEqualVolumeSystem g) {R' : Space → Finset (Fin 4 → CuspSite hΓ g)}
    (hR : IsQuadrupleChoice h hk R) (hτ : Describes h hk R τ) (hR' : IsQuadrupleChoice h hk R')
    (hτ' : Describes h hk R' τ') (H : SpineCalculus.IsCellStep h hk R R') :
    (∀ P, S.IsCanonicalCell g P → τ' P = τ P) ∨ ∃ P, S.IsCanonicalCell g P ∧
      (∃ Z Z', PointConfiguration.IsFlip kleinPoint Z Z' (τ P) (τ' P)) ∧
      ∀ P', S.IsCanonicalCell g P' → (∀ f ∈ deckMapsAtInfinity S, f '' P ≠ P') → τ' P' = τ P' := by
  have H₀ := ((isQuadrupleChoice_iff hg hτ).1 hR).1
  obtain ⟨H', P, hP, hstep, hoff⟩ := (exists_isCellStep_iff hg hR hτ).1 ⟨R', hR', hτ', H⟩
  refine hstep.imp (fun e P' hP' => ?_) fun ⟨hA, _, hω⟩ => ⟨P, hP,
    (FlipLabels.exists_isFlip_image_iff kleinPoint_injective).1 (hω.exists_isFlip hA), hoff⟩
  by_cases h' : ∃ f ∈ deckMapsAtInfinity S, f '' P = P'
  · obtain ⟨f, hf, rfl⟩ := h'
    rw [(H' P hP).2 f hf, (H₀ P hP).2 f hf, e]
  · exact hoff P' hP' fun f hf e => h' ⟨f, hf, e⟩

end Published3.Links.QuadrupleTriangulation
