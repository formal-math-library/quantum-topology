/-
The square glued to the torus in two steps.
-/
import Canon.Models.ChainFactorization.BlobGluing.FourCells
import Canon.Lemmas.TopManifold.Double

/-!
# The torus from the square

The left and the right side of the square are glued first, then the two circles of the cylinder.
The four corners become one point, which no single gluing does.
-/

open Set Topology

noncomputable section

namespace ChainFactorization.BlobGluing

open BlobComplex ManifoldSanity

/-- The cylinder. -/
abbrev cylinder : Manifold 2 := circle.prodInterval

/-- The torus. -/
def torus : Manifold 2 where
  carrier := UnitAddCircle × UnitAddCircle
  isTopologicalManifold := TopManifold.isTopologicalManifold_torus.of_homeomorph
    ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
      (AddCircle.homeomorphCircle one_ne_zero).symm)

/-- A side of the square is in the boundary. -/
theorem mem_boundary_square {s t : unitInterval} (h : s = 0 ∨ s = 1) :
    ((s, t) : square) ∈ square.boundarySet := by
  refine (TopManifold.IsTopologicalManifold.boundary_prod_unitInterval
    (k := 1) interval.isTopologicalManifold).symm.subset (Or.inl ?_)
  exact TopManifold.boundary_unitInterval.symm.subset (by simpa using h)

/-- An end of the cylinder is in the boundary. -/
theorem mem_boundary_cylinder {c : UnitAddCircle} {t : unitInterval} (h : t = 0 ∨ t = 1) :
    ((c, t) : cylinder) ∈ cylinder.boundarySet :=
  (TopManifold.IsTopologicalManifold.boundary_prod_unitInterval
    (k := 1) circle.isTopologicalManifold).symm.subset (Or.inr h)

/-- The sides of the square give the cylinder. -/
def rollUp : Gluing square cylinder where
  seam := interval
  fst := ⟨fun t => ⟨((0 : unitInterval), t), mem_boundary_square (Or.inl rfl)⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  snd := ⟨fun t => ⟨((1 : unitInterval), t), mem_boundary_square (Or.inr rfl)⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  fst_injective _ _ h := congrArg (fun q : square.boundary => q.1.2) h
  snd_injective _ _ h := congrArg (fun q : square.boundary => q.1.2) h
  disjoint_range := disjoint_left.2 fun _ hp hq => by
    obtain ⟨_, rfl⟩ := hp
    obtain ⟨_, h⟩ := hq
    exact (one_ne_zero : (1 : unitInterval) ≠ 0) (congrArg (fun q : square.boundary => (q.1 : unitInterval × unitInterval).1) h)
  proj := ⟨fun q => (closeUp.proj q.1, q.2),
    (closeUp.proj.continuous.comp continuous_fst).prodMk continuous_snd⟩
  proj_surjective q := by
    obtain ⟨x, hx⟩ := closeUp.proj_surjective q.1
    exact ⟨(x, q.2), Prod.ext hx rfl⟩
  proj_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      rcases (closeUp.proj_eq_iff _ _).1 h₁ with e | ⟨_, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩
      · exact Or.inl (Prod.ext e h₂)
      · exact Or.inr ⟨x.2, Or.inl ⟨Prod.ext e₁ rfl, Prod.ext e₂ h₂.symm⟩⟩
      · exact Or.inr ⟨x.2, Or.inr ⟨Prod.ext e₁ rfl, Prod.ext e₂ h₂.symm⟩⟩
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact Prod.ext ((closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩)) rfl
      · exact Prod.ext ((closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inr ⟨rfl, rfl⟩⟩)) rfl

/-- The two circles of the cylinder give the torus. -/
def closeTube : Gluing cylinder torus where
  seam := circle
  fst := ⟨fun c => ⟨(c, (0 : unitInterval)), mem_boundary_cylinder (Or.inl rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  snd := ⟨fun c => ⟨(c, (1 : unitInterval)), mem_boundary_cylinder (Or.inr rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  fst_injective _ _ h := congrArg (fun q : cylinder.boundary => q.1.1) h
  snd_injective _ _ h := congrArg (fun q : cylinder.boundary => q.1.1) h
  disjoint_range := disjoint_left.2 fun _ hp hq => by
    obtain ⟨_, rfl⟩ := hp
    obtain ⟨_, h⟩ := hq
    exact (one_ne_zero : (1 : unitInterval) ≠ 0) (congrArg (fun q : cylinder.boundary => (q.1 : UnitAddCircle × unitInterval).2) h)
  proj := ⟨fun q => (q.1, closeUp.proj q.2),
    continuous_fst.prodMk (closeUp.proj.continuous.comp continuous_snd)⟩
  proj_surjective q := by
    obtain ⟨x, hx⟩ := closeUp.proj_surjective q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  proj_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      rcases (closeUp.proj_eq_iff _ _).1 h₂ with e | ⟨_, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩
      · exact Or.inl (Prod.ext h₁ e)
      · exact Or.inr ⟨x.1, Or.inl ⟨Prod.ext rfl e₁, Prod.ext h₁.symm e₂⟩⟩
      · exact Or.inr ⟨x.1, Or.inr ⟨Prod.ext rfl e₁, Prod.ext h₁.symm e₂⟩⟩
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact Prod.ext rfl ((closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩))
      · exact Prod.ext rfl ((closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inr ⟨rfl, rfl⟩⟩))

/-- The torus from the square in two gluings. -/
def torusDecomposition : GluingSequence square torus :=
  .glue rollUp (.glue closeTube (.homeo (Homeomorph.refl _)))

end ChainFactorization.BlobGluing

end
