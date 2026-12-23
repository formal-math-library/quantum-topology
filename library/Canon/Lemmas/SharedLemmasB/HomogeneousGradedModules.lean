import Canon.BarNatan.KhovanovHomology
import Canon.GradedModule.HomogeneousModuleCat
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Graded modules with all linear maps and with the homogeneous maps

The categories `InducedCategory (ModuleCat R) BarNatan.GradedModuleCatB.carrier` and
`HomogeneousModuleCat R` have the same objects.  The maps of the second are those maps of the first
that have a degree, and not every map has one.
-/

open CategoryTheory BarNatan

noncomputable section

namespace SharedLemmasB

variable (R : Type) [CommRing R]

/-- The two notions of a graded module agree, with the same module and the same parts. -/
def gradedModuleEquiv : GradedModuleCatB R ≃ HomogeneousModuleCat R where
  toFun M := ⟨M.carrier, M.part, M.isInternal⟩
  invFun M := ⟨M.carrier, M.part, M.isInternal⟩

/-- The homogeneous maps among all linear maps of graded modules. -/
def homogeneousInclusion :
    HomogeneousModuleCat R ⥤ InducedCategory (ModuleCat R) (GradedModuleCatB.carrier (R := R)) where
  obj := (gradedModuleEquiv R).symm
  map f := InducedCategory.homMk (ModuleCat.ofHom f.hom)

instance : (homogeneousInclusion R).Faithful where
  map_injective h := HomogeneousModuleCat.hom_ext <|
    congrArg (fun f => ModuleCat.Hom.hom (InducedCategory.Hom.hom f)) h

variable {R}

/-- A linear map of graded modules is a map of `HomogeneousModuleCat` exactly if it raises all
degrees by the same number. -/
theorem exists_homogeneousInclusion_map_iff {M N : HomogeneousModuleCat R}
    (g : (homogeneousInclusion R).obj M ⟶ (homogeneousInclusion R).obj N) :
    (∃ f : M ⟶ N, (homogeneousInclusion R).map f = g) ↔
      ∃ d : ℤ, ∀ n, ∀ x ∈ M.part n, g.hom.hom x ∈ N.part (n + d) :=
  ⟨by rintro ⟨f, rfl⟩; exact f.exists_degree, fun h => ⟨⟨g.hom.hom, h⟩, rfl⟩⟩

/-- Some maps of graded modules have no degree: on the Laurent polynomials, with their monomials as
parts, the multiplication by `1 + T`. -/
theorem not_full_homogeneousInclusion [Nontrivial R] : ¬ (homogeneousInclusion R).Full := by
  intro h
  let M : HomogeneousModuleCat R :=
    ⟨ModuleCat.of R (AddMonoidAlgebra R ℤ), AddMonoidAlgebra.grade R,
      AddMonoidAlgebra.grade.isInternal⟩
  let t : AddMonoidAlgebra R ℤ := .single 0 1 + .single 1 1
  let g : (homogeneousInclusion R).obj M ⟶ (homogeneousInclusion R).obj M :=
    InducedCategory.homMk (ModuleCat.ofHom (LinearMap.mulLeft R t))
  obtain ⟨d, hd⟩ := (exists_homogeneousInclusion_map_iff g).1 (h.map_surjective g)
  have h₁ : t * .single 0 1 ∈ AddMonoidAlgebra.grade R (0 + d) :=
    hd 0 (.single 0 1) (AddMonoidAlgebra.single_mem_grade 0 1)
  rw [AddMonoidAlgebra.mem_grade_iff] at h₁
  have h₂ : (0 : ℤ) ∈ (t * .single 0 1).coeff.support := by simp [t, add_mul]
  have h₃ : (1 : ℤ) ∈ (t * .single 0 1).coeff.support := by simp [t, add_mul]
  have h₄ := Finset.mem_singleton.1 (h₁ h₂)
  have h₅ := Finset.mem_singleton.1 (h₁ h₃)
  omega

end SharedLemmasB
