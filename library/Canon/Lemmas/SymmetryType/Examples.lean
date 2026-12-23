/-
Symmetry types on groups of orthogonal matrices.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.SymmetryType.RealForm

/-!
# Examples of symmetry types

A compact group with an injective continuous homomorphism to `O(n)` whose image contains `SO(n)`
is a symmetry type: the complex orthogonal group is a complexification, and the Wick rotation of
the orthochronous Lorentz group, or of its subgroup of determinant `1`, is the Lorentzian real
form.  This gives the symmetry types `SO(n) ⊂ O(n)` (bosons only) and `O(n)` (bosons with time
reversal), and one on every closed subgroup of `O(n)` that contains `SO(n)`.
-/

open Matrix

namespace SymmetryType

variable {n : ℕ}

/-- The group of a symmetry type is Hausdorff: it has a faithful continuous representation. -/
theorem t2Space {H : Type*} [Group H] [TopologicalSpace H] (S : SymmetryType n H) : T2Space H := by
  obtain ⟨N, f, hf, hinj⟩ := S.exists_faithful
  exact T2Space.of_injective_continuous
    (f := fun x => ((f x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
    (fun x y h => hinj (Units.ext h)) (Units.continuous_val.comp hf)

/-- A compact topological group with an injective continuous homomorphism `ρ` to `O(n)` whose
image contains `SO(n)` is a symmetry type. -/
def ofInjective {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (ρ : H →* orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    (hinj : Function.Injective ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    SymmetryType n H where
  isTopologicalGroup := inferInstance
  compactSpace := inferInstance
  exists_faithful := exists_injective_continuous_of_injective ρ hρ hinj
  ρ := ρ
  continuous_ρ := hρ
  specialOrthogonal_le := hSO
  exists_lorentzianRealForm := nonempty_lorentzianRealForm ρ hρ hinj hSO

@[simp]
theorem ofInjective_ρ {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (ρ : H →* orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    (hinj : Function.Injective ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    (ofInjective ρ hρ hinj hSO).ρ = ρ :=
  rfl

/-- The symmetry type `O(n)`, with `ρ` the identity: bosons with time reversal. -/
def full (n : ℕ) : SymmetryType n (orthogonalGroup (Fin n) ℝ) :=
  haveI := compactSpace_orthogonalGroup n
  ofInjective (MonoidHom.id _) continuous_id Function.injective_id fun A hA =>
    ⟨⟨A, (mem_specialOrthogonalGroup_iff.mp hA).1⟩, rfl⟩

@[simp]
theorem full_ρ (n : ℕ) : (full n).ρ = MonoidHom.id _ :=
  rfl

/-- The symmetry type `SO(n)`, with `ρ` the inclusion in `O(n)`: bosons only. -/
def special (n : ℕ) : SymmetryType n (specialOrthogonalGroup (Fin n) ℝ) :=
  haveI := compactSpace_specialOrthogonalGroup n
  haveI := isTopologicalGroup_specialOrthogonalGroup n
  ofInjective (specialOrthogonalGroup.toOrthogonalGroup n)
    (specialOrthogonalGroup.continuous_toOrthogonalGroup n)
    (specialOrthogonalGroup.toOrthogonalGroup_injective n) fun A hA => ⟨⟨A, hA⟩, rfl⟩

@[simp]
theorem special_ρ (n : ℕ) : (special n).ρ = specialOrthogonalGroup.toOrthogonalGroup n :=
  rfl

/-- The symmetry type on a closed subgroup `G` of `O(n)` that contains the orthogonal matrices of
determinant `1`, with `ρ` the inclusion. -/
def ofSubgroup (G : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hG : IsClosed (G : Set (orthogonalGroup (Fin n) ℝ)))
    (hSO : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → A ∈ G) :
    SymmetryType n G :=
  haveI := compactSpace_orthogonalGroup n
  haveI : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  ofInjective G.subtype continuous_subtype_val Subtype.val_injective fun A hA =>
    ⟨⟨⟨A, (mem_specialOrthogonalGroup_iff.mp hA).1⟩,
      hSO _ (mem_specialOrthogonalGroup_iff.mp hA).2⟩, rfl⟩

@[simp]
theorem ofSubgroup_ρ (G : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hG : IsClosed (G : Set (orthogonalGroup (Fin n) ℝ)))
    (hSO : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → A ∈ G) :
    (ofSubgroup G hG hSO).ρ = G.subtype :=
  rfl

end SymmetryType
