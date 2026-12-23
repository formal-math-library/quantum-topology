import Canon.Lemmas.LanglandsStatement.Satake.DeterminantClassNonzero
import Canon.Lemmas.SatakeTheory.GrassmannianClassValues

/-!
# The classes of the trivial group and those of its ambient varieties

No level of the affine Grassmannian of the trivial group has classes of positive degree, but the
ambient varieties of a lattice model may have some, such as the class of the determinant line.

## Main results

* `SatakeTheory.subsingleton_levelClasses_trivial`
* `SatakeTheory.exists_determinantClass_ne_zero`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.MatrixRealisation

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- **The levels of the trivial group have no classes of positive degree.** -/
theorem subsingleton_levelClasses_trivial {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (ρ : MatrixRealisation k k) {a : ℕ} (ha : a ≠ 0) : Subsingleton (LevelClasses ρ a) := by
  have h : ∀ n, Subsingleton
      (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) := fun n => by
    have := (finrank_closedCohomology_part (ρ := ρ) (a := a) (LanglandsSatake.isReductive_field k)
      (TrivialGroup.borelTorus k) n).1
    exact Module.finrank_zero_iff.1 ((finrank_trivial_part ρ a n).trans (if_neg ha))
  infer_instance

/-- **Some lattice model of the trivial group has an ambient variety with a class of degree two**,
that of the determinant line. -/
theorem exists_determinantClass_ne_zero (k : Type u) [Field k] [CharZero k] :
    ∃ (ρ : MatrixRealisation k k) (j : Fin ρ.count), ρ.determinantClass j 1 ≠ 0 := by
  let ρ : MatrixRealisation k k :=
    ⟨1, fun _ => 1, fun _ _ _ => 1,
      fun _ => ⟨fun _ _ => by simp,
        fun i j => by simp [Subsingleton.elim i j]⟩,
      Subsingleton.elim _ _⟩
  exact ⟨ρ, (0 : Fin 1), ρ.determinantClass_ne_zero_of_size_eq_one (0 : Fin 1)
    (fun i => Subsingleton.elim (α := Fin 1) i 0) rfl⟩

end SatakeTheory

end
