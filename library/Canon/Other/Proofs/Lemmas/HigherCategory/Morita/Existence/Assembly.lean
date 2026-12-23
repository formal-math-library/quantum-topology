import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Objects

/-!
# The cells of the higher Morita category

If binary families are composite and composite families restrict to composite ones, the objects of
the space of composite algebras are the algebras and its cells the composite families. If a
completion is surjective on components at every level, every cell of it comes from one of these.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

/-- The objects are the algebras and the cells the composite families, with their restrictions. -/
theorem EnMonoidalQuasicategory.moritaUple_cells (C : EnMonoidalQuasicategory.{u} n)
    (hbin : ∀ {v : MultiSimplex (n + 1)}, (∀ i : Fin n, (v i.castSucc).len ≤ 1) →
      ∀ B : BimoduleFamily C.diagram v, B.IsRelativeTensorComposite)
    (hstab : ∀ {v v' : MultiSimplex (n + 1)} (B : BimoduleFamily C.diagram v),
      B.IsRelativeTensorComposite → ∀ g : v' ⟶ v, (B.restrict g).IsRelativeTensorComposite) :
    Function.Bijective (fun x : C.moritaUple.Object ↦
        EnAlgebra.ofObject (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x) ∧
      ∀ v : MultiSimplex (n + 1),
        Function.Injective (fun x : (C.moritaUple.obj (op v)) _⦋0⦌ ↦ BimoduleFamily.ofCell
          (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x) ∧
        (∀ B : BimoduleFamily C.diagram v, B.IsRelativeTensorComposite ↔
          ∃ x : (C.moritaUple.obj (op v)) _⦋0⦌, BimoduleFamily.ofCell
            (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x = B) ∧
        ((∀ i : Fin n, (v i.castSucc).len ≤ 1) →
          ∀ B : BimoduleFamily C.diagram v, B.IsRelativeTensorComposite) ∧
        ∀ (v' : MultiSimplex (n + 1)) (g : v' ⟶ v) (x : (C.moritaUple.obj (op v)) _⦋0⦌),
          BimoduleFamily.ofCell (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram)
              ((C.moritaUple.map g.op).app (op ⦋0⦌) x) =
            (BimoduleFamily.ofCell (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram)
              x).restrict g := by
  let F := (Functor.const (Discrete PUnit.{1})).obj C.diagram
  have h : ∀ {v : MultiSimplex (n + 1)} (B : BimoduleFamily (F.obj ⟨⟨⟩⟩) v),
      B.IsRelativeTensorComposite → ∀ ⦃j' : Discrete PUnit.{1}⦄ (f : ⟨⟨⟩⟩ ⟶ j')
        ⦃v' : MultiSimplex (n + 1)⦄ (g : v' ⟶ v) i r,
        IsCompositeAlgebra ((B.toSection.transport (F.map f) g (𝟙 _)).atVertex i r) := by
    intro v B hB j' f v' g i r
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hstab B hB g i
  exact ⟨EnAlgebra.bijective_ofObject (F := F) (j := ⟨⟨⟩⟩)
      fun A ↦ h A.toBimoduleFamily (hbin (fun _ ↦ Nat.zero_le 1) _),
    fun v ↦ ⟨BimoduleFamily.ofCell_injective (F := F), fun B ↦
      BimoduleFamily.isRelativeTensorComposite_iff_exists_ofCell F (fun B hB ↦ h B hB) B, hbin,
      fun v' g x ↦ rfl⟩⟩

/-- Along maps surjective on components every cell of the target comes from one of the source. -/
theorem exists_cell_of_completion {N : ℕ} {M X U A : MultiSimplicialSpace.{u} N} {j : M ⟶ X}
    {ι : U ⟶ X} {η : U ⟶ A} (v : MultiSimplex N)
    (hj : Function.Surjective (SSet.mapπ₀ (j.app (op v))))
    (hη : Function.Surjective (SSet.mapπ₀ (η.app (op v)))) (a : (A.obj (op v)) _⦋0⦌) :
    ∃ (x : (M.obj (op v)) _⦋0⦌) (y : (U.obj (op v)) _⦋0⦌),
      SSet.π₀.mk ((ι.app (op v)).app (op ⦋0⦌) y) = SSet.π₀.mk ((j.app (op v)).app (op ⦋0⦌) x) ∧
        SSet.π₀.mk ((η.app (op v)).app (op ⦋0⦌) y) = SSet.π₀.mk (X := A.obj (op v)) a := by
  obtain ⟨c, hc⟩ := hη (SSet.π₀.mk a)
  induction c with | mk y =>
  obtain ⟨d, hd⟩ := hj (SSet.π₀.mk ((ι.app (op v)).app (op ⦋0⦌) y))
  induction d with | mk x =>
  exact ⟨x, y, by simpa using hd.symm, by simpa using hc⟩

end Canon
