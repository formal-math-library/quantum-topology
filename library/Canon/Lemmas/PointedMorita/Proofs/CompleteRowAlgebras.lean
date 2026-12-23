/-
Completeness of composite algebras in rows with fibrewise complete images.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CompleteSquare
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.PointedMorita.Proofs.CoCartesianComplete

/-!
# Completeness of composite algebras in the rows

Let the images of the row at `(0, …, 0)` form complete Segal spaces in a direction of the rows, over
every pointed finite set. Then the composite algebras in the rows are complete in this direction.

## Main results

* `HigherCat.isCompleteSegalSpace_rowAlgs_of_fibres`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat

open Bridge

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma) (I : Fin n → SimplexCategory)
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

/-- Composite algebras in the rows are complete in a direction in which they form a Segal space and
the images of the row at `(0, …, 0)` are complete over every pointed finite set. -/
theorem isCompleteSegalSpace_rowAlgs_of_fibres {s : SimplexCategory ⥤ (Fin m → SimplexCategory)}
    {J : SSet.{u}} (hT : IsSegalSpace (s.op ⋙ rowAlgs k I hπ hdeg ⋙ coreMaps J))
    (hE : ∀ (c : NFin.{u} _⦋0⦌) (j : ℕ),
      IsCompleteSegalSpace (s.op ⋙ fibreDiagram (imageRowProj π) c ⋙ coreMaps Δ[j])) :
    IsCompleteSegalSpace (s.op ⋙ rowAlgs k I hπ hdeg ⋙ coreMaps J) := by
  let F := fibreDiagram (ihomProj (NDelta.over.{u} I) (Functor.whiskerLeft s.op (imageRowProj π)))
    (homVertexEquiv _ NFin.{u} (valueBase k I))
  have h : IsCompleteSegalSpace (F ⋙ coreMaps J) :=
    isCompleteSegalSpace_fibreDiagram_ihom FinPtd.ofSegal.{u} FinPtd.toSegal.{u} rfl rfl
      (p := Functor.whiskerLeft s.op (imageRowProj π))
      (fun a => isCoCartesianFibration_imageRowProj (fun l => (hπ l).1) hdeg (s.op.obj a))
      (fun f e he => isCoCartesianEdge_imageRow_map (fun l => (hπ l).1) hdeg (s.op.map f) he)
      hE (NDelta.over.{u} I) J (valueBase k I)
  let v : s.op ⋙ rowAlgs k I hπ hdeg ⟶ F :=
    { app a := rowAlgValue π k I (s.obj a.unop)
      naturality a b f := rowAlgShift_value k I hπ hdeg (s.map f.unop) }
  have hv (l : Fin m → SimplexCategory) : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (InfinityCat.coreMap ((ihom J).map (rowAlgValue π k I l)))
      (InfinityCat.coreMap ((ihom J).map (rowAlgValue π k I l))) := by
    have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
    have := quasicategory_rowAlg (n := n) hπ k I l
    have h := isHomotopyPullback_diag_coreMap_rowAlgValue hπ (k := k) (I := I) (l := l) J
    rw [← SSet.coreMap_id] at h
    have h' := (isHomotopyPullback_coreMap_iff_sset rfl).2 h
    rwa [InfinityCat.coreMap_id] at h'
  have : SSet.KanComplex ((F ⋙ coreMaps J) _⦋0⦌) := h.1.1 0
  have : SSet.KanComplex ((F ⋙ coreMaps J) _⦋1⦌) := h.1.1 1
  exact isCompleteSegalSpace_of_square hT h (Functor.whiskerRight v (coreMaps J)) (𝟙 _)
    (hv (s.obj ⦋0⦌)) (hv (s.obj ⦋1⦌))
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left _))

end HigherCat
