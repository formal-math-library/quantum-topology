/-
Complete Segal spaces of pointed objects in the directions of the rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CompleteSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedSquares
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.InfinityCat.LinearTransform.Spans
import Canon.Lemmas.PointedMorita.Proofs.FibrewiseComplete

/-!
# Complete Segal spaces of pointed objects

A simplicial diagram of left fibrations with compatible strongly initial objects gives complete
Segal spaces of chains if its base does.  So the images of a pointed row at `(0, …, 0)` are complete
over every pointed finite set in the directions in which the images of the row are.

## Main results

* `HigherCat.isCompleteSegalSpace_comp_coreMaps_of_leftFibration`: left fibrations with initial
  objects.
* `HigherCat.isCompleteSegalSpace_fibreDiagram_imageRow_pointed`: pointed rows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.Bridge (coreMaps)

namespace HigherCat

open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

section LeftFibrations

variable {V V' : SimplicialObject SSet.{u}} [∀ a, Quasicategory (V.obj a)]
  [∀ a, Quasicategory (V'.obj a)]

/-- Left fibrations with compatible strongly initial objects over a simplicial diagram with complete
Segal spaces of chains have complete Segal spaces of chains. -/
theorem isCompleteSegalSpace_comp_coreMaps_of_leftFibration {U : V ⟶ V'}
    (hU : ∀ a, IsCoCartesianFibration (U.app a) ∧ ∀ e, IsCoCartesianEdge (U.app a) e)
    {z : ∀ a, (V.obj a) _⦋0⦌} (hz : ∀ a, IsStronglyInitial (z a))
    (hz' : ∀ {a b} (f : a ⟶ b), (V.map f).app _ (z a) = z b)
    (h : ∀ n : ℕ, IsCompleteSegalSpace (V' ⋙ coreMaps Δ[n])) (j : ℕ) :
    IsCompleteSegalSpace (V ⋙ coreMaps Δ[j]) := by
  have hs : IsSegalSpace (V ⋙ coreMaps Δ[j]) := by
    refine ⟨fun a => InfinityCat.kanComplex_core _, fun p q => ?_⟩
    have e := const_last_subinterval_eq p q (by omega) le_rfl
    exact Bridge.isHomotopyPullback_coreMap_ihom_of_leftFibration (hU _) (hU _) (hU _) (hU _)
      (hz _) (hz _) (hz _) (hz _) (U.naturality _) (U.naturality _) (U.naturality _)
      (U.naturality _) (by rw [← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp])
      (by rw [← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp]) (hz' _) (hz' _) (hz' _)
      (hz' _) (fun n => (h n).1.2 p q) j
  rw [isCompleteSegalSpace_comp_coreMaps_iff hs]
  have hUU (a) : IsCoCartesianFibration (U.app a ⊗ₘ U.app a) ∧
      ∀ e, IsCoCartesianEdge (U.app a ⊗ₘ U.app a) e :=
    ⟨(hU a).1.tensorHom (hU a).1, fun e => ((hU a).2 e.1).tensorHom ((hU a).2 e.2)⟩
  have hzz (a) : IsStronglyInitial (X := V.obj a ⊗ V.obj a) (z a, z a) := fun n σ hσ => by
    obtain ⟨τ, hτ⟩ := hz a n (σ ≫ fst _ _) (congrArg Prod.fst hσ)
    obtain ⟨τ', hτ'⟩ := hz a n (σ ≫ snd _ _) (congrArg Prod.snd hσ)
    exact ⟨lift τ τ', CartesianMonoidalCategory.hom_ext _ _ (by simpa) (by simpa)⟩
  refine Bridge.isHomotopyPullback_coreMap_ihom_of_leftFibration (hU _) (hU _) (hUU _) (hUU _)
    (hz _) (hz _) (hzz _) (hzz _) (U.naturality _) ?_ ?_ ?_ (map_const_comp_lift V)
    (map_const_comp_lift V') (hz' _) rfl (Prod.ext (hz' _) (hz' _)) (Prod.ext (hz' _) (hz' _))
    (fun n => (isCompleteSegalSpace_comp_coreMaps_iff (h n).1).1 (h n)) j
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SimplicialObject.σ]

end LeftFibrations

variable {m : ℕ} {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {U : 𝒱' ⟶ 𝒱} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

open Bridge

/-- If the images of the row at `(0, …, 0)` are complete over a pointed finite set in a direction of
the rows, so are those of the row of pointed objects. -/
theorem isCompleteSegalSpace_fibreDiagram_imageRow_pointed
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))
    (hS : IsSymmetricMonoidalComplete S) (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ)
    (i : Fin m) (l : Fin m → SimplexCategory)
    (hc : ∀ n : ℕ, IsCompleteSegalSpace
      ((sliceFunctor i l).op ⋙ SSet.fibreDiagram (imageRowProj π) c ⋙ coreMaps Δ[n])) :
    IsCompleteSegalSpace
      ((sliceFunctor i l).op ⋙ SSet.fibreDiagram (imageRowProj π') c ⋙ coreMaps Δ[j]) := by
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  obtain ⟨z, hz, hz'⟩ := exists_overFibre_initial h hU k
  let V := SSet.fibreDiagram (overImageForget U ≫ imageRowProj π) (NFin.pt.{u} k)
  let u : V ⟶ SSet.fibreDiagram (imageRowProj π) (NFin.pt k) :=
    { app l := overFibreForget π U k l.unop
      naturality _ _ f := overFibreMap_forget k f.unop }
  let v : SSet.fibreDiagram (imageRowProj π') (NFin.pt k) ⟶ V :=
    { app l := toOverFibre hU k l.unop
      naturality _ _ f := imageFibreMap_toOverFibre hU k f.unop }
  have hV (a) : Quasicategory (V.obj a) := quasicategory_overFibre hU h.1 k _
  have hV' (a) : Quasicategory (((sliceFunctor i l).op ⋙ V).obj a) := hV _
  have hπ (a) : Quasicategory (((sliceFunctor i l).op ⋙
      SSet.fibreDiagram (imageRowProj π) (NFin.pt k)).obj a) := quasicategory_imageFibre h.1 k _
  have hπ' (a) : Quasicategory ((SSet.fibreDiagram (imageRowProj π') (NFin.pt k)).obj a) :=
    quasicategory_imageFibre (fun l => (hU l).1) k _
  have hE : IsCompleteSegalSpace ((sliceFunctor i l).op ⋙ V ⋙ coreMaps Δ[j]) :=
    isCompleteSegalSpace_comp_coreMaps_of_leftFibration (V := (sliceFunctor i l).op ⋙ V)
      (U := Functor.whiskerLeft (sliceFunctor i l).op u)
      (fun a => isCoCartesianFibration_overFibreForget hU k _) (fun a => hz _) (fun f => hz' _) hc j
  have hv (l) : IsHomotopyPullback (𝟙 _) (𝟙 _) ((coreMaps Δ[j]).map (v.app l))
      ((coreMaps Δ[j]).map (v.app l)) := by
    have : Mono (v.app l) := mono_toOverFibre hU k l.unop
    rw [← CategoryTheory.Functor.map_id]
    refine (isHomotopyPullback_coreMap_iff_sset rfl).2 ?_
    rw [CategoryTheory.Functor.map_id, SSet.coreMap_id]
    exact isHomotopyPullback_diag_core_of_full (v.app l) (isFullImage_toOverFibre hU k l.unop) _
  have := hE.1.1 0
  have := hE.1.1 1
  exact isCompleteSegalSpace_of_square ⟨fun a => InfinityCat.kanComplex_core _, fun p q =>
    isHomotopyPullback_coreMap_imageFibre_segal_pointed hU hS h _ j i l p q⟩ hE
    (Functor.whiskerLeft _ (Functor.whiskerRight v _)) (𝟙 _) (hv _) (hv _)
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left _))

end HigherCat
