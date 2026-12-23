/-
Complete Segal spaces of the images of the row at `(0, …, 0)`.
-/
import Canon.Lemmas.PointedMorita.Proofs.FibrewiseComplete

/-!
# Complete fibres of the images of a row

Let the rows present a complete `S`.  Over every pointed finite set the fibres of the images of the
row at `(0, …, 0)`, with the cores of maps out of any simplex, are the levels of `S` up to weak
equivalence.  So they are complete Segal spaces in every direction of the rows, when the later
entries of the multi-index are `0`.

## Main results

* `HigherCat.isHomotopyPullback_contracted_iff`: the square which says that a Segal space is
  complete is invariant under weak equivalences.
* `HigherCat.isCompleteSegalSpace_fibreDiagram_imageRow`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits InfinityCat
open CartesianMonoidalCategory (lift)

namespace HigherCat

open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

/-- A levelwise weak equivalence keeps the square which says that every map from the walking
isomorphism is constant up to homotopy. -/
theorem isHomotopyPullback_contracted_iff {X Y : SimplicialObject SSet.{u}} (η : X ⟶ Y)
    (hη : ∀ a, IsWeakEquivalence (η.app a)) :
    IsHomotopyPullback (X.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op)
        (lift (𝟙 (X _⦋0⦌)) (𝟙 (X _⦋0⦌)))
        (lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
          (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op)) (X.σ 0 ⊗ₘ X.σ 0) ↔
      IsHomotopyPullback (Y.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op)
        (lift (𝟙 (Y _⦋0⦌)) (𝟙 (Y _⦋0⦌)))
        (lift (Y.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
          (Y.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op)) (Y.σ 0 ⊗ₘ Y.σ 0) := by
  refine isHomotopyPullback_iff_of_isWeakEquivalence (hη _) (hη _)
    (isWeakEquivalence_tensorHom (hη _) (hη _)) (isWeakEquivalence_tensorHom (hη _) (hη _))
    (η.naturality _) ?_ ?_ ?_ (map_const_comp_lift X) (map_const_comp_lift Y)
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SimplicialObject.σ]

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

open Bridge

/-- If the rows present a complete `S`, the fibres of the images of the row at `(0, …, 0)` over a
pointed finite set are complete Segal spaces in every direction of the rows. -/
theorem isCompleteSegalSpace_fibreDiagram_imageRow (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ) (i : Fin m)
    (l : Fin m → SimplexCategory) :
    IsCompleteSegalSpace ((sliceFunctor i (zeroAfter i l)).op ⋙
      SSet.fibreDiagram (imageRowProj π) c ⋙ coreMaps Δ[j]) := by
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  obtain ⟨hπ, Y, B, ii, jj, ⟨ι, hι⟩, hwe⟩ := id h
  have hq (l) : Quasicategory (imageFibre π k l : SSet.{u}) := quasicategory_imageFibre hπ k l
  have hq' (a) : Quasicategory ((SSet.fibreDiagram (imageRowProj π) (NFin.pt.{u} k)).obj a) := hq _
  have hs : IsSegalSpace ((sliceFunctor i (zeroAfter i l)).op ⋙
      SSet.fibreDiagram (imageRowProj π) (NFin.pt.{u} k) ⋙ coreMaps Δ[j]) :=
    ⟨fun a => InfinityCat.kanComplex_core _, fun p q =>
      isHomotopyPullback_coreMap_imageFibre_segal hS h _ j i _ p q⟩
  rw [Checks.InvertibleArrows.isCompleteSegalSpace_iff hs]
  let u : Fin (0 + 1) → SimplexCategory := fun _ => ⦋j⦌
  let F := sliceFunctor (Fin.natAdd (0 + 1) i) (Fin.append u (zeroAfter i l))
  obtain ⟨hFu, hFl⟩ := sliceFunctor_append_take_drop u i (zeroAfter i l)
  have hu : ∀ a, (takeFunctor (0 + 1) m).obj (F.obj a) = u := fun a => Functor.congr_obj hFu a
  have hl : ∀ a, (dropFunctor (0 + 1) m).obj (F.obj a) = (sliceFunctor i (zeroAfter i l)).obj a :=
    fun a => Functor.congr_obj hFl a
  choose E hE₁ hE₂ using fun a => exists_levelEquiv hπ hι k (hu a) (hl a)
  have hgu : ∀ {a b : SimplexCategory} (φ : a ⟶ b),
      (takeFunctor (0 + 1) m).map (F.map φ) = eqToHom ((hu a).trans (hu b).symm) := fun φ =>
    (Functor.congr_hom hFu φ).trans (by simp)
  let e : F.op ⋙ Y.obj (k : SegalGamma) ⟶ (sliceFunctor i (zeroAfter i l)).op ⋙
      SSet.fibreDiagram (imageRowProj π) (NFin.pt.{u} k) ⋙ coreMaps Δ[j] :=
    { app a := E a.unop ≫ Subcomplex.homOfLE (core_eq_core _).ge
      naturality a b φ := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (levelEquiv_comm (hgu φ.unop)
          (Functor.congr_hom hFl φ.unop) (hE₂ _) (hE₂ _))).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (E a.unop ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm)
        exact (cancel_mono (InfinityCat.core _).ι).1 rfl }
  have hc (A : SSet.{u}) [Quasicategory A] :
      IsWeakEquivalence (Subcomplex.homOfLE (core_eq_core A).ge) :=
    have : IsIso (Subcomplex.homOfLE (core_eq_core A).ge) :=
      ⟨Subcomplex.homOfLE (core_eq_core A).le, rfl, rfl⟩
    isWeakEquivalence_of_isIso _
  have he (a) : IsWeakEquivalence (e.app a) := (hE₁ _).comp (hc _)
  have hX : IsCompleteSegalSpace (F.op ⋙ S.obj (k : SegalGamma)) := by
    have h := (hS.2 (k : SegalGamma)).2.2 (Fin.natAdd (0 + 1) i) (Fin.append u l)
    have hz : zeroAfter (Fin.natAdd (0 + 1) i) (Fin.append u l) =
        Fin.append u (zeroAfter i l) := funext fun s => by
      induction s using Fin.addCases with
      | left s =>
        have : ¬ Fin.natAdd (0 + 1) i < Fin.castAdd m s := by simp [Fin.lt_def]
        simp [zeroAfter, this]
      | right s => simp [zeroAfter]
    rwa [hz] at h
  refine (isHomotopyPullback_contracted_iff e he).1 ?_
  refine (isHomotopyPullback_contracted_iff (Functor.whiskerLeft F.op (jj.app (k : SegalGamma)))
    fun a => (hwe (k : SegalGamma) _).2).2 ?_
  exact (isHomotopyPullback_contracted_iff (Functor.whiskerLeft F.op (ii.app (k : SegalGamma)))
    fun a => (hwe (k : SegalGamma) _).1).1
      ((Checks.InvertibleArrows.isCompleteSegalSpace_iff hX.1).1 hX)

end HigherCat
