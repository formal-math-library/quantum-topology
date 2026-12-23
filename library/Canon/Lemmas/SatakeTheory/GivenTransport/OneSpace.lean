import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# Natural equivalences of sections along a space as universal transformations

A natural equivalence of sections along a space is a universal transformation with one input.

## Main results

* `SatakeTheory.exists_isUniversalTransformation`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- The one projection from one point is the identity. -/
theorem rho_one (i : Fin 1) : FinPtd.rho.{w} 1 i = 𝟙 (FinPtd.of.{w} 1) :=
  funext fun j => (if_pos (Subsingleton.elim j i)).trans (congrArg some (Subsingleton.elim 0 j))

/-- Sending one point to one is the identity. -/
theorem fold_one : FinPtd.fold.{w} 1 = 𝟙 (FinPtd.of.{w} 1) :=
  funext fun j => congrArg some (Subsingleton.elim 0 j)

/-- An isomorphism over an identity is universal for the identity functor. -/
theorem isUniversalOver_of_isIso {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {R : C ⥤ C}
    (hR : R = 𝟭 C) {a : D} {φ : a ⟶ a} (hφ : φ = 𝟙 a) {x y : C} {θ : x ⟶ R.obj y} [IsIso θ]
    (hθ : P.IsHomLift φ θ) : IsUniversalOver P P R φ (𝟙 a) θ := by
  subst hR hφ
  intro W g hg
  rw [Category.comp_id] at hg
  refine ⟨inv θ ≫ g, ⟨?_, IsIso.hom_inv_id_assoc θ g⟩, fun f hf => ?_⟩
  · have := hθ
    rw [← Category.comp_id (𝟙 a)]
    infer_instance
  · exact (IsIso.eq_inv_comp θ).2 hf.2

variable {B E K L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {k : K ⟶ B}

/-- Pullback along the identity is the identity on homotopy categories. -/
theorem sectionsFunctor_id (k : K ⟶ B) :
    sectionsFunctor p (𝟙 K) (Category.id_comp k) = 𝟭 _ :=
  (congrArg (fun r => (SSet.hoFunctor.map r).toFunctor) (sectionsPullback_id p)).trans
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

/-- **A natural equivalence of sections along a space** is a universal transformation with one
input. -/
theorem exists_isUniversalTransformation [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p)
    {V N : L ⟶ (underlying (coCartesianSectionsProj p (k ▷ NFin.{w})) : SSet.{w})}
    (h : AreNaturallyEquivalent V N) :
    ∃ (x : L ⟶ sectionsOn p k) (pr : Fin 1 → (L ⊗ Δ[1] ⟶ sectionsOn p k))
      (u : L ⊗ Δ[1] ⟶ sectionsOn p k), IsUniversalTransformation
        (fun _ => V ≫ (underlying _).ι) (N ≫ (underlying _).ι) (𝟙 K) (Category.id_comp k) x pr
          u := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have hI := (hp.isCoCartesianFibration_familiesProj (g := k ▷ NFin.{w})).1
  have : Quasicategory (sectionsOn p k) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj p (k ▷ NFin.{w}))
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr₃, hr₄⟩ := exists_isTransport_id hI (areNaturallyEquivalent_refl V)
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu₃, hu₄⟩ := exists_isTransport_id hI h
  have hρ : ∀ i : Fin 1, (Edge.id (NFin.pt 1)).edge = (NFin.rho.{w} 1 i).edge := fun i => by
    rw [NFin.rho, rho_one, nerve.edgeMk_id]
    rfl
  have hf : (Edge.id (NFin.pt 1)).edge = (NFin.fold.{w} 1).edge := by
    rw [NFin.fold, fold_one, nerve.edgeMk_id]
    rfl
  have hu₄' : ι₁ ≫ u = (N ≫ (underlying _).ι) ≫
      sectionsPullback p (𝟙 K) (Category.id_comp k) := by
    rw [sectionsPullback_id, Category.comp_id, hu₄]
  refine ⟨V ≫ (underlying _).ι, fun _ => r, u, fun _ => hr₃, fun _ => hr₄,
    fun i => hρ i ▸ ⟨hr₁, hr₂⟩, hu₃, hu₄', hf ▸ hu₁, fun l => ?_⟩
  let e := MapEdge.component u hu₃ hu₄' l
  have he : (coCartesianSectionsProj p (k ▷ NFin.{w})).app _ e.edge =
      ComposableArrows.mk₁ (FinPtd.fold.{w} 1) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hu₁, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply, hf]
    rfl
  have hs := IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := coCartesianSectionsProj p (k ▷ NFin.{w})) (e := e) (hu₂ l) (FinPtd.fold.{w} 1) he
  have : IsIso (FinPtd.fold.{w} 1) := by
    rw [fold_one]
    infer_instance
  have hi := Functor.IsStronglyCocartesian.isIso_of_base_isIso (sectionsIndex p k)
    (FinPtd.fold.{w} 1) (HomotopyCategory.homMk e.toTruncated)
  exact @isUniversalOver_of_isIso _ _ _ _ _ _ (sectionsFunctor_id k) _ _ fold_one _ _ _ hi
    hs.toIsHomLift

end SatakeTheory

end
