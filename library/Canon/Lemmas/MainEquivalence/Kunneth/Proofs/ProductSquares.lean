import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageCharts
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor

/-!
# Products with prestacks with compact units

Let the structure sheaf of a prestack `A` be compact over every algebra.  Then pushforward along the
projection from the product with `A` satisfies the projection formula, and the pushforward of an
inverse image from `A` is the inverse image of its global sections.

## Main results

* `MainEquivalence.nonempty_iso_comp_rightAdjoint`: couniversal arrows and right adjoints.
* `SatakeTheory.MainEquivalence.isPullback_dgPointsMap_toPoint`: the points of a product.
* `SatakeTheory.MainEquivalence.hasCompactUnits_dgPointsMap`: compact units.
* `SatakeTheory.MainEquivalence.exists_productSquare_of_hasCompactUnits`: base change and the
  projection formula.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  LanglandsSpectral
open DerivedGeometry.Prestack

namespace MainEquivalence

/-- Couniversal arrows along a functor with a right adjoint are values of the right adjoint. -/
theorem nonempty_iso_comp_rightAdjoint {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {κ : D ⥤ A} {T : A ⥤ C} {Q : D ⥤ C} (ε : κ ⋙ T ⟶ Q)
    (hε : ∀ N M, Function.Bijective fun g : N ⟶ κ.obj M => T.map g ≫ ε.app M) {R : C ⥤ A}
    (adj : T ⊣ R) : Nonempty (κ ≅ Q ⋙ R) := by
  let τ : κ ⟶ Q ⋙ R :=
    { app M := adj.homEquiv _ _ (ε.app M)
      naturality M M' f := by
        have h := ε.naturality f
        dsimp at h ⊢
        rw [← adj.homEquiv_naturality_left, h, adj.homEquiv_naturality_right] }
  have h (M) : IsIso (τ.app M) := by
    refine isIso_of_yoneda_map_bijective _ fun N => ?_
    refine (Function.Bijective.of_comp_iff' (adj.homEquiv _ _).symm.bijective _).1 ?_
    convert hε N M using 1
    funext g
    simp [τ, adj.homEquiv_counit, adj.homEquiv_unit]
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {P A W : Prestack k} {q₁ : P ⟶ A} {q₂ : P ⟶ W}
  (hq : IsIso (prod.lift q₁ q₂))

include hq

/-- The points of a product are those over the point. -/
theorem isPullback_dgPointsMap_toPoint : IsPullback (dgPointsMap q₁) (dgPointsMap q₂)
    (dgPointsMap (toPoint A)) (dgPointsMap (toPoint W)) := by
  have := isIso_algebra_point (k := k)
  let i := asIso (prod.lift q₁ q₂)
  let e : (dgPoints (prod A W) : SSet.{u + 1}) ≅ dgPoints P :=
    { hom := dgPointsMap i.inv
      inv := dgPointsMap i.hom
      hom_inv_id := by rw [← dgPointsMap_comp, i.inv_hom_id, dgPointsMap_id]
      inv_hom_id := by rw [← dgPointsMap_comp, i.hom_inv_id, dgPointsMap_id] }
  refine (isPullback_dgPointsMap_prod A W).flip.of_iso e (Iso.refl _) (Iso.refl _)
    (asIso (dgPoints.algebra (point k))).symm ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans ((congrArg dgPointsMap ((Iso.eq_inv_comp i).2
      (prod.lift_fst q₁ q₂))).trans (dgPointsMap_comp _ _))
  · exact (Category.comp_id _).trans ((congrArg dgPointsMap ((Iso.eq_inv_comp i).2
      (prod.lift_snd q₁ q₂))).trans (dgPointsMap_comp _ _))
  · exact ((Iso.comp_inv_eq (asIso (dgPoints.algebra (point k)))).2
      (dgPointsMap_algebra (toPoint A)).symm).trans (Category.id_comp _).symm
  · exact ((Iso.comp_inv_eq (asIso (dgPoints.algebra (point k)))).2
      (dgPointsMap_algebra (toPoint W)).symm).trans (Category.id_comp _).symm

omit hq in
/-- The projection from a product with a prestack with compact units has compact units. -/
theorem hasCompactUnits_dgPointsMap [CharZero k] [Quasicategory (DGAlgebra k)]
    (sq : IsPullback (dgPointsMap q₁) (dgPointsMap q₂) (dgPointsMap (toPoint A))
      (dgPointsMap (toPoint W)))
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra (point k))
        (dgPointsMap (toPoint A)) ∧
      HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra W)
        (dgPointsMap q₂) := by
  have := isIso_algebra_point (k := k)
  have h : IsPullback (𝟙 _) (dgPointsMap (toPoint A)) (dgPoints.algebra A)
      (dgPoints.algebra (point k)) :=
    .of_horiz_isIso ⟨(Category.id_comp _).trans (dgPointsMap_algebra _).symm⟩
  have h₁ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra (point k))
      (dgPointsMap (toPoint A)) := (Category.comp_id (dgPoints.algebra (point k))) ▸
    hA.of_isPullback h (leftFibrations_dgPointsAlgebra (point k))
  have h₂ := h₁.of_isPullback sq (leftFibrations_dgPointsMap (toPoint W) W.property)
  rw [dgPointsMap_algebra] at h₂
  exact ⟨h₁, h₂⟩

/-- **The square of a product with a prestack with compact units** satisfies base change and the
projection formula. -/
theorem exists_productSquare_of_hasCompactUnits [CharZero k] [Quasicategory (DGAlgebra k)]
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) :
    ∃ (Γ : sheafColours A ⥤ sheafColours (point k)) (_ : colourPullback (toPoint A) ⊣ Γ)
      (R : sheafColours P ⥤ sheafColours W) (adj : colourPullback q₂ ⊣ R),
      (∀ M N, IsIso (adj.projectionMapRight M N)) ∧
        Nonempty (Γ ⋙ colourPullback (toPoint W) ≅ colourPullback q₁ ⋙ R) := by
  have sq := isPullback_dgPointsMap_toPoint hq
  have hr : leftFibrations (Hom.points (toPoint A)) := A.property
  have hl : leftFibrations (dgPointsMap (toPoint A)) := leftFibrations_dgPointsMap _ hr
  have hl' : leftFibrations (dgPointsMap q₂) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hl
  obtain ⟨h₁, h₂⟩ := hasCompactUnits_dgPointsMap sq hA
  obtain ⟨Γ, adjΓ, -⟩ := exists_projection_of_hasCompactUnits hl h₁
  obtain ⟨R, adj, hR⟩ := exists_projection_of_hasCompactUnits hl' h₂
  refine ⟨Γ, adjΓ, R, adj, hR, ?_⟩
  have w : q₁ ≫ toPoint A = q₂ ≫ toPoint W := toPoint_ext _ _
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  let ε : (Γ ⋙ colourPullback (toPoint W)) ⋙ colourPullback q₂ ⟶ colourPullback q₁ :=
    Functor.whiskerLeft Γ e.inv ≫ Functor.whiskerRight adjΓ.counit (colourPullback q₁)
  refine _root_.MainEquivalence.nonempty_iso_comp_rightAdjoint ε (fun N M => ?_) adj
  have hc : IsDirectImage (toPoint A) (adjΓ.counit.app M) := fun V =>
    (congrArg Function.Bijective (funext fun φ => (adjΓ.homEquiv_counit (g := φ)).symm)).mpr
      (adjΓ.homEquiv V M).symm.bijective
  have he' : e.inv.app (Γ.obj M) = eqToHom (colourPullback_obj_eq w (Γ.obj M)).symm := by
    rw [← cancel_epi (e.hom.app (Γ.obj M)), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  have hε : ε.app M = MainEquivalence.pullImage w (adjΓ.counit.app M) :=
    congrArg (· ≫ (colourPullback q₁).map (adjΓ.counit.app M)) he'
  rw [hε]
  exact hc.pullImage_of_leftFibration hr (exists_pushforward_of_hasCompactUnits _ hl h₁).1 sq w N

end SatakeTheory.MainEquivalence

end
