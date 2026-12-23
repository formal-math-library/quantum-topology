import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.Torsor.AffinePointsDescent
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceSpaces
import Canon.Lemmas.SatakeTheory.OpenWindow.Ambient

/-!
# D-modules on the ambient of one moving label

A non-empty affine open of a curve over an algebraically closed field is the spectrum of a smooth
domain.  So the inverse image of D-modules from the lattice ambient to its product with the open is
fully faithful.

## Main results

* `SatakeTheory.OpenWindow.exists_iso_baseOver`: affine opens of the curve.
* `SatakeTheory.OpenWindow.bijective_map_transferDModule_snd`: the inverse image.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open LanglandsSatake (baseOver transferPullbackCongr transferPullbackCompIso)

namespace SatakeTheory.OpenWindow

/-- A functor between full subcategories is bijective on maps where the functor that it restricts
is so. -/
theorem bijective_map_lift {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C}
    {Q : ObjectProperty D} {T : C ⥤ D} {F : P.FullSubcategory ⥤ Q.FullSubcategory}
    {hT : ∀ M, Q ((P.ι ⋙ T).obj M)} (hF : F = Q.lift (P.ι ⋙ T) hT) {M M' : P.FullSubcategory}
    (h : Function.Bijective (T.map : (M.obj ⟶ M'.obj) → _)) :
    Function.Bijective (F.map : (M ⟶ M') → _) := by
  subst hF
  refine ⟨fun g g' e => ObjectProperty.hom_ext _ (h.1 (congrArg (·.hom) e)), fun g => ?_⟩
  obtain ⟨g', hg⟩ := h.2 g.hom
  exact ⟨ObjectProperty.homMk g', ObjectProperty.hom_ext _ hg⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} (hV : IsAffineOpen V) [Nonempty V]

include hV

/-- A non-empty affine open of the curve is the spectrum of a smooth domain with a point. -/
theorem exists_iso_baseOver : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C),
    Algebra.Smooth k C ∧ IsDomain C ∧ Nonempty (C →ₐ[k] k) ∧
      Nonempty (openCurve V ≅ baseOver k C) := by
  have : IsAffine (openCurve V).left := hV
  have : Smooth (openCurve V).hom := (smoothSeparatedFiniteType_openCurve V hV).1
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsIntegral (openCurve V).left := inferInstanceAs (IsIntegral V.toScheme)
  obtain ⟨C, _, _, ⟨e⟩⟩ := SchemeTorsor.exists_isoSpecAlgebra (openCurve V)
  let f : Spec (.of C) ⟶ (openCurve V).left := e.hom.left
  have : IsIso f := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Nonempty (Spec (.of C)) := ⟨e.inv.left (Classical.arbitrary V)⟩
  have : IsDomain C := (affine_isIntegral_iff (.of C)).1 (isIntegral_of_isOpenImmersion f)
  have hf : f ≫ (openCurve V).hom = Spec.map (CommRingCat.ofHom (algebraMap k C)) := Over.w e.hom
  have : Algebra.Smooth k C := RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1
    (hf ▸ (inferInstance : Smooth (f ≫ (openCurve V).hom))))
  exact ⟨C, _, _, this, ‹_›, LanglandsTheory.exists_algHom_of_finiteType, ⟨e.symm⟩⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

/-- **The inverse image from the lattice ambient** to its product with an affine open of the curve
is fully faithful. -/
theorem bijective_map_transferDModule_snd (M M' : DModule (ρ.latticeAmbient N k)) :
    Function.Bijective ((transferDModule (prod.snd : openAmbient V ρ N ⟶ _)).map :
      (M ⟶ M') → _) := by
  obtain ⟨C, _, _, _, _, ⟨ε⟩, ⟨e⟩⟩ := exists_iso_baseOver hV
  have : Smooth (openAmbient V ρ N).hom := (openAmbientSmooth V ρ N hV).property.1
  let i : openAmbient V ρ N ≅ baseOver k C ⨯ ρ.latticeAmbient N k := prod.mapIso e (Iso.refl _)
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget _).map i.inv))
  have : Smooth (baseOver k C ⨯ ρ.latticeAmbient N k).hom :=
    Over.w i.inv ▸ (inferInstance : Smooth (i.inv.left ≫ (openAmbient V ρ N).hom))
  refine bijective_map_lift (F := transferDModule prod.snd) (T := (transferBimodule
    (prod.snd : openAmbient V ρ N ⟶ _)).sheafTensorOnSheaves) rfl ⟨?_, ?_⟩
  · have hε : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ (baseOver k C).hom = 𝟙 _ :=
      (Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (CommRingCat.hom_ext ε.comp_algebraMap)).trans (Spec.map_id _))
    let s : ρ.latticeAmbient N k ⟶ openAmbient V ρ N := prod.lift
      (Over.homMk ((ρ.latticeAmbient N k).hom ≫ Spec.map (CommRingCat.ofHom ε.toRingHom)) (by
        rw [Category.assoc, hε, Category.comp_id]) ≫ e.inv) (𝟙 _)
    have : (transferBimodule (prod.snd : openAmbient V ρ N ⟶ _)).sheafTensorOnSheaves.Faithful :=
      Functor.Faithful.of_comp_iso (transferPullbackCompIso s prod.snd ≪≫
        transferPullbackCongr (prod.lift_snd _ _) ≪≫ sheafTensorTransferIdIso _)
    exact (transferBimodule (prod.snd : openAmbient V ρ N ⟶ _)).sheafTensorOnSheaves.map_injective
  · have h := LanglandsSatake.surjective_map_snd_pullback ρ N ε i
      (g := (prod.snd : openAmbient V ρ N ⟶ _)) (by simp [i]) M.property M'.property
    obtain ⟨m, hm⟩ : ∃ m, m = @CategoryTheory.Functor.map.{u, u, u + 1, u + 1} := ⟨_, rfl⟩
    rw [← hm] at h ⊢
    exact id h

end SatakeTheory.OpenWindow

end
