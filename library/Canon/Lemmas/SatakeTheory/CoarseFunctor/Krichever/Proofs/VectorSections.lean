import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FrameVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OriginClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Vectors at a point of a prestack as values of sections

Let `a` be a point of a prestack `P` over `Z`.  A vector over `P` in the pullback of a sheaf on `Z`
is a section of this pullback, and its vector at `a` is the pullback of the section.  The value of
this at a dg point of the point is the value of the section.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.vectorSection`, `SatakeTheory.CoarseFunctor.exists_vectorSection`: the
  section of a vector.
* `SatakeTheory.CoarseFunctor.sheafValueMap_pullSection`: values of pullbacks of sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Two composites around commutative squares. -/
theorem comp_eq_of_squares {D : Type*} [Category* D] {O O₁ O₂ O₃ A B B' B'' Q Q' M N : D}
    {δ : M ⟶ Q} {δ' : Q ⟶ M} (hδ : δ' ≫ δ = 𝟙 Q) {η : N ⟶ M} {t₁ : N ⟶ B''} {τ : B'' ⟶ B'}
    {c' : B' ⟶ Q} (h₁ : η ≫ δ = t₁ ≫ τ ≫ c') {v : O₂ ⟶ N} {t : O₂ ⟶ O₃} {w : O₃ ⟶ B''}
    (h₂ : v ≫ t₁ = t ≫ w) {j : O₃ ⟶ A} {u : A ⟶ B} {i' : B ⟶ B'} (h₃ : w ≫ τ = j ≫ u ≫ i')
    {c : B ⟶ Q'} {i : Q' ⟶ Q} (h₄ : i' ≫ c' = c ≫ i) {j₁ : O ⟶ O₁} {ε : O₁ ⟶ A} {e : O ⟶ O₂}
    (h₅ : j₁ ≫ ε = e ≫ t ≫ j) :
    (j₁ ≫ (ε ≫ u ≫ c) ≫ i ≫ δ') ≫ δ = (e ≫ v) ≫ η ≫ δ := by
  simp only [Category.assoc, hδ, h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, Category.comp_id,
    reassoc_of% h₅]

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the point does not vanish. -/
theorem id_unitObject_ne_zero : 𝟙 (unitObject (point k)) ≠ 0 := by
  intro h
  have h' : 𝟙 ((hoPull (toPoint (deRham (point k)))).obj (unitObject (point k))) = 0 := by
    rw [← CategoryTheory.Functor.map_id, h, Functor.map_zero]
  obtain ⟨σ, -⟩ : ∃ σ : k ≃+* End (unitObject (deRham (point k))), ∀ c,
      (hoEvaluation k).map (σ c) = hoScalar c _ :=
    exists_ringEquiv_end isShiftedField_structureSheaf
  rw [hoPull_obj_unitObject] at h'
  exact one_ne_zero (σ.injective ((map_one σ).trans (h'.trans (map_zero σ).symm)))

section Vectors

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {P Z : Prestack k} (a : point k ⟶ P) (p : P ⟶ Z)

/-- The section of a vector in the pullback of a sheaf. -/
def vectorSection {K : StableHomotopy (isStableCategory_qcoh Z)} {C : ColoursQCoh hm Z}
    (j : (toColours hm P).obj (unitObject P) ≅ 𝟙_ _) (i : (toColours hm Z).obj K ≅ C)
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj C) : unitObject P ⟶ (hoPull p).obj K :=
  (toColours hm P).preimage (j.hom ≫ u ≫ (pullbackColourMap hm p).map i.inv ≫
    (toColoursPull hm p).inv.app K)

variable {hm p} in
/-- Maps of sheaves act on the sections of vectors. -/
theorem map_vectorSection_comp {K K' : StableHomotopy (isStableCategory_qcoh Z)}
    {C : ColoursQCoh hm Z} (j : (toColours hm P).obj (unitObject P) ≅ 𝟙_ _)
    {i : (toColours hm Z).obj K ≅ C} (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj C) {φ : K ⟶ K'}
    {i' : C ⟶ (toColours hm Z).obj K'} (hφ : (toColours hm Z).map φ = i.hom ≫ i') :
    (toColours hm P).map (vectorSection hm p j i u ≫ (hoPull p).map φ) =
      j.hom ≫ u ≫ (pullbackColourMap hm p).map i' ≫ (toColoursPull hm p).inv.app K' := by
  have h₁ := (toColoursPull hm p).inv.naturality φ
  have h₂ : (pullbackColourMap hm p).map i.inv ≫ (toColours hm Z ⋙ pullbackColourMap hm p).map φ =
      (pullbackColourMap hm p).map i' := by
    refine ((pullbackColourMap hm p).map_comp _ _).symm.trans
      (congrArg (pullbackColourMap hm p).map ?_)
    rw [hφ, Iso.inv_hom_id_assoc]
  refine ((toColours hm P).map_comp _ _).trans ((congrArg (· ≫ _) (Functor.map_preimage _ _)).trans
    ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)

/-- **Vectors at a point are pullbacks of sections**, for some identification of the structure sheaf
with the unit. -/
theorem exists_vectorSection : ∃ j : (toColours hm P).obj (unitObject P) ≅ 𝟙_ _,
    ∀ {K : StableHomotopy (isStableCategory_qcoh Z)} {C : ColoursQCoh hm Z}
      (i : (toColours hm Z).obj K ≅ C) (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj C),
      pointVector hm i (vectorAt (colourPullbacks hm) a u) =
        pullSection a (vectorSection hm p j i u) ≫ (hoPullComp (Eq.refl (a ≫ p))).hom.app K := by
  let D := colourPullbacks hm
  have hD := isStrict_colourPullbacks hm
  let T := toColours hm (point k)
  let A := pullbackColourMap hm a
  let t := toColoursPull hm a
  obtain ⟨j₀⟩ := nonempty_toColours_unitObject_iso hm P
  let j₁ := (nonempty_toColours_unitObject_iso hm (point k)).some
  let h₀ : T.obj (unitObject (point k)) ≅ A.obj (𝟙_ _) :=
    T.mapIso (eqToIso (hoPull_obj_unitObject a).symm) ≪≫ t.app (unitObject P) ≪≫ A.mapIso j₀
  let f := T.preimageIso ((j₁ ≪≫ Functor.Monoidal.εIso A) ≪≫ h₀.symm)
  obtain ⟨c, hc⟩ := exists_eq_smul_unitObject f.hom
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact id_unitObject_ne_zero (by rw [← f.hom_inv_id, hc, zero_smul, Limits.zero_comp])
  let j : (toColours hm P).obj (unitObject P) ≅ 𝟙_ _ := (toColours hm P).mapIso
    ⟨c • 𝟙 _, c⁻¹ • 𝟙 _, by simp [smul_smul, hc₀], by simp [smul_smul, hc₀]⟩ ≪≫ j₀
  have h : j₁.hom ≫ Functor.LaxMonoidal.ε A = T.map (eqToHom (hoPull_obj_unitObject a).symm) ≫
      t.hom.app (unitObject P) ≫ A.map j.hom := by
    have h₁ : j₁.hom ≫ Functor.LaxMonoidal.ε A = T.map f.hom ≫ h₀.hom := by
      refine Eq.trans ?_ (congrArg (· ≫ h₀.hom) (T.map_preimage _).symm)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₀.inv_hom_id).trans
        (Category.comp_id _))).symm
    have h₂ : f.hom ≫ eqToHom (hoPull_obj_unitObject a).symm =
        eqToHom (hoPull_obj_unitObject a).symm ≫ (hoPull a).map (c • 𝟙 _) := by
      rw [hc, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp]
    have h₃ := t.hom.naturality (c • 𝟙 (unitObject P))
    have h₄ := congrArg T.map h₂
    rw [Functor.map_comp, Functor.map_comp] at h₄
    refine h₁.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans ?_))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (A.map_comp _ _).symm)
  refine ⟨j, fun {K C} i u => T.map_injective
    ((cancel_mono ((toColoursPull hm (a ≫ p)).hom.app K)).1 ?_)⟩
  have key := app_comp_of_eqToHom (hoPullComp (Eq.refl (a ≫ p))) (D.comp (Eq.refl (a ≫ p)))
    (toColoursPull hm p) t (toColoursPull hm (a ≫ p)) K
    (exists_hoPullComp_app _ K) (hD _ _) (exists_toColoursPull_app hm p K)
    (exists_toColoursPull_app hm a _) (exists_toColoursPull_app hm (a ≫ p) K)
  have h₁ : T.map (pointVector hm i (vectorAt D a u)) = j₁.hom ≫ (Functor.LaxMonoidal.ε A ≫
      A.map u ≫ (D.comp (Eq.refl (a ≫ p))).hom.app C) ≫ (pullbackColourMap hm (a ≫ p)).map i.inv ≫
        (toColoursPull hm (a ≫ p)).inv.app K := T.map_preimage _
  have h₂ : (toColours hm P).map (vectorSection hm p j i u) = j.hom ≫ u ≫
    (pullbackColourMap hm p).map i.inv ≫ (toColoursPull hm p).inv.app K := Functor.map_preimage _ _
  have h₃ := t.hom.naturality (vectorSection hm p j i u)
  have h₄ := (D.comp (Eq.refl (a ≫ p))).hom.naturality i.inv
  have h₅ : T.map (pullSection a (vectorSection hm p j i u)) =
      T.map (eqToHom (hoPull_obj_unitObject a).symm) ≫
        T.map ((hoPull a).map (vectorSection hm p j i u)) := T.map_comp _ _
  have h₆ : A.map ((toColours hm P).map (vectorSection hm p j i u)) ≫
      A.map ((toColoursPull hm p).hom.app K) = A.map j.hom ≫ A.map u ≫
        A.map ((pullbackColourMap hm p).map i.inv) := by
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp, h₂]
    simp
  refine (congrArg (· ≫ _) h₁).trans (Eq.trans ?_ ((congrArg (· ≫ _) ((T.map_comp _ _).trans
    (congrArg (· ≫ _) h₅))).trans (Category.assoc _ _ _)).symm)
  exact comp_eq_of_squares ((toColoursPull hm (a ≫ p)).inv_hom_id_app K) key h₃ h₆ h₄ h

end Vectors

section Values

variable {Y Y' Y'' : Prestack k} {f : Y'' ⟶ Y'} (g : Y' ⟶ Y)

/-- The homology of a pullback on the homotopy category of dg points. -/
theorem sheafPointHomology_pullback (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sheafPointHomology ((underlyingPullback g).app _ F) =
      mapHomotopyCategory ((truncation 2).map (dgPointsMap g)) ⋙ sheafPointHomology F := by
  have h : sheafSingle ((underlyingPullback g).app _ F) = dgPointsMap g ≫ sheafSingle F := by
    refine (cancel_mono (singleModules k).ι).1 ?_
    rw [Category.assoc, sheafSingle, sheafSingle, Subcomplex.lift_ι, Subcomplex.lift_ι,
      sectionMap_pullback]
  have h' : mapHomotopyCategory ((truncation 2).map (dgPointsMap g ≫ sheafSingle F)) =
      mapHomotopyCategory ((truncation 2).map (dgPointsMap g)) ⋙
        mapHomotopyCategory ((truncation 2).map (sheafSingle F)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [sheafPointHomology, h, h']
  rfl

variable {K : StableHomotopy (isStableCategory_qcoh Y)}

/-- Values of sections of equal sheaves. -/
theorem sectionValue_comp_eqToHom {K' : StableHomotopy (isStableCategory_qcoh Y)} (h : K' = K)
    (x : unitObject Y ⟶ K') (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    sectionValue K v (x ≫ eqToHom h) =
      (eqToHom (congrArg (fun K => sheafValue K v) h)).map (sectionValue K' v x) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

variable {g} {v : (dgPoints Y'' : SSet.{u + 1}) _⦋0⦌} {w : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}

/-- **The value of the pullback of a section**, along a map of points. -/
theorem sheafValueMap_pullSection (d : Edge ((dgPointsMap f).app (op ⦋0⦌) v) w)
    (x : unitObject Y' ⟶ (hoPull g).obj K) :
    (sheafValueMap K (d.map (dgPointsMap g))).map ((eqToHom (sheafValue_pullback (f ≫ g) K v)).map
        (sectionValue _ v (pullSection f x ≫ (hoPullComp (Eq.refl (f ≫ g))).hom.app K))) =
      (eqToHom (sheafValue_pullback g K w)).map (sectionValue _ w x) := by
  have h₁ : Arrow.mk (sheafValueMap ((hoPull g).obj K) d) =
      Arrow.mk (sheafValueMap K (d.map (dgPointsMap g))) :=
    congrArg (fun F => Arrow.mk (F.map (HomotopyCategory.homMk d.toTruncated)))
      (sheafPointHomology_pullback g K.as.as)
  obtain ⟨e, he⟩ := exists_hoPullComp_app (Eq.refl (f ≫ g)) K
  rw [he, sectionValue_comp_eqToHom]
  refine (congrArg _ (eqToHom_map_eqToHom_map _ _ (sheafValue_pullback f ((hoPull g).obj K) v)
    (sheafValue_pullback g K _) _)).trans ?_
  refine (congrArg _ (congrArg _ (sectionValue_pullSection f v x))).trans ?_
  refine (map_eqToHom_of_arrowMk h₁.symm _ (sheafValue_pullback g K w) _).trans ?_
  exact congrArg _ (sheafValueMap_sectionValue _ d x)

/-- The value of the pullback of a section, along a map of points and a map of sheaves. -/
theorem sheafValues_map_pullSection {d : Edge ((dgPointsMap f).app (op ⦋0⦌) v) w}
    {q : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {c : Edge ((dgPointsMap (f ≫ g)).app (op ⦋0⦌) v) q}
    {m : (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) w) :
      ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk q}
    (hc : HomotopyCategory.homMk c.toTruncated =
      HomotopyCategory.homMk (d.map (dgPointsMap g)).toTruncated ≫ m)
    (x : unitObject Y' ⟶ (hoPull g).obj K) {K' : StableHomotopy (isStableCategory_qcoh Y)}
    (φ : K ⟶ K') :
    (((sheafValues Y).map φ).app (HomotopyCategory.mk q)).map ((sheafValueMap K c).map
        ((eqToHom (sheafValue_pullback (f ≫ g) K v)).map (sectionValue _ v
          (pullSection f x ≫ (hoPullComp (Eq.refl (f ≫ g))).hom.app K)))) =
      ((sheafPointHomology K'.as.as).map m).map ((eqToHom (sheafValue_pullback g K' w)).map
        (sectionValue _ w (x ≫ (hoPull g).map φ))) := by
  let ψ := (sheafValues Y).map φ
  have h₁ : sheafValueMap K c = sheafValueMap K (d.map (dgPointsMap g)) ≫
      (sheafPointHomology K.as.as).map m :=
    (congrArg (sheafPointHomology K.as.as).map hc).trans (Functor.map_comp _ _ _)
  have h₂ : Arrow.mk (ψ.app (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) w))) =
      Arrow.mk (((sheafValues Y').map ((hoPull g).map φ)).app (HomotopyCategory.mk w)) :=
    congrArg (fun F => Arrow.mk (F.map φ)) (sheafValues_pullback g w)
  have e₁ : (ψ.app (HomotopyCategory.mk q)).map ((sheafValueMap K c).map
      ((eqToHom (sheafValue_pullback (f ≫ g) K v)).map (sectionValue _ v
        (pullSection f x ≫ (hoPullComp (Eq.refl (f ≫ g))).hom.app K)))) =
      (ψ.app (HomotopyCategory.mk q)).map (((sheafPointHomology K.as.as).map m).map
        ((eqToHom (sheafValue_pullback g K w)).map (sectionValue _ w x))) := by
    rw [h₁]
    exact congrArg (fun n => (ψ.app (HomotopyCategory.mk q)).map
      (((sheafPointHomology K.as.as).map m).map n)) (sheafValueMap_pullSection d x)
  have e₂ (n) : (ψ.app (HomotopyCategory.mk q)).map (((sheafPointHomology K.as.as).map m).map n) =
      ((sheafPointHomology K'.as.as).map m).map ((ψ.app (HomotopyCategory.mk _)).map n) :=
    congrArg (fun F => RingModule.Hom.map F n) (ψ.naturality m)
  have e₃ : (ψ.app (HomotopyCategory.mk _)).map ((eqToHom (sheafValue_pullback g K w)).map
      (sectionValue _ w x)) = (eqToHom (sheafValue_pullback g K' w)).map
        (sectionValue _ w (x ≫ (hoPull g).map φ)) :=
    (map_eqToHom_of_arrowMk h₂ _ (sheafValue_pullback g K' w) _).trans
      (congrArg _ (sheafValues_map_sectionValue _ x ((hoPull g).map φ)))
  exact e₁.trans ((e₂ _).trans (congrArg ((sheafPointHomology K'.as.as).map m).map e₃))

end Values

end SatakeTheory.CoarseFunctor

end
