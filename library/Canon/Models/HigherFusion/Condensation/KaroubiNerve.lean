import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherFusion.Condensation.ChainObjects
import Canon.Models.HigherFusion.Condensation.NerveSplitting
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Retractions in the idempotent completion

Let `C` be a category whose idempotent completion has no isomorphisms but identities. An object
`P` of the completion is a retract of exactly one object of `C`, in exactly one way. So a map of
the presentation of the walking 1-condensation into the nerve of the completion that sends `X`
into `C` is determined by the image of `Y`.

## Main results

* `HigherFusion.KaroubiNerve.exists_factor_toKaroubi`: maps with all vertices in `C` come from
  the nerve of `C`.
* `HigherFusion.KaroubiNerve.shapeHom_eq`: the maps out of the presentation.
-/

universe u

open CategoryTheory CategoryTheory.Idempotents Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

namespace HigherFusion.KaroubiNerve

variable {C : Type u} [Category.{u} C]

/-- The nerve with discrete levels. -/
abbrev discreteNerve (D : Type u) [Category.{u} D] : NUpleSimplicialSpace.{u} 1 :=
  discreteSpace.obj (nerve D)

/-- The inclusion of the nerve of `C` in that of its idempotent completion. -/
abbrev toKaroubiMap (C : Type u) [Category.{u} C] : discreteNerve C ⟶ discreteNerve (Karoubi C) :=
  discreteSpace.map (nerveMap (toKaroubi C))

/-- The underlying morphism of an identification of two objects. -/
theorem eqToHom_f {P Q : Karoubi C} (h : P = Q) :
    (eqToHom h).f = P.p ≫ eqToHom (congrArg Karoubi.X h) := by
  subst h
  simp

/-- The idempotents of equal objects. -/
theorem p_congr {P Q : Karoubi C} (h : P = Q) :
    Q.p = eqToHom (congrArg Karoubi.X h).symm ≫ P.p ≫ eqToHom (congrArg Karoubi.X h) := by
  subst h
  simp

/-- If the idempotent completion has no isomorphisms but identities, neither has `C`. -/
theorem forall_isIso_eq_eqToHom
    (hK : ∀ (P Q : Karoubi C) (f : P ⟶ Q), IsIso f → ∃ h : P = Q, f = eqToHom h) (a b : C)
    (f : a ⟶ b) (hf : IsIso f) : ∃ h : a = b, f = eqToHom h := by
  obtain ⟨h, e⟩ := hK _ _ ((toKaroubi C).map f) inferInstance
  refine ⟨congrArg Karoubi.X h, ?_⟩
  have := congrArg Karoubi.Hom.f e
  rw [eqToHom_f] at this
  simpa using this

/-- The nerve of `toKaroubi` is injective on chains. -/
theorem injective_nerveMap_toKaroubi (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap (toKaroubi C)).app k) := by
  intro s t h
  refine CategoryTheory.Functor.ext (fun i => congrArg Karoubi.X (Functor.congr_obj h i))
    fun i j g => ?_
  have := congrArg Karoubi.Hom.f (Functor.congr_hom h g)
  simp only [Karoubi.comp_f, eqToHom_f] at this
  change s.map g = (𝟙 (s.obj i) ≫ eqToHom _) ≫ t.map g ≫ 𝟙 (t.obj j) ≫ eqToHom _ at this
  simpa using this

/-- Maps into the nerve of `C` are determined by their composites into that of the completion. -/
theorem toKaroubiMap_cancel {W : NUpleSimplicialSpace.{u} 1} {H H' : W ⟶ discreteNerve C}
    (h : H ≫ toKaroubiMap C = H' ≫ toKaroubiMap C) : H = H' := by
  ext1
  funext k
  refine discrete_hom_ext fun x => injective_nerveMap_toKaroubi _ ?_
  exact congrArg (fun t => (t.app k).app (op ⦋0⦌) x) h

/-- The objects of `C` in the idempotent completion. -/
abbrev IsTrivial : ObjectProperty (Karoubi C) := fun P => P.p = 𝟙 P.X

/-- The category of these objects is `C`. -/
def forgetTrivial : (IsTrivial (C := C)).FullSubcategory ⥤ C where
  obj P := P.obj.X
  map f := f.hom.f
  map_id P := P.property
  map_comp _ _ := rfl

/-- A map into the nerve of the completion all whose vertices lie in `C` comes from the nerve of
`C`. -/
theorem exists_factor_toKaroubi {W : NUpleSimplicialSpace.{u} 1}
    (G : W ⟶ discreteNerve (Karoubi C))
    (hG : ∀ (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (W.obj k) _⦋0⦌)
      (i : Fin ((k.unop 0).len + 1)), IsTrivial ((show ComposableArrows (Karoubi C) (k.unop 0).len
        from (G.app k).app (op ⦋0⦌) x).obj i)) :
    ∃ H : W ⟶ discreteNerve C, H ≫ toKaroubiMap C = G := by
  obtain ⟨H, hH⟩ := exists_factor_nerve_fullSubcategory IsTrivial G hG
  have e : forgetTrivial ⋙ toKaroubi C = (IsTrivial (C := C)).ι :=
    CategoryTheory.Functor.ext
      (fun P => Karoubi.ext rfl (by simp [forgetTrivial, P.property]; rfl))
      fun P Q f => by
        ext
        erw [Karoubi.comp_f, Karoubi.comp_f, eqToHom_f, eqToHom_f]
        simp [forgetTrivial, Q.property]
  refine ⟨H ≫ discreteSpace.map (nerveMap forgetTrivial), ?_⟩
  rw [← hH, ← e, Category.assoc, toKaroubiMap, ← Functor.map_comp]
  rfl

/-- The retraction of `P` by its underlying object. -/
noncomputable def retraction (P : Karoubi C) : WalkingRetract.{u} ⥤ Karoubi C :=
  WalkingRetract.desc (Karoubi.decompId_p P) (Karoubi.decompId_i P) (Karoubi.decompId P).symm

/-- An object of the completion is a retract of only one object of `C`, in only one way. -/
theorem mk₂_retraction_eq
    (hK : ∀ (P Q : Karoubi C) (f : P ⟶ Q), IsIso f → ∃ h : P = Q, f = eqToHom h)
    {P Q : Karoubi C} (hQ : Q.p = 𝟙 Q.X) (g : P ⟶ Q) (f : Q ⟶ P) (w : g ≫ f = 𝟙 P) :
    ComposableArrows.mk₂ g f =
      ComposableArrows.mk₂ (Karoubi.decompId_i P) (Karoubi.decompId_p P) := by
  have wf : g.f ≫ f.f = P.p := congrArg Karoubi.Hom.f w
  let R : Karoubi C := ⟨Q.X, f.f ≫ g.f, by simp [reassoc_of% wf]⟩
  let m : P ⟶ R := ⟨g.f, by simp [R, reassoc_of% wf]⟩
  let m' : R ⟶ P := ⟨f.f, by simp [R, wf]⟩
  have hm : m ≫ m' = 𝟙 P := by ext; exact wf
  have hm' : m' ≫ m = 𝟙 R := by ext; rfl
  obtain ⟨h, e⟩ := hK P R m ⟨m', hm, hm'⟩
  have hX : P.X = Q.X := (congrArg Karoubi.X h :)
  have hg : g.f = P.p ≫ eqToHom hX := (congrArg Karoubi.Hom.f e).trans (eqToHom_f h)
  have hf : f.f = eqToHom hX.symm ≫ P.p := by
    have e' : m' = eqToHom h.symm := by
      have : eqToHom h.symm ≫ m = 𝟙 R := by rw [e, eqToHom_trans, eqToHom_refl]
      rw [← Category.id_comp m', ← this, Category.assoc, hm, Category.comp_id]
    refine (congrArg Karoubi.Hom.f e').trans ((eqToHom_f _).trans ?_)
    rw [p_congr h]
    simp
  have hQ' : Q = (P.X : Karoubi C) := Karoubi.ext hX.symm (by simp [hQ])
  refine ComposableArrows.ext₂ rfl hQ' rfl ?_ ?_
  · change g = eqToHom rfl ≫ Karoubi.decompId_i P ≫ eqToHom hQ'.symm
    ext
    simp [hg]
  · change f = eqToHom hQ' ≫ Karoubi.decompId_p P ≫ eqToHom rfl
    ext
    simp [hf, hQ]

/-- A map out of the presentation of the walking condensation that sends `X` into `C` is the
retraction of the image of `Y`. -/
theorem shapeHom_eq (hK : ∀ (P Q : Karoubi C) (f : P ⟶ Q), IsIso f → ∃ h : P = Q, f = eqToHom h)
    (φ : condensationPresentation.{u} 1 ⟶ discreteNerve (Karoubi C))
    (hX : IsTrivial (nerveEquiv (objMap φ (condensationPresentationX 1)))) :
    φ = toWalkingRetract ≫
      discreteSpace.map (nerveMap (retraction (nerveEquiv (objMap φ (condensationPresentationY
          1))))) := by
  refine shapeHom_ext ?_
  let u : ComposableArrows (Karoubi C) 2 := generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)
  have hh := δ_one_eq_id φ
  have h₀₂ : u.obj 2 = u.obj 0 := Functor.congr_obj hh 1
  have h' : u.map' 0 2 ≫ eqToHom h₀₂ = 𝟙 _ := by
    have := Functor.congr_hom hh (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    change u.map' 0 2 = _ ≫ 𝟙 _ ≫ _ at this
    refine (congrArg (· ≫ eqToHom h₀₂) this).trans ?_
    erw [Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_refl]
    rfl
  have hv : ∀ v : Fin 3, nerveEquiv (generatorValue (representableMap (firstVertex 0 (a := ⦋2⦌) v) ≫
      pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)) = u.obj v := fun v => by
    rw [generatorValue_representableMap_comp]
    rfl
  have hY : nerveEquiv (objMap φ (condensationPresentationY 1)) = u.obj 0 := by
    rw [← hv 0]
    have h₀ := congrArg (fun f => generatorValue (f ≫ pushout.inl _ _ ≫ φ))
      (firstVertex_inl_loopTriangle.{u} 0).1
    simp only [Category.assoc] at h₀
    exact congrArg nerveEquiv h₀.symm
  have hX' : IsTrivial (u.obj 1) := by
    have e : generatorValue (representableMap (firstVertex 0 (a := ⦋2⦌) 1) ≫
        pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ) = objMap φ (condensationPresentationX 1) := by
      simp only [← Category.assoc]
      rfl
    rw [← hv 1, e]
    exact hX
  rw [hY]
  refine Eq.trans (b := ComposableArrows.mk₂ (Karoubi.decompId_i (u.obj 0))
    (Karoubi.decompId_p (u.obj 0))) ?_ ?_
  · refine Eq.trans ?_ (mk₂_retraction_eq hK hX' (u.map' 0 1) (u.map' 1 2 ≫ eqToHom h₀₂)
      (by rw [← Category.assoc, ← u.map'_comp 0 1 2, h']))
    refine ComposableArrows.ext₂ rfl rfl h₀₂ ?_ ?_
    · change u.map' 0 1 = eqToHom rfl ≫ u.map' 0 1 ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · change u.map' 1 2 = eqToHom rfl ≫ (u.map' 1 2 ≫ eqToHom h₀₂) ≫ eqToHom h₀₂.symm
      simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]
  · refine Eq.trans ?_ (congrArg (fun x => (nerveMap (retraction (u.obj 0))).app (op ⦋2⦌) x)
      (show generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ toWalkingRetract.{u}) =
        retractChain from ?_)).symm
    · refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
      · change Karoubi.decompId_i (u.obj 0) =
          eqToHom rfl ≫ Karoubi.decompId_i (u.obj 0) ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      · change Karoubi.decompId_p (u.obj 0) =
          eqToHom rfl ≫ Karoubi.decompId_p (u.obj 0) ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · unfold toWalkingRetract
      erw [pushout.inl_desc, pushout.inl_desc]
      exact generatorValue_desc _

end HigherFusion.KaroubiNerve
