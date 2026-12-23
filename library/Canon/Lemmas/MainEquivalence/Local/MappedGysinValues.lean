import Canon.Lemmas.MainEquivalence.Local.FullGysinValues
import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins

/-!
# Targets of Gysin maps under maps of categories with strata

A functor over the tuples of colours, given by exact functors that commute with transport, carries
the joins of values after arrows to such joins, and the targets of Gysin maps to such targets. If it
is fully faithful on the values at one label, then some of its maps over two labels are images as
soon as their restrictions to the complement of the diagonal vanish.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_attach`: images of joins after arrows.
* `SatakeTheory.MainEquivalence.IsGysinValue.map`: images of targets of Gysin maps.
* `SatakeTheory.MainEquivalence.exists_map_comp_eq_of_apart_attach`: maps that vanish off the
  diagonal.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v v' u u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad SatakeTheory.OneLabelFunctor
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {Ψ : 𝒳 ⥤ 𝒴} {hΨ : Ψ ⋙ Q = P}
  {hk : ∀ ⦃Y Z : FactorisationOperad.{w}⦄ (f : Y ⟶ Z) x, KeepsAt P Q Ψ f x} {hP : HasTuples P}
  {hQ : HasTuples Q} {R : OneLabelFunctor C P}

/-- **Added values** go to added values. -/
theorem exists_map_add {x : 𝒳} {X : FactorisationOperad.{w}} (hx : P.obj x = X) (V : C) :
    ∃ θ : (R.map hΨ hk hP hQ).add hQ (Ψ.obj x) V ⟶ Ψ.obj (R.add hP x V),
      Q.IsStronglyCocartesian (𝟙 (addStep X)) θ ∧
        θ ≫ Ψ.map (R.base hP x V) = (R.map hΨ hk hP hQ).base hQ (Ψ.obj x) V ∧
          θ ≫ Ψ.map (R.added hP x V) = (R.map hΨ hk hP hQ).added hQ (Ψ.obj x) V := by
  have hx' : Q.obj (Ψ.obj x) = X := (Functor.congr_obj hΨ x).trans hx
  have hb := hk _ _ _ (R.isStronglyCocartesian_base hP (V := V) hx)
  have ha := hk _ _ _ (R.isStronglyCocartesian_added hP (V := V) hx)
  have hb' := (R.map hΨ hk hP hQ).isStronglyCocartesian_base hQ (V := V) hx'
  have ha' := (R.map hΨ hk hP hQ).isStronglyCocartesian_added hQ (V := V) hx'
  obtain ⟨θ, ⟨hθ, e, e'⟩, -⟩ := hQ.existsUnique_added hb ha (h := 𝟙 _)
    (isHomLift_congr hb'.toIsHomLift (Category.id_comp _).symm)
    (isHomLift_congr ha'.toIsHomLift (Category.id_comp _).symm)
  refine ⟨θ, hQ.isStronglyCocartesian_added hb ha hθ ?_ ?_, e, e'⟩
  · rw [e, Category.id_comp]
    exact hb'
  · rw [e', Category.id_comp]
    exact ha'

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}
  {𝒯' : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯' X)]
  [∀ X, HasZeroObject (𝒯' X)] [∀ X, HasShift (𝒯' X) ℤ] [∀ X, Preadditive (𝒯' X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯' X) n).Additive] [∀ X, Pretriangulated (𝒯' X)]
  {T' : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯' X ⥤ 𝒯' Y} {h : HasColourStrata T}
  {h' : HasColourStrata T'} {M : h.stratification.Realisation P}
  {M' : h'.stratification.Realisation Q} {S : ∀ X, 𝒯 X ⥤ 𝒯' X}
  (α : ∀ X, M.incl X ⋙ Ψ ≅ S X ⋙ M'.incl X)
  (hα : ∀ X A, Q.IsHomLift (𝟙 X) ((α X).hom.app A))

include hα in
/-- **Joins of values after arrows** go to such joins. -/
theorem exists_map_attach {c : FactorisationColour.{w}} {hc : c.isHecke = true}
    {E E₁ J J₁ : 𝒯 (single c)} {t : E ⟶ E₁} {V : C} {j : c.Label}
    {i : R.add hP ((M.incl _).obj E) V ⟶ (M.incl _).obj J}
    (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i)
    {i₁ : R.add hP ((M.incl _).obj E₁) V ⟶ (M.incl _).obj J₁}
    (hi₁ : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i₁)
    {t' : J ⟶ J₁} (e : R.addMap hP ((M.incl _).map t) (𝟙 V) ≫ i₁ = i ≫ (M.incl _).map t') :
    ∃ (i' : (R.map hΨ hk hP hQ).add hQ ((M'.incl _).obj ((S _).obj E)) V ⟶
        (M'.incl _).obj ((S _).obj J))
      (i₁' : (R.map hΨ hk hP hQ).add hQ ((M'.incl _).obj ((S _).obj E₁)) V ⟶
        (M'.incl _).obj ((S _).obj J₁)),
      Q.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i' ∧
        Q.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i₁' ∧
          (R.map hΨ hk hP hQ).addMap hQ ((M'.incl _).map ((S _).map t)) (𝟙 V) ≫ i₁' =
            i' ≫ (M'.incl _).map ((S _).map t') := by
  let F := R.map hΨ hk hP hQ
  choose θ hθ h₁ h₂ using fun E : 𝒯 (single c) =>
    exists_map_add (hΨ := hΨ) (hk := hk) (hP := hP) (hQ := hQ) (R := R) (M.obj_incl E) V
  let ι {E J : 𝒯 (single c)} (i : R.add hP ((M.incl _).obj E) V ⟶ (M.incl _).obj J) :
      F.add hQ ((M'.incl _).obj ((S _).obj E)) V ⟶ (M'.incl _).obj ((S _).obj J) :=
    F.addMap hQ ((α _).inv.app E) (𝟙 V) ≫ θ E ≫ Ψ.map i ≫ (α _).hom.app J
  have hι {E J : 𝒯 (single c)} {i : R.add hP ((M.incl _).obj E) V ⟶ (M.incl _).obj J}
      (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i) :
      Q.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) (ι i) := by
    have hE : Q.IsHomLift (𝟙 (single c)) ((α _).app E).hom := hα _ E
    have hE' : Q.IsHomLift (𝟙 (single c)) ((α _).inv.app E) :=
      IsHomLift.lift_id_inv Q (single c) ((α _).app E)
    have hJ := hα _ J
    have h₁ := F.isStronglyCocartesian_addMap hQ (k := 𝟙 (single c)) (.of_isIso Q _
      ((α _).inv.app E)) V
    have h₂ := isStronglyCocartesian_comp (hk _ _ _ hi)
      (.of_isIso Q (𝟙 (single c)) ((α _).hom.app J)) (Category.comp_id _).symm
    exact isStronglyCocartesian_comp h₁ (isStronglyCocartesian_comp (hθ E) h₂
      (Category.id_comp _).symm) (by rw [mapStep_id, Category.id_comp])
  have key : F.addMap hQ (Ψ.map ((M.incl _).map t)) (𝟙 V) ≫ θ E₁ =
      θ E ≫ Ψ.map (R.addMap hP ((M.incl _).map t) (𝟙 V)) := by
    refine hQ.added_ext (hk _ _ _ (R.isStronglyCocartesian_base hP (M.obj_incl E₁)))
      (hk _ _ _ (R.isStronglyCocartesian_added hP (M.obj_incl E₁))) ?_ ?_
    · rw [Category.assoc, h₁, addMap_base, Category.assoc, ← Ψ.map_comp, addMap_base, Ψ.map_comp,
        reassoc_of% h₁]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂ E₁)).trans
        ((F.addMap_added hQ _ (𝟙 V)).trans ((congrArg _ (F.toFunctor.map_id V)).trans
          ((Category.comp_id _).trans ((h₂ E).symm.trans ?_)))))
      rw [Category.assoc, ← Ψ.map_comp, addMap_added, CategoryTheory.Functor.map_id,
        Category.comp_id]
  refine ⟨ι i, ι i₁, hι hi, hι hi₁, ?_⟩
  have hα₁ : (M'.incl _).map ((S _).map t) ≫ (α _).inv.app E₁ =
      (α _).inv.app E ≫ Ψ.map ((M.incl _).map t) := (α _).inv.naturality t
  have hα₂ : Ψ.map ((M.incl _).map t') ≫ (α _).hom.app J₁ =
      (α _).hom.app J ≫ (M'.incl _).map ((S _).map t') := (α _).hom.naturality t'
  dsimp only [ι]
  rw [← addMap_comp_left_assoc, hα₁, addMap_comp_left_assoc, reassoc_of% key, ← Ψ.map_comp_assoc, e,
    Ψ.map_comp_assoc, hα₂]
  simp only [Category.assoc]
  rfl

variable (hS : ∀ X, IsExactFunctor (S X))
  (hc : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y), Nonempty (T f ⋙ S Y ≅ S X ⋙ T' f))

include hα hS hc in
/-- **Targets of Gysin maps** go to such targets. -/
theorem IsGysinValue.map {V : C} {N : 𝒯 (single twoLabels)} (hN : IsGysinValue R M V N) :
    IsGysinValue (R.map hΨ hk hP hQ) M' V ((S _).obj N) := by
  obtain ⟨hN, A, i, hi, ⟨e⟩⟩ := hN
  refine ⟨fun {U r R' D} hr hD => ((hS _).isZero (hN hr hD)).of_iso ((hc r).some.app N).symm,
    (S _).obj A, Ψ.mapIso i ≪≫ (α _).app A, ?_, ?_⟩
  · exact isHomLift_comp (hk _ _ _ (.of_isIso P (𝟙 (steps 1)) i.hom)).toIsHomLift (hα _ A)
      (Category.id_comp _).symm
  · obtain ⟨s₁⟩ := (hS (steps 1)).nonempty_shiftIso A
    obtain ⟨s₂⟩ := (hS (steps 1)).nonempty_shiftIso (A⟦(1 : ℤ)⟧)
    exact ⟨((hc (mergeLabels 1)).some.app N).symm ≪≫ (S _).mapIso (e ≪≫
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app A) ≪≫ s₂ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso s₁ ≪≫
        ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app _).symm⟩

include hα in
/-- **Maps between shifted values** come from maps of the arguments. -/
theorem surjective_map_of_isFullyFaithful (hf : (R.map hΨ hk hP hQ).IsFullyFaithful)
    [(S (steps 1)).CommShift ℤ] {V W : C} {B A B' A' : 𝒯 (steps 1)}
    {b : R.toFunctor.obj V ≅ (M.incl _).obj B} (hb : P.IsHomLift (𝟙 (steps 1)) b.hom)
    {a : R.toFunctor.obj W ≅ (M.incl _).obj A} (ha : P.IsHomLift (𝟙 (steps 1)) a.hom)
    {n : ℤ} (e : B' ≅ B⟦n⟧) (e' : A' ≅ A⟦n⟧) :
    Function.Surjective ((S (steps 1)).map : (B' ⟶ A') → _) := fun g => by
  let G := S (steps 1)
  let d : G.obj B' ≅ (G.obj B)⟦n⟧ := G.mapIso e ≪≫ (G.commShiftIso n).app B
  let d' : G.obj A' ≅ (G.obj A)⟦n⟧ := G.mapIso e' ≪≫ (G.commShiftIso n).app A
  obtain ⟨g₀, hg₀⟩ := (shiftFunctor (𝒯' (steps 1)) n).map_surjective (d.inv ≫ g ≫ d'.hom)
  obtain ⟨u, hu⟩ : ∃ u : B ⟶ A, G.map u = g₀ := by
    have lift {x y z : 𝒴} {f : x ⟶ y} {g : y ⟶ z} (hf : Q.IsHomLift (𝟙 (steps 1)) f)
        (hg : Q.IsHomLift (𝟙 (steps 1)) g) : Q.IsHomLift (𝟙 (steps 1)) (f ≫ g) :=
      isHomLift_comp hf hg (Category.comp_id _).symm
    have hb' := (hk _ _ _ (.of_isIso P (𝟙 (steps 1)) b.hom)).toIsHomLift
    have ha' : P.IsHomLift (𝟙 (steps 1)) a.inv := IsHomLift.lift_id_inv P (steps 1) a
    have ha'' := (hk _ _ _ (.of_isIso P (𝟙 (steps 1)) a.inv)).toIsHomLift
    have hA : Q.IsHomLift (𝟙 (steps 1)) ((α _).app A).hom := hα _ A
    have hA' : Q.IsHomLift (𝟙 (steps 1)) ((α _).inv.app A) :=
      IsHomLift.lift_id_inv Q (steps 1) ((α _).app A)
    let ψ : Ψ.obj (R.toFunctor.obj V) ⟶ Ψ.obj (R.toFunctor.obj W) :=
      Ψ.map b.hom ≫ (α _).hom.app B ≫ (M'.incl _).map g₀ ≫ (α _).inv.app A ≫ Ψ.map a.inv
    obtain ⟨f, hf, -⟩ := hf (V := V) (W := W) ψ (lift hb' (lift (hα _ B) (lift (M'.isHomLift g₀)
      (lift hA' ha''))))
    obtain ⟨u, hu, -⟩ := M.existsUnique_map (b.inv ≫ R.toFunctor.map f ≫ a.hom)
      (isHomLift_comp (IsHomLift.lift_id_inv P (steps 1) b) (isHomLift_comp (R.isHomLift_map f) ha
        (Category.comp_id _).symm) (Category.comp_id _).symm)
    refine ⟨u, (M'.existsUnique_map _ (M'.isHomLift g₀)).unique ?_ rfl⟩
    have h₁ : Ψ.map ((M.incl _).map u) ≫ (α _).hom.app A = (α _).hom.app B ≫
      (M'.incl _).map (G.map u) := (α _).hom.naturality u
    have h₂ : Ψ.map (R.toFunctor.map f) = ψ := hf
    have h₃ : Ψ.map a.inv ≫ Ψ.map a.hom = 𝟙 _ := by rw [← Ψ.map_comp, a.inv_hom_id, Ψ.map_id]
    have h₄ : Ψ.map b.inv ≫ Ψ.map b.hom = 𝟙 _ := by rw [← Ψ.map_comp, b.inv_hom_id, Ψ.map_id]
    rw [← cancel_epi ((α _).hom.app B), ← h₁, hu, Ψ.map_comp, Ψ.map_comp, h₂]
    simp only [ψ, Category.assoc]
    rw [reassoc_of% h₄, reassoc_of% h₃, Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id _)
  have h₁ : G.map (e.hom ≫ u⟦n⟧' ≫ e'.inv) = d.hom ≫ (G.map u)⟦n⟧' ≫ d'.inv := by
    have := (Functor.commShiftIso_hom_naturality_assoc (F := G) u n
      ((G.commShiftIso n).inv.app A ≫ G.map e'.inv))
    simp only [d, d', Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Category.assoc, G.map_comp]
    rw [← this, Iso.hom_inv_id_app_assoc]
  refine ⟨e.hom ≫ u⟦n⟧' ≫ e'.inv, h₁.trans ?_⟩
  rw [hu, hg₀, Category.assoc, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
  exact Category.comp_id g

include hα hS hc in
/-- **Maps that vanish where the labels are apart** are images, if they go from the join of a value
after `J` to an object with a twice shifted value on the diagonal, and if one arrow `t` from `J` has
an image through which all maps to targets of Gysin maps go. They are even images of maps through
the join of the value after `t`. -/
theorem exists_map_comp_eq_of_apart_attach [RightRigidCategory C] [(S (steps 1)).CommShift ℤ]
    {𝒬 : ObjectProperty 𝒴} [∀ X, (𝒬.inverseImage (M'.incl X)).IsTriangulated]
    (h𝒬 : IsTupleClass Q 𝒬) (hF𝒬 : ∀ V, 𝒬 ((R.map hΨ hk hP hQ).toFunctor.obj V))
    (h𝒬' : IsStrataClass T' fun X => 𝒬.inverseImage (M'.incl X))
    (hF : (R.map hΨ hk hP hQ).KeepsUnitsIn 𝒬 hQ) (hf : (R.map hΨ hk hP hQ).IsFullyFaithful)
    (hs : R.KeepsTriangles hP M) (hs' : (R.map hΨ hk hP hQ).KeepsTriangles hQ M')
    {J N J' N' K : 𝒯 (single twoLabels)} {t : J ⟶ N} (hJ : 𝒬 ((M'.incl _).obj ((S _).obj J)))
    (hN : IsGysinValue R M (𝟙_ C) N)
    (ht : ∀ (W : C) L, IsGysinValue (R.map hΨ hk hP hQ) M' W L →
      Function.Surjective fun g : (S _).obj N ⟶ L => (S _).map t ≫ g) {V : C}
    {j : twoLabels.{w}.Label} {i : R.add hP ((M.incl _).obj J) V ⟶ (M.incl _).obj J'}
    (hi : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i)
    {i₁ : R.add hP ((M.incl _).obj N) V ⟶ (M.incl _).obj N'}
    (hi₁ : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i₁)
    {t' : J' ⟶ N'} (e : R.addMap hP ((M.incl _).map t) (𝟙 V) ≫ i₁ = i ≫ (M.incl _).map t') {W : C}
    (hK : ∃ (A : 𝒯 (steps 1)) (a : R.toFunctor.obj W ≅ (M.incl _).obj A),
      P.IsHomLift (𝟙 (steps 1)) a.hom ∧ Nonempty ((T (mergeLabels 1)).obj K ≅ A⟦(2 : ℤ)⟧))
    (φ : (S _).obj J' ⟶ (S _).obj K) (hφ : (T' (separateLabels 1)).map φ = 0) :
    ∃ g : N' ⟶ K, (S _).map (t' ≫ g) = φ := by
  have hN' := hN.attach hs hi₁
  obtain ⟨i', i₁', hi', hi₁', e'⟩ :=
    exists_map_attach (hΨ := hΨ) (hk := hk) (hQ := hQ) α hα hi hi₁ e
  obtain ⟨B, b, hb, ⟨eN⟩⟩ := hN'.2
  obtain ⟨A, a, ha, ⟨eK⟩⟩ := hK
  exact exists_map_comp_eq_of_apart h h' S hS hc (t := t') hN'.1 (fun {G} hG ⟨eG⟩ =>
    IsGysinValue.surjective_comp_attach_of_mem h𝒬 hF𝒬 h𝒬' hF hs' hJ
      (IsGysinValue.mem h𝒬 hF𝒬 h𝒬' (IsGysinValue.map α hα hS hc hN)) ht hi' hi₁' e'
        (IsGysinValue.map α hα hS hc ⟨hG, A, a, ha, ⟨eG ≪≫ eK⟩⟩))
    (surjective_map_of_isFullyFaithful α hα hf hb ha eN eK) φ hφ

end SatakeTheory.MainEquivalence
