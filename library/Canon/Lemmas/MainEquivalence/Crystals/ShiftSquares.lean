import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Squares of exact functors commute with shifts

A functor of stable infinity-categories that preserves small colimits carries suspension squares to
suspension squares, so the functor on homotopy categories commutes with the shift in one way that
depends only on the functor. For a square of such functors that commutes strictly the two
composites commute with the shift in the same way.

## Main definition and results

* `SatakeTheory.StableHomotopy.commShift`: the commutation with shifts.
* `SatakeTheory.StableHomotopy.isTriangulated_commShift`: the functor is triangulated with it.
* `SatakeTheory.StableHomotopy.commShift_square`: squares.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory InfinityFoundations InfinityCat

noncomputable section

namespace CategoryTheory

/-- The image under a second functor of a connecting morphism. -/
theorem map_map_connecting {A B E : Type*} [Category* A] [Category* B] [Category* E] {sA : A ⥤ A}
    {sB : B ⥤ B} {sE : E ⥤ E} {L : A ⥤ B} {M : B ⥤ E} (e : sA ⋙ L ≅ L ⋙ sB)
    (f : sB ⋙ M ≅ M ⋙ sE) {U W : A} {x : U ⟶ sA.obj W} {N N' : B} {y : N ⟶ sB.obj N'}
    {b : L.obj U = N} {c : N' = L.obj W}
    (he : L.map x ≫ e.hom.app W = eqToHom b ≫ y ≫ sB.map (eqToHom c)) {P P' : E}
    {z : P ⟶ sE.obj P'} {b' : M.obj N = P} {c' : P' = M.obj N'}
    (hf : M.map y ≫ f.hom.app N' = eqToHom b' ≫ z ≫ sE.map (eqToHom c')) :
    M.map (L.map x) ≫ M.map (e.hom.app W) ≫ f.hom.app (L.obj W) =
      eqToHom ((congrArg M.obj b).trans b') ≫ z ≫
        sE.map (eqToHom (c'.trans (congrArg M.obj c))) := by
  subst b c
  rw [eqToHom_refl, eqToHom_refl, sB.map_id, Category.id_comp, Category.comp_id] at he
  rw [← M.map_comp_assoc, he, hf]

/-- Two ways in which equal functors commute with given endofunctors agree if they do so at enough
objects, up to identifications. -/
theorem app_comp_eqToHom_of_essSurj {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {sA : A ⥤ A} {sE : E ⥤ E} {H H' : A ⥤ E} (h : H = H') (α : sA ⋙ H ⟶ H ⋙ sE)
    (β : sA ⋙ H' ⟶ H' ⋙ sE) (S : B ⥤ A) [S.EssSurj]
    (hS : ∀ X, ∃ (U : A) (x : U ≅ sA.obj (S.obj X)) (P P' Q Q' : E) (z : P ⟶ sE.obj P')
      (z' : Q ⟶ sE.obj Q') (a : H.obj U = P) (a' : P' = H.obj (S.obj X)) (b : H'.obj U = Q)
      (b' : Q' = H'.obj (S.obj X)) (p : Q = P) (p' : P' = Q'),
      z' = eqToHom p ≫ z ≫ sE.map (eqToHom p') ∧
      H.map x.hom ≫ α.app (S.obj X) = eqToHom a ≫ z ≫ sE.map (eqToHom a') ∧
      H'.map x.hom ≫ β.app (S.obj X) = eqToHom b ≫ z' ≫ sE.map (eqToHom b')) (Y : A) :
    α.app Y ≫ sE.map (eqToHom (Functor.congr_obj h Y)) =
      eqToHom (Functor.congr_obj h (sA.obj Y)) ≫ β.app Y := by
  subst h
  have key (X : B) : α.app (S.obj X) = β.app (S.obj X) := by
    obtain ⟨U, x, P, P', Q, Q', z, z', a, a', b, b', p, p', rfl, h, h'⟩ := hS X
    subst a p p'
    rw [← cancel_epi (H.map x.hom), h, h']
    simp
  have hY := key (S.objPreimage Y)
  rw [eqToHom_refl, eqToHom_refl, sE.map_id, Category.id_comp]
  refine (Category.comp_id _).trans ?_
  rw [← cancel_epi ((sA ⋙ H).map (S.objObjPreimageIso Y).hom), α.naturality, β.naturality, hY]

end CategoryTheory

namespace InfinityCat

section

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
  (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
  (hF₀ : ∀ x, IsZeroVertex C x → IsZeroVertex D (F.app _ x))
  [HasShift (hoFunctor.obj C) ℤ] [HasShift (hoFunctor.obj D) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (ψ : SuspensionIso D (shiftFunctor (hoFunctor.obj D) (1 : ℤ)))

/-- The functor on homotopy categories commutes with the shift by suspension squares. -/
def IsSuspensionShift (e : shiftFunctor (hoFunctor.obj C) (1 : ℤ) ⋙ (hoFunctor.map F).toFunctor ≅
    (hoFunctor.map F).toFunctor ⋙ shiftFunctor (hoFunctor.obj D) (1 : ℤ)) : Prop :=
  ∀ X, (hoFunctor.map F).toFunctor.map (φ.inv.app X) ≫
    e.hom.app ((hoFunctor.map (suspensionSource C)).toFunctor.obj X) =
      eqToHom (congrArg (fun f => (hoFunctor.map f).toFunctor.obj X)
          (suspensionDiagramsMap_target hF hF₀)).symm ≫
        ψ.inv.app ((hoFunctor.map (suspensionDiagramsMap hF hF₀)).toFunctor.obj X) ≫
        (shiftFunctor (hoFunctor.obj D) (1 : ℤ)).map
          (eqToHom (congrArg (fun f => (hoFunctor.map f).toFunctor.obj X)
            (suspensionDiagramsMap_source hF hF₀)))

variable [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj D)] [Preadditive (hoFunctor.obj D)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D) n).Additive] [Pretriangulated (hoFunctor.obj D)]

/-- With this commutation the functor is triangulated. -/
theorem IsSuspensionShift.isTriangulated {e} (he : IsSuspensionShift hF hF₀ φ ψ e)
    (hdC : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hdD : ∀ T : Triangle (hoFunctor.obj D), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T) :
    letI := Functor.CommShift.ofOne e
    (hoFunctor.map F).toFunctor.IsTriangulated := by
  let := Functor.CommShift.ofOne e
  refine ⟨fun T hT => ?_⟩
  obtain ⟨K, hK, ⟨i⟩⟩ := (hdC T).1 hT
  have hK' := isCofiberDiagram_comp hF hF₀ hK
  refine isomorphic_distinguished _ ((hdD _).2 ⟨K ≫ F, hK', ⟨Iso.refl _⟩⟩) _
    ((hoFunctor.map F).toFunctor.mapTriangle.mapIso i ≪≫
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hout : (hoFunctor.map (suspensionDiagramsMap hF hF₀)).toFunctor.obj hK.outer = hK'.outer :=
      congrArg (hoObj (X := (suspensionDiagrams D : SSet.{u})))
        (Subtype.ext (ihom_map_app_diagramVertex _ F))
    have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams D : SSet.{u})) (h : a = b),
        ψ.inv.app b = eqToHom (congrArg _ h.symm) ≫ ψ.inv.app a ≫ eqToHom (congrArg _ h) := by
      rintro a _ rfl
      simp
    refine ((congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans (congrArg (fun i => _ ≫ i.hom.app _)
      (Functor.CommShift.ofOne_commShiftIso_one e)) ?_
    exact map_connecting _ _ _ e _ _ _ _ (he hK.outer) (congrArg _ hout) _ (key _ _ hout) _ _

end

variable {C D₀ D₁ E : SSet.{u}} [Quasicategory C] [Quasicategory D₀] [Quasicategory D₁]
  [Quasicategory E] {F₀ : C ⟶ D₀} {F₁ : C ⟶ D₁} {G₀ : D₀ ⟶ E} {G₁ : D₁ ⟶ E}
  [HasShift (hoFunctor.obj C) ℤ] [HasShift (hoFunctor.obj D₀) ℤ] [HasShift (hoFunctor.obj D₁) ℤ]
  [HasShift (hoFunctor.obj E) ℤ]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
  {ψ₀ : SuspensionIso D₀ (shiftFunctor (hoFunctor.obj D₀) (1 : ℤ))}
  {ψ₁ : SuspensionIso D₁ (shiftFunctor (hoFunctor.obj D₁) (1 : ℤ))}
  {χ : SuspensionIso E (shiftFunctor (hoFunctor.obj E) (1 : ℤ))}

/-- The two composites of a square commute with the shift in the same way. -/
theorem IsSuspensionShift.square (w : F₀ ≫ G₀ = F₁ ≫ G₁)
    {hF₀ hF₀' e₀} (h₀ : IsSuspensionShift (F := F₀) hF₀ hF₀' φ ψ₀ e₀)
    {hF₁ hF₁' e₁} (h₁ : IsSuspensionShift (F := F₁) hF₁ hF₁' φ ψ₁ e₁)
    {hG₀ hG₀' f₀} (k₀ : IsSuspensionShift (F := G₀) hG₀ hG₀' ψ₀ χ f₀)
    {hG₁ hG₁' f₁} (k₁ : IsSuspensionShift (F := G₁) hG₁ hG₁' ψ₁ χ f₁)
    [(hoFunctor.map (suspensionSource C)).toFunctor.EssSurj]
    (hw : (hoFunctor.map F₀).toFunctor ⋙ (hoFunctor.map G₀).toFunctor =
      (hoFunctor.map F₁).toFunctor ⋙ (hoFunctor.map G₁).toFunctor) (Y : hoFunctor.obj C) :
    (hoFunctor.map G₀).toFunctor.map (e₀.hom.app Y) ≫
        f₀.hom.app ((hoFunctor.map F₀).toFunctor.obj Y) ≫
          (eqToHom (Functor.congr_obj hw Y))⟦(1 : ℤ)⟧' =
      eqToHom (Functor.congr_obj hw (Y⟦(1 : ℤ)⟧)) ≫
        (hoFunctor.map G₁).toFunctor.map (e₁.hom.app Y) ≫
          f₁.hom.app ((hoFunctor.map F₁).toFunctor.obj Y) := by
  let α := Functor.whiskerRight e₀.hom (hoFunctor.map G₀).toFunctor ≫
    Functor.whiskerLeft (hoFunctor.map F₀).toFunctor f₀.hom
  let β := Functor.whiskerRight e₁.hom (hoFunctor.map G₁).toFunctor ≫
    Functor.whiskerLeft (hoFunctor.map F₁).toFunctor f₁.hom
  refine (Category.assoc _ _ _).symm.trans (app_comp_eqToHom_of_essSurj
    (sE := shiftFunctor _ (1 : ℤ)) hw α β (hoFunctor.map (suspensionSource C)).toFunctor
    (fun X => ?_) Y)
  have hΦ : (hoFunctor.map (suspensionDiagramsMap hG₁ hG₁')).toFunctor.obj
      ((hoFunctor.map (suspensionDiagramsMap hF₁ hF₁')).toFunctor.obj X) =
      (hoFunctor.map (suspensionDiagramsMap hG₀ hG₀')).toFunctor.obj
        ((hoFunctor.map (suspensionDiagramsMap hF₀ hF₀')).toFunctor.obj X) := by
    have h : suspensionDiagramsMap hF₁ hF₁' ≫ suspensionDiagramsMap hG₁ hG₁' =
        suspensionDiagramsMap hF₀ hF₀' ≫ suspensionDiagramsMap hG₀ hG₀' := by
      rw [← cancel_mono (suspensionDiagrams E).ι]
      have hι {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {F : A ⟶ B} (hF hF') :
          suspensionDiagramsMap (F := F) hF hF' ≫ (suspensionDiagrams B).ι =
            (suspensionDiagrams A).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F :=
        Subcomplex.lift_ι _ _
      simp only [Category.assoc, hι, reassoc_of% hι, ← Functor.map_comp, w]
    have h' := congrArg (fun f => (hoFunctor.map f).toFunctor.obj X) h
    simp only [Functor.map_comp] at h'
    exact h'
  have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams E : SSet.{u})) (h : b = a),
      χ.inv.app b = eqToHom (congrArg _ h) ≫ χ.inv.app a ≫
        (shiftFunctor _ (1 : ℤ)).map (eqToHom (congrArg _ h.symm)) := by
    rintro a _ rfl
    simp
  exact ⟨_, (φ.app X).symm, _, _, _, _, _, _, _, _, _, _, _, _, key _ _ hΦ,
    map_map_connecting e₀ f₀ (h₀ X) (k₀ _), map_map_connecting e₁ f₁ (h₁ X) (k₁ _)⟩

end InfinityCat

namespace SatakeTheory.StableHomotopy

variable {C D D' E : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}
  {hD' : IsStableCategory D'} {hE : IsStableCategory E}

/-- A functor that preserves small colimits commutes with the shift by suspension squares. -/
theorem exists_isSuspensionShift [UnivLE.{w, u}] {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    have := hC.quasicategory
    have := hD.quasicategory
    ∃ (h : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
      (h' : ∀ x, IsZeroVertex C x → IsZeroVertex D (F.app _ x))
      (e : shiftFunctor (StableHomotopy hC) (1 : ℤ) ⋙ map hC hD F ≅
        map hC hD F ⋙ shiftFunctor (StableHomotopy hD) (1 : ℤ)),
      letI := suspensionHasShift hC
      letI := suspensionHasShift hD
      IsSuspensionShift h h' (suspensionShiftIso hC) (suspensionShiftIso hD) e := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  have h := (preservesSmallColimits_iff F).1 hF (Λ[2, 0] : SSet.{u}) fun _ => inferInstance
  have h' (x) (hx : IsZeroVertex C x) : IsZeroVertex D (F.app _ x) :=
    isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero hx
  exact ⟨h, h', exists_shiftOneIso h h' (suspensionShiftIso hC) (suspensionShiftIso hD)
    hC.exists_zero (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)⟩

variable (hC hD) in
/-- The commutation with shifts of a functor that preserves small colimits. -/
@[implicit_reducible] def commShift [UnivLE.{w, u}] {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) : (map hC hD F).CommShift ℤ :=
  Functor.CommShift.ofOne
    (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose

/-- With this commutation it is triangulated. -/
theorem isTriangulated_commShift [UnivLE.{w, u}] {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    letI := commShift hC hD hF
    (map hC hD F).IsTriangulated := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := hasZeroObject_hoFunctor hD.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  have := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  exact IsSuspensionShift.isTriangulated _ _ _ _
    (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose_spec
    (fun _ => Iff.rfl) fun _ => Iff.rfl

/-- **The two composites of a square** of functors that preserve small colimits commute with the
shift by `1` in the same way. -/
theorem commShift_square [UnivLE.{w, u}] {F : C ⟶ D} {F' : C ⟶ D'} {G : D ⟶ E} {G' : D' ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) (hF' : SSet.PreservesSmallColimits.{w} F')
    (hG : SSet.PreservesSmallColimits.{w} G) (hG' : SSet.PreservesSmallColimits.{w} G')
    (w : F ≫ G = F' ≫ G') (h : map hC hD F ⋙ map hD hE G = map hC hD' F' ⋙ map hD' hE G')
    (X : StableHomotopy hC) :
    letI := commShift hC hD hF
    letI := commShift hC hD' hF'
    letI := commShift hD hE hG
    letI := commShift hD' hE hG'
    (map hD hE G).map (((map hC hD F).commShiftIso (1 : ℤ)).hom.app X) ≫
        ((map hD hE G).commShiftIso (1 : ℤ)).hom.app ((map hC hD F).obj X) ≫
          (eqToHom (Functor.congr_obj h X))⟦(1 : ℤ)⟧' =
      eqToHom (Functor.congr_obj h (X⟦(1 : ℤ)⟧)) ≫
        (map hD' hE G').map (((map hC hD' F').commShiftIso (1 : ℤ)).hom.app X) ≫
          ((map hD' hE G').commShiftIso (1 : ℤ)).hom.app ((map hC hD' F').obj X) := by
  have := hC.quasicategory
  have := hD.quasicategory
  have := hD'.quasicategory
  have := hE.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := suspensionHasShift hD'
  let := suspensionHasShift hE
  have := isEquivalence_hoFunctor_suspensionSource hC
  have e (C D) {hC : IsStableCategory C} {hD : IsStableCategory D} {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :=
    (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose_spec
  have key := IsSuspensionShift.square w (e C D hF) (e C D' hF') (e D E hG) (e D' E hG') h X
  have e' (C D) {hC : IsStableCategory C} {hD : IsStableCategory D} {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    @Functor.commShiftIso _ _ _ _ (map hC hD F) ℤ _ _ _ (commShift hC hD hF) 1 =
      (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose :=
    Functor.CommShift.ofOne_commShiftIso_one _
  rw [e', e', e', e']
  exact key

end SatakeTheory.StableHomotopy

end
