import Canon.HigherCat.SegalSpace.Sanity
import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherFusion.Condensation.ModelIndependence
import Canon.Lemmas.HigherFusion.Condensation.MonadExtension
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve
import Canon.Models.HigherFusion.Condensation.NerveFullSub

/-!
# Idempotents and condensation monads in nerves

In the nerve of a category with discrete levels every idempotent is a condensation monad, and
when this monad splits the idempotent splits.

## Main results

* `HigherFusion.exists_split_of_isCondensationComplete`: idempotents split in a category with a
  condensation complete nerve, once the walking 1-condensation exists.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- A map of the zero multi-index to `(a)` is a vertex. -/
theorem exists_eq_firstVertex {a : SimplexCategory} (v : zeroIndex 1 ⟶ firstIndex 0 a) :
    ∃ j, v = firstVertex 0 j := by
  refine ⟨(v 0).toOrderHom 0, funext fun i => ?_⟩
  fin_cases i
  exact SimplexCategory.eq_const_of_zero _

variable {C : Type u} [Category.{u} C]

/-- If two triangles share their short sides in the opposite order and the long side of one is
an identity, then the long side of the other is a split idempotent. -/
theorem exists_split_of_faces {a : C} (e : a ⟶ a) (u τ : ComposableArrows C 2)
    (h₂ : (nerve C).δ (2 : Fin 3) τ = (nerve C).δ (0 : Fin 3) u)
    (h₀ : (nerve C).δ (0 : Fin 3) τ = (nerve C).δ (2 : Fin 3) u)
    (h₁ : (nerve C).δ (1 : Fin 3) τ = ComposableArrows.mk₁ e)
    (h : (nerve C).δ (1 : Fin 3) u = ComposableArrows.mk₁ (𝟙 (u.obj 0))) :
    ∃ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b ∧ p ≫ j = e := by
  obtain ⟨u₀, u₁, u₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective u
  obtain ⟨t₀, t₁, t₂, f', g', rfl⟩ := ComposableArrows.mk₂_surjective τ
  obtain rfl : t₀ = u₁ := Functor.congr_obj h₂ 0
  obtain rfl : t₁ = u₂ := Functor.congr_obj h₂ 1
  obtain rfl : t₂ = t₀ := Functor.congr_obj h₀ 1
  obtain rfl : t₁ = u₀ := Functor.congr_obj h₀ 0
  obtain rfl : t₂ = a := Functor.congr_obj h₁ 0
  have e₂ := Functor.congr_hom h₂ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have e₀ := Functor.congr_hom h₀ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have e₁ := Functor.congr_hom h₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have e' := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change f' = eqToHom (rfl : t₂ = t₂) ≫ g ≫ eqToHom (rfl : t₁ = t₁) at e₂
  change g' = eqToHom (rfl : t₁ = t₁) ≫ f ≫ eqToHom (rfl : t₂ = t₂) at e₀
  change f' ≫ g' = eqToHom (rfl : t₂ = t₂) ≫ e ≫ eqToHom (rfl : t₂ = t₂) at e₁
  change f ≫ g = eqToHom (rfl : t₁ = t₁) ≫ 𝟙 t₁ ≫ eqToHom (rfl : t₁ = t₁) at e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₂ e₀ e₁ e'
  exact ⟨t₁, f', g', by rw [e₀, e₂]; exact e', e₁⟩

/-- The long side of a triangle with the sides of the walking retract in the opposite order is
the idempotent. -/
theorem δ_eq_idem (τ : ComposableArrows WalkingRetract.{u} 2)
    (h₂ : (nerve _).δ (2 : Fin 3) τ = (nerve _).δ (0 : Fin 3) retractChain)
    (h₀ : (nerve _).δ (0 : Fin 3) τ = (nerve _).δ (2 : Fin 3) retractChain) :
    (nerve _).δ (1 : Fin 3) τ = ComposableArrows.mk₁ WalkingRetract.idem := by
  obtain ⟨t₀, t₁, t₂, p, q, rfl⟩ := ComposableArrows.mk₂_surjective τ
  obtain rfl : t₀ = .big := Functor.congr_obj h₂ 0
  obtain rfl : t₁ = .small := Functor.congr_obj h₂ 1
  obtain rfl : t₂ = .big := Functor.congr_obj h₀ 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  change WalkingRetract.Hom _ _ at p q
  cases p
  cases q
  rfl

section Monad

variable {R : NUpleSimplicialSpace.{u} 1} (i : condensationPresentation.{u} 1 ⟶ R)

/-- The triangle `Y ⟶ X ⟶ Y` in a space under the presentation. -/
noncomputable def shapeTriangle : (R.obj (op (firstIndex 0 ⦋2⦌))) _⦋0⦌ :=
  generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ i)

/-- The vertices of the triangle are `Y`, `X`, `Y`. -/
theorem map_shapeTriangle :
    (R.map (firstVertex 0 (a := ⦋2⦌) 0).op).app (op ⦋0⦌) (shapeTriangle i) =
        objMap i (condensationPresentationY 1) ∧
      (R.map (firstVertex 0 (a := ⦋2⦌) 1).op).app (op ⦋0⦌) (shapeTriangle i) =
        objMap i (condensationPresentationX 1) ∧
      (R.map (firstVertex 0 (a := ⦋2⦌) 2).op).app (op ⦋0⦌) (shapeTriangle i) =
        objMap i (condensationPresentationY 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (generatorValue_representableMap_comp _ _).symm.trans ?_
    erw [← Category.assoc, (firstVertex_inl_loopTriangle 0).1, ← Category.assoc]
    rfl
  · refine (generatorValue_representableMap_comp _ _).symm.trans ?_
    erw [← Category.assoc, ← Category.assoc]
    rfl
  · refine (generatorValue_representableMap_comp _ _).symm.trans ?_
    erw [← Category.assoc, (firstVertex_inl_loopTriangle 0).2, ← Category.assoc]
    rfl

/-- An endomorphism of `X` in the walking condensation monad that is a composite of the two
arrows of the triangle. -/
theorem exists_monadArrow (hR : IsNFoldSegal R) :
    ∃ (t : (R.obj (op (firstIndex 0 ⦋2⦌))) _⦋0⦌)
      (z : ((modelMonad i).obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌),
      ((modelMonadι i).app _).app (op ⦋0⦌) z =
          (R.map (firstHom 0 (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) t ∧
        SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) t) =
          SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌)
            (shapeTriangle i)) ∧
        SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) t) =
          SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌)
            (shapeTriangle i)) := by
  obtain ⟨hv₀, hv₁, hv₂⟩ := map_shapeTriangle i
  have map_map : ∀ {a b c : Fin 1 → SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
      (x : (R.obj (op c)) _⦋0⦌), (R.map f.op).app (op ⦋0⦌) ((R.map g.op).app (op ⦋0⦌) x) =
        (R.map (f ≫ g).op).app (op ⦋0⦌) x := fun f g x => by
    rw [op_comp, R.map_comp]
    rfl
  obtain ⟨t, ht₁, ht₂⟩ := Condensation.exists_segalTriangle (hR.1.isSegalSpace_curry_comp_evaluation
      (zeroIndex 0))
    ((R.map (firstHom 0 (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) (shapeTriangle i))
    ((R.map (firstHom 0 (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) (shapeTriangle i)) (by
      change (R.map (firstHom 0 (SimplexCategory.δ (0 : Fin 2))).op).app (op ⦋0⦌) _ =
        (R.map (firstHom 0 (SimplexCategory.δ (1 : Fin 2))).op).app (op ⦋0⦌) _
      rw [map_map, map_map]
      have e₁ : firstHom 0 (SimplexCategory.δ (0 : Fin 2)) ≫ firstHom 0 (SimplexCategory.δ
          (0 : Fin 3)) = toZero (firstIndex 0 ⦋0⦌) ≫ firstVertex 0 (a := ⦋2⦌) 2 := by
        funext j
        fin_cases j
        apply SimplexCategory.Hom.ext
        ext x
        fin_cases x
        rfl
      have e₂ : firstHom 0 (SimplexCategory.δ (1 : Fin 2)) ≫ firstHom 0 (SimplexCategory.δ
          (2 : Fin 3)) = toZero (firstIndex 0 ⦋0⦌) ≫ firstVertex 0 (a := ⦋2⦌) 0 := by
        funext j
        fin_cases j
        apply SimplexCategory.Hom.ext
        ext x
        fin_cases x
        rfl
      rw [e₁, e₂, ← map_map, ← map_map, hv₂, hv₀])
  have hz : ∀ v : zeroIndex 1 ⟶ firstIndex 0 ⦋1⦌,
      SSet.π₀.mk ((R.map v.op).app (op ⦋0⦌)
        ((R.map (firstHom 0 (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) t)) =
        SSet.π₀.mk (objMap i (condensationPresentationX 1)) := by
    intro v
    obtain ⟨j, rfl⟩ := exists_eq_firstVertex v
    erw [map_map, firstVertex_comp_firstHom]
    fin_cases j
    · have h := congrArg (SSet.mapπ₀ (R.map (firstVertex 0 (a := ⦋1⦌) 0).op)) ht₁
      erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_map, map_map, firstVertex_comp_firstHom,
        firstVertex_comp_firstHom] at h
      exact h.trans (congrArg SSet.π₀.mk hv₁)
    · have h := congrArg (SSet.mapπ₀ (R.map (firstVertex 0 (a := ⦋1⦌) 1).op)) ht₂
      erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_map, map_map, firstVertex_comp_firstHom,
        firstVertex_comp_firstHom] at h
      exact h.trans (congrArg SSet.π₀.mk hv₁)
  exact ⟨t, ⟨_, fun v => mem_componentsSubcomplex_zero.2 (hz v)⟩, rfl, ht₁, ht₂⟩

/-- A map to a nerve that sends `X` to `big` restricts, on the walking condensation monad, to the
nerve of the endomorphisms of `big`. -/
theorem exists_monadMap (G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u}))
    (hG : i ≫ G = toWalkingRetract.{u}) :
    ∃ H : modelMonad i ⟶
        discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory),
      H ≫ discreteSpace.map (nerveMap WalkingRetract.IsEndOnly.ι) =
        modelMonadι i ≫ G := by
  refine exists_factor_nerve_fullSubcategory _ _ fun k x j => ?_
  let v : zeroIndex 1 ⟶ k.unop := fun l =>
    SimplexCategory.const ⦋0⦌ (k.unop l)
      (Fin.cast (by rw [Subsingleton.elim l 0]) j)
  have h := (mem_componentsSubcomplex_zero (b := (R.map v.op).app (op ⦋0⦌) x.1)).1 (x.2 v)
  have h' := congrArg (discreteHomEquiv (G.app (op (zeroIndex 1))))
    (Set.mem_singleton_iff.1 h)
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  have h'' : (G.app (op (zeroIndex 1))).app (op ⦋0⦌) (objMap i (condensationPresentationX 1)) =
      nerveEquiv.symm WalkingRetract.big :=
    (congrArg (fun f => objMap f (condensationPresentationX 1)) hG).trans objMap_toWalkingRetract_X
  have nat := congrArg (fun f => f.app (op ⦋0⦌) x.1) (G.naturality v.op)
  have key := congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
    (nat.symm.trans (h'.trans h''))
  exact key

/-- Naturality of a map to a nerve with discrete levels on the faces of a triangle. -/
theorem δ_app_eq {D : Type u} [Category.{u} D] (Φ : R ⟶ discreteSpace.obj (nerve D))
    (j : Fin 3) (t : (R.obj (op (firstIndex 0 ⦋2⦌))) _⦋0⦌) :
    (Φ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌)
        ((R.map (firstHom 0 (SimplexCategory.δ j)).op).app (op ⦋0⦌) t) =
      (nerve D).δ j ((Φ.app (op (firstIndex 0 ⦋2⦌))).app (op ⦋0⦌) t) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) t)
    (Φ.naturality (firstHom 0 (SimplexCategory.δ j)).op)
  exact h

end Monad

/-- The degenerate edge at the first vertex of a chain is an identity. -/
theorem const_eq_mk₁_id (u : ComposableArrows C 2) :
    (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op u) =
      ComposableArrows.mk₁ (𝟙 (u.obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change u.map (𝟙 (0 : Fin 3)) =
    eqToHom (rfl : u.obj 0 = u.obj 0) ≫ 𝟙 (u.obj 0) ≫ eqToHom (rfl : u.obj 0 = u.obj 0)
  simp

/-- The long side of a triangle of the presentation is sent to an identity. -/
theorem δ_one_eq_id (φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)) :
    (nerve C).δ (1 : Fin 3) (show ComposableArrows C 2 from
        generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)) =
      ComposableArrows.mk₁ (𝟙 ((show ComposableArrows C 2 from
        generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)).obj 0)) :=
  (hom_loopTriangle_eq φ).trans (const_eq_mk₁_id _)

/-- A condensation monad in the nerve of a category with discrete levels that is given, through
a map to the walking retract, by an idempotent splits only when the idempotent does. -/
theorem exists_split_of_splits {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hR : IsNFoldSegal R)
    (G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u})) (hG : i ≫ G = toWalkingRetract.{u})
    (H : modelMonad i ⟶
      discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))
    (hH : H ≫ discreteSpace.map (nerveMap WalkingRetract.IsEndOnly.ι) =
      modelMonadι i ≫ G)
    {a : C} (e : a ⟶ a) (w : e ≫ e = e)
    (hs : SplitsIn i (coherentNat.ofNatTrans
      (H ≫ discreteSpace.map (nerveMap (WalkingRetract.descIdem e w))))) :
    ∃ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b ∧ p ≫ j = e := by
  obtain ⟨ψ, hψ⟩ := hs
  obtain ⟨Ψ, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) ψ
  erw [coherentNat.precomp_ofNatTrans] at hψ
  have hΨ : modelMonadι i ≫ Ψ =
      H ≫ discreteSpace.map (nerveMap (WalkingRetract.descIdem e w)) :=
    natTrans_eq_of_π₀_mk_eq
      (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) hψ
  obtain ⟨t, z, hz, ht₂, ht₀⟩ := exists_monadArrow i hR
  have face : ∀ {D : Type u} [Category.{u} D] (Φ : R ⟶ discreteSpace.obj (nerve D))
      (j k : Fin 3),
      SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ j)).op).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((R.map (firstHom 0 (SimplexCategory.δ k)).op).app (op ⦋0⦌)
          (shapeTriangle i)) →
      (nerve D).δ j ((Φ.app (op (firstIndex 0 ⦋2⦌))).app (op ⦋0⦌) t) =
        (nerve D).δ k ((Φ.app (op (firstIndex 0 ⦋2⦌))).app (op ⦋0⦌) (shapeTriangle i)) := by
    intro D _ Φ j k h
    have h' := congrArg (discreteHomEquiv (Φ.app (op (firstIndex 0 ⦋1⦌)))) h
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
    exact (δ_app_eq Φ j t).symm.trans (h'.trans (δ_app_eq Φ k _))
  have long : ∀ {D : Type u} [Category.{u} D] (Φ : R ⟶ discreteSpace.obj (nerve D)),
      ((modelMonadι i ≫ Φ).app _).app (op ⦋0⦌) z =
        (nerve D).δ (1 : Fin 3) ((Φ.app (op (firstIndex 0 ⦋2⦌))).app (op ⦋0⦌) t) := by
    intro D _ Φ
    exact (congrArg ((Φ.app _).app (op ⦋0⦌)) hz).trans (δ_app_eq Φ 1 t)
  have hu : (G.app (op (firstIndex 0 ⦋2⦌))).app (op ⦋0⦌) (shapeTriangle i) =
      (show ((discreteSpace.obj (nerve WalkingRetract.{u})).obj
        (op (firstIndex 0 ⦋2⦌))) _⦋0⦌ from retractChain) := by
    refine Eq.trans (b := generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ i ≫ G)) rfl ?_
    erw [hG]
    erw [pushout.inl_desc, pushout.inl_desc]
    exact generatorValue_desc _
  have hidem := δ_eq_idem _ ((face G 2 0 ht₂).trans (congrArg ((nerve _).δ (0 : Fin 3)) hu))
    ((face G 0 2 ht₀).trans (congrArg ((nerve _).δ (2 : Fin 3)) hu))
  let E : ComposableArrows WalkingRetract.IsEndOnly.{u}.FullSubcategory 1 :=
    ComposableArrows.mk₁
      (ObjectProperty.homMk WalkingRetract.idem :
        (⟨.big, rfl⟩ : WalkingRetract.IsEndOnly.{u}.FullSubcategory) ⟶ ⟨.big, rfl⟩)
  have hHz : (H.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z =
      (show ((discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).obj
        (op (firstIndex 0 ⦋1⦌))) _⦋0⦌ from E) :=
    Condensation.injective_nerveMap_app _ _ (by
      refine ((congrArg (fun f => (f.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z) hH).trans
        ((long G).trans hidem)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl rfl)
  refine exists_split_of_faces e _ _ (face Ψ 2 0 ht₂) (face Ψ 0 2 ht₀) ?_ ?_
  · refine (long Ψ).symm.trans ?_
    refine (congrArg (fun f => (f.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z) hΨ).trans ?_
    refine (congrArg (fun x => ((nerveMap (WalkingRetract.descIdem e w)).app (op ⦋1⦌)) x)
      hHz).trans ?_
    exact ComposableArrows.ext₁ rfl rfl (by
      change e = eqToHom (rfl : a = a) ≫ e ≫ eqToHom (rfl : a = a)
      simp)
  · exact δ_one_eq_id (i ≫ Ψ)

/-- Over a Segal space with a map to the walking retract under the presentation, an idempotent
that does not split is a condensation monad that does not split. -/
theorem exists_not_splits {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hR : IsNFoldSegal R)
    (G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u})) (hG : i ≫ G = toWalkingRetract.{u})
    {a : C} (e : a ⟶ a) (w : e ≫ e = e)
    (h : ∀ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b → p ≫ j ≠ e) :
    ∃ φ : (coherentNat (modelMonad i) (discreteSpace.obj (nerve C))) _⦋0⦌,
      ¬ SplitsIn i φ := by
  obtain ⟨H, hH⟩ := exists_monadMap i G hG
  exact ⟨_, fun hs => by
    obtain ⟨b, p, j, h₁, h₂⟩ := exists_split_of_splits i hR G hG H hH e w hs
    exact h b p j h₁ h₂⟩

/-- If the nerve of a category with discrete levels is condensation complete and the walking
1-condensation exists, every idempotent of the category splits. -/
theorem exists_split_of_isCondensationComplete {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i)
    (hC : IsCondensationComplete (discreteSpace.obj (nerve C))) {a : C} (e : a ⟶ a)
    (w : e ≫ e = e) : ∃ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b ∧ p ≫ j = e := by
  obtain ⟨g, hg⟩ := (hi.2 _ WalkingRetract.isCompleteNFoldSegal_nerve).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans toWalkingRetract.{u}))
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective g
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) g
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hg
  have hG : i ≫ G = toWalkingRetract.{u} := natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) hg
  obtain ⟨H, hH⟩ := exists_monadMap i G hG
  exact exists_split_of_splits i hi.1.1 G hG H hH e w
    ((Condensation.forall_splitsIn_iff hi fun _ => discrete_kanComplex _).2 hC.2 _)

end HigherFusion
