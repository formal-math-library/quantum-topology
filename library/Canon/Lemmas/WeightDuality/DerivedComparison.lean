import Canon.Lemmas.ComplementaryLemmas.StratifiedSpace.Support
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator

/-!
# Maps of complexes after an exact functor

Let `G` be an exact functor with an exact left adjoint `L`, and let `T` and `S` be exact
endofunctors with a transformation from `S G` to `G T`. If the adjoint map from `L S G` to `T` is an
isomorphism on the cohomology objects of a complex `N`, then a map from `T N` is determined by its
composite with the given transformation after `G`.

## Main definitions

* `WeightDuality.derivedSquare σ`: the transformation on complexes.
* `WeightDuality.counitSquare adj σ`: the adjoint transformation.

## Main results

* `WeightDuality.derivedSquare_naturality`
* `WeightDuality.eq_zero_of_derivedSquare`: maps of complexes that become zero.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {L : B ⥤ A} {G : A ⥤ B} (adj : L ⊣ G) {T : A ⥤ A} {S : B ⥤ B}
  [L.Additive] [G.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (σ : G ⋙ S ⟶ T ⋙ G)

/-- The transformation of the functors on complexes that a transformation of exact functors
gives. -/
def derivedSquare : G.mapDerivedCategory ⋙ S.mapDerivedCategory ⟶
    T.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  (G.mapDerivedComp S).inv ≫ NatTrans.mapDerived σ ≫ (T.mapDerivedComp G).hom

/-- The transformation on the class of a complex. -/
theorem derivedSquare_app_Q (K : CochainComplex A ℤ) :
    (derivedSquare σ).app (Q.obj K) ≫
        G.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
          G.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex _).obj K) =
      (S.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        S.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex _).obj K)) ≫
          Q.map ((NatTrans.mapHomologicalComplex σ _).app K) := by
  have key {X Y Z U V W : DerivedCategory B} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ U) (f : V ≅ U)
      (g : V ≅ W) : (a ≫ (b ≫ c ≫ f.inv) ≫ g.hom) ≫ g.inv ≫ f.hom = (a ≫ b) ≫ c := by simp
  refine (congrArg ((derivedSquare σ).app (Q.obj K) ≫ ·) (mapDerivedComp_app_Q T G K).symm).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ Q.map ((NatTrans.mapHomologicalComplex σ _).app K))
    (mapDerivedComp_app_Q G S K))
  refine Eq.trans ?_ (key _ _ _ ((T ⋙ G).mapDerivedCategoryFactors.app K)
    ((T.mapDerivedComp G).app (Q.obj K)))
  exact congrArg (fun t ↦ ((G.mapDerivedComp S).inv.app (Q.obj K) ≫ t ≫
    (T.mapDerivedComp G).hom.app (Q.obj K)) ≫ (T.mapDerivedComp G).inv.app (Q.obj K) ≫
      (T ⋙ G).mapDerivedCategoryFactors.hom.app K) (NatTrans.mapDerived_app σ K)

section

/-- The last face of a cube of maps commutes, if the other faces do. -/
theorem comp_eq_of_squares {D D' : Type*} [Category* D] [Category* D'] (G : D ⥤ D')
    {X₁ X₂ X₃ X₄ : D} {t : X₁ ≅ X₂} {b : X₃ ⟶ X₁} {t' : X₃ ≅ X₄} {qβ : X₄ ⟶ X₂}
    (h₄ : b = t'.hom ≫ qβ ≫ t.inv)
    {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ : D'} {a : Y₁ ⟶ Y₂} {q : Y₂ ⟶ G.obj X₁} {g' : G.obj X₂ ≅ Y₃}
    {sg : Y₂ ⟶ Y₄} {s : Y₄ ≅ Y₅} {m : Y₅ ⟶ Y₃} (h₁ : q ≫ G.map t.hom ≫ g'.hom = (sg ≫ s.hom) ≫ m)
    {p : Y₁ ⟶ Y₆} {α : Y₆ ⟶ Y₄} (n₁ : p ≫ α = a ≫ sg) {s' : Y₆ ≅ Y₇} {qα : Y₇ ⟶ Y₅}
    (h₃ : α = s'.hom ≫ qα ≫ s.inv) {q' : Y₁ ⟶ G.obj X₃} {g'' : G.obj X₄ ⟶ Y₈} {m' : Y₇ ⟶ Y₈}
    (h₂ : q' ≫ G.map t'.hom ≫ g'' = (p ≫ s'.hom) ≫ m') {c : Y₈ ⟶ Y₃}
    (n₂ : G.map qβ ≫ g'.hom = g'' ≫ c) (h : qα ≫ m = m' ≫ c) : a ≫ q = q' ≫ G.map b := by
  subst h₄ h₃
  rw [← cancel_mono (G.map t.hom ≫ g'.hom), Category.assoc, h₁, Category.assoc sg,
    ← reassoc_of% n₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h, Functor.map_comp] at h₂ ⊢
  rw [← reassoc_of% h₂, ← n₂, ← G.map_comp_assoc t.inv, t.inv_hom_id]
  simp

variable {T' : A ⥤ A} {S' : B ⥤ B} [T'.Additive] [S'.Additive] [PreservesFiniteLimits T']
  [PreservesFiniteColimits T'] [PreservesFiniteLimits S'] [PreservesFiniteColimits S']
  {σ} {σ' : G ⋙ S' ⟶ T' ⋙ G} (α : S' ⟶ S) (β : T' ⟶ T)

/-- The transformation is natural in the functors. -/
theorem derivedSquare_naturality
    (h : ∀ X, α.app (G.obj X) ≫ σ.app X = σ'.app X ≫ G.map (β.app X)) (N : DerivedCategory A) :
    (NatTrans.mapDerived α).app (G.mapDerivedCategory.obj N) ≫ (derivedSquare σ).app N =
      (derivedSquare σ').app N ≫ G.mapDerivedCategory.map ((NatTrans.mapDerived β).app N) := by
  suffices h' : Functor.whiskerLeft G.mapDerivedCategory (NatTrans.mapDerived α) ≫
      derivedSquare σ = derivedSquare σ' ≫
        Functor.whiskerRight (NatTrans.mapDerived β) G.mapDerivedCategory from congr_app h' N
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K ↦ ?_
  have h₁ := derivedSquare_app_Q σ K
  have h₂ := derivedSquare_app_Q σ' K
  have h₃ := NatTrans.mapDerived_app α ((G.mapHomologicalComplex _).obj K)
  have h₄ := NatTrans.mapDerived_app β K
  have n₁ := (NatTrans.mapDerived α).naturality (G.mapDerivedCategoryFactors.hom.app K)
  have n₂ := G.mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K)
  have h₅ : (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
      ((G.mapHomologicalComplex _).obj K) ≫ (NatTrans.mapHomologicalComplex σ _).app K =
        (NatTrans.mapHomologicalComplex σ' _).app K ≫ (G.mapHomologicalComplex _).map
          ((NatTrans.mapHomologicalComplex β _).app K) :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ h _
  exact comp_eq_of_squares G.mapDerivedCategory (t := T.mapDerivedCategoryFactors.app K)
    (t' := T'.mapDerivedCategoryFactors.app K) h₄
    (g' := G.mapDerivedCategoryFactors.app ((T.mapHomologicalComplex _).obj K))
    (s := S.mapDerivedCategoryFactors.app ((G.mapHomologicalComplex _).obj K)) h₁ n₁
    (s' := S'.mapDerivedCategoryFactors.app ((G.mapHomologicalComplex _).obj K)) h₃ h₂ n₂
    ((Q.map_comp _ _).symm.trans ((congrArg Q.map h₅).trans (Q.map_comp _ _)))

end

/-- The composite of the transformation with the counit, on all complexes. -/
def derivedCounit : (G.mapDerivedCategory ⋙ S.mapDerivedCategory) ⋙ L.mapDerivedCategory ⟶
    T.mapDerivedCategory :=
  Functor.whiskerRight (derivedSquare σ) L.mapDerivedCategory ≫
    Functor.whiskerLeft T.mapDerivedCategory adj.mapDerived.counit

/-- The composite of the transformation with the counit, on objects. -/
def counitSquare : (G ⋙ S) ⋙ L ⟶ T :=
  Functor.whiskerRight σ L ≫ Functor.whiskerLeft T adj.counit

theorem derivedCounit_app_Q (K : CochainComplex A ℤ) :
    (derivedCounit adj σ).app (Q.obj K) ≫ T.mapDerivedCategoryFactors.hom.app K =
      (L.mapDerivedCategory.map (S.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        S.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex _).obj K)) ≫
          L.mapDerivedCategoryFactors.hom.app _) ≫
            Q.map ((NatTrans.mapHomologicalComplex (counitSquare adj σ) _).app K) := by
  have h₁ := congrArg L.mapDerivedCategory.map (derivedSquare_app_Q σ K)
  have h₂ := adj.mapDerived.counit.naturality (T.mapDerivedCategoryFactors.hom.app K)
  have h₃ : adj.mapDerived.counit.app (Q.obj ((T.mapHomologicalComplex _).obj K)) =
      L.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app _) ≫
        L.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (adj.mapComplexes.counit.app _) := by
    unfold Adjunction.mapDerived
    rw [Adjunction.localization_counit_app]
    rfl
  have h₄ := L.mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app K)
  have h₅ : Q.map ((NatTrans.mapHomologicalComplex (counitSquare adj σ) _).app K) =
      Q.map ((L.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex σ _).app K)) ≫
        Q.map (adj.mapComplexes.counit.app ((T.mapHomologicalComplex _).obj K)) :=
    (congrArg Q.map (HomologicalComplex.hom_ext _ _ fun _ ↦ rfl)).trans
      (Q.map_comp ((L.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex σ _).app K))
        (adj.mapComplexes.counit.app ((T.mapHomologicalComplex _).obj K)))
  have key {D : Type _} [Category D] {D' : Type _} [Category D'] (L : D ⥤ D') {X₁ X₂ X₃ X₄ X₅ : D}
      {Y₁ Y₂ Y₃ Y₄ : D'} {x : X₁ ⟶ X₂} {t : X₂ ⟶ X₃} {g : X₃ ⟶ X₄} {a : X₁ ⟶ X₅} {m : X₅ ⟶ X₄}
      (h₁ : L.map (x ≫ t ≫ g) = L.map (a ≫ m)) {ε : L.obj X₂ ⟶ Y₁} {t' : Y₁ ⟶ Y₂}
      {ε' : L.obj X₃ ⟶ Y₂} (h₂ : L.map t ≫ ε' = ε ≫ t') {l : L.obj X₄ ⟶ Y₃} {e : Y₃ ⟶ Y₂}
      (h₃ : ε' = L.map g ≫ l ≫ e) {l' : L.obj X₅ ⟶ Y₄} {m' : Y₄ ⟶ Y₃}
      (h₄ : L.map m ≫ l = l' ≫ m') {τ : Y₄ ⟶ Y₂} (h₅ : τ = m' ≫ e) :
      (L.map x ≫ ε) ≫ t' = (L.map a ≫ l') ≫ τ := by
    subst h₃ h₅
    rw [Category.assoc, ← h₂, Category.assoc, ← reassoc_of% h₄, ← L.map_comp_assoc a m, ← h₁]
    simp
  exact key L.mapDerivedCategory h₁ h₂ h₃ h₄ h₅

/-- The composite is an isomorphism on a complex, if it is one on its cohomology objects. -/
theorem isIso_derivedCounit_app (N : DerivedCategory A)
    (h : ∀ n, IsIso ((counitSquare adj σ).app ((homologyFunctor A n).obj N))) :
    IsIso ((derivedCounit adj σ).app N) := by
  refine (NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso N)).1 ?_
  have h₁ := (NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso N)).2
    (ComplementaryLemmas.StratifiedSpace.isIso_mapDerived_app (counitSquare adj σ) N h)
  rw [NatTrans.mapDerived_app] at h₁
  have key {D : Type _} [Category D] {X₁ X₂ X₃ X₄ X₅ : D} {a : X₁ ≅ X₂} {q : X₂ ⟶ X₃} {b : X₄ ≅ X₃}
      (h₁ : IsIso (a.hom ≫ q ≫ b.inv)) {d : X₅ ⟶ X₄} {c : X₅ ⟶ X₂} (hc : IsIso c)
      (h₂ : d ≫ b.hom = c ≫ q) : IsIso d := by
    have h₃ := IsIso.of_isIso_comp_left a.hom (q ≫ b.inv)
    have h₄ := IsIso.of_isIso_comp_right q b.inv
    have h₅ : IsIso (d ≫ b.hom) := h₂ ▸ inferInstance
    exact IsIso.of_isIso_comp_right d b.hom
  exact key (a := ((G ⋙ S) ⋙ L).mapDerivedCategoryFactors.app _)
    (b := T.mapDerivedCategoryFactors.app _) h₁ (Iso.isIso_hom (L.mapDerivedCategory.mapIso
      (S.mapDerivedCategory.mapIso (G.mapDerivedCategoryFactors.app _) ≪≫
        S.mapDerivedCategoryFactors.app _) ≪≫ L.mapDerivedCategoryFactors.app _))
          (derivedCounit_app_Q adj σ (Q.objPreimage N))

/-- A map from a complex is zero, if it is so after the exact functor `G`. -/
theorem eq_zero_of_derivedSquare {N M : DerivedCategory A}
    (h : ∀ n, IsIso ((counitSquare adj σ).app ((homologyFunctor A n).obj N)))
    {f : T.mapDerivedCategory.obj N ⟶ M}
    (hf : (derivedSquare σ).app N ≫ G.mapDerivedCategory.map f = 0) : f = 0 := by
  have := isIso_derivedCounit_app adj σ N h
  have key {X₁ X₂ X₃ : DerivedCategory B} {Y : DerivedCategory A} {x : X₁ ⟶ X₂} {t : X₂ ⟶ X₃}
      (h : x ≫ t = 0) {ε : L.mapDerivedCategory.obj X₂ ⟶ Y} {ε' : L.mapDerivedCategory.obj X₃ ⟶ M}
      {f : Y ⟶ M} (h' : L.mapDerivedCategory.map t ≫ ε' = ε ≫ f) :
      (L.mapDerivedCategory.map x ≫ ε) ≫ f = 0 := by
    rw [Category.assoc, ← h', ← L.mapDerivedCategory.map_comp_assoc, h, Functor.map_zero, zero_comp]
  exact (cancel_epi ((derivedCounit adj σ).app N)).1
    ((key hf (adj.mapDerived.counit.naturality f)).trans comp_zero.symm)

end WeightDuality
