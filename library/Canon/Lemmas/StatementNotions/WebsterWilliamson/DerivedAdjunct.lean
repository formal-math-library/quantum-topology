import Canon.Lemmas.MicrolocalSheaf.Derived.Model
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator

/-!
# Adjuncts on derived categories

Let `G` be an exact functor with right adjoint `F`, and `U` an exact functor. Maps from the values
of `U` to those of `U ⋙ F` have adjuncts from the values of `U ⋙ G` to those of `U`. On derived
categories these adjuncts are computed on complexes.

## Main results

* `StatementNotions.WebsterWilliamson.homEquiv_mapDerivedPlus`: the adjunct on derived categories.
* `StatementNotions.WebsterWilliamson.comp_eq_of_homEquiv`: squares of adjuncts.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Squares

variable {C D : Type*} [Category* C] [Category* D]

/-- The adjunct of a map that an isomorphism takes to the adjunct of `t`. -/
theorem homEquiv_eq_of_comp {L R : C ⥤ C} (adj : L ⊣ R) {X Y : C} (e : X ≅ Y) {τ : L.obj X ⟶ X}
    {t : Y ⟶ R.obj Y} (h : τ ≫ e.hom = L.map e.hom ≫ (adj.homEquiv _ _).symm t) :
    adj.homEquiv _ _ τ = e.hom ≫ t ≫ R.map e.inv := by
  have h₁ : τ = L.map e.hom ≫ (adj.homEquiv _ _).symm t ≫ e.inv := by
    rw [← reassoc_of% h, e.hom_inv_id, Category.comp_id]
  rw [h₁, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]

variable {P : C ⥤ D} {Q' : C ⥤ C} {Q : D ⥤ D} (t : Q' ⋙ P ⟶ P ⋙ Q)

/-- Maps to the values of right adjoints commute if their adjuncts do. -/
theorem comp_eq_of_homEquiv {L' : C ⥤ C} {L : D ⥤ D} (adj' : L' ⊣ Q') (adj : L ⊣ Q) {M : D} {e : C}
    {c : M ⟶ P.obj e} {τ : L.obj M ⟶ M} {τ' : L'.obj e ⟶ e}
    {b : L.obj (P.obj e) ⟶ P.obj (L'.obj e)}
    (hb : adj.homEquiv _ _ b = P.map (adj'.unit.app e) ≫ 𝟙 _ ≫ t.app _)
    (h : adj.homEquiv _ _ τ ≫ Q.map c = c ≫ P.map (adj'.homEquiv _ _ τ') ≫ t.app e) :
    τ ≫ c = L.map c ≫ b ≫ P.map τ' := by
  have ht := t.naturality τ'
  dsimp at ht
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, h, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, hb, adj'.homEquiv_unit, P.map_comp]
  simp [ht]

/-- Maps to the values of two functors commute with a map `c`, if on models of the objects `c` is a
map `v` and they commute with `v`. -/
theorem comp_map_eq_of_model {M a b b' b'' : D} {e e₀ e₀' : C} {u : a ⟶ M} (hu : IsIso u)
    {s : M ⟶ Q.obj M} {s₀ : a ⟶ Q.obj a} (h₁ : u ≫ s = s₀ ≫ Q.map u) (ν : a ≅ b) {S : b ⟶ b'}
    {w : b' ⟶ Q.obj b} (h₂ : s₀ = ν.hom ≫ (S ≫ w) ≫ Q.map ν.inv) (κ : e ≅ e₀) {S' : e₀ ⟶ e₀'}
    {w' : e₀' ⟶ Q'.obj e₀} {s' : e ⟶ Q'.obj e} (h₃ : s' = κ.hom ≫ (S' ≫ w') ≫ Q'.map κ.inv)
    {c : M ⟶ P.obj e} {q : b ⟶ b} (hq : q = 𝟙 b) {v : b ⟶ P.obj e₀}
    (h₄ : u ≫ c = ν.hom ≫ q ≫ v ≫ P.map κ.inv) {r : b ⟶ b''} {v' : b'' ⟶ P.obj e₀'}
    (h₅ : r ≫ v' = v ≫ P.map S') {p : b'' ⟶ b'}
    (h₆ : (v' ≫ P.map w') ≫ t.app e₀ = p ≫ w ≫ Q.map v) (h₇ : S = r ≫ p) :
    s ≫ Q.map c = c ≫ P.map s' ≫ t.app e := by
  have h₈ := congrArg Q.map h₄
  have h₉ := t.naturality κ.inv
  have h₁₀ : P.map κ.inv ≫ P.map κ.hom = 𝟙 _ := by rw [← P.map_comp, κ.inv_hom_id, P.map_id]
  have h₁₁ : Q.map ν.inv ≫ Q.map ν.hom = 𝟙 _ := by rw [← Q.map_comp, ν.inv_hom_id, Q.map_id]
  subst hq h₂ h₃ h₇
  dsimp at h₉
  simp only [Functor.map_comp, Category.id_comp, Category.assoc] at h₁ h₄ h₆ h₈ ⊢
  rw [← cancel_epi u, reassoc_of% h₁, h₈, reassoc_of% h₁₁, reassoc_of% h₄, reassoc_of% h₁₀, h₉,
    ← reassoc_of% h₅, reassoc_of% h₆]

end Squares

variable {A A' : Type*} [Category* A] [Category* A'] [Abelian A] [Abelian A'] {U : A' ⥤ A}
  [U.Additive] {G F : A ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F) (σ : U ⟶ U ⋙ F)

/-- A map to the values of an additive functor, on bounded below complexes up to homotopy. -/
def homotopyStr :
    U.mapHomotopyCategoryPlus ⟶ U.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus where
  app K := (homotopyMap σ).app K
  naturality K L f := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective f
    exact (homotopyMap σ).naturality (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f))

variable {σ} {s : U ⋙ G ⟶ U} (h : ∀ V, s.app V = (adj.homEquiv _ _).symm (σ.app V))

include h in
/-- Adjuncts of maps of functors, on bounded below complexes up to homotopy. -/
theorem homotopyMap_app_eq_homEquiv_symm (K : HomotopyCategory.Plus A') :
    (homotopyMap s).app K = (adj.mapHomotopyPlus.homEquiv (U.mapHomotopyCategoryPlus.obj K)
      (U.mapHomotopyCategoryPlus.obj K)).symm ((homotopyStr σ).app K) := by
  refine Eq.trans ?_ (adj.mapHomotopyPlus.homEquiv_counit (U.mapHomotopyCategoryPlus.obj K)
    (U.mapHomotopyCategoryPlus.obj K) ((homotopyStr σ).app K)).symm
  refine ObjectProperty.hom_ext _ (Eq.trans ?_ ((HomotopyCategory.quotient A
    (ComplexShape.up ℤ)).map_comp
      ((NatTrans.mapHomologicalComplex (Functor.whiskerRight σ G) (ComplexShape.up ℤ)).app K.obj.as)
      (adj.mapComplexes.counit.app ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as))))
  exact congrArg (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
    (HomologicalComplex.hom_ext _ _ fun n ↦ (h _).trans (adj.homEquiv_counit _ _ _))

variable [HasDerivedCategory A] [HasDerivedCategory A'] [EnoughInjectives A]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits (U ⋙ G)] [PreservesFiniteColimits (U ⋙ G)]

include h in
/-- The adjunct on derived categories of a map from the values of a left adjoint, on the class of a
complex. -/
theorem homEquiv_mapDerivedPlus (K : HomotopyCategory.Plus A')
    (hK : ∀ n, Injective ((U.mapHomotopyCategoryPlus.obj K).obj.as.X n)) :
    adj.derivedPlus.homEquiv _ _ (((U.mapDerivedPlusComp G).inv ≫
        NatTrans.mapDerivedPlus s).app (Plus.Qh.obj K)) =
      U.mapDerivedPlusFactors.hom.app K ≫ (Plus.Qh.map ((homotopyStr σ).app K) ≫
        F.rightDerivedFunctorPlusUnit.app (U.mapHomotopyCategoryPlus.obj K)) ≫
          F.rightDerivedFunctorPlus.map (U.mapDerivedPlusFactors.inv.app K) := by
  refine homEquiv_eq_of_comp adj.derivedPlus (U.mapDerivedPlusFactors.app K) ?_
  have key {X Y Z W T Q : DerivedCategory.Plus A} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ W} {d : Y ⟶ T}
      {e : T ⟶ W} {f : X ⟶ Q} {g : Q ⟶ T} {e' : T ⟶ W} {k : Q ⟶ W} (h₁ : k = g ≫ e')
      (h₂ : a ≫ d = f ≫ g) (h₃ : b ≫ c = d ≫ e) (h₄ : e = e') : (a ≫ b) ≫ c = f ≫ k := by
    rw [Category.assoc, h₃, reassoc_of% h₂, h₁, h₄]
  exact key (adj.derivedPlus_homEquiv_symm hK ((homotopyStr σ).app K))
    (mapDerivedPlusComp_app_Qh U G K) (mapDerivedPlus_app_Qh s K)
    (congrArg Plus.Qh.map (homotopyMap_app_eq_homEquiv_symm adj h K))

end StatementNotions.WebsterWilliamson
