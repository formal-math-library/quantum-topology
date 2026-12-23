import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChainMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingCycles
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Inverse images of the classes where characters agree

Smooth maps of quotient stacks that respect two families of characters give maps of the cubes of
zeros, and these are compatible with the inverse images on the parts where the characters agree.

## Main definitions

* `WebsterWilliamson.QuotientStack.zeroCubeHom`: the map of the cubes.

## Main results

* `WebsterWilliamson.QuotientStack.classMap_extMap`: inverse images of classes.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson

section Square

universe w₁ w₂ w₃ w₄

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B'] [Abelian A]
  [Abelian A'] [Abelian B] [Abelian B'] [HasExt.{w₁} A] [HasExt.{w₂} A'] [HasExt.{w₃} B]
  [HasExt.{w₄} B'] [EnoughInjectives A'] (R : Type*) [CommRing R] [Linear R A] [Linear R A']
  [Linear R B] [Linear R B'] {P : A' ⥤ A} [P.Additive] [P.Linear R] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P] {J : A ⥤ B} [J.Additive] [J.Linear R] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J] {J' : A' ⥤ B'} [J'.Additive] [J'.Linear R]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] {W : B' ⥤ B} [W.Additive] [W.Linear R]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] {G : A' ⥤ B} [G.Additive] [G.Linear R]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : P ⋙ J ≅ G) (β : J' ⋙ W ≅ G)

omit [EnoughInjectives A'] in
theorem extMap_eq_mk₀_comp {X L : A'} {X' L' : A} (e : P.obj X ≅ X') (l : P.obj L ≅ L') {n : ℕ}
    (x : Ext X L n) : extMap R P e l n x =
      (Ext.mk₀ e.inv).comp (extMap R P (.refl _) l n x) (zero_add n) := by
  simp [extMap_apply]

/-- Two ways to map extensions along a commutative square of functors. -/
theorem extMap_square {X' L' V' : A'} {X L V : A} {Y' M' : B'} {Y M : B} {g : X ⟶ P.obj X'}
    {l : P.obj L' ≅ L} {e : J.obj X ≅ Y} {m : J.obj L ≅ M} {e' : J'.obj X' ≅ Y'}
    {m' : J'.obj L' ≅ M'} {w : W.obj Y' ≅ Y} {w' : W.obj M' ≅ M} {m'' : G.obj L' ≅ M}
    (hl : J.map l.hom ≫ m.hom = α.hom.app L' ≫ m''.hom)
    (hm : W.map m'.hom ≫ w'.hom = β.hom.app L' ≫ m''.hom) {v : X ⟶ V} {v' : X' ⟶ V'}
    {ρ : P.obj V' ⟶ V} {σ : J.obj V ⟶ Y} {σ' : J'.obj V' ⟶ Y'} {ρ' : G.obj V' ⟶ Y}
    (h₁ : J.map ρ ≫ σ = α.hom.app V' ≫ ρ') (h₂ : W.map σ' ≫ w.hom = β.hom.app V' ≫ ρ')
    (h₃ : g ≫ P.map v' ≫ ρ = v) (h₄ : e.hom = J.map v ≫ σ) (h₅ : e'.hom = J'.map v' ≫ σ') {n : ℕ}
    (z : Ext X' L' n) :
    extMap R J e m n ((Ext.mk₀ g).comp (extMap R P (.refl _) l n z) (zero_add n)) =
      extMap R W w w' n (extMap R J' e' m' n z) := by
  let ε : G.obj X' ≅ Y := (β.app X').symm ≪≫ W.mapIso e' ≪≫ w
  have hε : ε.hom = G.map v' ≫ ρ' := by
    have : β.inv.app X' ≫ W.map (J'.map v') ≫ β.hom.app V' = G.map v' := by
      simpa using (β.inv.naturality_assoc v' (β.hom.app V')).symm
    simp [ε, h₅, h₂, ← this]
  have h₆ : J.map g ≫ (α.app X' ≪≫ ε).hom = e.hom ≫ 𝟙 Y := by
    have h := α.hom.naturality_assoc v' ρ'
    rw [← h₁] at h
    rw [Category.comp_id, h₄, ← h₃, J.map_comp, J.map_comp, Category.assoc, Category.assoc,
      Iso.trans_hom, hε]
    exact congrArg (J.map g ≫ ·) h.symm
  rw [extMap_mk₀_comp R J (f := α.app X' ≪≫ ε) m h₆, Ext.mk₀_id_comp]
  exact (extMap_extMap R _ α.hom (e'' := ε) (by simp) hl z).trans
    (extMap_extMap R _ β.hom (e'' := ε) (by simp [ε]) hm z).symm

end Square

namespace QuotientStack

theorem comp_map_comp_eq {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D} {X Y R : D}
    {W Z V : C} {t : X ⟶ Y} {a : Y ⟶ G.obj Z} {b : X ⟶ G.obj W} {t' : W ⟶ Z} {i : Z ⟶ V}
    {r' : W ⟶ V} {ρ : G.obj V ⟶ R} {j : Y ⟶ R} {r : X ⟶ R} (_ : Epi t) (h₁ : b ≫ G.map r' ≫ ρ = r)
    (h₂ : t ≫ a = b ≫ G.map t') (h₃ : t' ≫ i = r') (h₄ : t ≫ j = r) : a ≫ G.map i ≫ ρ = j := by
  rw [← cancel_epi t, h₄, reassoc_of% h₂, ← G.map_comp_assoc, h₃, h₁]

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S S' U U' : QuotientStack k} {N : ℕ}
  {θ : Fin N → Character S} {θ' : Fin N → Character S'} {ψ : Map S S'} (hψ : ψ.IsSmooth)
  {hθ : ∀ i, (θ' i).pullback ψ = θ i} (hΨ : (lineSum.map ψ hθ).IsSmooth)

variable (F ℓ) in
/-- The maps of the restrictions of the regular sheaf to the zeros of coordinates. -/
def zeroCubeHom : zeroCube F ℓ θ ⟶ zeroCube F ℓ θ' ⋙ inverseImage hΨ ℤ_[ℓ] where
  app I := lineSum.zerosHom (lineSum.isAffineBundle_projection θ).isSmooth
    (lineSum.isAffineBundle_projection θ').isSmooth @hψ @hΨ (regularIso F hψ ℓ).inv I
  naturality _ _ u := (lineSum.zerosHom_map_zerosMap
    (lineSum.isAffineBundle_projection θ).isSmooth (lineSum.isAffineBundle_projection θ').isSmooth
      @hψ @hΨ (regularIso F hψ ℓ).inv u).symm

theorem regularEnd_regularIso_inv : regularEnd F ℓ S ≫ (regularIso F hψ ℓ).inv =
    (regularIso F hψ ℓ).inv ≫ (inverseImage hψ ℤ_[ℓ]).map (regularEnd F ℓ S') := by
  have h : (inverseImage hψ ℤ_[ℓ]).map (regularEnd F ℓ S') ≫ (regularIso F hψ ℓ).hom =
    (regularIso F hψ ℓ).hom ≫ regularEnd F ℓ S := rfl
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The Frobenius automorphism commutes with inverse images. -/
theorem zeroCubeEnd_zeroCubeHom : zeroCubeEnd F ℓ θ ≫ zeroCubeHom F ℓ hψ hΨ =
    zeroCubeHom F ℓ hψ hΨ ≫ Functor.whiskerRight (zeroCubeEnd F ℓ θ') _ := by
  refine NatTrans.ext (funext fun I ↦ ?_)
  refine (lineSum.map_zerosHom _ I _ _ _ (regularEnd F ℓ S) (regularIso F hψ ℓ).inv).trans
    (.trans ?_ (lineSum.zerosHom_map _ I _ _ _ (regularIso F hψ ℓ).inv
      (regularEnd F ℓ S')).symm)
  rw [regularEnd_regularIso_inv]

/-- The first vertices of the cubes are the regular sheaves. -/
theorem zeroCubeHom_zeroCubeIso : (zeroCubeHom F ℓ hψ hΨ).app ∅ ≫
    (inverseImage hΨ ℤ_[ℓ]).map (zeroCubeIso F ℓ θ').hom ≫ (regularIso F hΨ ℓ).hom =
      (zeroCubeIso F ℓ θ).hom := by
  have hπ : (lineSum.projection θ).IsSmooth := (lineSum.isAffineBundle_projection θ).isSmooth
  have hπ' : (lineSum.projection θ').IsSmooth := (lineSum.isAffineBundle_projection θ').isSmooth
  have h₁ : lineSum.sheafHom @hπ @hπ' @hψ @hΨ (regularIso F hψ ℓ).inv ≫
      (inverseImage hΨ ℤ_[ℓ]).map (regularIso F hπ' ℓ).hom ≫ (regularIso F hΨ ℓ).hom =
        (regularIso F hπ ℓ).hom := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
    rfl
  have h₂ : Epi (lineSum.toZeros @hπ (regularSheaf S F ℓ) ∅) := inferInstance
  have h₃ := lineSum.toZeros_zerosHom @hπ @hπ' @hψ @hΨ (regularIso F hψ ℓ).inv ∅
  have h₄ := toZeros_zeroCubeIso F ℓ θ'
  have h₅ := toZeros_zeroCubeIso F ℓ θ
  refine .trans ?_ (comp_map_comp_eq h₂ h₁ h₃ h₄ h₅)
  rfl

section Vertex

theorem functorCyclesMap_comp_zeroCubeIso : functorCyclesMap (inverseImage hΨ ℤ_[ℓ])
    (vertexMap _ (zeroCubeHom F ℓ hψ hΨ)) (0 : ℕ) ≫ (inverseImage hΨ ℤ_[ℓ]).map
      (cyclesVertex (zeroCube F ℓ θ') ≫ (zeroCubeIso F ℓ θ').hom) ≫ (regularIso F hΨ ℓ).hom =
        cyclesVertex (zeroCube F ℓ θ) ≫ (zeroCubeIso F ℓ θ).hom := by
  have key {C D : Type 1} [Category.{1} C] [Category.{1} D] {G : C ⥤ D} {X Y Z : D} {V W R : C}
      {g : X ⟶ G.obj V} {c' : V ⟶ W} {i' : W ⟶ R} {ρ : G.obj R ⟶ Z} {c : X ⟶ Y} {a : Y ⟶ G.obj W}
      {i : Y ⟶ Z} (h₁ : g ≫ G.map c' = c ≫ a) (h₂ : a ≫ G.map i' ≫ ρ = i) :
      g ≫ G.map (c' ≫ i') ≫ ρ = c ≫ i := by
    rw [← h₂, ← reassoc_of% h₁, G.map_comp, Category.assoc]
  exact key (functorCyclesMap_cyclesVertex (inverseImage hΨ ℤ_[ℓ]) (zeroCubeHom F ℓ hψ hΨ))
    (zeroCubeHom_zeroCubeIso hψ hΨ)

variable {φ : Map U S} {φ' : Map U' S'} {χ χ' : Fin N → Character S} {ξ ξ' : Fin N → Character S'}
  (h : φ.IsClosing χ χ') (h' : φ'.IsClosing ξ ξ') {ω : Map U U'} (hω : ω.IsSmooth)
  (hc : φ'.comp ω = ψ.comp φ) {hξ : ∀ s, (ξ s / ξ' s).pullback ψ = χ s / χ' s}
  (hΞ : (lineSum.map ψ hξ).IsSmooth) [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

include hc in
/-- The classes where the characters agree respect inverse images. -/
theorem classMap_extMap {b : ℤ} {ε n : ℕ} (z : Ext
    (C := Sheaf (etaleTopology (lineSum fun s ↦ ξ s / ξ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ ξ s / ξ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)) :
    h.classMap F ℓ b ε n ((Ext.mk₀ (functorCyclesMap (inverseImage hΞ ℤ_[ℓ])
      (vertexMap _ (zeroCubeHom F ℓ hψ hΞ)) (0 : ℕ))).comp (extMap ℤ_[ℓ] (inverseImage hΞ ℤ_[ℓ])
        (.refl _) (constantIso F hΞ ℓ (b + n)) _ z) (zero_add _)) =
      pullPiece F ℓ hω b ε n (h'.classMap F ℓ b ε n z) := by
  have hj : h.toLineSum.IsSmooth := h.isSmooth_toLineSum
  have hj' : h'.toLineSum.IsSmooth := h'.isSmooth_toLineSum
  have hη : (h'.toLineSum.comp ω).IsSmooth := hj'.comp hω
  have hc' := h.map_comp_toLineSum h' hc hξ
  exact extMap_square ℤ_[ℓ] (Classes.compIso F ℓ @hj @hΞ @hη hc')
    (Classes.compIso F ℓ @hω @hj' @hη rfl)
    (Classes.map_constantIso_compIso @hj @hΞ @hη hc' _)
    (Classes.map_constantIso_compIso @hω @hj' @hη rfl _)
    (ChernClasses.map_regularIso_compIso @hΞ @hj @hη hc')
    (ChernClasses.map_regularIso_compIso @hj' @hω @hη rfl)
    (functorCyclesMap_comp_zeroCubeIso hψ hΞ) h.cyclesIso_hom h'.cyclesIso_hom z

end Vertex

end QuotientStack

end WebsterWilliamson
