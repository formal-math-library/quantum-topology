import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Unit
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointShift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Colinear
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal.Push

/-!
# The isomorphisms of the action at a marked interval

Out of a universal cocone acting by two objects one after the other is acting by their tensor
product, and the unit acts as the identity: at the values these are the slide and the push.

## Main definitions

* `Canon.MarkedInterval.shiftTensorIso`, `Canon.MarkedInterval.shiftUnitIso`: the isomorphisms.

## Main results

* `Canon.MarkedInterval.shiftTensorIso_value`, `Canon.MarkedInterval.shiftUnitIso_value`: their
  components at the values.
* `Canon.MarkedInterval.shiftTensorIso_natural`: the first one is natural in both objects.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uD uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}

namespace MarkedInterval

namespace JoinCoconeIso

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E] {I : MarkedInterval o}
  {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E} (T : JoinCoconeIso I σ act) {r : ℕ}

/-- The associativity at a family is the two comparisons, the slide and a comparison. -/
theorem assocIso_eq_slideAt (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    T.assocIso e a b X = (act.obj b).mapIso (T.comparisonAt e a X) ≪≫ T.comparisonAt _ b _ ≪≫
      slideAt I σ e a b X ≪≫ (T.comparisonAt e (a ⊗ b) X).symm := by
  simp only [assocIso, slideAt, Iso.trans_assoc]
  exact congrArg (fun g => _ ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ g) (Iso.trans_assoc _ _ _).symm

omit [Preadditive E] in
theorem natural_chain {F G : E ⥤ E} (η : F ⟶ G) {V V' W W' P₀ P₁ P₂ R R' U U' : E} {p : V ⟶ V'}
    {c : V ⟶ W} {c' : V' ⟶ W'} {u : W ⟶ W'} {d₀ : F.obj W ⟶ P₀} {d₁ : F.obj W' ⟶ P₁}
    {d₂ : G.obj W' ⟶ P₂} {w₁ : P₀ ⟶ P₁} {w₂ : P₁ ⟶ P₂} {s : P₀ ⟶ R} {s' : P₂ ⟶ R'}
    {z : R ⟶ R'} {i : R ⟶ U} {i' : R' ⟶ U'} {q : U ⟶ U'} (h₁ : p ≫ c' = c ≫ u)
    (h₂ : F.map u ≫ d₁ = d₀ ≫ w₁) (h₃ : η.app W' ≫ d₂ = d₁ ≫ w₂)
    (h₄ : w₁ ≫ w₂ ≫ s' = s ≫ z) (h₅ : z ≫ i' = i ≫ q) :
    F.map p ≫ η.app V' ≫ G.map c' ≫ d₂ ≫ s' ≫ i' = (F.map c ≫ d₀ ≫ s ≫ i) ≫ q := by
  rw [← η.naturality_assoc, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc,
    reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₄, h₅]
  simp only [Category.assoc]

/-- The associativity at a family is natural in the two objects. -/
theorem assocIso_natural (e : DiscEmbeddings o r) {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b')
    (X : Fin r → A) :
    (act.obj b).map ((act.map f).app _) ≫ (act.map g).app _ ≫ (T.assocIso e a' b' X).hom =
      (T.assocIso e a b X).hom ≫ (act.map (f ⊗ₘ g)).app _ := by
  let u := ((DiscTuple.prepend A r).map f).app X
  let w : (Fin.cons b (Fin.cons a X) : Fin (r + 2) → A) ⟶ Fin.cons b' (Fin.cons a' X) :=
    ((DiscTuple.prepend A (r + 1)).obj b).map u ≫ ((DiscTuple.prepend A (r + 1)).map g).app _
  let z := ((DiscTuple.prepend A r).map (f ⊗ₘ g)).app X
  have hs := slideAt_natural I σ e f g (𝟙 X) (w := w) (z := z) (Category.id_comp g)
    (Category.comp_id f) (fun _ => Category.comp_id _) rfl fun _ => rfl
  have hn : (act.obj b).map (((σ.value (r + 1)).obj ⟨I.join r e⟩).map u) ≫
      (T.comparisonAt _ b (Fin.cons a' X)).hom =
    (T.comparisonAt _ b (Fin.cons a X)).hom ≫ ((σ.value (r + 2)).obj ⟨_⟩).map
      (((DiscTuple.prepend A (r + 1)).obj b).map u) :=
    (((T.comparison (r + 1)).hom.app b).app ⟨I.join r e⟩).naturality u
  have hend : ((σ.value (r + 1)).obj ⟨I.join r e⟩).map z ≫ (T.comparisonAt e (a' ⊗ b') X).inv =
      (T.comparisonAt e (a ⊗ b) X).inv ≫ (act.map (f ⊗ₘ g)).app _ :=
    (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 (T.comparisonAt_act (f ⊗ₘ g) X).symm).trans
      (Category.assoc _ _ _).symm)
  simp only [assocIso_eq_slideAt, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  refine natural_chain (act.map g) (T.comparisonAt_act f X) hn
    (T.comparisonAt_act g (Fin.cons a' X)) ?_ hend
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (((σ.value (r + 2)).obj _).map_comp _ _).symm).trans hs)

end JoinCoconeIso

variable {D : PresentableLinearCategory.{w, v, uD} k} (I : MarkedInterval o)
  {σ : DiscCocone k A D o} (hσ : σ.IsUniversal)

theorem shiftAct_comp_property (a b : A) :
    ∃ _ : ((shiftAct I hσ).obj a ⋙ (shiftAct I hσ).obj b).Additive,
      ((shiftAct I hσ).obj a ⋙ (shiftAct I hσ).obj b).Linear k ∧
        PreservesColimitsOfSize.{v, v} ((shiftAct I hσ).obj a ⋙ (shiftAct I hσ).obj b) := by
  obtain ⟨_, _, _⟩ := shiftAct_property I hσ a
  obtain ⟨_, _, _⟩ := shiftAct_property I hσ b
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Two objects acting one after the other compose to the cocone shifted by their tensor
product. -/
def shiftTensorCoconeIso (a b : A) :
    (σ.postcompTransformations D).obj ⟨_, shiftAct_comp_property I hσ a b⟩ ≅
      (σ.postcompTransformations D).obj ⟨_, shiftAct_property I hσ (a ⊗ b)⟩ :=
  haveI := (shiftAct_property I hσ b).1
  haveI := (shiftAct_property I hσ b).2.1
  haveI := (shiftAct_property I hσ b).2.2
  haveI := (shiftAct_comp_property I hσ a b).1
  haveI := (shiftAct_comp_property I hσ a b).2.1
  haveI := (shiftAct_comp_property I hσ a b).2.2
  (shiftInsertion I hσ).toShiftIso ((shiftAct I hσ).obj b) a ≪≫
    (shiftCoconeFunctor I a).mapIso ((shiftActIso I hσ).app b) ≪≫
      (slideHom I σ a b).toIso ≪≫ ((shiftActIso I hσ).app (a ⊗ b)).symm

/-- Two objects acting one after the other are their tensor product acting. -/
def shiftTensorIso (a b : A) :
    (shiftAct I hσ).obj a ⋙ (shiftAct I hσ).obj b ≅ (shiftAct I hσ).obj (a ⊗ b) :=
  haveI := hσ D
  (ObjectProperty.ι _).mapIso
    ((σ.postcompTransformations D).preimageIso (shiftTensorCoconeIso I hσ a b))

/-- At the values the two objects slide together. -/
theorem shiftTensorIso_value {r : ℕ} (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    (shiftTensorIso I hσ a b).hom.app (σ.value.obj e X) =
      ((shiftInsertion I hσ).assocIso e a b X).hom := by
  have := hσ D
  refine (congrArg (fun t => ((DiscCocone.Transformation.app t r).app ⟨e⟩).app X)
    ((σ.postcompTransformations D).map_preimage (shiftTensorCoconeIso I hσ a b).hom)).trans ?_
  rw [JoinCoconeIso.assocIso_eq_slideAt]
  rfl

/-- The identity composes to the cocone shifted by the unit. -/
def shiftUnitCoconeIso :
    (σ.postcompTransformations D).obj ⟨𝟭 D.carrier, inferInstance, inferInstance, inferInstance⟩ ≅
      (σ.postcompTransformations D).obj ⟨_, shiftAct_property I hσ (𝟙_ A)⟩ :=
  (pushHom I σ).toIso ≪≫ ((shiftActIso I hσ).app (𝟙_ A)).symm

/-- The unit acts as the identity. -/
def shiftUnitIso : 𝟭 D.carrier ≅ (shiftAct I hσ).obj (𝟙_ A) :=
  haveI := hσ D
  (ObjectProperty.ι _).mapIso
    ((σ.postcompTransformations D).preimageIso (shiftUnitCoconeIso I hσ))

/-- At the values the unit forgets the marked disc. -/
theorem shiftUnitIso_value {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    (shiftUnitIso I hσ).hom.app (σ.value.obj e X) =
      ((shiftInsertion I hσ).unitIsoAt e X).inv := by
  have := hσ D
  refine (congrArg (fun t => ((DiscCocone.Transformation.app t r).app ⟨e⟩).app X)
    ((σ.postcompTransformations D).map_preimage (shiftUnitCoconeIso I hσ).hom)).trans ?_
  rw [JoinCoconeIso.unitIsoAt_inv]
  exact Category.assoc _ _ _

/-- Acting one after the other is natural in both objects. -/
theorem shiftTensorIso_natural {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    ((shiftAct I hσ).map f ◫ (shiftAct I hσ).map g) ≫ (shiftTensorIso I hσ a' b').hom =
      (shiftTensorIso I hσ a b).hom ≫ (shiftAct I hσ).map (f ⊗ₘ g) := by
  refine DiscCocone.natTrans_ext_values hσ (shiftAct_comp_property I hσ a b)
    (shiftAct_property I hσ (a' ⊗ b')) fun r e X => ?_
  simp only [NatTrans.comp_app, shiftTensorIso_value]
  refine Eq.trans ?_ ((shiftInsertion I hσ).assocIso_natural e f g X)
  simp [NatTrans.hcomp_app]

end MarkedInterval

end Canon

end
