/-
Linear 2-functors out of 2-vector spaces are determined by the image of the line.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Transformation
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Linear 2-functors out of 2-vector spaces

Every 2-vector space is a sum of copies of the line, and every endofunctor of the line is a sum of
copies of the identity. So a linear 2-functor out of the 2-category of 2-vector spaces is determined
by the image of the line, up to equivalence, if the categories of 1-morphisms of its target have
finite sums and split idempotents. They do if some equivalence goes there from 2-vector spaces.

## Main results

* `Supplements.nonempty_equivalence_of_line`: two linear 2-functors are equivalent if they agree
  at the line.
* `Supplements.nonempty_equivalence_of_isLinearBiequivalence`: the same if one of them is an
  equivalence.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion FurtherProofs.EmergentFermions
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

section Sums

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {E : Type u₂} [Category.{v₂} E]
  [Preadditive E] {G : C}
  (hG : ∀ X : C, ∃ (J : Type) (_ : Fintype J) (p : J → (X ⟶ G)) (i : J → (G ⟶ X)),
    ∑ j, p j ≫ i j = 𝟙 X)

include hG

/-- Morphisms out of an image agree if they agree at the images of the summands. -/
theorem hom_ext_of_sums (P : C ⥤ E) [P.Additive] {X : C} {Y : E} {u v : P.obj X ⟶ Y}
    (h : ∀ i : G ⟶ X, P.map i ≫ u = P.map i ≫ v) : u = v := by
  obtain ⟨J, _, p, i, hX⟩ := hG X
  rw [← Category.id_comp u, ← Category.id_comp v, ← P.map_id, ← hX, P.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by simp [h]

/-- A morphism at the summand extends to a natural transformation. -/
theorem exists_natTrans_of_sums {P Q : C ⥤ E} [P.Additive] [Q.Additive] (ν : P.obj G ⟶ Q.obj G)
    (hν : ∀ s : G ⟶ G, P.map s ≫ ν = ν ≫ Q.map s) :
    ∃ α : P ⟶ Q, ∀ {X : C} (i : G ⟶ X), P.map i ≫ α.app X = ν ≫ Q.map i := by
  have hG' := hG
  choose J _ p i hp using hG
  have h {X : C} (f : G ⟶ X) :
      P.map f ≫ ∑ j, P.map (p X j) ≫ ν ≫ Q.map (i X j) = ν ≫ Q.map f := by
    rw [Preadditive.comp_sum]
    have e (j) : P.map f ≫ P.map (p X j) ≫ ν ≫ Q.map (i X j) =
        ν ≫ Q.map (f ≫ p X j ≫ i X j) := by
      rw [← P.map_comp_assoc, reassoc_of% hν (f ≫ p X j), ← Q.map_comp, Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => e j, ← Preadditive.comp_sum, ← Q.map_sum,
      ← Preadditive.comp_sum, hp, Category.comp_id]
  refine ⟨{ app X := ∑ j, P.map (p X j) ≫ ν ≫ Q.map (i X j), naturality X Y f := ?_ }, h⟩
  refine hom_ext_of_sums hG' P fun g => ?_
  rw [← P.map_comp_assoc, h, reassoc_of% h g, Q.map_comp]

/-- An isomorphism at the summand extends to a natural isomorphism. -/
theorem exists_natIso_of_sums {P Q : C ⥤ E} [P.Additive] [Q.Additive] (ν : P.obj G ≅ Q.obj G)
    (hν : ∀ s : G ⟶ G, P.map s ≫ ν.hom = ν.hom ≫ Q.map s) :
    ∃ α : P ≅ Q, ∀ {X : C} (i : G ⟶ X), P.map i ≫ α.hom.app X = ν.hom ≫ Q.map i := by
  obtain ⟨α, hα⟩ := exists_natTrans_of_sums hG ν.hom hν
  obtain ⟨β, hβ⟩ := exists_natTrans_of_sums hG ν.inv fun s => by
    rw [Iso.comp_inv_eq, Category.assoc, hν, Iso.inv_hom_id_assoc]
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩ <;> ext X
  · refine hom_ext_of_sums hG P fun i => ?_
    rw [NatTrans.comp_app, reassoc_of% hα i, hβ]
    simp
  · refine hom_ext_of_sums hG Q fun i => ?_
    rw [NatTrans.comp_app, reassoc_of% hβ i, hα]
    simp

end Sums

section Square

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] [∀ a b : M, Preadditive (a ⟶ b)]
  {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]
  (k : Type w) [Field k] [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k M] [LocallyLinear k N] {F F' : M ⥤ᵖ N} (hF : F.IsLinear k)
  (hF' : F'.IsLinear k) {L : M} (hL : ∀ s : 𝟙 L ⟶ 𝟙 L, ∃ c : k, s = c • 𝟙 (𝟙 L))
  (hG : ∀ x : L ⟶ L, ∃ (J : Type) (_ : Fintype J) (p : J → (x ⟶ 𝟙 L)) (i : J → (𝟙 L ⟶ x)),
    ∑ j, p j ≫ i j = 𝟙 x)

include hF hF' hL hG

/-- A 1-morphism between the values of two linear pseudofunctors at an object all whose
1-endomorphisms are sums of the identity is natural at the object. -/
theorem exists_objectTrans (e : F.obj L ⟶ F'.obj L) :
    ∃ t : ObjectTrans (fun _ : Unit => L) F F', t.app () = e := by
  have := hF.additive L L
  have := hF'.additive L L
  have := hF.linear L L
  have := hF'.linear L L
  have := postcomp_additive k (F.obj L) e
  have := precomp_additive k (F'.obj L) e
  let ν : F.map (𝟙 L) ≫ e ≅ e ≫ F'.map (𝟙 L) :=
    whiskerRightIso (F.mapId L) e ≪≫ λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (F'.mapId L).symm
  obtain ⟨α, hα⟩ := exists_natIso_of_sums hG (P := F.mapFunctor L L ⋙ postcomp _ e)
    (Q := F'.mapFunctor L L ⋙ precomp _ e) ν fun s => by
      obtain ⟨c, rfl⟩ := hL s
      have h : F.map₂ (c • 𝟙 (𝟙 L)) = c • 𝟙 (F.map (𝟙 L)) :=
        ((F.mapFunctor L L).map_smul c _).trans (congrArg _ (F.map₂_id _))
      have h' : F'.map₂ (c • 𝟙 (𝟙 L)) = c • 𝟙 (F'.map (𝟙 L)) :=
        ((F'.mapFunctor L L).map_smul c _).trans (congrArg _ (F'.map₂_id _))
      change F.map₂ (c • 𝟙 (𝟙 L)) ▷ e ≫ ν.hom = ν.hom ≫ e ◁ F'.map₂ (c • 𝟙 (𝟙 L))
      rw [h, h', LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
      simp
  let σ (x : L ⟶ L) : F.map x ≫ e ≅ e ≫ F'.map x := α.app x
  have hσ {x y : L ⟶ L} (η : x ⟶ y) : F.map₂ η ▷ e ≫ (σ y).hom = (σ x).hom ≫ e ◁ F'.map₂ η :=
    α.hom.naturality η
  have hid : (σ (𝟙 L)).hom = ν.hom := by
    have h : F.map₂ (𝟙 (𝟙 L)) ▷ e ≫ (σ (𝟙 L)).hom = ν.hom ≫ e ◁ F'.map₂ (𝟙 (𝟙 L)) := hα (𝟙 (𝟙 L))
    simpa using h
  refine ⟨⟨fun _ => e, σ, hσ, fun {_ _ _} x y => ?_⟩, rfl⟩
  have := postcomp_additive k L y
  refine hom_ext_of_sums hG (postcomp L y ⋙ F.mapFunctor L L ⋙ postcomp _ e) fun i => ?_
  change F.map₂ (i ▷ y) ▷ e ≫ _ = F.map₂ (i ▷ y) ▷ e ≫ _
  have h₁ : (σ (𝟙 L ≫ y)).hom ≫ e ◁ (F'.mapComp (𝟙 L) y).hom =
      (F.mapComp (𝟙 L) y).hom ▷ e ≫ (α_ _ _ _).hom ≫ F.map (𝟙 L) ◁ (σ y).hom ≫
        (α_ _ _ _).inv ≫ (σ (𝟙 L)).hom ▷ F'.map y ≫ (α_ _ _ _).hom := by
    have h := hσ (λ_ y).hom
    rw [← cancel_mono (e ◁ ((F'.mapId L).hom ▷ F'.map y ≫ (λ_ _).hom)), hid]
    simp only [F.map₂_left_unitor, F'.map₂_left_unitor, Bicategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc] at h ⊢
    rw [← h]
    simp only [ν, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    simp
  rw [reassoc_of% hσ, ← Bicategory.whiskerLeft_comp, F'.map₂_whisker_right,
    F.map₂_whisker_right]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, inv_hom_whiskerRight_assoc, reassoc_of% h₁]
  rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← hσ, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]

end Square

section Line

open GradedTwoVect

variable {k : Type w} [Field k]

/-- Every endofunctor of the line is a sum of copies of the identity. -/
theorem exists_sum_id (x : unitObj k PUnit.{1} ⟶ unitObj k PUnit.{1}) :
    ∃ (J : Type) (_ : Fintype J) (p : J → (x ⟶ 𝟙 _)) (i : J → (𝟙 _ ⟶ x)), ∑ j, p j ≫ i j = 𝟙 x :=
  ⟨x.basis, inferInstance, vectorπ x, vectorι x, sum_vectorπ_ι x⟩

/-- Every 2-vector space is a sum of copies of the line. -/
theorem exists_cover_line (X : GradedTwoVect k PUnit.{1}) :
    ∃ c : ObjectCover (fun _ : Unit => unitObj k PUnit.{1}) X, ∑ i, c.part i = 𝟙 (𝟙 X) := by
  let p (x : X.ι) : unitObj k PUnit.{1} ⟶ X := ⟨Unit, id, fun _ => x, fun _ => rfl⟩
  let b (x : X.ι) : X ⟶ unitObj k PUnit.{1} := ⟨Unit, fun _ => x, id, fun _ => rfl⟩
  let m (x : X.ι) : single (place (𝟙 X) x) ≅ b x ≫ p x :=
    relabel ⟨fun _ => Meet.mk () () rfl, fun _ => (), fun _ => rfl, fun _ => rfl⟩
      (fun _ => rfl) fun _ => rfl
  refine ⟨⟨X.ι, fun _ => (), p, b, fun x => vectorπ (𝟙 X) x ≫ (m x).hom,
    fun x => (m x).inv ≫ vectorι (𝟙 X) x⟩, ?_⟩
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_vectorπ_ι (𝟙 X))
  change (vectorπ (𝟙 X) x ≫ (m x).hom) ≫ (m x).inv ≫ vectorι (𝟙 X) x = _
  simp

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {I I' : GradedTwoVect k PUnit.{1} ⥤ᵖ D}

/-- Two linear 2-functors out of 2-vector spaces are equivalent if they agree at the line. -/
theorem nonempty_equivalence_of_line [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (hI : I.IsLinear k) (hI' : I'.IsLinear k)
    (e : Bicategory.Equivalence (I.obj (unitObj k PUnit.{1})) (I'.obj (unitObj k PUnit.{1}))) :
    Nonempty (Bicategory.Equivalence I I') := by
  obtain ⟨t, ht⟩ := exists_objectTrans k hI hI' (single_scalar (X := unitObj k PUnit.{1})
    (Y := unitObj k PUnit.{1}) ⟨((), ()), rfl⟩) exists_sum_id e.hom
  have hR (X) : ∃ c : ObjectCover (fun _ : Unit => unitObj k PUnit.{1}) X,
      c.Splits I ∧ c.Splits I' := by
    obtain ⟨c, hc⟩ := exists_cover_line X
    have h {F : GradedTwoVect k PUnit.{1} ⥤ᵖ D} (hF : F.IsLinear k) : c.Splits F := by
      have := hF.additive X X
      have h := congrArg (F.mapFunctor X X).map hc
      rwa [Functor.map_sum, CategoryTheory.Functor.map_id] at h
    exact ⟨c, h hI, h hI'⟩
  obtain ⟨θ, i, -⟩ := t.exists_extension k hR hD
  have h (u : Unit) : Bicategory.IsEquivalence (θ.app (unitObj k PUnit.{1})) :=
    IsEquivalence.of_iso (i u ≪≫ eqToIso ht).symm ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨κ, ⟨u⟩, ⟨c⟩⟩ :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app θ (isEquivalence_app_of_cover k hR hD θ h)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c⟩

omit [LocallyLinear k D] in
/-- A target of an equivalence out of 2-vector spaces has sums and split idempotents. -/
theorem hom_of_isLinearBiequivalence (hI : IsLinearBiequivalence k I) (a b : D) :
    HasFiniteBiproducts (a ⟶ b) ∧ IsIdempotentComplete (a ⟶ b) := by
  obtain ⟨h₀, h₁⟩ := hI.isEquivalence.isBiequivalence
  obtain ⟨X, ⟨e⟩⟩ := h₀ a
  obtain ⟨Y, ⟨f⟩⟩ := h₀ b
  let E : (X ⟶ Y) ≌ (a ⟶ b) := (I.mapFunctor X Y).asEquivalence.trans
    ((postcompEquivalenceOfIso f.unit f.counit _).trans
      (precompEquivalenceOfIso e.unit e.counit b).symm)
  have h := (isFiniteSemisimple_hom X Y).1
  have : HasFiniteProducts (a ⟶ b) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.inverse⟩
  exact ⟨HasFiniteBiproducts.of_hasFiniteProducts,
    (Idempotents.isIdempotentComplete_iff_of_equivalence E).1 h.toIsIdempotentComplete⟩

/-- An equivalence out of 2-vector spaces and a linear 2-functor are equivalent if they agree at the
line. -/
theorem nonempty_equivalence_of_isLinearBiequivalence (hI : IsLinearBiequivalence k I)
    (hI' : I'.IsLinear k)
    (e : Bicategory.Equivalence (I.obj (unitObj k PUnit.{1})) (I'.obj (unitObj k PUnit.{1}))) :
    Nonempty (Bicategory.Equivalence I I') :=
  have (a b : D) := (hom_of_isLinearBiequivalence hI a b).1
  nonempty_equivalence_of_line (fun a b => (hom_of_isLinearBiequivalence hI a b).2) hI.isLinear
    hI' e

end Line

end Supplements
