/-
The gluing isomorphisms of an extended modular functor along other simple objects.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.OfExtended
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.ToExtended
import Canon.Lemmas.TensorCat.IntegralRep
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The gluing isomorphisms along other simple objects

The space of a glued surface is a sum over the classes `i` of simple objects, with a chosen object
of the class and its dual on the glued circles.  Any other objects of these classes will do:
isomorphisms with the chosen ones carry the gluing isomorphism over, all of them alike, and the
moves of fusion and S-type keep their form.

## Main definitions

* `TensorCat.ExtendedModularFunctor.pairEquiv`: an isomorphism of the label of two glued circles.
* `TensorCat.ExtendedModularFunctor.lastLetters`: a morphism of the last two of three letters.

## Main results

* `TensorCat.ExtendedModularFunctor.existsUnique_glueIso`: the gluing isomorphism for any choice of
  simple objects.
* `TensorCat.ExtendedModularFunctor.sphereIso_glueSummand`: the fusion move for any simple object.
* `TensorCat.ExtendedModularFunctor.sphereIso_sMove`: the S-move for any simple objects.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor BordismPresentation.ModularFunctor.Labels
open TensorCat.BakalovKirillov
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.ExtendedModularFunctor

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism of words of three letters that keeps the first. -/
def lastLetters (V : C) {X X' A A' : C} (x : X ⟶ X') (x' : A ⟶ A') :
    tensorWord [V, X, A] ⟶ tensorWord [V, X', A'] :=
  𝟙 V ⊗ₘ x ⊗ₘ x' ⊗ₘ 𝟙 (𝟙_ C)

section Dual

variable [RightRigidCategory C]

/-- Isomorphic objects have the same evaluation. -/
theorem eval_iso {X X' : C} (e : X ≅ X') :
    ((e.invᘁ) ⊗ₘ e.hom) ≫ ε_ X' X'ᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, ← Category.assoc,
    ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- Isomorphic objects have the same coevaluation. -/
theorem coev_iso {Y Y' : C} (d : Y ≅ Y') :
    η_ Y' Y'ᘁ ≫ (d.inv ⊗ₘ (d.homᘁ)) = η_ Y Yᘁ := by
  rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← comp_whiskerRight, d.hom_inv_id, id_whiskerRight, Category.comp_id]

end Dual

variable [BraidedCategory C]

/-- A morphism of the two ends of an arc slides along it past a new arc. -/
theorem comp_loop {X X' A A' Y B : C} (x : X ⟶ X') (x' : A ⟶ A') (c : 𝟙_ C ⟶ Y ⊗ B)
    (p : X' ⊗ A' ⟶ 𝟙_ C) :
    (x ⊗ₘ x') ≫ X' ◁ ((λ_ A').inv ≫ c ▷ A' ≫ (α_ Y B A').hom) ≫ (α_ X' Y (B ⊗ A')).inv ≫
      ((β_ X' Y).hom ⊗ₘ (β_ B A').hom) ≫ (α_ Y X' (A' ⊗ B)).hom ≫
        Y ◁ ((α_ X' A' B).inv ≫ p ▷ B ≫ (λ_ B).hom) =
    X ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ Y B A).hom) ≫ (α_ X Y (B ⊗ A)).inv ≫
      ((β_ X Y).hom ⊗ₘ (β_ B A).hom) ≫ (α_ Y X (A ⊗ B)).hom ≫
        Y ◁ ((α_ X A B).inv ≫ ((x ⊗ₘ x') ≫ p) ▷ B ≫ (λ_ B).hom) := by
  have h1 : (x ⊗ₘ x') ≫ X' ◁ ((λ_ A').inv ≫ c ▷ A' ≫ (α_ Y B A').hom) =
      X ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ Y B A).hom) ≫ (x ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 B ⊗ₘ x'))) := by
    have h : x' ≫ (λ_ A').inv ≫ c ▷ A' ≫ (α_ Y B A').hom =
        ((λ_ A).inv ≫ c ▷ A ≫ (α_ Y B A).hom) ≫ Y ◁ B ◁ x' := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Category.assoc, Category.assoc,
        associator_naturality_right]
    rw [tensorHom_def' x x', Category.assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc, h,
      whiskerLeft_comp_assoc, id_tensorHom, id_tensorHom, tensorHom_def' x]
  have h3 : ((x ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 B ⊗ₘ x')) ≫ ((β_ X' Y).hom ⊗ₘ (β_ B A').hom) =
      ((β_ X Y).hom ⊗ₘ (β_ B A).hom) ≫ ((𝟙 Y ⊗ₘ x) ⊗ₘ (x' ⊗ₘ 𝟙 B)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality,
      BraidedCategory.braiding_naturality]
  rw [reassoc_of% h1, associator_inv_naturality_assoc, reassoc_of% h3, associator_naturality_assoc]
  refine congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) ?_
  rw [id_tensorHom, ← whiskerLeft_comp, associator_inv_naturality_assoc, tensorHom_id,
    comp_whiskerRight, Category.assoc]

/-- A morphism of the two ends of the new arc slides along it past the old one. -/
theorem loop_comp {X A Y Y' B B' : C} (y : Y ⟶ Y') (y' : B ⟶ B') (c : 𝟙_ C ⟶ Y ⊗ B)
    (p : X ⊗ A ⟶ 𝟙_ C) :
    (X ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ Y B A).hom) ≫ (α_ X Y (B ⊗ A)).inv ≫
      ((β_ X Y).hom ⊗ₘ (β_ B A).hom) ≫ (α_ Y X (A ⊗ B)).hom ≫
        Y ◁ ((α_ X A B).inv ≫ p ▷ B ≫ (λ_ B).hom)) ≫ (y ⊗ₘ y') =
    X ◁ ((λ_ A).inv ≫ (c ≫ (y ⊗ₘ y')) ▷ A ≫ (α_ Y' B' A).hom) ≫ (α_ X Y' (B' ⊗ A)).inv ≫
      ((β_ X Y').hom ⊗ₘ (β_ B' A).hom) ≫ (α_ Y' X (A ⊗ B')).hom ≫
        Y' ◁ ((α_ X A B').inv ≫ p ▷ B' ≫ (λ_ B').hom) := by
  have h1 : Y ◁ ((α_ X A B).inv ≫ p ▷ B ≫ (λ_ B).hom) ≫ (y ⊗ₘ y') =
      (y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 A ⊗ₘ y'))) ≫ Y' ◁ ((α_ X A B').inv ≫ p ▷ B' ≫ (λ_ B').hom) := by
    have h : ((α_ X A B).inv ≫ p ▷ B ≫ (λ_ B).hom) ≫ y' =
        X ◁ A ◁ y' ≫ (α_ X A B').inv ≫ p ▷ B' ≫ (λ_ B').hom := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, Category.assoc,
        Category.assoc, leftUnitor_naturality]
    rw [tensorHom_def' y y', ← whiskerLeft_comp_assoc, h, whiskerLeft_comp, Category.assoc,
      whisker_exchange, id_tensorHom, id_tensorHom, tensorHom_def' y, Category.assoc]
  have h3 : ((β_ X Y).hom ⊗ₘ (β_ B A).hom) ≫ ((y ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 A ⊗ₘ y')) =
      ((𝟙 X ⊗ₘ y) ⊗ₘ (y' ⊗ₘ 𝟙 A)) ≫ ((β_ X Y').hom ⊗ₘ (β_ B' A).hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality,
      BraidedCategory.braiding_naturality]
  simp only [Category.assoc]
  rw [h1, ← associator_naturality_assoc, reassoc_of% h3, ← associator_inv_naturality_assoc]
  rw [id_tensorHom, ← whiskerLeft_comp_assoc]
  refine congrArg (X ◁ · ≫ _) ?_
  rw [Category.assoc, Category.assoc, ← associator_naturality, comp_whiskerRight, Category.assoc,
    tensorHom_id]

variable [RightRigidCategory C]

/-- Isomorphic objects have the same evaluation on the other side. -/
theorem rightEval_iso (θ : 𝟭 C ≅ 𝟭 C) {X X' : C} (e : X ≅ X') :
    (e.hom ⊗ₘ (e.invᘁ)) ≫ rightEval θ X' = rightEval θ X := by
  have h : e.hom ≫ θ.hom.app X' = θ.hom.app X ≫ e.hom := θ.hom.naturality e.hom
  have h' : (e.hom ⊗ₘ (e.invᘁ)) ≫ θ.hom.app X' ▷ X'ᘁ =
      θ.hom.app X ▷ Xᘁ ≫ (e.hom ⊗ₘ (e.invᘁ)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.id_comp, Category.comp_id]
  rw [rightEval, reassoc_of% h', BraidedCategory.braiding_naturality_assoc, eval_iso, rightEval]

/-- Isomorphic colours of the two arcs give the same morphism. -/
theorem loopMap_iso (θ : 𝟭 C ≅ 𝟭 C) {X X' Y Y' : C} (e : X ≅ X') (d : Y ≅ Y') :
    (e.hom ⊗ₘ (e.invᘁ)) ≫ loopMap θ X' Y' ≫ (d.inv ⊗ₘ (d.homᘁ)) = loopMap θ X Y := by
  rw [loopMap, loop_comp, coev_iso, comp_loop, rightEval_iso, loopMap]

/-- So it is on words of three letters. -/
theorem loopWord_iso (θ : 𝟭 C ≅ 𝟭 C) (V : C) {X X' Y Y' : C} (e : X ≅ X') (d : Y ≅ Y') :
    lastLetters V e.hom (e.invᘁ) ≫ loopWord θ V X' Y' ≫ lastLetters V d.inv (d.homᘁ) =
      loopWord θ V X Y := by
  have h1 : (e.hom ⊗ₘ (e.invᘁ) ⊗ₘ 𝟙 (𝟙_ C)) ≫ X' ◁ (ρ_ X'ᘁ).hom =
      X ◁ (ρ_ Xᘁ).hom ≫ (e.hom ⊗ₘ (e.invᘁ)) := by
    rw [tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, rightUnitor_naturality, Category.id_comp, Category.comp_id]
  have h2 : Y' ◁ (ρ_ Y'ᘁ).inv ≫ (d.inv ⊗ₘ (d.homᘁ) ⊗ₘ 𝟙 (𝟙_ C)) =
      (d.inv ⊗ₘ (d.homᘁ)) ≫ Y ◁ (ρ_ Yᘁ).inv := by
    rw [tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, rightUnitor_inv_naturality, Category.id_comp, Category.comp_id]
  unfold loopWord
  show (𝟙 V ⊗ₘ e.hom ⊗ₘ (e.invᘁ) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      V ◁ (X' ◁ (ρ_ X'ᘁ).hom ≫ loopMap θ X' Y' ≫ Y' ◁ (ρ_ Y'ᘁ).inv) ≫
        (𝟙 V ⊗ₘ d.inv ⊗ₘ (d.homᘁ) ⊗ₘ 𝟙 (𝟙_ C)) =
    V ◁ (X ◁ (ρ_ Xᘁ).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ Yᘁ).inv)
  rw [id_tensorHom, id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp]
  simp only [Category.assoc]
  rw [h2, reassoc_of% h1, ← loopMap_iso θ e d]
  simp only [Category.assoc]

end Word

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

section Glue

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)

/-- The space with `V` and its dual on the glued circles is that with an isomorphic object. -/
def pairEquiv {V W : C} (e : V ≅ W) :
    (τ.space S).obj (G.labels V Vᘁ l) ≃ₗ[ℂ] (τ.space S).obj (G.labels W Wᘁ l) :=
  FGModuleCat.isoToLinearEquiv ((τ.space S).mapIso
    { hom := pairMap G e.hom (e.invᘁ) (𝟙 l)
      inv := pairMap G e.inv (e.homᘁ) (𝟙 l)
      hom_inv_id := by
        rw [pairMap_comp, e.hom_inv_id, ← comp_rightAdjointMate, e.hom_inv_id,
          rightAdjointMate_id, Category.comp_id, pairMap_id]
      inv_hom_id := by
        rw [pairMap_comp, e.inv_hom_id, ← comp_rightAdjointMate, e.inv_hom_id,
          rightAdjointMate_id, Category.comp_id, pairMap_id] })

theorem pairEquiv_apply {V W : C} (e : V ≅ W) (x : (τ.space S).obj (G.labels V Vᘁ l)) :
    τ.pairEquiv G l e x = (τ.space S).map (pairMap G e.hom (e.invᘁ) (𝟙 l)) x :=
  rfl

variable [IsFusion ℂ C]

/-- All isomorphisms of an object with a chosen simple object act alike. -/
theorem pairEquiv_congr {V : C} {i : SimpleClass C} (e e' : V ≅ i.out)
    (x : (τ.space S).obj (G.labels V Vᘁ l)) : τ.pairEquiv G l e x = τ.pairEquiv G l e' x := by
  obtain ⟨z, hz⟩ := exists_eq_smul_id i (e'.inv ≫ e.hom)
  have h1 : e.hom = z • e'.hom := by
    rw [← Category.comp_id e'.hom, ← Linear.comp_smul, ← hz, e'.hom_inv_id_assoc]
  have hz0 : z ≠ 0 := fun h => SimpleClass.id_out_ne_zero i (by
    rw [← e.inv_hom_id, h1, h, zero_smul, Limits.comp_zero])
  have h2 : e.inv = z⁻¹ • e'.inv := by
    rw [← cancel_epi e.hom, e.hom_inv_id, h1, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hz0, one_smul, e'.hom_inv_id]
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [pairEquiv_apply, pairEquiv_apply, h1, h2, IntegralRep.rightAdjointMate_smul]
  refine (space_pairMap_smul_fst G τ.surfaceFunctor z _ _ _ x).trans ?_
  refine (congrArg (z • ·) (space_pairMap_smul_snd G τ.surfaceFunctor z⁻¹ _ _ _ x)).trans ?_
  exact smul_inv_smul₀ hz0 _

/-- **The gluing isomorphism does not depend on the chosen simple objects.**  For any objects `V i`
of the classes `i` there is exactly one isomorphism onto the sum of the spaces with `V i` and its
dual on the glued circles that every isomorphism of `V i` with the chosen object takes to the gluing
isomorphism. -/
theorem existsUnique_glueIso (V : SimpleClass C → C) (hV : ∀ i, Nonempty (V i ≅ i.out)) :
    ∃! φ : (τ.space T).obj l ≃ₗ[ℂ] ⨁ i, (τ.space S).obj (G.labels (V i) (V i)ᘁ l),
      ∀ x i (e : V i ≅ i.out),
        (τ.space S).map (pairMap G e.hom (e.invᘁ) (𝟙 l)) (φ x i) = τ.glueIso G l x i := by
  let ψ : (⨁ i : SimpleClass C, (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) ≃ₗ[ℂ]
      ⨁ i, (τ.space S).obj (G.labels (V i) (V i)ᘁ l) :=
    DFinsupp.mapRange.linearEquiv fun i => (τ.pairEquiv G l (hV i).some).symm
  refine ⟨(τ.glueIso G l).trans ψ, fun x i e => ?_, fun φ hφ => LinearEquiv.ext fun x =>
    DFinsupp.ext fun i => (τ.pairEquiv G l (hV i).some).injective ?_⟩
  · exact (τ.pairEquiv_congr G l e (hV i).some _).trans
      ((τ.pairEquiv G l (hV i).some).apply_symm_apply _)
  · exact (hφ x i _).trans ((τ.pairEquiv G l (hV i).some).apply_symm_apply _).symm

end Glue

/-- **The fusion move along any simple object** is the composition with its evaluation, as it is for
the chosen one; an isomorphism of the two objects identifies their summands. -/
theorem sphereIso_glueSummand {V : C} {i : SimpleClass C} (e : V ≅ i.out)
    {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (h1 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (h2 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (h3 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (h4 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (A B : List C)
    (hl : U.labels lS lS' = G.labels V Vᘁ l)
    (hS : A ++ [Vᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : V :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [Vᘁ])) (v : 𝟙_ C ⟶ tensorWord (V :: B)) :
    τ.sphereIso Q l (τ.glueSummand G l i ((τ.space X).map (pairMap G e.hom (e.invᘁ) (𝟙 l))
        ((τ.space X).map (eqToHom hl) ((τ.unionIso U lS lS').symm
          ((τ.sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
            (τ.sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS'))))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A V B ≫ eqToHom (congrArg tensorWord hT) := by
  have hb : U.indexEquiv (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) = .inl _ :=
    U.indexEquiv.apply_symm_apply _
  have ha : U.indexEquiv (U.indexEquiv.symm (.inr (P'.order 0))) = .inr _ :=
    U.indexEquiv.apply_symm_apply _
  have hlast : lS (P.order (Fin.last n)) = Vᘁ :=
    (union_labels_of_inl U lS lS' hb).symm.trans ((congrFun hl _).trans (labels_snd G _ _ l))
  have hfirst : lS' (P'.order 0) = V :=
    (union_labels_of_inr U lS lS' ha).symm.trans ((congrFun hl _).trans (labels_fst G _ _ l))
  have hinl k s (h : U.indexEquiv (G.keep k) = .inl s) : s ≠ P.order (Fin.last n) ∧ lS s = l k :=
    ⟨fun hs => keep_ne_snd G k (U.indexEquiv.eq_symm_apply.2 (h.trans (congrArg Sum.inl hs))),
      (union_labels_of_inl U lS lS' h).symm.trans ((congrFun hl _).trans (labels_keep G _ _ l k))⟩
  have hinr k t (h : U.indexEquiv (G.keep k) = .inr t) : t ≠ P'.order 0 ∧ lS' t = l k :=
    ⟨fun ht => keep_ne_fst G k (U.indexEquiv.eq_symm_apply.2 (h.trans (congrArg Sum.inr ht))),
      (union_labels_of_inr U lS lS' h).symm.trans ((congrFun hl _).trans (labels_keep G _ _ l k))⟩
  obtain ⟨mS, hc, hlS, ζ, hζ, hζ'⟩ := exists_replace lS _ hlast (e.invᘁ)
  obtain ⟨mS', hc', hlS', ξ, hξ, hξ'⟩ := exists_replace lS' _ hfirst e.hom
  have hm : U.labels mS mS' = G.labels i.out (i.out)ᘁ l := funext fun j => by
    rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    · rw [labels_keep]
      rcases h : U.indexEquiv (G.keep k) with s | t
      · rw [union_labels_of_inl U mS mS' h, ← hlS s (hinl k s h).1, (hinl k s h).2]
      · rw [union_labels_of_inr U mS mS' h, ← hlS' t (hinr k t h).1, (hinr k t h).2]
    · rw [labels_fst, union_labels_of_inr U mS mS' ha, hc']
    · rw [labels_snd, union_labels_of_inl U mS mS' hb, hc]
  have key : eqToHom hl ≫ pairMap G e.hom (e.invᘁ) (𝟙 l) = U.labelsMap ζ ξ ≫ eqToHom hm := by
    refine labels_hom_ext (G := G) (fun k => ?_) ?_ ?_
    · rcases h : U.indexEquiv (G.keep k) with s | t
      · simp [pairMap_keep, unionMap_of_inl U _ _ h, hζ' s (hinl k s h).1]
      · simp [pairMap_keep, unionMap_of_inr U _ _ h, hξ' t (hinr k t h).1]
    · simp [pairMap_fst, unionMap_of_inr U _ _ ha, hξ]
    · simp [pairMap_snd, unionMap_of_inl U _ _ hb, hζ]
  obtain ⟨A', B', hgS, hgS', hgT, u', v', hu, hv, hnat⟩ :=
    exists_contractPair_natural (fun k => ζ (P.order k)) (fun k => ξ (P'.order k))
      (fun k => 𝟙 (l (Q.order k)))
      (fun k => by rw [hζ' _ (hinl _ _ (h3 k)).1, arrow_mk_eqToHom _ (hinl _ _ (h3 k)).2])
      (fun k => by rw [hξ' _ (hinr _ _ (h4 k)).1, arrow_mk_eqToHom _ (hinr _ _ (h4 k)).2])
      (e.invᘁ) e.hom (by rw [hζ, arrow_mk_conj]) (by rw [hξ, arrow_mk_conj])
      (ε_ V Vᘁ) (ε_ i.out (i.out)ᘁ) (eval_iso e) hS hS' hT u v
  have hF := τ.ribbonData.fusion P P' U G Q h1 h2 h3 h4 l mS mS' i A' B' hm hgS hgS' hgT u' v'
  rw [tensorWordMap_id, Category.comp_id, contractPair_eval, contractPair_eval] at hnat
  rw [← hnat, ← hu, ← hv] at hF
  refine Eq.trans ?_ hF
  rw [← Functor.map_comp_apply, key, Functor.map_comp_apply]
  refine congrArg (fun z => τ.sphereIso Q l (τ.glueSummand G l i ((τ.space X).map (eqToHom hm) z)))
    ((LinearEquiv.eq_symm_apply _).2 ?_)
  rw [τ.unionIso_natural, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ((LinearEquiv.eq_symm_apply _).2 ?_)
    ((LinearEquiv.eq_symm_apply _).2 ?_)
  · exact (τ.sphereIso_natural P ζ _).trans (by rw [LinearEquiv.apply_symm_apply])
  · exact (τ.sphereIso_natural P' ξ _).trans (by rw [LinearEquiv.apply_symm_apply])

/-- Morphisms of the labels of two glued circles of the standard sphere with three holes act on the
last two letters. -/
theorem exists_sphereIso_pairMap {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (l : T.index → C) {V X X' A A' : C} (x : X ⟶ X')
    (x' : A ⟶ A') (hs : [V, X, A] = List.ofFn fun k => G.labels X A l (P.order k)) :
    ∃ hs' : [V, X', A'] = List.ofFn fun k => G.labels X' A' l (P.order k),
      ∀ u : 𝟙_ C ⟶ tensorWord [V, X, A],
        τ.sphereIso P _ ((τ.space S).map (pairMap G x x' (𝟙 l))
            ((τ.sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
          u ≫ lastLetters V x x' ≫ eqToHom (congrArg tensorWord hs') := by
  obtain ⟨k, hk⟩ : ∃ k, G.keep k = P.order 0 :=
    ((keep_cases G (P.order 0)).resolve_right fun h => by
      rcases h with h | h <;> simpa using P.order.injective h)
  have hl (X A : C) : (List.ofFn fun k => G.labels X A l (P.order k)) = [l k, X, A] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact congrArg₂ (· :: ·) ((congrArg _ hk.symm).trans (labels_keep G X A l k))
      (congrArg₂ (· :: [·]) (labels_fst G X A l) (labels_snd G X A l))
  obtain rfl : V = l k := (List.cons.inj (hs.trans (hl X A))).1
  have hs' : [l k, X', A'] = List.ofFn fun k => G.labels X' A' l (P.order k) := (hl X' A').symm
  refine ⟨hs', fun u => ?_⟩
  have h := tensorWordMap_three (fun j => pairMap G x x' (𝟙 l) (P.order j)) (𝟙 (l k)) x x'
    (by rw [pairMap_of_keep G _ _ _ hk, arrow_mk_conj]; rfl)
    (by rw [pairMap_fst, arrow_mk_conj]) (by rw [pairMap_snd, arrow_mk_conj]) hs hs'
  rw [τ.sphereIso_natural, LinearEquiv.apply_symm_apply, Category.assoc]
  exact congrArg (u ≫ ·) h

/-- **The S-move has the same entries for any simple objects** as for the chosen ones; isomorphisms
of the objects identify their summands. -/
theorem sphereIso_sMove {r : ℂ} (h : τ.HasModularData r) {X Y : C} {i j : SimpleClass C}
    (e : X ≅ i.out) (d : Y ≅ j.out) {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (h1 : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (h2 : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (h3 : f.IsRepresentedBy ((ta.trans tb).trans ta)) (h4 : f.weight = 0)
    (l : T.index → C) (V : C)
    (hs : [V, X, Xᘁ] = List.ofFn fun k => G.labels X Xᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [V, Y, Yᘁ] = List.ofFn fun k => G.labels Y Yᘁ l (P.order k))
    (u : 𝟙_ C ⟶ tensorWord [V, X, Xᘁ]) :
    τ.sphereIso P _ ((τ.space S).map (pairMap G d.inv (d.homᘁ) (𝟙 l))
        (τ.glueIso G l (τ.map f l (τ.glueSummand G _ i
          ((τ.space S).map (pairMap G e.hom (e.invᘁ) (𝟙 _))
            ((τ.sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))))) j)) =
      (ribbonScalarDim ℂ θ Y / r) •
        (u ≫ loopWord θ V X Y ≫ eqToHom (congrArg tensorWord ht)) := by
  obtain ⟨hs', hin⟩ := τ.exists_sphereIso_pairMap P G _ e.hom (e.invᘁ) hs
  obtain ⟨ht', _⟩ := τ.exists_sphereIso_pairMap P G l d.hom (d.invᘁ) ht
  obtain ⟨_, hout⟩ := τ.exists_sphereIso_pairMap P G l d.inv (d.homᘁ) ht'
  have h5 := h.sMove P G ta tb h1 h2 f h3 h4 l V i j hs' ht'
    (u ≫ lastLetters V e.hom (e.invᘁ))
  have h6 := hout ((ribbonScalarDim ℂ θ j.out / r) •
    ((u ≫ lastLetters V e.hom (e.invᘁ)) ≫ loopWord θ V i.out j.out))
  rw [← loopWord_iso θ V e d, ribbonScalarDim_eq_of_iso ℂ θ d]
  refine (congrArg (fun z => τ.sphereIso P _ ((τ.space S).map (pairMap G d.inv (d.homᘁ) (𝟙 l)) z))
    ?_).trans (h6.trans ?_)
  · refine (LinearEquiv.eq_symm_apply _).2 ?_
    refine Eq.trans ?_ (h5.trans ?_)
    · refine congrArg (fun z => τ.sphereIso P _ (τ.glueIso G l (τ.map f l
        (τ.glueSummand G _ i z)) j)) ((LinearEquiv.eq_symm_apply _).2 ?_)
      rw [hin, Category.assoc]
    · simp only [Linear.smul_comp, Category.assoc]
  · simp only [Linear.smul_comp, Category.assoc]

end TensorCat.ExtendedModularFunctor
