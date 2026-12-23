/-
The inclusions of the summands of a gluing of an extended modular functor.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairMap
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.GluingLaws

/-!
# The summands of a gluing

For a modular functor extended by a category the space of a glued surface is a sum over the simple
objects.  The laws of the gluing isomorphisms are read on the inclusions of the summands.

## Main definitions

* `TensorCat.ExtendedModularFunctor.glueSummand τ G l i`: the inclusion of the summand of `i`.

## Main results

* `TensorCat.ExtendedModularFunctor.map_glueSummand`, `map_glueSummand_of_glued`,
  `glueSummand_comm`, `glueSummand_swap`, `unionIso_glueSummand`.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor (dualOutIso)
open BordismPresentation.ModularFunctor.Labels (labels_keep labels_fst labels_snd keep_ne_fst
  keep_ne_snd exists_swap_iso)
open BordismPresentation.ModularFunctor.LabelCore (labels_comp_perm labels_comm)
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.ExtendedModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

section

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)

open Classical in
/-- The inclusion of the summand of the simple object `i` into the space of a glued surface. -/
def glueSummand (i : SimpleClass C) :
    (τ.space S).obj (G.labels i.out (i.out)ᘁ l) →ₗ[ℂ] (τ.space T).obj l :=
  (τ.glueIso G l).symm.toLinearMap ∘ₗ DirectSum.lof ℂ (SimpleClass C)
    (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i

/-- The component of an included vector at its simple object. -/
theorem glueIso_glueSummand_self (i : SimpleClass C)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    τ.glueIso G l (τ.glueSummand G l i y) i = y := by
  classical
  simp [glueSummand, DirectSum.lof_eq_of]

/-- Its component at another simple object. -/
theorem glueIso_glueSummand_of_ne {i j : SimpleClass C} (h : i ≠ j)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    τ.glueIso G l (τ.glueSummand G l i y) j = 0 := by
  classical
  simp [glueSummand, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- A vector with one component is the included component. -/
theorem eq_glueSummand {i : SimpleClass C} {x : (τ.space T).obj l}
    (h : ∀ j ≠ i, τ.glueIso G l x j = 0) : x = τ.glueSummand G l i (τ.glueIso G l x i) := by
  classical
  refine (τ.glueIso G l).injective (DFinsupp.ext fun j => ?_)
  rcases eq_or_ne i j with rfl | hj
  · exact (τ.glueIso_glueSummand_self G l i _).symm
  · exact (h j hj.symm).trans (τ.glueIso_glueSummand_of_ne G l hj _).symm

/-- The inclusions are natural in the labels. -/
theorem map_glueSummand {l l' : T.index → C} (η : l ⟶ l') (i : SimpleClass C)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    (τ.space T).map η (τ.glueSummand G l i y) =
      τ.glueSummand G l' i ((τ.space S).map (G.labelsMap i.out (i.out)ᘁ η) y) := by
  refine (τ.eq_glueSummand G l' fun j hj => ?_).trans (congrArg _ ?_)
  · rw [τ.glueIso_natural, τ.glueIso_glueSummand_of_ne G l hj.symm]
    exact map_zero _
  · rw [τ.glueIso_natural, τ.glueIso_glueSummand_self]

end

/-- A morphism glued from another one maps summand to summand. -/
theorem map_glueSummand_of_glued {S T S' T' : ParametrizedSurface} {a b : S.index}
    {a' b' : S'.index} (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S')
    (g : Morphism T T') (hf : S.surface.carrier ≃ₜ S'.surface.carrier)
    (hg : T.surface.carrier ≃ₜ T'.surface.carrier) (h1 : f.IsRepresentedBy hf)
    (h2 : g.IsRepresentedBy hg) (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (ha : f.perm a = a') (hb : f.perm b = b') (hk : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hw : g.weight = f.weight) (l : T'.index → C) (i : SimpleClass C)
    (hl : G.labels i.out (i.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels i.out (i.out)ᘁ l (f.perm j))
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ fun j => l (g.perm j))) :
    τ.map g l (τ.glueSummand G _ i y) =
      τ.glueSummand G' l i (τ.map f _ ((τ.space S).map (eqToHom hl) y)) := by
  have hl' := fun X Y : C => labels_comp_perm G G' f g ha hb hk X Y l
  refine (τ.eq_glueSummand G' l fun j hj => ?_).trans (congrArg _ ?_)
  · rw [τ.glueIso_map G G' f g hf hg h1 h2 h3 ha hb hk hw l j (hl' _ _),
      τ.glueIso_glueSummand_of_ne G _ hj.symm]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · rw [τ.glueIso_map G G' f g hf hg h1 h2 h3 ha hb hk hw l i hl, τ.glueIso_glueSummand_self]

/-- The two orders of gluing at disjoint pairs of circles include the summands alike. -/
theorem glueSummand_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index}
    {c₁ d₁ : S₁.index} {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T)
    (G₂ : Gluing S c d S₂) (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d)
    (ha : G₂.keep a₂ = a) (hb : G₂.keep b₂ = b)
    (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hx : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (y : (τ.space S).obj (G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l))) :
    τ.glueSummand G₁₂ l j (τ.glueSummand G₁ _ i y) =
      τ.glueSummand G₂₁ l i (τ.glueSummand G₂ _ j ((τ.space S).map (eqToHom hl) y)) := by
  have hl' := fun X Y X' Y' : C => labels_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk X Y X' Y' l
  have key := fun p q : SimpleClass C => τ.glueIso_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l p q
    (hl' _ _ _ _) (τ.glueSummand G₁₂ l j (τ.glueSummand G₁ _ i y))
  have h0 : ∀ p q, q ≠ j → τ.glueIso G₂ _ (τ.glueIso G₂₁ l
      (τ.glueSummand G₁₂ l j (τ.glueSummand G₁ _ i y)) p) q = 0 := fun p q hq => by
    rw [← key, τ.glueIso_glueSummand_of_ne G₁₂ l hq.symm, map_zero]
    exact map_zero _
  refine (τ.eq_glueSummand G₂₁ l fun p hp => ?_).trans (congrArg _ ?_)
  · refine (τ.glueIso G₂ _).injective ((DFinsupp.ext fun q => ?_).trans (map_zero _).symm)
    by_cases hq : q = j
    · subst hq
      rw [← key, τ.glueIso_glueSummand_self, τ.glueIso_glueSummand_of_ne G₁ _ hp.symm]
      exact map_zero _
    · exact h0 p q hq
  · refine (τ.eq_glueSummand G₂ _ (h0 i)).trans (congrArg _ ?_)
    rw [← key, τ.glueIso_glueSummand_self, τ.glueIso_glueSummand_self]

/-- The inclusions commute with disjoint union. -/
theorem unionIso_glueSummand {S S' T X X' : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b S') (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (hl : ∀ i : SimpleClass C, G'.labels i.out (i.out)ᘁ (P'.labels l m) =
      P.labels (G.labels i.out (i.out)ᘁ l) m)
    (y : (τ.space X).obj (G'.labels i.out (i.out)ᘁ (P'.labels l m))) :
    τ.unionIso P' l m (τ.glueSummand G' _ i y) =
      TensorProduct.map (τ.glueSummand G l i) LinearMap.id
        (τ.unionIso P _ m ((τ.space X).map (eqToHom (hl i)) y)) := by
  set z := τ.unionIso P _ m ((τ.space X).map (eqToHom (hl i)) y) with hz
  let x := (τ.unionIso P' l m).symm (TensorProduct.map (τ.glueSummand G l i) LinearMap.id z)
  have hx : τ.unionIso P' l m x = TensorProduct.map (τ.glueSummand G l i) LinearMap.id z :=
    LinearEquiv.apply_symm_apply _ _
  have key : ∀ j, τ.unionIso P _ m ((τ.space X).map (eqToHom (hl j)) (τ.glueIso G' _ x j)) =
      TensorProduct.map ((DirectSum.component ℂ (SimpleClass C)
        (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) j ∘ₗ
          (τ.glueIso G l).toLinearMap) ∘ₗ τ.glueSummand G l i) LinearMap.id z := fun j => by
    rw [τ.glueIso_union G P P' G' h1 h2 l m j (hl j) x, hx, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, LinearMap.comp_id]
  have hne : ∀ j ≠ i, τ.glueIso G' _ x j = 0 := fun j hj => by
    refine (ConcreteCategory.bijective_of_isIso ((τ.space X).map (eqToHom (hl j)))).1
      ((τ.unionIso P _ m).injective ((key j).trans ?_))
    rw [show (DirectSum.component ℂ (SimpleClass C)
        (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) j ∘ₗ
          (τ.glueIso G l).toLinearMap) ∘ₗ τ.glueSummand G l i = 0 from LinearMap.ext fun y =>
      τ.glueIso_glueSummand_of_ne G l hj.symm y, TensorProduct.map_zero_left, map_zero, map_zero]
    rfl
  have hi : τ.glueIso G' _ x i = y := by
    refine (ConcreteCategory.bijective_of_isIso ((τ.space X).map (eqToHom (hl i)))).1
      ((τ.unionIso P _ m).injective ((key i).trans ?_))
    rw [show (DirectSum.component ℂ (SimpleClass C)
        (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (τ.glueIso G l).toLinearMap) ∘ₗ τ.glueSummand G l i = LinearMap.id from
      LinearMap.ext fun y => τ.glueIso_glueSummand_self G l i y, TensorProduct.map_id]
    rfl
  rw [← hx, ← hi, ← τ.eq_glueSummand G' _ hne]

open BakalovKirillov (pairMap pairMap_keep pairMap_fst pairMap_snd pairMap_of_keep)

/-- With the circles in the other order the summand of `i` is that of the class of its dual. -/
theorem glueSummand_swap [IsFusion ℂ C] {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (G' : Gluing S b a T) (hx : ∀ x ∈ S.body, G'.toFun x = G.toFun x)
    (hkeep : G'.keep = G.keep) (l : T.index → C) (i j : SimpleClass C) (s : (i.out)ᘁ ≅ j.out)
    (t : i.out ≅ (j.out)ᘁ) (hst : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ)
    (hl : ∀ X Y : C, G.labels X Y l = G'.labels Y X l)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    τ.glueSummand G' l j ((τ.space S).map (pairMap G (𝟙 i.out) s.hom (𝟙 l) ≫ eqToHom (hl _ _) ≫
      pairMap G' (𝟙 j.out) t.hom (𝟙 l)) y) = τ.glueSummand G l i y := by
  have hk : ∀ (X Y X' Y' : C) (k : T.index),
      G.labels X Y l (G.keep k) = G'.labels X' Y' l (G.keep k) := fun X Y X' Y' k => by
    rw [labels_keep]
    conv_rhs => rw [← congrFun hkeep k, labels_keep]
  have key : ∀ (p q : SimpleClass C) (s : (p.out)ᘁ ≅ q.out) (t : p.out ≅ (q.out)ᘁ)
      (_ : (s.hom ⊗ₘ t.hom) ≫ rightEval θ q.out = ε_ p.out (p.out)ᘁ) (x : (τ.space T).obj l),
      τ.glueIso G' l x q = (τ.space S).map (pairMap G (𝟙 p.out) s.hom (𝟙 l) ≫ eqToHom (hl _ _) ≫
        pairMap G' (𝟙 q.out) t.hom (𝟙 l)) (τ.glueIso G l x p) := fun p q s t h x => by
    refine τ.glueIso_swap G G' hx hkeep l p q s t h _ (labels_fst G _ _ l)
      (labels_snd G' _ _ l).symm (labels_snd G _ _ l) (labels_fst G' _ _ l).symm
      (fun k => hk _ _ _ _ k) ?_ ?_ (fun k => ?_) x
    · rw [Pi.comp_apply, Pi.comp_apply, pairMap_fst, pairMap_snd, Functor.eqToHom_proj]
      simp
    · rw [Pi.comp_apply, Pi.comp_apply, pairMap_snd, pairMap_fst, Functor.eqToHom_proj]
      simp
    · rw [Pi.comp_apply, Pi.comp_apply, pairMap_keep, pairMap_of_keep G' _ _ _ (congrFun hkeep k),
        Functor.eqToHom_proj]
      simp
  refine Eq.symm ((τ.eq_glueSummand G' l fun q hq => ?_).trans (congrArg _ ?_))
  · let p := SimpleClass.dual ℂ q
    let d : (p.out)ᘁ ≅ q.out :=
      dualOutIso p ≪≫ eqToIso (congrArg SimpleClass.out (SimpleClass.dual_dual ℂ q))
    obtain ⟨t', ht'⟩ := exists_swap_iso θ d
    have hp : i ≠ p := fun h => hq (SimpleClass.eq_of_nonempty_out_iso
      ⟨d.symm ≪≫ eqToIso (congrArg (fun r : SimpleClass C => ((r.out)ᘁ : C)) h.symm) ≪≫ s⟩)
    rw [key p q d t' ht', τ.glueIso_glueSummand_of_ne G l hp]
    exact map_zero _
  · rw [key i j s t hst, τ.glueIso_glueSummand_self]

end TensorCat.ExtendedModularFunctor
