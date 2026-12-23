/-
The gluing map of a simple object and its dual for the modular functors of Bakalov and Kirillov.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.GraphSum
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Gluing

/-!
# The gluing map of a simple object and its dual

A modular functor of Bakalov and Kirillov has a gluing map for each pair of simple objects and each
multiplicity.  For a multiplicity of `i` and the chosen simple object of the class of its dual this
gives a gluing map with the dual of `i` itself as label, and the gluing laws carry over.

## Main definitions

* `TensorCat.BakalovKirillov.summandMap F r G l i`: the gluing map with the labels `i` and `iᘁ`.

## Main results

* `TensorCat.BakalovKirillov.summandMap_bijective`: the sum of these maps is an isomorphism if the
  other multiplicities are zero.
* `TensorCat.BakalovKirillov.summandMap_map`, `TensorCat.BakalovKirillov.summandMap_union`,
  `TensorCat.BakalovKirillov.summandMap_comm`: morphisms of surfaces, disjoint unions and two
  gluings.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor BordismPresentation.ModularFunctor.Labels
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [RightRigidCategory C] (F : ModularFunctor C)
  (r : ∀ i, F.R.mult i (SimpleClass.dual ℂ i))
  {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)

/-- The **gluing map of a simple object `i` and its dual**. -/
def summandMap (i : SimpleClass C) :
    (F.space S).obj (G.labels i.out (i.out)ᘁ l) →ₗ[ℂ] (F.space T).obj l :=
  F.glue G l i (SimpleClass.dual ℂ i) (r i) ∘ₗ
    (sndEquiv G F.toSurfaceFunctor i.out (dualOutIso i) l).toLinearMap

/-- It is the gluing map of the chosen simple objects after this action. -/
theorem summandMap_apply (i : SimpleClass C) (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    summandMap F r G l i x = F.glue G l i (SimpleClass.dual ℂ i) (r i)
      ((F.space S).map (pairMap G (𝟙 i.out) (dualOutIso i).hom (𝟙 l)) x) :=
  rfl

variable (h0 : ∀ i j, j ≠ SimpleClass.dual ℂ i → ∀ s : F.R.mult i j, s = 0)
  (h1 : ∀ i (s : F.R.mult i (SimpleClass.dual ℂ i)), ∃ c : ℂ, s = c • r i) (hr : ∀ i, r i ≠ 0)

include h0 h1 hr in
open Classical in
/-- The space of the glued surface is the sum over the simple objects if the other multiplicities
are zero and the given ones span. -/
theorem summandMap_bijective :
    Function.Bijective (DirectSum.toModule ℂ (SimpleClass C) ((F.space T).obj l)
      fun i => summandMap F r G l i) :=
  (bijective_toModule_graph_iff (R := fun p => F.R.mult p.1 p.2)
    (V := fun p => (F.space S).obj (G.labels p.1.out p.2.out l))
    (fun i => sndEquiv G F.toSurfaceFunctor i.out (dualOutIso i) l) r (fun p => h0 p.1 p.2) h1 hr
    fun p => F.glue G l p.1 p.2).2 (F.glue_bijective G l)

/-- It is natural in the labels. -/
theorem summandMap_natural {l l' : T.index → C} (η : l ⟶ l') (i : SimpleClass C)
    (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    summandMap F r G l' i ((F.space S).map (G.labelsMap i.out (i.out)ᘁ η) x) =
      (F.space T).map η (summandMap F r G l i x) := by
  rw [summandMap_apply, summandMap_apply, ← F.glue_natural, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply]
  simp only [labelsMap_eq_pairMap, pairMap_comp, Category.id_comp, Category.comp_id]

/-- A morphism of surfaces that comes from one of the surfaces to be glued. -/
theorem summandMap_map {S' T' : ParametrizedSurface} {a' b' : S'.index}
    (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg)
    (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (h4 : f.perm a = a') (h5 : f.perm b = b') (h6 : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (h7 : g.weight = f.weight) (l : T'.index → C) (i : SimpleClass C)
    (hl : G.labels i.out (i.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels i.out (i.out)ᘁ l (f.perm j))
    (x : (F.space S).obj (G.labels i.out (i.out)ᘁ fun j => l (g.perm j))) :
    F.map g l (summandMap F r G _ i x) =
      summandMap F r G' l i (F.map f _ ((F.space S).map (eqToHom hl) x)) := by
  have hl' := LabelCore.labels_comp_perm G G' f g h4 h5 h6 i.out (SimpleClass.dual ℂ i).out l
  rw [summandMap_apply, summandMap_apply,
    F.glue_map G G' f g hf hg h1 h2 h3 h4 h5 h6 h7 l i _ (r i) hl', ← F.map_natural,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  congr 4
  exact congrArg (F.space S).map (pairMap_perm G G' h4 h5 h6 (𝟙 _) _ (𝟙 l) hl hl')

/-- Gluing commutes with disjoint unions. -/
theorem summandMap_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (hl : G'.labels i.out (i.out)ᘁ (P'.labels l m) = P.labels (G.labels i.out (i.out)ᘁ l) m)
    (x : (F.space X).obj (G'.labels i.out (i.out)ᘁ (P'.labels l m))) :
    F.unionIso P' l m (summandMap F r G' _ i x) =
      TensorProduct.map (summandMap F r G l i) LinearMap.id
        (F.unionIso P _ m ((F.space X).map (eqToHom hl) x)) := by
  have hl' := labels_union G P P' G' h2 i.out (SimpleClass.dual ℂ i).out l m
  rw [summandMap_apply, F.glue_union G P P' G' h1 h2 l m i _ (r i) hl']
  have key := pairMap_union G P P' G' h2 (𝟙 i.out) (dualOutIso i).hom (𝟙 l) (𝟙 m) hl hl'
  rw [unionMap_id] at key
  rw [← Functor.map_comp_apply, key, Functor.map_comp_apply, F.unionIso_natural,
    CategoryTheory.Functor.map_id, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

/-- Two gluings at disjoint pairs of circles may be made in either order. -/
theorem summandMap_comm {S S₁ S₂ T : ParametrizedSurface} {a b c e : S.index} {c₁ e₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ e₁ T) (G₂ : Gluing S c e S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (h1 : G₁.keep c₁ = c) (h2 : G₁.keep e₁ = e) (h3 : G₂.keep a₂ = a)
    (h4 : G₂.keep b₂ = b) (h5 : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (h6 : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (x : (F.space S).obj (G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l))) :
    summandMap F r G₁₂ l j (summandMap F r G₁ _ i x) =
      summandMap F r G₂₁ l i (summandMap F r G₂ _ j ((F.space S).map (eqToHom hl) x)) := by
  have hl' := LabelCore.labels_comm G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 i.out (SimpleClass.dual ℂ i).out
    j.out (SimpleClass.dual ℂ j).out l
  rw [summandMap_apply, summandMap_apply, summandMap_apply, summandMap_apply, ← F.glue_natural,
    ← F.glue_natural, F.glue_comm G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 h6 l i _ j _ (r i) (r j) hl']
  simp only [← Functor.map_comp_apply, labelsMap_eq_pairMap, Category.assoc, pairMap_comp,
    Category.id_comp, Category.comp_id]
  congr 4
  exact congrArg (F.space S).map (pairMap_comm G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 _ _ _ _ (𝟙 l) hl hl')

end TensorCat.BakalovKirillov
