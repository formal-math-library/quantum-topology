/-
Natural transformations between additive functors out of a Deligne product.
-/
import Canon.Lemmas.TensorCat.DeligneProductPremodular

/-!
# Extending natural transformations from the pure objects of a Deligne product

Let `T : C × D ⥤ E` exhibit `E` as a Deligne product and let `F`, `G` be additive functors out of
`E`.  A family of morphisms `F (T p) ⟶ G (T p)` natural in `p` extends to exactly one natural
transformation `F ⟶ G`.

* `TensorCat.IsDeligneProduct.app_ext`: natural transformations agreeing on the `T p` agree;
* `TensorCat.IsDeligneProduct.extend`, `TensorCat.IsDeligneProduct.extend_app_obj`: the extension;
* `TensorCat.IsDeligneProduct.extendIso`: the extension of a family of isomorphisms.
-/

noncomputable section

universe w v v' u₁ u₂ u₃ u'

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

namespace IsDeligneProduct

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} {V : Type u'} [Category.{v'} V] [Preadditive V] (F G : E ⥤ V)
  [F.Additive] [G.Additive]

include k in
omit [G.Additive] in
/-- Natural transformations out of an additive functor on a Deligne product agree as soon as
they agree at the objects `T p`. -/
theorem app_ext (hT : IsDeligneProduct k T) {θ θ' : F ⟶ G}
    (h : ∀ p, θ.app (T.obj p) = θ'.app (T.obj p)) : θ = θ' := by
  ext Z
  obtain ⟨n, X, Y, p, i, hsum⟩ := hT.exists_sum_comp_eq_id Z
  rw [← Category.id_comp (θ.app Z), ← Category.id_comp (θ'.app Z), ← F.map_id, ← hsum, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [F.map_comp, Category.assoc, θ.naturality, θ'.naturality, h]

variable (θ : ∀ p, F.obj (T.obj p) ⟶ G.obj (T.obj p))

include k in
/-- A family natural at the morphisms `T f` is natural at every morphism between two objects
`T p`: these are sums of morphisms `T f`. -/
theorem family_naturality (hT : IsDeligneProduct k T)
    (hθ : ∀ {p q : C × D} (f : p ⟶ q), F.map (T.map f) ≫ θ q = θ p ≫ G.map (T.map f))
    {X X' : C} {Y Y' : D} (g : T.obj (X, Y) ⟶ T.obj (X', Y')) :
    F.map g ≫ θ (X', Y') = θ (X, Y) ≫ G.map g := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective g
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => rw [he]; exact hθ _
  | add s t hs ht =>
    rw [map_add, F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]

/-- The value of the extension at an object, through a chosen decomposition of it. -/
def extendApp (hT : IsDeligneProduct k T) (Z : E) : F.obj Z ⟶ G.obj Z :=
  let h := hT.exists_sum_comp_eq_id Z
  ∑ a, F.map (h.choose_spec.choose_spec.choose_spec.choose a) ≫
    θ (h.choose_spec.choose a, h.choose_spec.choose_spec.choose a) ≫
      G.map (h.choose_spec.choose_spec.choose_spec.choose_spec.choose a)

include k in
/-- The extension turns a morphism out of an object `T p` into the value of the family there. -/
theorem map_comp_extendApp (hT : IsDeligneProduct k T)
    (hθ : ∀ {p q : C × D} (f : p ⟶ q), F.map (T.map f) ≫ θ q = θ p ≫ G.map (T.map f))
    {p : C × D} {Z : E} (g : T.obj p ⟶ Z) :
    F.map g ≫ extendApp F G θ hT Z = θ p ≫ G.map g := by
  have hs :=
    (hT.exists_sum_comp_eq_id Z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rw [extendApp, Preadditive.comp_sum]
  conv_rhs => rw [← Category.comp_id g, ← hs, Preadditive.comp_sum, G.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← F.map_comp_assoc, reassoc_of% (family_naturality F G θ hT hθ _), G.map_comp, G.map_comp,
    G.map_comp, Category.assoc]

include k in
/-- The extension commutes with every morphism. -/
theorem extendApp_naturality (hT : IsDeligneProduct k T)
    (hθ : ∀ {p q : C × D} (f : p ⟶ q), F.map (T.map f) ≫ θ q = θ p ≫ G.map (T.map f))
    {Z Z' : E} (f : Z ⟶ Z') :
    F.map f ≫ extendApp F G θ hT Z' = extendApp F G θ hT Z ≫ G.map f := by
  obtain ⟨n, X, Y, p, i, hsum⟩ := hT.exists_sum_comp_eq_id Z
  rw [← Category.id_comp (extendApp F G θ hT Z), ← F.map_id, ← hsum]
  conv_lhs => rw [← Category.id_comp f, ← hsum]
  simp only [Preadditive.sum_comp, F.map_sum, F.map_comp, Category.assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← F.map_comp_assoc (i a) f, map_comp_extendApp F G θ hT hθ,
    reassoc_of% (map_comp_extendApp F G θ hT hθ (i a)), G.map_comp]

/-- The extension of a natural family to a natural transformation. -/
def extend (hT : IsDeligneProduct k T)
    (hθ : ∀ {p q : C × D} (f : p ⟶ q), F.map (T.map f) ≫ θ q = θ p ≫ G.map (T.map f)) :
    F ⟶ G where
  app := extendApp F G θ hT
  naturality _ _ f := extendApp_naturality F G θ hT hθ f

include k in
/-- The extension takes the given values at the objects `T p`. -/
theorem extend_app_obj (hT : IsDeligneProduct k T)
    (hθ : ∀ {p q : C × D} (f : p ⟶ q), F.map (T.map f) ≫ θ q = θ p ≫ G.map (T.map f))
    (p : C × D) : (extend F G θ hT hθ).app (T.obj p) = θ p := by
  change extendApp F G θ hT (T.obj p) = θ p
  simpa using map_comp_extendApp F G θ hT hθ (𝟙 (T.obj p))

omit θ in
/-- The extension of a natural family of isomorphisms. -/
def extendIso (hT : IsDeligneProduct k T) (e : ∀ p, F.obj (T.obj p) ≅ G.obj (T.obj p))
    (he : ∀ {p q : C × D} (f : p ⟶ q),
      F.map (T.map f) ≫ (e q).hom = (e p).hom ≫ G.map (T.map f)) : F ≅ G :=
  have he' : ∀ {p q : C × D} (f : p ⟶ q),
      G.map (T.map f) ≫ (e q).inv = (e p).inv ≫ F.map (T.map f) := fun {p q} f => by
    rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
  { hom := extend F G (fun p => (e p).hom) hT he
    inv := extend G F (fun p => (e p).inv) hT he'
    hom_inv_id := app_ext F F hT fun p => by
      rw [NatTrans.comp_app, extend_app_obj, extend_app_obj, Iso.hom_inv_id, NatTrans.id_app]
    inv_hom_id := app_ext G G hT fun p => by
      rw [NatTrans.comp_app, extend_app_obj, extend_app_obj, Iso.inv_hom_id, NatTrans.id_app] }

end IsDeligneProduct

end TensorCat
