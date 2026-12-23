import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Corepresented values

Objects that corepresent a functor after a right adjoint, and the natural equivalences that they
give.

## Main results

* `CategoryTheory.Adjunction.exists_bijective_map`: corepresenting elements after a right adjoint.
* `CategoryTheory.exists_natural_addEquiv`: corepresenting elements give natural equivalences.
* `CategoryTheory.exists_natural_addEquiv_of_iso`: they follow isomorphisms of functors.
-/

universe w

namespace CategoryTheory

/-- Corepresenting elements for functors after a right adjoint and a fully faithful functor. -/
theorem Adjunction.exists_bijective_map {C C' B : Type*} [Category* C] [Category* C'] [Category* B]
    {S : C ⥤ C} [S.Full] [S.Faithful] {F : C ⥤ C'} [F.Full] [F.Faithful] {L : B ⥤ C'} {R : C' ⥤ B}
    (adj : L ⊣ R) {H H' : B ⥤ Type w} (e : S ⋙ F ⋙ R ⋙ H ≅ F ⋙ R ⋙ H') {P : B} {p : H.obj P}
    (hp : ∀ M, Function.Bijective fun f : P ⟶ M => H.map f p) {Y : C}
    (i : F.obj (S.obj Y) ≅ L.obj P) : ∃ u : H'.obj (R.obj (F.obj Y)),
      ∀ K, Function.Bijective fun f : Y ⟶ K => H'.map (R.map (F.map f)) u := by
  refine ⟨e.hom.app Y (H.map (adj.homEquiv _ _ i.inv) p), fun K => ?_⟩
  have h1 : Function.Bijective fun f : Y ⟶ K => i.inv ≫ F.map (S.map f) :=
    i.homFromEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (S ⋙ F)).map_bijective Y K)
  have h2 : Function.Bijective fun f : Y ⟶ K =>
      e.hom.app K (H.map (adj.homEquiv _ _ (i.inv ≫ F.map (S.map f))) p) :=
    (e.app K).toEquiv.bijective.comp ((hp _).comp ((adj.homEquiv _ _).bijective.comp h1))
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp h2
  have h3 := ConcreteCategory.congr_hom (e.hom.naturality f) (H.map (adj.homEquiv _ _ i.inv) p)
  refine Eq.trans ?_ h3
  rw [adj.homEquiv_naturality_right, H.map_comp]
  rfl

/-- Corepresenting elements give natural equivalences. -/
theorem exists_natural_addEquiv {C D Z : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] [Category* Z] {R : Type*} [Ring R] {c : Z ⥤ C} {Q : Z ⥤ D} {O : C} {P V : D}
    {θ : ∀ N, (O ⟶ c.obj N) ≃+ (P ⟶ Q.obj N)}
    (hθ : ∀ {N N'} (f : N ⟶ N') (x), θ N' (x ≫ c.map f) = θ N x ≫ Q.map f) (j : P ≅ V)
    {G : D ⥤ ModuleCat.{w} R} [G.Additive] {u : G.obj V}
    (hu : ∀ M, Function.Bijective fun f : V ⟶ M => G.map f u) :
    ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ G.obj (Q.obj N), ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = G.map (Q.map f) (φ N x) := by
  let φ (N) : (O ⟶ c.obj N) →+ G.obj (Q.obj N) :=
    { toFun := fun x => G.map (j.inv ≫ θ N x) u
      map_zero' := by
        rw [map_zero, Limits.comp_zero, G.map_zero]
        rfl
      map_add' := fun x y => by
        rw [map_add, Preadditive.comp_add, G.map_add]
        rfl }
  refine ⟨fun N => AddEquiv.ofBijective (φ N) ((hu _).comp
    (j.homFromEquiv.bijective.comp (θ N).bijective)), fun {N N'} f x => ?_⟩
  change G.map (j.inv ≫ θ N' _) u = G.map (Q.map f) (G.map (j.inv ≫ θ N x) u)
  rw [hθ, ← Category.assoc, G.map_comp]
  rfl

/-- Natural equivalences follow isomorphisms of functors. -/
theorem exists_natural_addEquiv_of_iso {C Z : Type*} [Category* C] [Preadditive C] [Category* Z]
    {c : Z ⥤ C} {O : C} {S S' : Z ⥤ AddCommGrpCat.{w}}
    (h : ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ S.obj N, ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = S.map f (φ N x)) (e : Nonempty (S ≅ S')) :
    ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ S'.obj N, ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = S'.map f (φ N x) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e⟩ := e
  exact ⟨fun N => (φ N).trans (e.app N).addCommGroupIsoToAddEquiv, fun {N N'} f x =>
    (congrArg (e.hom.app N') (hφ f x)).trans
      (ConcreteCategory.congr_hom (e.hom.naturality f) (φ N x))⟩

end CategoryTheory
