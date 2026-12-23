/-
A tensoring of a linear category by finite-dimensional vector spaces exhibits the category
as its own Deligne tensor product with the category of vector spaces.
-/
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.FiniteModules.VectAction
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.DeligneTensor

/-!
# Tensorings by vector spaces are Deligne tensor products

Let `C` be a `k`-linear category and let `T : C × Vect → C` be a functor of two variables,
right exact and linear in each variable, with a natural isomorphism `ψ c : T (c, k) ≅ c`,
where `k` is the one-dimensional space. Then `T` exhibits `C` as a Deligne tensor product of
`C` and the category of finite-dimensional vector spaces
(`TensorCat.isDeligneTensorProduct_of_unitIso`): a right exact bilinear functor
`F : C × Vect → L` is recovered from the right exact linear functor `F (-, k)`, because a
right exact linear functor on vector spaces and the natural transformations out of it are
determined at `k`.

* `TensorCat.flip_map_unitIso_hom_app`: `T (ψ c, k) = ψ (T (c, k))`.
* `TensorCat.unitEvalIso`: the isomorphism `F (T (c, V), k) ≅ F (c, V)`, natural in `c`
  and `V`.
* `TensorCat.isDeligneTensorProduct_of_unitIso`: the universal property.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section Universal

variable {k : Type w} [Field k]
variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
variable {T : C ⥤ FGModuleCat.{w} k ⥤ C}
variable (ψ : T.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C)

omit [Preadditive C] [Linear k C] in
/-- For a natural isomorphism `ψ c : T (c, k) ≅ c`, the morphism `T (ψ c, k)` is the
component of `ψ` at the object `T (c, k)`. -/
theorem flip_map_unitIso_hom_app (c : C) :
    (T.map (ψ.hom.app c)).app (𝟙_ (FGModuleCat.{w} k)) =
      ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) := by
  have h := ψ.hom.naturality (ψ.hom.app c)
  rw [← cancel_mono (ψ.hom.app c)]
  exact h

variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
variable (hT : IsRightExactBilinear k T)

include hT in
/-- For a right exact bilinear functor `F : C × Vect → L` and an object `c`, there is an
isomorphism `F (T (c, V), k) ≅ F (c, V)`, natural in the vector space `V`, which is
`F (ψ c, k)` at the one-dimensional space. -/
theorem exists_unitEvalIso {F : C ⥤ FGModuleCat.{w} k ⥤ L} (hF : IsRightExactBilinear k F)
    (c : C) :
    ∃ θ : T.obj c ⋙ F.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ F.obj c,
      θ.hom.app (𝟙_ (FGModuleCat.{w} k)) =
        (F.map (ψ.hom.app c)).app (𝟙_ (FGModuleCat.{w} k)) := by
  have h1 : IsRightExactLinear k (T.obj c ⋙ F.flip.obj (𝟙_ (FGModuleCat.{w} k))) :=
    (hT.1 c).comp (hF.2 _)
  have h2 : IsRightExactLinear k (F.obj c) := hF.1 c
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_app_unit h1 h2
    ((F.map (ψ.hom.app c)).app (𝟙_ (FGModuleCat.{w} k)))
  obtain ⟨_, -, _⟩ := h1
  obtain ⟨_, -, _⟩ := h2
  have hiso : IsIso (θ.app (FGModuleCat.of k k)) := by
    change IsIso (θ.app (𝟙_ (FGModuleCat.{w} k)))
    rw [hθ]
    exact inferInstanceAs (IsIso ((F.flip.obj (𝟙_ (FGModuleCat.{w} k))).map (ψ.hom.app c)))
  have := FiniteModules.isIso_of_isIso_app_ring θ
  exact ⟨asIso θ, hθ⟩

/-- A chosen isomorphism `F (T (c, V), k) ≅ F (c, V)`, natural in `V`, which is `F (ψ c, k)`
at the one-dimensional space; it is the only one. -/
noncomputable def unitEvalIso {F : C ⥤ FGModuleCat.{w} k ⥤ L} (hF : IsRightExactBilinear k F)
    (c : C) : T.obj c ⋙ F.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ F.obj c :=
  (exists_unitEvalIso ψ hT hF c).choose

/-- At the one-dimensional space the isomorphism `F (T (c, V), k) ≅ F (c, V)` is
`F (ψ c, k)`. -/
theorem unitEvalIso_hom_app_unit {F : C ⥤ FGModuleCat.{w} k ⥤ L}
    (hF : IsRightExactBilinear k F) (c : C) :
    (unitEvalIso ψ hT hF c).hom.app (𝟙_ (FGModuleCat.{w} k)) =
      (F.map (ψ.hom.app c)).app (𝟙_ (FGModuleCat.{w} k)) :=
  (exists_unitEvalIso ψ hT hF c).choose_spec

/-- The isomorphisms `F (T (c, V), k) ≅ F (c, V)` are natural in the object `c`. -/
theorem unitEvalIso_naturality {F : C ⥤ FGModuleCat.{w} k ⥤ L}
    (hF : IsRightExactBilinear k F) {c c' : C} (f : c ⟶ c') (V : FGModuleCat.{w} k) :
    (F.map ((T.map f).app V)).app (𝟙_ (FGModuleCat.{w} k)) ≫
        (unitEvalIso ψ hT hF c').hom.app V =
      (unitEvalIso ψ hT hF c).hom.app V ≫ (F.map f).app V := by
  have h1 : IsRightExactLinear k (T.obj c ⋙ F.flip.obj (𝟙_ (FGModuleCat.{w} k))) :=
    (hT.1 c).comp (hF.2 _)
  refine FiniteModules.eq_of_naturality_of_unit h1
    (G' := F.obj c')
    (a := fun V => (F.map ((T.map f).app V)).app (𝟙_ (FGModuleCat.{w} k)) ≫
      (unitEvalIso ψ hT hF c').hom.app V)
    (b := fun V => (unitEvalIso ψ hT hF c).hom.app V ≫ (F.map f).app V) ?_ ?_ ?_ V
  · intro V V' g
    have h := (unitEvalIso ψ hT hF c').hom.naturality g
    dsimp at h ⊢
    rw [← Category.assoc, ← NatTrans.comp_app, ← F.map_comp, (T.map f).naturality g,
      F.map_comp, NatTrans.comp_app, Category.assoc, h, Category.assoc]
  · intro V V' g
    have h := (unitEvalIso ψ hT hF c).hom.naturality g
    dsimp at h ⊢
    rw [← Category.assoc, h, Category.assoc, Category.assoc, (F.map f).naturality g]
  · rw [unitEvalIso_hom_app_unit, unitEvalIso_hom_app_unit, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← F.map_comp, ← F.map_comp]
    congr 2
    exact ψ.hom.naturality f

include ψ hT in
/-- **A tensoring by vector spaces is a Deligne tensor product.** Let `C` be a `k`-linear
abelian category and `T : C × Vect → C` a functor, right exact and linear in each variable,
with a natural isomorphism `ψ c : T (c, k) ≅ c`. Then `T` exhibits `C` as a Deligne tensor
product of `C` and the category of finite-dimensional vector spaces: composition with `T`
is an equivalence from right exact linear functors `C ⥤ L` to right exact bilinear functors
`C × Vect → L`, with inverse the evaluation at the one-dimensional space. -/
theorem isDeligneTensorProduct_of_unitIso
    (hC : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›) : IsDeligneTensorProduct k T where
  isRightExactBilinear := hT
  abelian := hC
  isEquivalence L _ _ _ :=
    { faithful := ⟨fun {G G'} θ θ' h => by
        apply ObjectProperty.hom_ext
        ext c
        have h1 : ∀ t : G ⟶ G', t.hom.app c = G.obj.map (ψ.inv.app c) ≫
            t.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) ≫ G'.obj.map (ψ.hom.app c) := by
          intro t
          have h2 : G.obj.map (ψ.hom.app c) ≫ t.hom.app c =
              t.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) ≫ G'.obj.map (ψ.hom.app c) :=
            t.hom.naturality (ψ.hom.app c)
          have h3 : ψ.inv.app c ≫ ψ.hom.app c = 𝟙 c := by
            rw [← NatTrans.comp_app, ψ.inv_hom_id]
            rfl
          rw [← h2, ← Category.assoc, ← G.obj.map_comp, h3]
          exact ((congrArg (fun s => s ≫ t.hom.app c) (G.obj.map_id c)).trans
            (Category.id_comp _)).symm
        rw [h1 θ, h1 θ']
        have h4 : θ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) =
            θ'.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) :=
          congrArg (fun t => (t.hom.app c).app (𝟙_ (FGModuleCat.{w} k))) h
        rw [h4]⟩
      full := ⟨fun {G G'} τ => by
        have hinv : ∀ c : C, ψ.inv.app c ≫ ψ.hom.app c = 𝟙 c := fun c => by
          rw [← NatTrans.comp_app, ψ.inv_hom_id]
          rfl
        let t : ∀ (c : C) (V : FGModuleCat.{w} k),
            G.obj.obj ((T.obj c).obj V) ⟶ G'.obj.obj ((T.obj c).obj V) :=
          fun c V => (τ.hom.app c).app V
        have ht₁ : ∀ {c c' : C} (f : c ⟶ c') (V : FGModuleCat.{w} k),
            G.obj.map ((T.map f).app V) ≫ t c' V = t c V ≫ G'.obj.map ((T.map f).app V) :=
          fun f V => congrArg (fun s => s.app V) (τ.hom.naturality f)
        have ht₂ : ∀ (c : C) {V V' : FGModuleCat.{w} k} (g : V ⟶ V'),
            G.obj.map ((T.obj c).map g) ≫ t c V' = t c V ≫ G'.obj.map ((T.obj c).map g) :=
          fun c _ _ g => (τ.hom.app c).naturality g
        let θ : G.obj ⟶ G'.obj :=
          { app := fun c => G.obj.map (ψ.inv.app c) ≫
              t c (𝟙_ (FGModuleCat.{w} k)) ≫ G'.obj.map (ψ.hom.app c)
            naturality := fun {c c'} f => by
              have h1 : f ≫ ψ.inv.app c' =
                  ψ.inv.app c ≫ (T.map f).app (𝟙_ (FGModuleCat.{w} k)) :=
                ψ.inv.naturality f
              have h2 : (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ ψ.hom.app c' =
                  ψ.hom.app c ≫ f := ψ.hom.naturality f
              rw [← Category.assoc, ← G.obj.map_comp, h1, G.obj.map_comp, Category.assoc,
                ← Category.assoc (G.obj.map ((T.map f).app _)), ht₁ f, Category.assoc,
                Category.assoc, Category.assoc, ← G'.obj.map_comp, ← G'.obj.map_comp, h2] }
        refine ⟨ObjectProperty.homMk θ, ?_⟩
        apply ObjectProperty.hom_ext
        ext c V
        have h1 : IsRightExactLinear k (T.obj c ⋙ G.obj) := (hT.1 c).comp G.property
        refine FiniteModules.eq_of_naturality_of_unit h1 (G' := T.obj c ⋙ G'.obj)
          (a := fun V => θ.app ((T.obj c).obj V)) (b := fun V => t c V) ?_ ?_ ?_ V
        · intro V V' g
          exact θ.naturality ((T.obj c).map g)
        · intro V V' g
          exact ht₂ c g
        · have h2 : G.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) ≫
                t c (𝟙_ (FGModuleCat.{w} k)) =
              t ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) (𝟙_ (FGModuleCat.{w} k)) ≫
                G'.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) := by
            have h := ht₁ (ψ.hom.app c) (𝟙_ (FGModuleCat.{w} k))
            rw [flip_map_unitIso_hom_app] at h
            exact h
          change G.obj.map (ψ.inv.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) ≫
              t ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) (𝟙_ (FGModuleCat.{w} k)) ≫
                G'.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) =
            t c (𝟙_ (FGModuleCat.{w} k))
          rw [← h2, ← Category.assoc, ← G.obj.map_comp, hinv]
          exact (congrArg (fun s => s ≫ t c (𝟙_ (FGModuleCat.{w} k))) (G.obj.map_id _)).trans
            (Category.id_comp _)⟩
      essSurj := ⟨fun F =>
        ⟨⟨F.obj.flip.obj (𝟙_ (FGModuleCat.{w} k)), F.property.2 _⟩,
          ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
            (fun c => unitEvalIso ψ hT F.property c) (fun {c c'} f => by
              ext V
              exact unitEvalIso_naturality ψ hT F.property f V))⟩⟩⟩ }

end Universal

section Existence

open scoped MonoidalRightAction

variable (k : Type w) [Field k]
variable (C : Type (w + 1)) [Category.{w} C] [Preadditive C] [Linear k C]

attribute [local instance] FiniteModules.vectRightAction in
/-- **Existence of a tensoring by vector spaces.** A finite linear abelian category `C` has
a functor of two variables `T : C × Vect → C`, right exact and linear in each variable,
with a natural isomorphism `T (c, k) ≅ c`: through an equivalence of `C` with the finitely
generated modules over a finite-dimensional algebra, it is `(M, V) ↦ M ⊗[k] V`. -/
theorem IsFiniteAbelian.exists_vectTensoring [IsFiniteAbelian k C] :
    ∃ T : C ⥤ FGModuleCat.{w} k ⥤ C, IsRightExactBilinear k T ∧
      Nonempty (T.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C) := by
  obtain ⟨A, _, _, _, e, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k C
  have he : IsRightExactLinear k e.functor := isRightExactLinear_of_equivalence k e
  have he' : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e he
  have hT₀ : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) (FGModuleCat.{w} A)).flip :=
    (FiniteModules.isRightExactBilinear_vectRightAction k A).flip
  refine ⟨e.functor ⋙
    (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) (FGModuleCat.{w} A)).flip ⋙
      (Functor.whiskeringRight _ _ _).obj e.inverse,
    ⟨fun c => (hT₀.1 (e.functor.obj c)).comp he',
      fun V => he.comp ((hT₀.2 V).comp he')⟩, ⟨?_⟩⟩
  exact NatIso.ofComponents
    (fun c => e.inverse.mapIso (ρᵣ[FGModuleCat.{w} k] (e.functor.obj c)) ≪≫
      (e.unitIso.app c).symm)
    (fun {c c'} f => by
      have h1 : (e.functor.map f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) ≫
          (ρᵣ[FGModuleCat.{w} k] (e.functor.obj c')).hom =
            (ρᵣ[FGModuleCat.{w} k] (e.functor.obj c)).hom ≫ e.functor.map f :=
        (MonoidalRightAction.actionUnitIso_hom_naturality (e.functor.map f)).symm
      have h2 : e.inverse.map (e.functor.map f) ≫ e.unitIso.inv.app c' =
          e.unitIso.inv.app c ≫ f := e.unitIso.inv.naturality f
      change e.inverse.map (e.functor.map f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) ≫
          e.inverse.map (ρᵣ[FGModuleCat.{w} k] (e.functor.obj c')).hom ≫
            e.unitIso.inv.app c' =
        (e.inverse.map (ρᵣ[FGModuleCat.{w} k] (e.functor.obj c)).hom ≫
          e.unitIso.inv.app c) ≫ f
      rw [← Category.assoc, ← e.inverse.map_comp, h1, e.inverse.map_comp, Category.assoc, h2,
        Category.assoc])

end Existence

end TensorCat
