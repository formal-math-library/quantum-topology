import Canon.TensorCat.LocalModule.Braided

/-!
# The free module functor is braided monoidal

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved
by the tensor product, and let `G : D ⥤ C` be a monoidal functor all of whose values centralize
`A`.  Then `d ↦ G d ⊗ A` is a monoidal functor from `D` to the local `A`-modules, braided when
`G` is, and the morphisms `G d ⟶ G d ⊗ A` given by the unit of `A` form a monoidal natural
transformation.  The proofs rest on two facts: a module map out of a free module is determined
by its restriction to the generators, and the tensor product over `A` of a free module
`X ⊗ A` with a local module `N` is `X ⊗ N`.

## Main definitions

* `TensorCat.LocalMod.freeGen X h`: the generators `X ⟶ X ⊗ A` of the free module, given by
  the unit of `A`.
* `TensorCat.LocalMod.freeDesc h N g`: the module map `X ⊗ A ⟶ N` induced by `g : X ⟶ N`.
* `TensorCat.LocalMod.freeFunctor G h`: the functor `d ↦ G d ⊗ A`, with its monoidal and
  braided structures.
* `TensorCat.LocalMod.freeUnit G h`: the natural transformation with components `freeGen`.
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Free

open MonObj

/-- A module map whose underlying morphism is an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_underlying {M N : LocalMod A} (f : M ⟶ N) (hf : IsIso f.1) : IsIso f :=
  (isoMk (asIso f.1) f.2).isIso_hom

/-- A morphism followed by the unit of the algebra and the action is the morphism. -/
theorem unit_whiskerRight_act (N : LocalMod A) {X : C} (g : X ⟶ N.X) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ≫ g ▷ A ≫ N.act = g := by
  rw [Category.assoc, whisker_exchange_assoc, N.act_one, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- The unit of the algebra followed by the multiplication on `X ⊗ A` is the identity. -/
theorem unit_whiskerRight_mul (X : C) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, MonObj.one_mul]
  monoidal

omit [BraidedCategory C] in
/-- A morphism out of `X ⊗ A` that commutes with the multiplication on `X ⊗ A` and an action
on its target is induced by its restriction along the unit of the algebra. -/
theorem eq_unit_comp_whiskerRight_act (X : C) {Z : C} (b : Z ⊗ A ⟶ Z) (k : X ⊗ A ⟶ Z)
    (hk : ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ k = k ▷ A ≫ b) :
    k = (((ρ_ X).inv ≫ X ◁ η[A]) ≫ k) ▷ A ≫ b := by
  rw [comp_whiskerRight, Category.assoc, ← hk, ← Category.assoc, ← Category.assoc,
    Category.assoc _ (α_ X A A).hom, unit_whiskerRight_mul, Category.id_comp]

variable [IsCommMonObj A]

/-- The generators of the free module on `X`: the morphism `X ⟶ X ⊗ A` given by the unit of
`A`. -/
def freeGen (X : C) (h : Centralize X A) : X ⟶ (free A X h).X :=
  (ρ_ X).inv ≫ X ◁ η[A]

/-- On a free module the generators followed by the action are the identity of `X ⊗ A`, so an
isomorphism. -/
theorem isIso_freeGen_whiskerRight_act (X : C) (h : Centralize X A) :
    IsIso (freeGen X h ▷ A ≫ (free A X h).act) :=
  ⟨⟨𝟙 (X ⊗ A), (Category.comp_id _).trans (unit_whiskerRight_mul X),
    (Category.id_comp _).trans (unit_whiskerRight_mul X)⟩⟩

/-- The module map out of the free module on `X` induced by a morphism `g` from `X` to the
underlying object of a local module: `g ⊗ A` followed by the action. -/
def freeDesc {X : C} (h : Centralize X A) (N : LocalMod A) (g : X ⟶ N.X) : free A X h ⟶ N :=
  ⟨g ▷ A ≫ N.act, by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ g ▷ A ≫ N.act = (g ▷ A ≫ N.act) ▷ A ≫ N.act
    rw [Category.assoc, whisker_exchange_assoc, N.act_mul, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]⟩

@[reassoc (attr := simp)]
theorem freeGen_freeDesc {X : C} (h : Centralize X A) (N : LocalMod A) (g : X ⟶ N.X) :
    freeGen X h ≫ (freeDesc h N g).1 = g :=
  unit_whiskerRight_act N g

/-- A module map out of a free module is induced by its restriction to the generators. -/
theorem eq_freeDesc {X : C} (h : Centralize X A) {N : LocalMod A} (f : free A X h ⟶ N) :
    f = freeDesc h N (freeGen X h ≫ f.1) :=
  hom_ext (eq_unit_comp_whiskerRight_act X N.act f.1 f.2)

/-- Module maps out of a free module that agree on the generators are equal. -/
theorem free_hom_ext {X : C} (h : Centralize X A) {N : LocalMod A} {f f' : free A X h ⟶ N}
    (w : freeGen X h ≫ f.1 = freeGen X h ≫ f'.1) : f = f' := by
  rw [eq_freeDesc h f, eq_freeDesc h f', w]

end Free

variable [IsCommMonObj A]

section Tensor

open MonObj

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product over `A` of the free module on `X` with a local module `N` is `X ⊗ N`:
the morphism `X ⊗ N ⟶ (X ⊗ A) ⊗_A N` given by the generators is an isomorphism.  Its inverse
is induced by the left action of `A` on `N`. -/
theorem isIso_freeGen_whiskerRight_tensorπ (X : C) (h : Centralize X A) (N : LocalMod A) :
    IsIso (freeGen X h ▷ N.X ≫ tensorπ (free A X h) N) := by
  obtain ⟨l, hl⟩ : ∃ l : A ⊗ N.X ⟶ N.X, l = (β_ A N.X).hom ≫ N.act := ⟨_, rfl⟩
  have hl1 : η[A] ▷ N.X ≫ l = (λ_ N.X).hom := by
    rw [hl]
    exact lact_one N
  have hl2 : μ[A] ▷ N.X ≫ l = (α_ A A N.X).hom ≫ A ◁ l ≫ l := by
    rw [hl]
    exact lact_mul N
  have hcond : (free A X h).act ▷ N.X ≫ tensorπ (free A X h) N =
      (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l ≫ tensorπ (free A X h) N := by
    rw [hl]
    exact tensorπ_condition (free A X h) N
  have nat : ∀ {Y : C} (u : X ⟶ Y), (u ▷ A) ▷ N.X ≫ (α_ Y A N.X).hom ≫ Y ◁ l =
      ((α_ X A N.X).hom ≫ X ◁ l) ≫ u ▷ N.X := by
    intro Y u
    rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]
  have hcoeq : ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l) =
      (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ ((α_ X A N.X).hom ≫ X ◁ l) := by
    calc ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l)
        = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫ X ◁ (μ[A] ▷ N.X ≫ l) := by monoidal
      _ = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫
            X ◁ ((α_ A A N.X).hom ≫ A ◁ l ≫ l) := by rw [hl2]
      _ = (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ ((α_ X A N.X).hom ≫ X ◁ l) := by monoidal
  have hsec : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l) = 𝟙 (X ⊗ N.X) := by
    calc ((ρ_ X).inv ≫ X ◁ η[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l)
        = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫ X ◁ (η[A] ▷ N.X ≫ l) := by monoidal
      _ = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫ X ◁ (λ_ N.X).hom := by rw [hl1]
      _ = 𝟙 (X ⊗ N.X) := by monoidal
  obtain ⟨f, hf⟩ : ∃ f : (free A X h).X ⊗ N.X ⟶ X ⊗ N.X, f = (α_ X A N.X).hom ≫ X ◁ l :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : X ⟶ (free A X h).X, u = freeGen X h := ⟨_, rfl⟩
  have hcoeq' : (free A X h).act ▷ N.X ≫ f =
      (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f := by
    rw [hf, ← hl]
    exact hcoeq
  obtain ⟨j, hj⟩ : ∃ j : (free A X h).X ⟶ (free A X h).X ⊗ A, j = u ▷ A := ⟨_, rfl⟩
  have hja : j ≫ (free A X h).act = 𝟙 (free A X h).X := by
    rw [hj, hu]
    exact unit_whiskerRight_mul X
  have huf : u ▷ N.X ≫ f = 𝟙 (X ⊗ N.X) := by
    rw [hu, hf]
    exact hsec
  have hnat : j ▷ N.X ≫ (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l =
      f ≫ u ▷ N.X := by
    rw [hj, hf]
    exact nat u
  rw [← hu]
  refine ⟨tensorDesc f hcoeq', ?_, ?_⟩
  · rw [Category.assoc, tensorπ_desc, huf]
  · rw [← cancel_epi (tensorπ (free A X h) N), tensorπ_desc_assoc]
    refine Eq.trans ?_ (Category.comp_id _).symm
    calc f ≫ u ▷ N.X ≫ tensorπ (free A X h) N
        = j ▷ N.X ≫ (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l ≫
            tensorπ (free A X h) N := by
          rw [← Category.assoc, ← hnat, Category.assoc, Category.assoc]
      _ = (j ≫ (free A X h).act) ▷ N.X ≫ tensorπ (free A X h) N := by
          rw [← hcond, comp_whiskerRight, Category.assoc]
      _ = tensorπ (free A X h) N := by
          rw [hja, id_whiskerRight, Category.id_comp]

/-- The unit of the algebra, as a morphism to the underlying object of the unit local
module. -/
def unitGen (A : C) [MonObj A] [IsCommMonObj A] : 𝟙_ C ⟶ (𝟙_ (LocalMod A)).X :=
  η[A]

/-- The unit of the algebra followed by the action of the unit local module is the left
unitor, so an isomorphism. -/
theorem isIso_unitGen_whiskerRight_act : IsIso (unitGen A ▷ A ≫ (𝟙_ (LocalMod A)).act) :=
  ⟨⟨(λ_ A).inv,
    (by rw [MonObj.one_mul, Iso.hom_inv_id] : (η[A] ▷ A ≫ μ[A]) ≫ (λ_ A).inv = 𝟙 _),
    (by rw [MonObj.one_mul, Iso.inv_hom_id] : (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] = 𝟙 _)⟩⟩

/-- The inverse of the left unitor of local modules is given by the unit of the algebra. -/
theorem leftUnitor_inv_val (M : LocalMod A) :
    (λ_ M).inv.1 = (λ_ M.X).inv ≫ unitGen A ▷ M.X ≫ tensorπ (𝟙_ (LocalMod A)) M := by
  have h1 : unitGen A ▷ M.X ≫ tensorπ (𝟙_ (LocalMod A)) M ≫ (λ_ M).hom.1 = (λ_ M.X).hom :=
    (congrArg (fun t => η[A] ▷ M.X ≫ t) (tensorπ_leftUnitor M)).trans (lact_one M)
  have key : ((λ_ M.X).inv ≫ unitGen A ▷ M.X ≫ tensorπ (𝟙_ (LocalMod A)) M) ≫
      (λ_ M).hom.1 = 𝟙 M.X := by
    rw [Category.assoc, Category.assoc, h1, Iso.inv_hom_id]
  calc (λ_ M).inv.1
      = (((λ_ M.X).inv ≫ unitGen A ▷ M.X ≫ tensorπ (𝟙_ (LocalMod A)) M) ≫ (λ_ M).hom.1) ≫
          (λ_ M).inv.1 := by rw [key, Category.id_comp]
    _ = (λ_ M.X).inv ≫ unitGen A ▷ M.X ≫ tensorπ (𝟙_ (LocalMod A)) M := by
        rw [Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

/-- The inverse of the right unitor of local modules is given by the unit of the algebra. -/
theorem rightUnitor_inv_val (M : LocalMod A) :
    (ρ_ M).inv.1 = (ρ_ M.X).inv ≫ M.X ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalMod A)) := by
  have h1 : M.X ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalMod A)) ≫ (ρ_ M).hom.1 = (ρ_ M.X).hom :=
    (congrArg (fun t => M.X ◁ η[A] ≫ t) (tensorπ_rightUnitor M)).trans M.act_one
  have key : ((ρ_ M.X).inv ≫ M.X ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalMod A))) ≫
      (ρ_ M).hom.1 = 𝟙 M.X := by
    rw [Category.assoc, Category.assoc, h1, Iso.inv_hom_id]
  calc (ρ_ M).inv.1
      = (((ρ_ M.X).inv ≫ M.X ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalMod A))) ≫ (ρ_ M).hom.1) ≫
          (ρ_ M).inv.1 := by rw [key, Category.id_comp]
    _ = (ρ_ M.X).inv ≫ M.X ◁ unitGen A ≫ tensorπ M (𝟙_ (LocalMod A)) := by
        rw [Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

end Tensor

section Functor

open MonObj

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)

/-- The free module functor `d ↦ G d ⊗ A` of a functor `G` whose values centralize `A`. -/
def freeFunctor : D ⥤ LocalMod A where
  obj d := free A (G.obj d) (h d)
  map {X Y} f := ⟨G.map f ▷ A, by
    change ((α_ (G.obj X) A A).hom ≫ G.obj X ◁ μ[A]) ≫ G.map f ▷ A =
      (G.map f ▷ A) ▷ A ≫ (α_ (G.obj Y) A A).hom ≫ G.obj Y ◁ μ[A]
    rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]⟩
  map_id X := hom_ext (by
    change G.map (𝟙 X) ▷ A = 𝟙 (G.obj X ⊗ A)
    rw [G.map_id, id_whiskerRight])
  map_comp {X Y Z} f g := hom_ext (by
    change G.map (f ≫ g) ▷ A = G.map f ▷ A ≫ G.map g ▷ A
    rw [G.map_comp, comp_whiskerRight])

/-- The generators of the free module `G d ⊗ A`. -/
def freeFunctorGen (d : D) : G.obj d ⟶ ((freeFunctor G h).obj d).X :=
  freeGen (G.obj d) (h d)

/-- The generators of the free modules are natural. -/
@[reassoc]
theorem freeFunctorGen_map {X Y : D} (f : X ⟶ Y) :
    freeFunctorGen G h X ≫ ((freeFunctor G h).map f).1 = G.map f ≫ freeFunctorGen G h Y :=
  (by rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc] :
    ((ρ_ (G.obj X)).inv ≫ G.obj X ◁ η[A]) ≫ G.map f ▷ A =
      G.map f ≫ (ρ_ (G.obj Y)).inv ≫ G.obj Y ◁ η[A])

/-- Module maps out of `G d ⊗ A` that agree on the generators are equal. -/
theorem freeFunctor_hom_ext {d : D} {N : LocalMod A} {f f' : (freeFunctor G h).obj d ⟶ N}
    (w : freeFunctorGen G h d ≫ f.1 = freeFunctorGen G h d ≫ f'.1) : f = f' :=
  free_hom_ext (h d) w

/-- The module map out of `G d ⊗ A` induced by a morphism out of `G d`. -/
def freeFunctorDesc {d : D} (N : LocalMod A) (g : G.obj d ⟶ N.X) :
    (freeFunctor G h).obj d ⟶ N :=
  freeDesc (h d) N g

@[reassoc (attr := simp)]
theorem freeFunctorGen_desc {d : D} (N : LocalMod A) (g : G.obj d ⟶ N.X) :
    freeFunctorGen G h d ≫ (freeFunctorDesc G h N g).1 = g :=
  freeGen_freeDesc (h d) N g

/-- The underlying object of the free module `G d ⊗ A`. -/
def freeFunctorObjIso (d : D) : G.obj d ⊗ A ≅ ((freeFunctor G h).obj d).X :=
  Iso.refl _

@[reassoc]
theorem freeFunctorObjIso_hom_desc {d : D} (N : LocalMod A) (g : G.obj d ⟶ N.X) :
    (freeFunctorObjIso G h d).hom ≫ (freeFunctorDesc G h N g).1 = g ▷ A ≫ N.act :=
  Category.id_comp _

theorem freeFunctorGen_whiskerRight_act (d : D) :
    freeFunctorGen G h d ▷ A ≫ ((freeFunctor G h).obj d).act = (freeFunctorObjIso G h d).hom :=
  unit_whiskerRight_mul (G.obj d)

/-- The natural transformation from `G` to the underlying object of the free module functor,
with components the generators `G d ⟶ G d ⊗ A`. -/
def freeUnit : G ⟶ freeFunctor G h ⋙ forget A where
  app d := freeFunctorGen G h d
  naturality _ _ f := (freeFunctorGen_map G h f).symm

/-- The module map `G d ⊗ A ⟶ G d ⊗ A` induced by the generators is an isomorphism. -/
theorem isIso_freeUnit_app_whiskerRight_act (d : D) :
    IsIso ((freeUnit G h).app d ▷ A ≫ ((freeFunctor G h).obj d).act) :=
  isIso_freeGen_whiskerRight_act (G.obj d) (h d)

/-- The free module functor is full and faithful when every morphism `G X ⟶ G Y ⊗ A` is the
image under `G` of a unique morphism `X ⟶ Y`, followed by the unit of `A`. -/
theorem freeFunctor_full_and_faithful
    (hG : ∀ (X Y : D) (g : G.obj X ⟶ G.obj Y ⊗ A),
      ∃! f : X ⟶ Y, G.map f ≫ (ρ_ (G.obj Y)).inv ≫ G.obj Y ◁ η[A] = g) :
    (freeFunctor G h).Full ∧ (freeFunctor G h).Faithful := by
  refine ⟨⟨fun {X Y} φ => ?_⟩, ⟨fun {X Y} f f' hff => ?_⟩⟩
  · obtain ⟨f, hf, -⟩ := hG X Y (freeFunctorGen G h X ≫ φ.1)
    exact ⟨f, freeFunctor_hom_ext G h ((freeFunctorGen_map G h f).trans hf)⟩
  · have e : G.map f ≫ freeFunctorGen G h Y = G.map f' ≫ freeFunctorGen G h Y := by
      rw [← freeFunctorGen_map, ← freeFunctorGen_map, hff]
    exact (hG X Y _).unique rfl e.symm

/-- The free module functor is essentially surjective when every local module is generated
freely by a morphism from a value of `G`. -/
theorem freeFunctor_essSurj
    (hG : ∀ N : LocalMod A, ∃ (d : D) (g : G.obj d ⟶ N.X), IsIso (g ▷ A ≫ N.act)) :
    (freeFunctor G h).EssSurj where
  mem_essImage N := by
    obtain ⟨d, g, hg⟩ := hG N
    have h1 : IsIso ((freeFunctorObjIso G h d).hom ≫ (freeFunctorDesc G h N g).1) := by
      rw [freeFunctorObjIso_hom_desc]
      exact hg
    have h2 : IsIso (freeFunctorDesc G h N g).1 :=
      IsIso.of_isIso_comp_left (freeFunctorObjIso G h d).hom _
    have := isIso_of_isIso_underlying _ h2
    exact ⟨d, ⟨asIso (freeFunctorDesc G h N g)⟩⟩

/-- Isomorphic functors have isomorphic free module functors. -/
def freeFunctorMapIso {G' : D ⥤ C} (h' : ∀ d, Centralize (G'.obj d) A) (e : G ≅ G') :
    freeFunctor G h ≅ freeFunctor G' h' :=
  NatIso.ofComponents
    (fun d => isoMk (whiskerRightIso (e.app d) A) (by
      change ((α_ (G.obj d) A A).hom ≫ G.obj d ◁ μ[A]) ≫ e.hom.app d ▷ A =
        (e.hom.app d ▷ A) ▷ A ≫ (α_ (G'.obj d) A A).hom ≫ G'.obj d ◁ μ[A]
      rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]))
    (fun {X Y} f => hom_ext (by
      change G.map f ▷ A ≫ e.hom.app Y ▷ A = e.hom.app X ▷ A ≫ G'.map f ▷ A
      rw [← comp_whiskerRight, ← comp_whiskerRight, e.hom.naturality]))

end Functor

section Monoidal

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : D ⥤ C) [G.Monoidal]
  (h : ∀ d, Centralize (G.obj d) A)

open Functor.OplaxMonoidal

/-- The counit comparison of the free module functor: the module map `G 𝟙 ⊗ A ⟶ A` induced by
the counit comparison of `G` and the unit of `A`. -/
noncomputable def freeFunctorη : (freeFunctor G h).obj (𝟙_ D) ⟶ 𝟙_ (LocalMod A) :=
  freeFunctorDesc G h _ (η G ≫ unitGen A)

/-- The cotensorator of the free module functor: the module map
`G (X ⊗ Y) ⊗ A ⟶ (G X ⊗ A) ⊗_A (G Y ⊗ A)` induced by the cotensorator of `G` and the
generators. -/
noncomputable def freeFunctorδ (X Y : D) :
    (freeFunctor G h).obj (X ⊗ Y) ⟶ (freeFunctor G h).obj X ⊗ (freeFunctor G h).obj Y :=
  freeFunctorDesc G h _ (δ G X Y ≫ (freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) ≫
    tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y))

@[reassoc]
theorem freeFunctorGen_η : freeFunctorGen G h (𝟙_ D) ≫ (freeFunctorη G h).1 = η G ≫ unitGen A :=
  freeFunctorGen_desc G h _ _

@[reassoc]
theorem freeFunctorGen_δ (X Y : D) :
    freeFunctorGen G h (X ⊗ Y) ≫ (freeFunctorδ G h X Y).1 =
      δ G X Y ≫ (freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) ≫
        tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y) :=
  freeFunctorGen_desc G h _ _

/-- The oplax monoidal structure of the free module functor. -/
@[instance_reducible]
noncomputable def freeFunctorOplaxMonoidal : (freeFunctor G h).OplaxMonoidal where
  η := freeFunctorη G h
  δ := freeFunctorδ G h
  δ_natural_left {X Y} f X' := by
    apply freeFunctor_hom_ext
    rw [comp_val, comp_val, freeFunctorGen_δ_assoc, tensorπ_whiskerRight,
      freeFunctorGen_map_assoc, freeFunctorGen_δ, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
      tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc, freeFunctorGen_map]
  δ_natural_right {X Y} X' f := by
    apply freeFunctor_hom_ext
    rw [comp_val, comp_val, freeFunctorGen_δ_assoc, tensorπ_whiskerLeft,
      freeFunctorGen_map_assoc, freeFunctorGen_δ, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
      tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom_assoc, freeFunctorGen_map]
  oplax_associativity X Y Z := by
    apply freeFunctor_hom_ext
    simp only [comp_val]
    rw [freeFunctorGen_δ_assoc, tensorπ_whiskerRight_assoc, tensorHom_comp_whiskerRight_assoc,
      freeFunctorGen_δ, freeFunctorGen_map_assoc, freeFunctorGen_δ_assoc, tensorπ_whiskerLeft,
      tensorHom_comp_whiskerLeft_assoc, freeFunctorGen_δ]
    rw [← whiskerRight_comp_tensorHom_assoc, ← tensorHom_comp_whiskerRight_assoc,
      tensorπ_associator, associator_naturality_assoc,
      Functor.OplaxMonoidal.associativity_assoc, ← whiskerLeft_comp_tensorHom_assoc,
      ← tensorHom_comp_whiskerLeft_assoc]
  oplax_left_unitality X := by
    apply freeFunctor_hom_ext
    simp only [comp_val]
    rw [leftUnitor_inv_val, freeFunctorGen_map_assoc, freeFunctorGen_δ_assoc,
      tensorπ_whiskerRight, tensorHom_comp_whiskerRight_assoc, freeFunctorGen_η]
    rw [leftUnitor_inv_naturality_assoc, ← whiskerRight_comp_tensorHom_assoc, tensorHom_def',
      Category.assoc, ← Functor.OplaxMonoidal.left_unitality_assoc]
  oplax_right_unitality X := by
    apply freeFunctor_hom_ext
    simp only [comp_val]
    rw [rightUnitor_inv_val, freeFunctorGen_map_assoc, freeFunctorGen_δ_assoc,
      tensorπ_whiskerLeft, tensorHom_comp_whiskerLeft_assoc, freeFunctorGen_η]
    rw [rightUnitor_inv_naturality_assoc, ← whiskerLeft_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← Functor.OplaxMonoidal.right_unitality_assoc]

theorem isIso_freeFunctorη : IsIso (freeFunctorη G h) := by
  apply isIso_of_isIso_underlying
  have h1 : (freeFunctorObjIso G h (𝟙_ D)).hom ≫ (freeFunctorη G h).1 =
      η G ▷ A ≫ unitGen A ▷ A ≫ (𝟙_ (LocalMod A)).act := by
    rw [freeFunctorη, freeFunctorObjIso_hom_desc, comp_whiskerRight, Category.assoc]
  have := isIso_unitGen_whiskerRight_act (A := A)
  have h2 : IsIso ((freeFunctorObjIso G h (𝟙_ D)).hom ≫ (freeFunctorη G h).1) := by
    rw [h1]
    infer_instance
  exact IsIso.of_isIso_comp_left (freeFunctorObjIso G h (𝟙_ D)).hom _

theorem isIso_freeFunctorδ (X Y : D) : IsIso (freeFunctorδ G h X Y) := by
  apply isIso_of_isIso_underlying
  have h1 : (freeFunctorObjIso G h (X ⊗ Y)).hom ≫ (freeFunctorδ G h X Y).1 =
      δ G X Y ▷ A ≫ (α_ (G.obj X) (G.obj Y) A).hom ≫
        G.obj X ◁ (freeFunctorObjIso G h Y).hom ≫
          freeFunctorGen G h X ▷ ((freeFunctor G h).obj Y).X ≫
          tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y) := by
    rw [freeFunctorδ, freeFunctorObjIso_hom_desc, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc, tensorπ_act,
      ← tensorHom_id (freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) A,
      associator_naturality_assoc, tensorHom_id, tensorHom_comp_whiskerLeft_assoc,
      freeFunctorGen_whiskerRight_act, tensorHom_def', Category.assoc]
  have : IsIso (freeFunctorGen G h X ▷ ((freeFunctor G h).obj Y).X ≫
      tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y)) :=
    isIso_freeGen_whiskerRight_tensorπ (G.obj X) (h X) ((freeFunctor G h).obj Y)
  have h2 : IsIso ((freeFunctorObjIso G h (X ⊗ Y)).hom ≫ (freeFunctorδ G h X Y).1) := by
    rw [h1]
    infer_instance
  exact IsIso.of_isIso_comp_left (freeFunctorObjIso G h (X ⊗ Y)).hom _

/-- The free module functor of a monoidal functor is monoidal. -/
noncomputable instance freeFunctorMonoidal : (freeFunctor G h).Monoidal :=
  letI := freeFunctorOplaxMonoidal G h
  haveI : IsIso (Functor.OplaxMonoidal.η (freeFunctor G h)) := isIso_freeFunctorη G h
  haveI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ (freeFunctor G h) X Y) :=
    isIso_freeFunctorδ G h
  Functor.Monoidal.ofOplaxMonoidal _

theorem δ_freeFunctor (X Y : D) :
    Functor.OplaxMonoidal.δ (freeFunctor G h) X Y = freeFunctorδ G h X Y :=
  rfl

/-- The generators of the free modules form a monoidal natural transformation from `G` to the
underlying object of the free module functor. -/
instance freeUnit_isMonoidal : NatTrans.IsMonoidal (freeUnit G h) where
  unit := by
    have h1 : Functor.LaxMonoidal.ε G ≫ freeFunctorGen G h (𝟙_ D) ≫ (freeFunctorη G h).1 =
        unitGen A := by
      rw [freeFunctorGen_η, Functor.Monoidal.ε_η_assoc]
    have h2 : (freeFunctorη G h).1 ≫ (Functor.LaxMonoidal.ε (freeFunctor G h)).1 = 𝟙 _ :=
      congrArg Subtype.val (Functor.Monoidal.η_ε (freeFunctor G h))
    have h3 : Functor.LaxMonoidal.ε G ≫ freeFunctorGen G h (𝟙_ D) =
        unitGen A ≫ (Functor.LaxMonoidal.ε (freeFunctor G h)).1 := by
      rw [← h1, Category.assoc, Category.assoc, h2, Category.comp_id]
    exact h3
  tensor X Y := by
    have h1 : Functor.LaxMonoidal.μ G X Y ≫ freeFunctorGen G h (X ⊗ Y) ≫ (freeFunctorδ G h X Y).1 =
        (freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) ≫
          tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y) := by
      rw [freeFunctorGen_δ, Functor.Monoidal.μ_δ_assoc]
    have h2 : (freeFunctorδ G h X Y).1 ≫ (Functor.LaxMonoidal.μ (freeFunctor G h) X Y).1 =
        𝟙 _ :=
      congrArg Subtype.val (Functor.Monoidal.δ_μ (freeFunctor G h) X Y)
    have h3 : Functor.LaxMonoidal.μ G X Y ≫ freeFunctorGen G h (X ⊗ Y) =
        (freeFunctorGen G h X ⊗ₘ freeFunctorGen G h Y) ≫
          tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y) ≫
          (Functor.LaxMonoidal.μ (freeFunctor G h) X Y).1 := by
      rw [← reassoc_of% h1, h2, Category.comp_id]
    exact h3

end Monoidal

section Braided

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C)
  [G.Braided] (h : ∀ d, Centralize (G.obj d) A)

open Functor.OplaxMonoidal

/-- The free module functor of a braided functor is braided. -/
noncomputable instance freeFunctorBraided : (freeFunctor G h).Braided where
  braided X Y := by
    have key : (freeFunctor G h).map (β_ X Y).hom ≫ freeFunctorδ G h Y X =
        freeFunctorδ G h X Y ≫
          (β_ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y)).hom := by
      apply freeFunctor_hom_ext
      have hb : tensorπ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y) ≫
          (β_ ((freeFunctor G h).obj X) ((freeFunctor G h).obj Y)).hom.1 =
          (β_ ((freeFunctor G h).obj X).X ((freeFunctor G h).obj Y).X).hom ≫
            tensorπ ((freeFunctor G h).obj Y) ((freeFunctor G h).obj X) :=
        tensorπ_braiding _ _
      rw [comp_val, comp_val, freeFunctorGen_map_assoc, freeFunctorGen_δ,
        freeFunctorGen_δ_assoc, hb, braiding_naturality_assoc, Functor.map_braiding,
        Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← cancel_mono (Functor.OplaxMonoidal.δ (freeFunctor G h) Y X), Category.assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, δ_freeFunctor, key,
      ← δ_freeFunctor, Functor.Monoidal.μ_δ_assoc]

end Braided

section Linear

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)
variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D]

instance freeFunctor_additive [G.Additive] : (freeFunctor G h).Additive where
  map_add {X Y f g} := hom_ext (by
    change G.map (f + g) ▷ A = G.map f ▷ A + G.map g ▷ A
    rw [G.map_add, MonoidalPreadditive.add_whiskerRight])

instance freeFunctor_linear (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]
    [Linear k D] [G.Linear k] : (freeFunctor G h).Linear k where
  map_smul {X Y} f r := hom_ext (by
    change G.map (r • f) ▷ A = r • G.map f ▷ A
    rw [G.map_smul, MonoidalLinear.smul_whiskerRight])

end Linear

end LocalMod

end TensorCat
