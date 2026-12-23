import Canon.Lemmas.StatementNotions.VectorProduct.Insertion

/-!
# Lifting maps along a balanced functor

Let `B` be a balanced functor of a vector space and an object of a category `N` on which `A` acts.
An object `a` of `A` with a map `a ⊙ₗ m ⟶ n` is an inner Hom of `m` and `n` for `B` if every such
map factors through it and its vectors are the maps `B (k, m) ⟶ B (k, n)`. Every other balanced
functor `F` then takes these maps to maps `F (k, m) ⟶ F (k, n)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [MonoidalRightAction A (ModuleCat.{u} k)]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- The maps `B (k, m) ⟶ B (k, n)` are the vectors of an object of `A` through which every map
`b ⊙ₗ m ⟶ n` factors. -/
def HasInnerHom (B : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N Q) (m n : N) : Prop :=
  ∃ (a : A) (ε : a ⊙ₗ m ⟶ n), (∀ (b : A) (p : b ⊙ₗ m ⟶ n), ∃ s : b ⟶ a, s ⊵ₗ m ≫ ε = p) ∧
    Function.Bijective fun x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a =>
      insertion B x m ≫ (atField B).map ε

namespace HasInnerHom

variable {B : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N Q} {l m n : N}

/-- Every map comes from a vector and a map of `N`. -/
theorem exists_eq (h : HasInnerHom B m n) (f : (atField B).obj m ⟶ (atField B).obj n) :
    ∃ (b : A) (y : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ b) (p : b ⊙ₗ m ⟶ n),
      insertion B y m ≫ (atField B).map p = f := by
  obtain ⟨a, ε, -, hε⟩ := h
  obtain ⟨x, hx⟩ := hε.2 f
  exact ⟨a, x, ε, hx⟩

/-- Composition with a fully faithful functor keeps inner Homs. -/
theorem postcomp (h : HasInnerHom B m n) (E : Q ⥤ L) [E.Full] [E.Faithful]
    (hE : TensorCat.IsRightExactLinear k E) : HasInnerHom (B.postcomp E hE) m n := by
  obtain ⟨a, ε, hp, hε⟩ := h
  refine ⟨a, ε, hp, (congrArg Function.Bijective (funext fun x => ?_)).mp
    (((Functor.FullyFaithful.ofFullyFaithful E).map_bijective _ _).comp hε)⟩
  exact (E.map_comp _ _).trans (congrArg (· ≫ _) (E.map_comp _ _))

variable (F : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N L)

/-- The maps go over to every balanced functor. -/
theorem exists_lift (h : HasInnerHom B m n) :
    ∃ t : ((atField B).obj m ⟶ (atField B).obj n) →ₗ[k] ((atField F).obj m ⟶ (atField F).obj n),
      ∀ (b : A) (y : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ b) (p : b ⊙ₗ m ⟶ n),
        t (insertion B y m ≫ (atField B).map p) = insertion F y m ≫ (atField F).map p := by
  obtain ⟨a, ε, hp, hε⟩ := h
  let e := LinearEquiv.ofBijective (Linear.rightComp k _ ((atField B).map ε) ∘ₗ
    insertionLinear B a m) hε
  refine ⟨Linear.rightComp k _ ((atField F).map ε) ∘ₗ insertionLinear F a m ∘ₗ
    e.symm.toLinearMap, fun b y p => ?_⟩
  obtain ⟨s, rfl⟩ := hp b p
  have he : e.symm (insertion B y m ≫ (atField B).map (s ⊵ₗ m ≫ ε)) =
      y ≫ ModuleCat.of k k ⊴ᵣ s := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = insertion B _ m ≫ (atField B).map ε
    rw [insertion_comp, Functor.map_comp, Category.assoc]
  change insertion F (e.symm _) m ≫ (atField F).map ε = _
  rw [he, insertion_comp, Functor.map_comp, Category.assoc]

/-- The map `F (k, m) ⟶ F (k, n)` that a map `B (k, m) ⟶ B (k, n)` gives. -/
def lift (h : HasInnerHom B m n) :
    ((atField B).obj m ⟶ (atField B).obj n) →ₗ[k] ((atField F).obj m ⟶ (atField F).obj n) :=
  (h.exists_lift F).choose

/-- The map that a vector and a map of `N` give. -/
theorem lift_insertion (h : HasInnerHom B m n) {b : A}
    (y : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ b) (p : b ⊙ₗ m ⟶ n) :
    h.lift F (insertion B y m ≫ (atField B).map p) = insertion F y m ≫ (atField F).map p :=
  (h.exists_lift F).choose_spec b y p

/-- The image of a map of `N` goes over to its image. -/
theorem lift_map (h : HasInnerHom B m n) (g : m ⟶ n) :
    h.lift F ((atField B).map g) = (atField F).map g := by
  have e := h.lift_insertion F (ρᵣ[A] (ModuleCat.of k k)).inv ((λₗ m).hom ≫ g)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, insertion_unit,
    insertion_unit, Category.id_comp, Category.id_comp] at e
  exact e

/-- The identity goes over to the identity. -/
theorem lift_id (h : HasInnerHom B m m) : h.lift F (𝟙 _) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id, lift_map, CategoryTheory.Functor.map_id]

/-- The images of maps of `N` go through. -/
theorem lift_comp_map (h : HasInnerHom B m n) (h' : HasInnerHom B m l)
    (f : (atField B).obj m ⟶ (atField B).obj n) (g : n ⟶ l) :
    h'.lift F (f ≫ (atField B).map g) = h.lift F f ≫ (atField F).map g := by
  obtain ⟨b, y, p, rfl⟩ := h.exists_eq f
  rw [lift_insertion, Category.assoc, ← Functor.map_comp, lift_insertion, Functor.map_comp,
    Category.assoc]

/-- The insertions go through. -/
theorem lift_comp_insertion {a : A} (h : HasInnerHom B m n) (h' : HasInnerHom B m (a ⊙ₗ n))
    (f : (atField B).obj m ⟶ (atField B).obj n)
    (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) :
    h'.lift F (f ≫ insertion B x n) = h.lift F f ≫ insertion F x n := by
  obtain ⟨b, y, p, rfl⟩ := h.exists_eq f
  rw [lift_insertion, Category.assoc, map_insertion, Category.assoc, map_insertion,
    ← Category.assoc, insertion_insertion, ← Category.assoc (insertion F y m),
    insertion_insertion, Category.assoc, Category.assoc, ← Functor.map_comp, lift_insertion,
    Functor.map_comp]

/-- Composites go over to composites. -/
theorem lift_comp (h : HasInnerHom B m n) (h' : HasInnerHom B n l) (h'' : HasInnerHom B m l)
    (h₁ : ∀ a : A, HasInnerHom B m (a ⊙ₗ n))
    (f : (atField B).obj m ⟶ (atField B).obj n) (g : (atField B).obj n ⟶ (atField B).obj l) :
    h''.lift F (f ≫ g) = h.lift F f ≫ h'.lift F g := by
  obtain ⟨b, y, p, rfl⟩ := h'.exists_eq g
  rw [lift_insertion, ← Category.assoc, lift_comp_map F (h₁ b), lift_comp_insertion F h,
    Category.assoc]

end HasInnerHom

end StatementNotions.VectorProduct
