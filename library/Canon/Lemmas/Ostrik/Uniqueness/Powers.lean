/-
An intertwiner for a generating object extends to the powers of that object.
-/
import Canon.Lemmas.BraidRep.Markov
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Intertwiners on the tensor powers of a self-dual object

A linear monoidal category `C` acts on `M` and on `N`, `X` is an object of `C` with an exact
pairing with itself, `Φ : M ⥤ N` is a linear functor and `θ p : X ⊙ₗ Φ p ≅ Φ (X ⊙ₗ p)` is a
natural family that respects the coevaluation and the evaluation.

* `TensorCat.Ostrik.powIso`: the induced isomorphisms for the tensor powers of `X`.
* `TensorCat.Ostrik.compatible_of_generated`: when the Temperley–Lieb generators generate the
  endomorphisms of the powers, the loop is nonzero and there are no morphisms between powers of
  different parity, these isomorphisms are natural in all morphisms between powers.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction BraidRep

namespace TensorCat.Ostrik

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₁} [Category.{v₁} M] [MonoidalLeftAction C M]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
  {X : C} {Φ : M ⥤ N}

/-- A natural family `X ⊙ₗ Φ p ≅ Φ (X ⊙ₗ p)`. -/
structure Intertwiner (X : C) (Φ : M ⥤ N) where
  /-- The isomorphism at an object. -/
  app (p : M) : X ⊙ₗ Φ.obj p ≅ Φ.obj (X ⊙ₗ p)
  /-- The family is natural. -/
  naturality {p q : M} (f : p ⟶ q) :
    X ⊴ₗ Φ.map f ≫ (app q).hom = (app p).hom ≫ Φ.map (X ⊴ₗ f)

variable (θ : Intertwiner X Φ)

/-- The isomorphism `X^n ⊙ₗ Φ p ≅ Φ (X^n ⊙ₗ p)` induced by an intertwiner for `X`. -/
def powIso : (n : ℕ) → (p : M) →
    (tensorPow X n ⊙ₗ Φ.obj p ≅ Φ.obj (tensorPow X n ⊙ₗ p))
  | 0, p => λₗ (Φ.obj p) ≪≫ Φ.mapIso (λₗ p).symm
  | n + 1, p => αₗ X (tensorPow X n) (Φ.obj p) ≪≫ (actionLeft N X).mapIso (powIso n p) ≪≫
      θ.app (tensorPow X n ⊙ₗ p) ≪≫ Φ.mapIso (αₗ X (tensorPow X n) p).symm

/-- The isomorphism for the next power. -/
theorem powIso_succ_hom (n : ℕ) (p : M) :
    (powIso θ (n + 1) p).hom = (αₗ X (tensorPow X n) (Φ.obj p)).hom ≫
      X ⊴ₗ (powIso θ n p).hom ≫ (θ.app (tensorPow X n ⊙ₗ p)).hom ≫
        Φ.map (αₗ X (tensorPow X n) p).inv := rfl

/-- The isomorphisms for the powers are natural in the object acted on. -/
theorem powIso_naturality : ∀ (n : ℕ) {p q : M} (f : p ⟶ q),
    tensorPow X n ⊴ₗ Φ.map f ≫ (powIso θ n q).hom =
      (powIso θ n p).hom ≫ Φ.map (tensorPow X n ⊴ₗ f)
  | 0, p, q, f => by
    simp [powIso]
  | n + 1, p, q, f => by
    change (X ⊗ tensorPow X n) ⊴ₗ Φ.map f ≫ _ = _ ≫ Φ.map ((X ⊗ tensorPow X n) ⊴ₗ f)
    rw [powIso_succ_hom, powIso_succ_hom, tensor_actionHomRight, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp_assoc, powIso_naturality n f, actionHomRight_comp_assoc,
      reassoc_of% θ.naturality]
    simp only [← Φ.map_comp, Iso.inv_hom_id_assoc]

/-- A morphism between powers of `X` is compatible with the intertwiner. -/
def Compatible {m n : ℕ} (f : tensorPow X m ⟶ tensorPow X n) : Prop :=
  ∀ p : M, f ⊵ₗ Φ.obj p ≫ (powIso θ n p).hom = (powIso θ m p).hom ≫ Φ.map (f ⊵ₗ p)

/-- Identities are compatible. -/
theorem compatible_id (n : ℕ) : Compatible θ (𝟙 (tensorPow X n)) := fun p => by
  simp

variable {θ}

/-- Composites of compatible morphisms are compatible. -/
theorem Compatible.comp {l m n : ℕ} {f : tensorPow X l ⟶ tensorPow X m}
    {g : tensorPow X m ⟶ tensorPow X n} (hf : Compatible θ f) (hg : Compatible θ g) :
    Compatible θ (f ≫ g) := fun p => by
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, hg p, ← Category.assoc, hf p,
    Category.assoc, Φ.map_comp]

/-- Tensoring with the identity of `X` preserves compatibility. -/
theorem Compatible.whiskerLeft {m n : ℕ} {f : tensorPow X m ⟶ tensorPow X n}
    (hf : Compatible θ f) : Compatible θ (m := m + 1) (n := n + 1) (X ◁ f) := fun p => by
  change (X ◁ f) ⊵ₗ Φ.obj p ≫ _ = _ ≫ Φ.map ((X ◁ f) ⊵ₗ p)
  rw [powIso_succ_hom, powIso_succ_hom, whiskerLeft_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, hf p, actionHomRight_comp_assoc,
    reassoc_of% θ.naturality]
  simp only [← Φ.map_comp, Iso.inv_hom_id_assoc]

section Pairing

variable [ExactPairing X X]

/-- The coevaluation of `X` acting on an object. -/
def unitApp (p : M) : p ⟶ X ⊙ₗ (X ⊙ₗ p) :=
  (λₗ[C] p).inv ≫ (η_ X X) ⊵ₗ p ≫ (αₗ X X p).hom

/-- The evaluation of `X` acting on an object. -/
def counitApp (p : M) : X ⊙ₗ (X ⊙ₗ p) ⟶ p :=
  (αₗ X X p).inv ≫ (ε_ X X) ⊵ₗ p ≫ (λₗ p).hom

/-- The acting coevaluation is natural. -/
theorem unitApp_naturality {p q : M} (f : p ⟶ q) :
    f ≫ unitApp (X := X) q = unitApp (X := X) p ≫ X ⊴ₗ X ⊴ₗ f := by
  simp only [unitApp, Category.assoc]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
  simp

/-- The acting evaluation is natural. -/
theorem counitApp_naturality {p q : M} (f : p ⟶ q) :
    X ⊴ₗ X ⊴ₗ f ≫ counitApp (X := X) q = counitApp (X := X) p ≫ f := by
  simp only [counitApp, Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight]
  simp

variable (X) in
/-- The coevaluation on the first two factors of a power. -/
def cupFirst (n : ℕ) : tensorPow X n ⟶ tensorPow X (n + 2) :=
  (λ_ (tensorPow X n)).inv ≫ (η_ X X) ▷ tensorPow X n ≫ (α_ X X (tensorPow X n)).hom

variable (X) in
/-- The evaluation on the first two factors of a power. -/
def capFirst (n : ℕ) : tensorPow X (n + 2) ⟶ tensorPow X n :=
  (α_ X X (tensorPow X n)).inv ≫ (ε_ X X) ▷ tensorPow X n ≫ (λ_ (tensorPow X n)).hom

/-- The coevaluation in front of an object, acting on an object. -/
theorem unit_whiskerRight_actionHomLeft (T : C) (p : M) :
    ((λ_ T).inv ≫ (η_ X X) ▷ T ≫ (α_ X X T).hom) ⊵ₗ p ≫ (αₗ X (X ⊗ T) p).hom ≫
        X ⊴ₗ (αₗ X T p).hom =
      unitApp (X := X) (T ⊙ₗ p) := by
  have h : (λ_ T).inv ⊵ₗ p = (λₗ (T ⊙ₗ p)).inv ≫ (αₗ (𝟙_ C) T p).inv := by
    rw [← cancel_epi ((λ_ T).hom ⊵ₗ p), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  simp only [unitApp, comp_actionHomLeft, Category.assoc, associator_actionHom, h,
    whiskerRight_actionHomLeft]
  simp [-actionHomLeft_action]

/-- The evaluation in front of an object, acting on an object. -/
theorem counit_whiskerRight_actionHomLeft (T : C) (p : M) :
    (αₗ X (X ⊗ T) p).hom ≫ X ⊴ₗ (αₗ X T p).hom ≫ counitApp (X := X) (T ⊙ₗ p) =
      ((α_ X X T).inv ≫ (ε_ X X) ▷ T ≫ (λ_ T).hom) ⊵ₗ p := by
  rw [← cancel_epi ((α_ X X T).hom ⊵ₗ p), ← comp_actionHomLeft, Iso.hom_inv_id_assoc]
  simp only [counitApp, comp_actionHomLeft, whiskerRight_actionHomLeft, leftUnitor_actionHom]
  simp [-actionHomLeft_action, associator_actionHom_assoc]

/-- An intertwiner respects the pairing when it carries the acting coevaluation and evaluation
on `Φ p` to those on `p`. -/
structure RespectsPairing (θ : Intertwiner X Φ) : Prop where
  /-- The coevaluations agree. -/
  unit (p : M) : unitApp (X := X) (Φ.obj p) ≫ X ⊴ₗ (θ.app p).hom ≫ (θ.app (X ⊙ₗ p)).hom =
    Φ.map (unitApp (X := X) p)
  /-- The evaluations agree. -/
  counit (p : M) : X ⊴ₗ (θ.app p).hom ≫ (θ.app (X ⊙ₗ p)).hom ≫ Φ.map (counitApp (X := X) p) =
    counitApp (X := X) (Φ.obj p)

omit [ExactPairing X X] in
/-- The rearrangement behind the isomorphism for two more factors. -/
theorem intertwiner_twice (T : C) (p : M) (r : T ⊙ₗ Φ.obj p ⟶ Φ.obj (T ⊙ₗ p)) :
    (αₗ X (X ⊗ T) (Φ.obj p)).hom ≫ X ⊴ₗ ((αₗ X T (Φ.obj p)).hom ≫ X ⊴ₗ r ≫
        (θ.app (T ⊙ₗ p)).hom ≫ Φ.map (αₗ X T p).inv) ≫
        (θ.app ((X ⊗ T) ⊙ₗ p)).hom ≫ Φ.map (αₗ X (X ⊗ T) p).inv =
      (αₗ X (X ⊗ T) (Φ.obj p)).hom ≫ X ⊴ₗ (αₗ X T (Φ.obj p)).hom ≫ X ⊴ₗ X ⊴ₗ r ≫
        X ⊴ₗ (θ.app (T ⊙ₗ p)).hom ≫ (θ.app (X ⊙ₗ (T ⊙ₗ p))).hom ≫
          Φ.map (X ⊴ₗ (αₗ X T p).inv ≫ (αₗ X (X ⊗ T) p).inv) := by
  simp only [actionHomRight_comp, Category.assoc, Φ.map_comp]
  rw [reassoc_of% θ.naturality]

omit [ExactPairing X X] in
/-- The isomorphism for two more factors. -/
theorem powIso_succ_succ_hom (n : ℕ) (p : M) :
    (powIso θ (n + 2) p).hom =
      (αₗ X (X ⊗ tensorPow X n) (Φ.obj p)).hom ≫ X ⊴ₗ (αₗ X (tensorPow X n) (Φ.obj p)).hom ≫
        X ⊴ₗ X ⊴ₗ (powIso θ n p).hom ≫ X ⊴ₗ (θ.app (tensorPow X n ⊙ₗ p)).hom ≫
        (θ.app (X ⊙ₗ (tensorPow X n ⊙ₗ p))).hom ≫ Φ.map (X ⊴ₗ (αₗ X (tensorPow X n) p).inv ≫
          (αₗ X (X ⊗ tensorPow X n) p).inv) :=
  intertwiner_twice (tensorPow X n) p (powIso θ n p).hom

/-- An intertwiner that respects the pairing commutes with a coevaluation in front of an
object. -/
theorem RespectsPairing.unit_step (hθ : RespectsPairing θ) (T : C) (p : M)
    (r : T ⊙ₗ Φ.obj p ⟶ Φ.obj (T ⊙ₗ p)) :
    ((λ_ T).inv ≫ (η_ X X) ▷ T ≫ (α_ X X T).hom) ⊵ₗ Φ.obj p ≫
        (αₗ X (X ⊗ T) (Φ.obj p)).hom ≫ X ⊴ₗ (αₗ X T (Φ.obj p)).hom ≫ X ⊴ₗ X ⊴ₗ r ≫
        X ⊴ₗ (θ.app (T ⊙ₗ p)).hom ≫ (θ.app (X ⊙ₗ (T ⊙ₗ p))).hom ≫
          Φ.map (X ⊴ₗ (αₗ X T p).inv ≫ (αₗ X (X ⊗ T) p).inv) =
      r ≫ Φ.map (((λ_ T).inv ≫ (η_ X X) ▷ T ≫ (α_ X X T).hom) ⊵ₗ p) := by
  rw [reassoc_of% unit_whiskerRight_actionHomLeft T (Φ.obj p),
    ← reassoc_of% unitApp_naturality (X := X) r, reassoc_of% hθ.unit (T ⊙ₗ p), ← Φ.map_comp,
    ← unit_whiskerRight_actionHomLeft]
  simp [-actionHomLeft_action, -comp_actionHomLeft]

/-- An intertwiner that respects the pairing commutes with an evaluation in front of an
object. -/
theorem RespectsPairing.counit_step (hθ : RespectsPairing θ) (T : C) (p : M)
    (r : T ⊙ₗ Φ.obj p ⟶ Φ.obj (T ⊙ₗ p)) :
    ((α_ X X T).inv ≫ (ε_ X X) ▷ T ≫ (λ_ T).hom) ⊵ₗ Φ.obj p ≫ r =
      ((αₗ X (X ⊗ T) (Φ.obj p)).hom ≫ X ⊴ₗ (αₗ X T (Φ.obj p)).hom ≫ X ⊴ₗ X ⊴ₗ r ≫
        X ⊴ₗ (θ.app (T ⊙ₗ p)).hom ≫ (θ.app (X ⊙ₗ (T ⊙ₗ p))).hom ≫
          Φ.map (X ⊴ₗ (αₗ X T p).inv ≫ (αₗ X (X ⊗ T) p).inv)) ≫
        Φ.map (((α_ X X T).inv ≫ (ε_ X X) ▷ T ≫ (λ_ T).hom) ⊵ₗ p) := by
  rw [← counit_whiskerRight_actionHomLeft T (Φ.obj p)]
  simp only [Category.assoc]
  rw [← counitApp_naturality, ← hθ.counit, ← counit_whiskerRight_actionHomLeft]
  simp only [← Φ.map_comp, Category.assoc, Iso.inv_hom_id_assoc, 
    actionHomRight_inv_hom_assoc]

/-- The coevaluations on the first two factors are compatible. -/
theorem RespectsPairing.compatible_cupFirst (hθ : RespectsPairing θ) (n : ℕ) :
    Compatible θ (cupFirst X n) := fun p =>
  ((congrArg (cupFirst X n ⊵ₗ Φ.obj p ≫ ·) (powIso_succ_succ_hom n p)).trans
    (hθ.unit_step (tensorPow X n) p (powIso θ n p).hom) :)

/-- The evaluations on the first two factors are compatible. -/
theorem RespectsPairing.compatible_capFirst (hθ : RespectsPairing θ) (n : ℕ) :
    Compatible θ (capFirst X n) := fun p =>
  ((hθ.counit_step (tensorPow X n) p (powIso θ n p).hom).trans
    (congrArg (· ≫ Φ.map (capFirst X n ⊵ₗ p)) (powIso_succ_succ_hom n p).symm) :)

/-- The cap followed by the cup on the first two factors. -/
theorem capFirst_comp_cupFirst (n : ℕ) :
    capFirst X n ≫ cupFirst X n = onFirstTwo X (tensorPow X n) (ε_ X X ≫ η_ X X) := by
  simp [capFirst, cupFirst, onFirstTwo]

/-- The Temperley–Lieb generators are compatible. -/
theorem RespectsPairing.compatible_tl (hθ : RespectsPairing θ) : ∀ (n : ℕ) (i : Fin n),
    Compatible θ (tl X n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change Compatible θ (m := n + 2) (n := n + 2) (onFirstTwo X (tensorPow X n) (ε_ X X ≫ η_ X X))
      rw [← capFirst_comp_cupFirst]
      exact (hθ.compatible_capFirst n).comp (hθ.compatible_cupFirst n)
    | succ j => exact (hθ.compatible_tl n j).whiskerLeft

section Linear

variable [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N] [ActionLinear k C M]
  [ActionLinear k C N] [Φ.Additive] [Φ.Linear k]

/-- The compatible morphisms between two powers form a subspace. -/
def compatibleSubmodule (θ : Intertwiner X Φ) (m n : ℕ) :
    Submodule k (tensorPow X m ⟶ tensorPow X n) where
  carrier := {f | Compatible θ f}
  add_mem' {f g} hf hg p := by
    rw [ActionLinear.add_actionHomLeft (k := k), ActionLinear.add_actionHomLeft (k := k),
      Preadditive.add_comp, hf p, hg p, Φ.map_add, Preadditive.comp_add]
  zero_mem' p := by
    have h : ∀ (q : M), (0 : tensorPow X m ⟶ tensorPow X n) ⊵ₗ q = 0 := fun q => by
      simpa using ActionLinear.smul_actionHomLeft (k := k) (C := C) (0 : k)
        (0 : tensorPow X m ⟶ tensorPow X n) q
    have h' : (0 : tensorPow X m ⟶ tensorPow X n) ⊵ₗ Φ.obj p = 0 := by
      simpa using ActionLinear.smul_actionHomLeft (k := k) (C := C) (0 : k)
        (0 : tensorPow X m ⟶ tensorPow X n) (Φ.obj p)
    rw [h, h', Φ.map_zero, Limits.zero_comp, Limits.comp_zero]
  smul_mem' c f hf p := by
    rw [ActionLinear.smul_actionHomLeft, ActionLinear.smul_actionHomLeft, Linear.smul_comp,
      hf p, Φ.map_smul, Linear.comp_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Compatibility with all morphisms between powers.** When the Temperley–Lieb generators
generate the endomorphisms of the powers of `X`, the loop `δ` is nonzero and there are no
morphisms between powers of different parity, an intertwiner that respects the pairing is
compatible with every morphism between powers. -/
theorem RespectsPairing.compatible_of_generated (hθ : RespectsPairing θ) {δ : k} (hδ : δ ≠ 0)
    (hloop : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C))
    (hgen : ∀ n, Algebra.adjoin k (Set.range (tlEnd X n : Fin n → End (tensorPow X (n + 1)))) = ⊤)
    (hpar : ∀ m n, Odd (m + n) → ∀ f : tensorPow X m ⟶ tensorPow X n, f = 0)
    {m n : ℕ} (f : tensorPow X m ⟶ tensorPow X n) : Compatible θ f := by
  have hend : ∀ (l : ℕ) (g : tensorPow X (l + 1) ⟶ tensorPow X (l + 1)),
      g ∈ compatibleSubmodule (k := k) θ (l + 1) (l + 1) := fun l g => by
    let W : Submodule k (End (tensorPow X (l + 1))) :=
      compatibleSubmodule (k := k) θ (l + 1) (l + 1)
    let S : Subalgebra k (End (tensorPow X (l + 1))) :=
      W.toSubalgebra (compatible_id θ (l + 1)) fun a b ha hb =>
        Compatible.comp (θ := θ) hb ha
    have hle : Algebra.adjoin k (Set.range (tlEnd X l : Fin l → End (tensorPow X (l + 1)))) ≤ S := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact hθ.compatible_tl l i
    rw [hgen l] at hle
    let g' : End (tensorPow X (l + 1)) := g
    exact hle (Algebra.mem_top (x := g'))
  have hcc : ∀ l, cupFirst X l ≫ capFirst X l = δ • 𝟙 (tensorPow X l) := fun l => by
    simp [cupFirst, capFirst, ← comp_whiskerRight_assoc, hloop,
      MonoidalLinear.smul_whiskerRight]
  have hS : ∀ (j : ℕ) {a b : ℕ} (g : tensorPow X a ⟶ tensorPow X b),
      (b = a + 2 * j ∨ a = b + 2 * j) → g ∈ compatibleSubmodule (k := k) θ a b := by
    intro j
    induction j with
    | zero =>
      intro a b g h
      obtain rfl : a = b := by omega
      cases a with
      | zero =>
        have h' : g = δ⁻¹ • δ⁻¹ • (cupFirst X 0 ≫ (capFirst X 0 ≫ g ≫ cupFirst X 0) ≫
            capFirst X 0) := by
          simp only [Category.assoc, hcc, Linear.comp_smul, Category.comp_id, smul_smul]
          rw [reassoc_of% hcc 0, Linear.smul_comp, Category.id_comp, smul_smul]
          rw [show δ⁻¹ * (δ⁻¹ * δ) * δ = (1 : k) by simp [hδ]]
          exact (one_smul k g).symm
        rw [h']
        refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
        exact (hθ.compatible_cupFirst 0).comp
          (Compatible.comp (hend 1 _) (hθ.compatible_capFirst 0))
      | succ l => exact hend l g
    | succ j ih =>
      intro a b g h
      rcases h with h | h
      · have h' : g = δ⁻¹ • (cupFirst X a ≫ capFirst X a ≫ g) := by
          rw [reassoc_of% hcc a, Linear.smul_comp, Category.id_comp, smul_smul]
          simp [hδ]
        rw [h']
        exact Submodule.smul_mem _ _ ((hθ.compatible_cupFirst a).comp
          (ih _ (Or.inl (by omega))))
      · have h' : g = δ⁻¹ • ((g ≫ cupFirst X b) ≫ capFirst X b) := by
          rw [Category.assoc, hcc b, Linear.comp_smul, Category.comp_id, smul_smul]
          simp [hδ]
        rw [h']
        exact Submodule.smul_mem _ _ (Compatible.comp (ih _ (Or.inr (by omega)))
          (hθ.compatible_capFirst b))
  rcases Nat.even_or_odd (m + n) with ⟨c, hc⟩ | ho
  · rcases le_total m n with hmn | hmn
    · exact hS (c - m) f (Or.inl (by omega))
    · exact hS (c - n) f (Or.inr (by omega))
  · rw [hpar m n ho f]
    exact (compatibleSubmodule (k := k) θ m n).zero_mem

end Linear

end Pairing

end TensorCat.Ostrik
