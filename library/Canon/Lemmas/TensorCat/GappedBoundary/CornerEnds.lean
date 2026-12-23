/-
Idempotents of the colours moved round the corners of a vertex.
-/
import Canon.Lemmas.TensorCat.GappedBoundary.CornerNaturality

/-!
# Endomorphisms of the colours at the corners of a vertex

Let `s` colour a set of plaquettes and let `e` give an idempotent endomorphism of every colour.
At a vertex with loops inserted, whether the idempotent of a plaquette is applied on one edge at a
corner or on the other makes no difference. A morphism of colourings with a section carries the
insertion of one colouring to that of the other.

* `TensorCat.GappedBoundary.splitInsert_corner_congr`, `mergeInsert_corner_congr`,
  `inInsert_corner_congr`, `outInsert_corner_congr`: only the plaquettes at which some idempotent
  is applied matter.
* `TensorCat.GappedBoundary.splitInsert_retract`, `mergeInsert_retract`, `inInsert_retract`,
  `outInsert_retract`: the insertions of a retract of a colouring.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat.GappedBoundary

variable {C : Type u} [Category.{v} C]

/-- An endomorphism, or the identity. -/
def pick {X : C} (f : X ⟶ X) (b : Bool) : X ⟶ X :=
  bif b then f else 𝟙 X

/-- The identity for `false`. -/
@[simp]
theorem pick_false {X : C} (f : X ⟶ X) : pick f false = 𝟙 X := rfl

/-- The endomorphism for `true`. -/
@[simp]
theorem pick_true {X : C} (f : X ⟶ X) : pick f true = f := rfl

/-- Choices of an idempotent compose by disjunction. -/
theorem pick_comp_pick {X : C} {f : X ⟶ X} (hf : f ≫ f = f) (a b : Bool) :
    pick f a ≫ pick f b = pick f (a || b) := by
  cases a <;> cases b <;> simp [hf]

variable [MonoidalCategory C] [RightRigidCategory C]

variable {P : Type*} {s : P → C} (e : ∀ q, s q ⟶ s q)

/-- The idempotents of the two colours beside a bulk edge, each applied or not. -/
def edgeEnd (l r : P) (a b : Bool) (X : C) :
    bulkEdge (s l) (s r) X ⟶ bulkEdge (s l) (s r) X :=
  bulkMap (pick (e l) a) (pick (e r) b) (𝟙 X)

/-- Idempotents applied twice on an edge. -/
theorem edgeEnd_comp (he : ∀ q, e q ≫ e q = e q) (l r : P) (a b a' b' : Bool) (X : C) :
    edgeEnd e l r a b X ≫ edgeEnd e l r a' b' X = edgeEnd e l r (a || a') (b || b') X := by
  rw [edgeEnd, edgeEnd, edgeEnd, bulkMap_comp, pick_comp_pick (he l), pick_comp_pick (he r),
    Category.comp_id, Bool.or_comm b b']

section Vertices

variable [PivotalCategoryB C]

/-- **At a splitting vertex only the plaquettes with an idempotent at some end matter.** -/
theorem splitInsert_corner_congr (he : ∀ q, e q ≫ e q = e q) {lA rA lB rB lC rC : P}
    (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) {a b c : C} (φ : a ⟶ b ⊗ c)
    {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : Bool}
    (hl : (a₁ || b₁) = (a₁' || b₁')) (hm : (b₂ || c₁) = (b₂' || c₁'))
    (hr : (c₂ || a₂) = (c₂' || a₂')) :
    edgeEnd e lA rA a₁ a₂ a ≫ (splitInsert (s lA) (s lC) (s rA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
          bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c))) ≫
        (edgeEnd e lB rB b₁ b₂ b ⊗ₘ edgeEnd e lC rC c₁ c₂ c) =
      edgeEnd e lA rA a₁' a₂' a ≫ (splitInsert (s lA) (s lC) (s rA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
          bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c))) ≫
        (edgeEnd e lB rB b₁' b₂' b ⊗ₘ edgeEnd e lC rC c₁' c₂' c) := by
  subst h₁ h₂ h₃
  have key : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Bool,
      edgeEnd e lB rC x₁ x₂ a ≫ splitInsert (s lB) (s rB) (s rC) φ ≫
          (edgeEnd e lB rB y₁ y₂ b ⊗ₘ edgeEnd e rB rC z₁ z₂ c) =
        edgeEnd e lB rC (x₁ || y₁) (z₂ || x₂) a ≫ splitInsert (s lB) (s rB) (s rC) φ ≫
          (𝟙 (bulkEdge (s lB) (s rB) b) ⊗ₘ edgeEnd e rB rC (y₂ || z₁) false c) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂
    rw [edgeEnd, edgeEnd, edgeEnd, edgeEnd, edgeEnd,
      splitInsert_naturality (φ' := φ) (pick (e lB) y₁) (pick (e rB) y₂) (pick (e rB) z₁)
        (pick (e rC) z₂) (𝟙 a) (𝟙 b) (𝟙 c) (by simp),
      ← Category.assoc, bulkMap_comp, pick_comp_pick (he lB), pick_comp_pick (he rC),
      pick_comp_pick (he rB), Category.comp_id, pick_false]
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id]
  rw [key, key, hl, hm, hr]

omit [PivotalCategoryB C] in
/-- **At a merging vertex only the plaquettes with an idempotent at some end matter.** -/
theorem mergeInsert_corner_congr (he : ∀ q, e q ≫ e q = e q) {lA rA lB rB lC rC : P}
    (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) {a b c : C} (φ : b ⊗ c ⟶ a)
    {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : Bool}
    (hl : (b₁ || a₁) = (b₁' || a₁')) (hm : (b₂ || c₁) = (b₂' || c₁'))
    (hr : (c₂ || a₂) = (c₂' || a₂')) :
    (edgeEnd e lB rB b₁ b₂ b ⊗ₘ edgeEnd e lC rC c₁ c₂ c) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
            bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c)) ≫
          mergeInsert (s lA) (s lC) (s rA) φ) ≫ edgeEnd e lA rA a₁ a₂ a =
      (edgeEnd e lB rB b₁' b₂' b ⊗ₘ edgeEnd e lC rC c₁' c₂' c) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
            bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c)) ≫
          mergeInsert (s lA) (s lC) (s rA) φ) ≫ edgeEnd e lA rA a₁' a₂' a := by
  subst h₁ h₂ h₃
  have key : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Bool,
      (edgeEnd e lB rB y₁ y₂ b ⊗ₘ edgeEnd e rB rC z₁ z₂ c) ≫
          mergeInsert (s lB) (s rB) (s rC) φ ≫ edgeEnd e lB rC x₁ x₂ a =
        (𝟙 (bulkEdge (s lB) (s rB) b) ⊗ₘ edgeEnd e rB rC (y₂ || z₁) false c) ≫
          mergeInsert (s lB) (s rB) (s rC) φ ≫ edgeEnd e lB rC (y₁ || x₁) (z₂ || x₂) a := by
    intro x₁ x₂ y₁ y₂ z₁ z₂
    rw [edgeEnd, edgeEnd, edgeEnd, edgeEnd, edgeEnd, ← Category.assoc,
      mergeInsert_naturality (φ := φ) (pick (e lB) y₁) (pick (e rB) y₂) (pick (e rB) z₁)
        (pick (e rC) z₂) (𝟙 a) (𝟙 b) (𝟙 c) (by simp),
      Category.assoc, Category.assoc, bulkMap_comp, pick_comp_pick (he lB), pick_comp_pick (he rC),
      pick_comp_pick (he rB), Category.comp_id, pick_false, Bool.or_comm z₁ y₂, Bool.or_comm x₂ z₂]
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.id_comp]
  rw [key, key, hl, hm, hr]

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

omit [PivotalCategoryB C] in
/-- **Where a bulk edge enters only the plaquettes with an idempotent at some end matter.** -/
theorem inInsert_corner_congr (he : ∀ q, e q ≫ e q = e q) {l r qA qB : P}
    (h₁ : l = qA) (h₂ : r = qB) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n)
    {x₁ x₂ a b x₁' x₂' a' b' : Bool} (hA : (x₁ || a) = (x₁' || a'))
    (hB : (x₂ || b) = (x₂' || b')) :
    (edgeEnd e l r x₁ x₂ x ⊙ₗₘ (pick (e qB) b ⊙ₗₘ 𝟙 m)) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _) ≫
          inInsert (s qA) (s qB) φ) ≫ (pick (e qA) a ⊙ₗₘ 𝟙 n) =
      (edgeEnd e l r x₁' x₂' x ⊙ₗₘ (pick (e qB) b' ⊙ₗₘ 𝟙 m)) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _) ≫
          inInsert (s qA) (s qB) φ) ≫ (pick (e qA) a' ⊙ₗₘ 𝟙 n) := by
  subst h₁ h₂
  have key : ∀ y₁ y₂ c d : Bool,
      (edgeEnd e l r y₁ y₂ x ⊙ₗₘ (pick (e r) d ⊙ₗₘ 𝟙 m)) ≫ inInsert (s l) (s r) φ ≫
          (pick (e l) c ⊙ₗₘ 𝟙 n) =
        bulkEdge (s l) (s r) x ⊴ₗ (pick (e r) (y₂ || d) ⊵ₗ m) ≫ inInsert (s l) (s r) φ ≫
          (pick (e l) (y₁ || c) ⊙ₗₘ 𝟙 n) := by
    intro y₁ y₂ c d
    rw [edgeEnd, ← Category.assoc, inInsert_naturality (φ := φ) (pick (e l) y₁) (pick (e r) y₂)
        (pick (e r) d) (𝟙 x) (𝟙 m) (𝟙 n) (by simp),
      Category.assoc, Category.assoc, ← actionHom_comp, pick_comp_pick (he l),
      pick_comp_pick (he r), Category.comp_id, Bool.or_comm d y₂]
  simp only [eqToHom_refl, bulkMap_id, id_actionHom, actionHomRight_id, Category.id_comp]
  rw [key, key, hA, hB]

/-- **Where a bulk edge leaves only the plaquettes with an idempotent at some end matter.** -/
theorem outInsert_corner_congr (he : ∀ q, e q ≫ e q = e q) {l r qA qB : P}
    (h₁ : l = qB) (h₂ : r = qA) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n)
    {x₁ x₂ a b x₁' x₂' a' b' : Bool} (hB : (x₁ || b) = (x₁' || b'))
    (hA : (x₂ || a) = (x₂' || a')) :
    (pick (e qB) b ⊙ₗₘ 𝟙 m) ≫ (outInsert (s qB) (s qA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _)) ≫
        (edgeEnd e l r x₁ x₂ x ⊙ₗₘ (pick (e qA) a ⊙ₗₘ 𝟙 n)) =
      (pick (e qB) b' ⊙ₗₘ 𝟙 m) ≫ (outInsert (s qB) (s qA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _)) ≫
        (edgeEnd e l r x₁' x₂' x ⊙ₗₘ (pick (e qA) a' ⊙ₗₘ 𝟙 n)) := by
  subst h₁ h₂
  have key : ∀ y₁ y₂ c d : Bool,
      (pick (e l) d ⊙ₗₘ 𝟙 m) ≫ outInsert (s l) (s r) φ ≫
          (edgeEnd e l r y₁ y₂ x ⊙ₗₘ (pick (e r) c ⊙ₗₘ 𝟙 n)) =
        (pick (e l) (y₁ || d) ⊙ₗₘ 𝟙 m) ≫ outInsert (s l) (s r) φ ≫
          bulkEdge (s l) (s r) x ⊴ₗ (pick (e r) (y₂ || c) ⊵ₗ n) := by
    intro y₁ y₂ c d
    rw [edgeEnd, outInsert_naturality (φ' := φ) (pick (e l) y₁) (pick (e r) y₂) (pick (e r) c)
        (𝟙 x) (𝟙 m) (𝟙 n) (by simp),
      ← Category.assoc, ← actionHom_comp, pick_comp_pick (he l), pick_comp_pick (he r),
      Category.comp_id, Bool.or_comm d y₁]
  simp only [eqToHom_refl, bulkMap_id, id_actionHom, actionHomRight_id, Category.comp_id]
  rw [key, key, hA, hB]

end Vertices

section Retract

variable [PivotalCategoryB C] {t : P → C} (f : ∀ q, t q ⟶ s q) (g : ∀ q, s q ⟶ t q)

/-- The insertion of a retract of a colouring at a splitting vertex. -/
theorem splitInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) {lA rA lB rB lC rC : P}
    (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) {a b c : C} (φ : a ⟶ b ⊗ c) :
    bulkMap (f lA) (g rA) (𝟙 a) ≫ (splitInsert (s lA) (s lC) (s rA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
          bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c))) ≫
        (bulkMap (g lB) (f rB) (𝟙 b) ⊗ₘ bulkMap (g lC) (f rC) (𝟙 c)) =
      splitInsert (t lA) (t lC) (t rA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
          bulkMap (𝟙 (t lC)) (eqToHom (by rw [h₃])) (𝟙 c)) := by
  subst h₁ h₂ h₃
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id]
  rw [splitInsert_naturality (φ' := φ) (g lB) (f rB) (g rB) (f rC) (𝟙 a) (𝟙 b) (𝟙 c) (by simp),
    ← Category.assoc, bulkMap_comp, hfg, hfg, hfg]
  simp only [bulkMap_id, id_tensorHom_id, Category.id_comp, Category.comp_id]

omit [PivotalCategoryB C] in
/-- The insertion of a retract of a colouring at a merging vertex. -/
theorem mergeInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) {lA rA lB rB lC rC : P}
    (h₁ : lB = lA) (h₂ : rB = lC) (h₃ : rC = rA) {a b c : C} (φ : b ⊗ c ⟶ a) :
    (bulkMap (f lB) (g rB) (𝟙 b) ⊗ₘ bulkMap (f lC) (g rC) (𝟙 c)) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
            bulkMap (𝟙 (s lC)) (eqToHom (by rw [h₃])) (𝟙 c)) ≫
          mergeInsert (s lA) (s lC) (s rA) φ) ≫ bulkMap (g lA) (f rA) (𝟙 a) =
      (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 b) ⊗ₘ
          bulkMap (𝟙 (t lC)) (eqToHom (by rw [h₃])) (𝟙 c)) ≫
        mergeInsert (t lA) (t lC) (t rA) φ := by
  subst h₁ h₂ h₃
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc,
    mergeInsert_naturality (φ := φ) (f lB) (g rB) (f rB) (g rC) (𝟙 a) (𝟙 b) (𝟙 c) (by simp),
    Category.assoc, Category.assoc, bulkMap_comp, hfg, hfg, hfg]
  simp only [bulkMap_id, id_tensorHom_id, Category.id_comp, Category.comp_id]

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

omit [PivotalCategoryB C] in
/-- The insertion of a retract of a colouring where a bulk edge enters. -/
theorem inInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) {l r qA qB : P}
    (h₁ : l = qA) (h₂ : r = qB) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    (bulkMap (f l) (g r) (𝟙 x) ⊙ₗₘ (f qB ⊙ₗₘ 𝟙 m)) ≫
        ((bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _) ≫
          inInsert (s qA) (s qB) φ) ≫ (g qA ⊙ₗₘ 𝟙 n) =
      (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _) ≫
        inInsert (t qA) (t qB) φ := by
  subst h₁ h₂
  simp only [eqToHom_refl, bulkMap_id, id_actionHom, actionHomRight_id, Category.id_comp]
  rw [← Category.assoc,
    inInsert_naturality (φ := φ) (f l) (g r) (f r) (𝟙 x) (𝟙 m) (𝟙 n) (by simp),
    Category.assoc, Category.assoc, ← actionHom_comp, hfg, hfg]
  simp

/-- The insertion of a retract of a colouring where a bulk edge leaves. -/
theorem outInsert_retract (hfg : ∀ q, f q ≫ g q = 𝟙 (t q)) {l r qA qB : P}
    (h₁ : l = qB) (h₂ : r = qA) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    (f qB ⊙ₗₘ 𝟙 m) ≫ (outInsert (s qB) (s qA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _)) ≫
        (bulkMap (g l) (f r) (𝟙 x) ⊙ₗₘ (g qA ⊙ₗₘ 𝟙 n)) =
      outInsert (t qB) (t qA) φ ≫
        (bulkMap (eqToHom (by rw [h₁])) (eqToHom (by rw [h₂])) (𝟙 x) ⊙ₗₘ 𝟙 _) := by
  subst h₁ h₂
  simp only [eqToHom_refl, bulkMap_id, id_actionHom, actionHomRight_id, Category.comp_id]
  rw [outInsert_naturality (φ' := φ) (g l) (f r) (g r) (𝟙 x) (𝟙 m) (𝟙 n) (by simp),
    ← Category.assoc, ← actionHom_comp, hfg, hfg]
  simp

end Retract

end TensorCat.GappedBoundary
