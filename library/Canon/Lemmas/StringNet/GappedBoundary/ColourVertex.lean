/-
Laws of the loops inserted at one vertex.
-/
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.Lemmas.StringNet.GappedBoundary.Colour

/-!
# Laws of the loops inserted at one vertex

* `StringNet.bulkSandwich_comp`, `StringNet.boundarySandwich_comp`: sandwiches compose.
* `StringNet.bulkInsert_sandwich`, `StringNet.bulkInsert_bulkInsert`,
  `StringNet.bulkInsert_colour`: insertion is natural in the labels, two insertions are one, and
  isomorphic colourings give the same insertion; the same for boundary vertices.
* `StringNet.bulkComp_bulkUnit`: the unitors of two trivial pairs of loops.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The composite of two pairs of morphisms in opposite directions. -/
def pairComp {D : Type u₂} [Category.{v₂} D] {X Y Z : D} (r : (X ⟶ Y) × (Y ⟶ X))
    (r' : (Y ⟶ Z) × (Z ⟶ Y)) : (X ⟶ Z) × (Z ⟶ X) :=
  (r.1 ≫ r'.1, r'.2 ≫ r.2)

/-- Two sandwiches at a bulk vertex are one. -/
theorem bulkSandwich_comp (b : Bool) {A B D A' B' D' a c d : C} (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₁ : (c ⟶ B) × (B ⟶ c)) (r₂ : (d ⟶ D) × (D ⟶ d)) (s₀ : (A ⟶ A') × (A' ⟶ A))
    (s₁ : (B ⟶ B') × (B' ⟶ B)) (s₂ : (D ⟶ D') × (D' ⟶ D)) :
    bulkSandwich k b r₀ r₁ r₂ ∘ₗ bulkSandwich k b s₀ s₁ s₂ =
      bulkSandwich k b (pairComp r₀ s₀) (pairComp r₁ s₁) (pairComp r₂ s₂) := by
  cases b
  · refine LinearMap.ext fun (φ : B' ⊗ D' ⟶ A') => ?_
    change (r₁.1 ⊗ₘ r₂.1) ≫ ((s₁.1 ⊗ₘ s₂.1) ≫ (φ : B' ⊗ D' ⟶ A') ≫ s₀.2) ≫ r₀.2 =
      ((r₁.1 ≫ s₁.1) ⊗ₘ (r₂.1 ≫ s₂.1)) ≫ (φ : B' ⊗ D' ⟶ A') ≫ s₀.2 ≫ r₀.2
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  · refine LinearMap.ext fun (φ : A' ⟶ B' ⊗ D') => ?_
    change r₀.1 ≫ (s₀.1 ≫ (φ : A' ⟶ B' ⊗ D') ≫ (s₁.2 ⊗ₘ s₂.2)) ≫ (r₁.2 ⊗ₘ r₂.2) =
      (r₀.1 ≫ s₀.1) ≫ (φ : A' ⟶ B' ⊗ D') ≫ ((s₁.2 ≫ r₁.2) ⊗ₘ (s₂.2 ≫ r₂.2))
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc]

omit [Preadditive C] [Linear k C] in
/-- Two sandwiches at a boundary vertex are one. -/
theorem boundarySandwich_comp (b : Bool) {X X' x : C} {P Q P' Q' p q : M}
    (r : (x ⟶ X) × (X ⟶ x)) (r₁ : (p ⟶ P) × (P ⟶ p)) (r₂ : (q ⟶ Q) × (Q ⟶ q))
    (s : (X ⟶ X') × (X' ⟶ X)) (s₁ : (P ⟶ P') × (P' ⟶ P)) (s₂ : (Q ⟶ Q') × (Q' ⟶ Q)) :
    boundarySandwich k b r r₁ r₂ ∘ₗ boundarySandwich k b s s₁ s₂ =
      boundarySandwich k b (pairComp r s) (pairComp r₁ s₁) (pairComp r₂ s₂) := by
  cases b
  · refine LinearMap.ext fun (φ : X' ⊙ₗ P' ⟶ Q') => ?_
    change (r.1 ⊙ₗₘ r₁.1) ≫ ((s.1 ⊙ₗₘ s₁.1) ≫ (φ : X' ⊙ₗ P' ⟶ Q') ≫ s₂.2) ≫ r₂.2 =
      ((r.1 ≫ s.1) ⊙ₗₘ (r₁.1 ≫ s₁.1)) ≫ (φ : X' ⊙ₗ P' ⟶ Q') ≫ s₂.2 ≫ r₂.2
    rw [actionHom_comp]
    simp only [Category.assoc]
  · refine LinearMap.ext fun (φ : P' ⟶ X' ⊙ₗ Q') => ?_
    change r₁.1 ≫ (s₁.1 ≫ (φ : P' ⟶ X' ⊙ₗ Q') ≫ (s.2 ⊙ₗₘ s₂.2)) ≫ (r.2 ⊙ₗₘ r₂.2) =
      (r₁.1 ≫ s₁.1) ≫ (φ : P' ⟶ X' ⊙ₗ Q') ≫ ((s.2 ≫ r.2) ⊙ₗₘ (s₂.2 ≫ r₂.2))
    rw [actionHom_comp]
    simp only [Category.assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M]

/-- Morphisms of the labels pass through an insertion at a bulk vertex. -/
theorem bulkInsert_sandwich (split : Bool) {a b sM q r sR : C} (e₁ : a = b) (e₂ : q = sM)
    (e₃ : r = sR) {A B D A' B' D' : C} (r₀ : (A' ⟶ A) × (A ⟶ A')) (r₁ : (B' ⟶ B) × (B ⟶ B'))
    (r₂ : (D' ⟶ D) × (D ⟶ D')) :
    bulkInsert k split e₁ e₂ e₃ A' B' D' ∘ₗ bulkSandwich k split r₀ r₁ r₂ =
      bulkSandwich k split (bulkMap (𝟙 a) (𝟙 sR) r₀.1, bulkMap (𝟙 a) (𝟙 sR) r₀.2)
          (bulkMap (𝟙 b) (𝟙 q) r₁.1, bulkMap (𝟙 b) (𝟙 q) r₁.2)
          (bulkMap (𝟙 sM) (𝟙 r) r₂.1, bulkMap (𝟙 sM) (𝟙 r) r₂.2) ∘ₗ
        bulkInsert k split e₁ e₂ e₃ A B D := by
  cases split <;> refine LinearMap.ext fun φ => ?_
  · exact mergeAt_naturality e₁.symm e₂.symm e₃.symm r₁.1 r₂.1 r₀.2 φ
  · exact splitAt_naturality e₁ e₂ e₃ r₀.1 r₁.2 r₂.2 φ

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms of the labels pass through an insertion at a boundary vertex. -/
theorem boundaryInsert_sandwich (split : Bool) {p q B A : C} (e₁ : p = bif split then B else A)
    (e₂ : q = bif split then A else B) {x x' : C} {m n m' n' : M} (r : (x' ⟶ x) × (x ⟶ x'))
    (r₁ : (m' ⟶ m) × (m ⟶ m')) (r₂ : (n' ⟶ n) × (n ⟶ n')) :
    boundaryInsert k split e₁ e₂ x' m' n' ∘ₗ boundarySandwich k split r r₁ r₂ =
      boundarySandwich k split (bulkMap (𝟙 p) (𝟙 q) r.1, bulkMap (𝟙 p) (𝟙 q) r.2)
          (B ⊴ₗ r₁.1, B ⊴ₗ r₁.2) (A ⊴ₗ r₂.1, A ⊴ₗ r₂.2) ∘ₗ
        boundaryInsert k split e₁ e₂ x m n := by
  cases split <;> refine LinearMap.ext fun φ => ?_
  · exact inAt_naturality e₁ e₂.symm r.1 r₁.1 r₂.2 φ
  · exact outAt_naturality e₁.symm e₂ r₁.1 r.2 r₂.2 φ

/-- Two insertions at a bulk vertex are one insertion of the tensor products of the colours. -/
theorem bulkInsert_bulkInsert (split : Bool) {a b sM q r sR a' b' sM' q' r' sR' : C} (e₁ : a = b)
    (e₂ : q = sM) (e₃ : r = sR) (f₁ : a' = b') (f₂ : q' = sM') (f₃ : r' = sR') (A B D : C) :
    bulkInsert k split e₁ e₂ e₃ (bulkEdge a' sR' A) (bulkEdge b' q' B) (bulkEdge sM' r' D) ∘ₗ
        bulkInsert k split f₁ f₂ f₃ A B D =
      bulkSandwich k split ((bulkComp a a' sR sR' A).hom, (bulkComp a a' sR sR' A).inv)
          ((bulkComp b b' q q' B).hom, (bulkComp b b' q q' B).inv)
          ((bulkComp sM sM' r r' D).hom, (bulkComp sM sM' r r' D).inv) ∘ₗ
        bulkInsert k split (congrArg₂ (· ⊗ ·) e₁ f₁) (congrArg₂ (· ⊗ ·) e₂ f₂)
          (congrArg₂ (· ⊗ ·) e₃ f₃) A B D := by
  cases split <;> refine LinearMap.ext fun φ => ?_
  · exact mergeAt_comp e₁.symm e₂.symm e₃.symm f₁.symm f₂.symm f₃.symm φ
  · exact splitAt_comp e₁ e₂ e₃ f₁ f₂ f₃ φ

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two insertions at a boundary vertex are one insertion of the tensor products of the
colours. -/
theorem boundaryInsert_boundaryInsert (split : Bool) {p q B A p' q' B' A' : C}
    (e₁ : p = bif split then B else A) (e₂ : q = bif split then A else B)
    (f₁ : p' = bif split then B' else A') (f₂ : q' = bif split then A' else B') (x : C)
    (m n : M) :
    boundaryInsert k split e₁ e₂ (bulkEdge p' q' x) (B' ⊙ₗ m) (A' ⊙ₗ n) ∘ₗ
        boundaryInsert k split f₁ f₂ x m n =
      boundarySandwich k split ((bulkComp p p' q q' x).hom, (bulkComp p p' q q' x).inv)
          ((αₗ B B' m).inv, (αₗ B B' m).hom) ((αₗ A A' n).inv, (αₗ A A' n).hom) ∘ₗ
        boundaryInsert k split (B := B ⊗ B') (A := A ⊗ A')
          (by cases split <;> simp_all) (by cases split <;> simp_all) x m n := by
  cases split <;> refine LinearMap.ext fun φ => ?_
  · exact inAt_comp e₁ e₂.symm f₁ f₂.symm φ
  · exact outAt_comp e₁.symm e₂ f₁.symm f₂ φ

section Colour

variable {P : Type*} {s u : P → C} (φ : ∀ p, s p ≅ u p)

/-- The change of the colours on an edge. -/
def colourIso (l r : P) (X : C) : bulkEdge (s l) (s r) X ≅ bulkEdge (u l) (u r) X where
  hom := bulkMap (φ l).hom (φ r).inv (𝟙 X)
  inv := bulkMap (φ l).inv (φ r).hom (𝟙 X)
  hom_inv_id := by simp [bulkMap_comp, bulkMap_id]
  inv_hom_id := by simp [bulkMap_comp, bulkMap_id]

/-- Isomorphic colourings give the same insertion at a bulk vertex. -/
theorem bulkInsert_colour (split : Bool) {pa pb pM pq pr pR : P} (h₁ : pa = pb) (h₂ : pq = pM)
    (h₃ : pr = pR) (A B D : C) :
    bulkInsert k split (congrArg s h₁) (congrArg s h₂) (congrArg s h₃) A B D =
      bulkSandwich k split ((colourIso φ pa pR A).hom, (colourIso φ pa pR A).inv)
          ((colourIso φ pb pq B).hom, (colourIso φ pb pq B).inv)
          ((colourIso φ pM pr D).hom, (colourIso φ pM pr D).inv) ∘ₗ
        bulkInsert k split (congrArg u h₁) (congrArg u h₂) (congrArg u h₃) A B D := by
  subst h₁ h₂ h₃
  cases split
  · refine LinearMap.ext fun (f : B ⊗ D ⟶ A) => ?_
    have h := mergeInsert_naturality (φ := f) (φ' := f) (φ pa).hom (φ pq).inv (φ pq).hom
      (φ pr).inv (𝟙 A) (𝟙 B) (𝟙 D) (by simp)
    change (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom rfl) (𝟙 D)) ≫
        mergeInsert (s pa) (s pq) (s pr) f =
      ((colourIso φ pa pq B).hom ⊗ₘ (colourIso φ pq pr D).hom) ≫
        ((bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom rfl) (𝟙 D)) ≫
          mergeInsert (u pa) (u pq) (u pr) f) ≫ (colourIso φ pa pr A).inv
    simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id] at h ⊢
    simp only [colourIso]
    rw [reassoc_of% h]
    simp [bulkMap_comp, bulkMap_id]
  · refine LinearMap.ext fun (f : A ⟶ B ⊗ D) => ?_
    have h := splitInsert_naturality (φ := f) (φ' := f) (φ pa).hom (φ pq).inv (φ pq).hom
      (φ pr).inv (𝟙 A) (𝟙 B) (𝟙 D) (by simp)
    change splitInsert (s pa) (s pq) (s pr) f ≫
        (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom rfl) (𝟙 D)) =
      (colourIso φ pa pr A).hom ≫ (splitInsert (u pa) (u pq) (u pr) f ≫
        (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom rfl) (𝟙 D))) ≫
          ((colourIso φ pa pq B).inv ⊗ₘ (colourIso φ pq pr D).inv)
    simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id, Iso.inv_hom_id] at h ⊢
    simp only [colourIso]
    rw [← reassoc_of% h]
    simp [bulkMap_comp, bulkMap_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Isomorphic colourings give the same insertion at a boundary vertex. -/
theorem boundaryInsert_colour (split : Bool) {pl pr pB pA : P}
    (h₁ : pl = bif split then pB else pA) (h₂ : pr = bif split then pA else pB) (x : C)
    (m n : M) :
    boundaryInsert k split (B := s pB) (A := s pA) (p := s pl) (q := s pr)
        (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n =
      boundarySandwich k split ((colourIso φ pl pr x).hom, (colourIso φ pl pr x).inv)
          ((φ pB).hom ⊵ₗ m, (φ pB).inv ⊵ₗ m) ((φ pA).hom ⊵ₗ n, (φ pA).inv ⊵ₗ n) ∘ₗ
        boundaryInsert k split (B := u pB) (A := u pA) (p := u pl) (q := u pr)
          (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n := by
  cases split <;> dsimp only [cond_true, cond_false] at h₁ h₂ <;> subst h₁ h₂
  · refine LinearMap.ext fun (f : x ⊙ₗ m ⟶ n) => ?_
    have h := inInsert_naturality (φ := f) (φ' := f) (φ pl).hom (φ pr).inv (φ pr).hom
      (𝟙 x) (𝟙 m) (𝟙 n) (by simp)
    change (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 x) ⊙ₗₘ 𝟙 (s pr ⊙ₗ m)) ≫
        inInsert (s pl) (s pr) f =
      ((colourIso φ pl pr x).hom ⊙ₗₘ (φ pr).hom ⊵ₗ m) ≫
        ((bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 x) ⊙ₗₘ 𝟙 (u pr ⊙ₗ m)) ≫
          inInsert (u pl) (u pr) f) ≫ (φ pl).inv ⊵ₗ n
    simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.id_comp,
      Iso.hom_inv_id, actionHomRight_id] at h ⊢
    simp only [colourIso]
    rw [reassoc_of% h]
    simp
  · refine LinearMap.ext fun (f : m ⟶ x ⊙ₗ n) => ?_
    have h := outInsert_naturality (φ := f) (φ' := f) (φ pl).hom (φ pr).inv (φ pr).hom
      (𝟙 x) (𝟙 m) (𝟙 n) (by simp)
    change outInsert (s pl) (s pr) f ≫
        (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 x) ⊙ₗₘ 𝟙 (s pr ⊙ₗ n)) =
      (φ pl).hom ⊵ₗ m ≫ (outInsert (u pl) (u pr) f ≫
        (bulkMap (eqToHom rfl) (eqToHom rfl) (𝟙 x) ⊙ₗₘ 𝟙 (u pr ⊙ₗ n))) ≫
          ((colourIso φ pl pr x).inv ⊙ₗₘ (φ pr).inv ⊵ₗ n)
    simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.comp_id,
      Iso.inv_hom_id, actionHomRight_id] at h ⊢
    simp only [colourIso]
    rw [← reassoc_of% h, ← actionHom_comp]
    simp [bulkMap_comp, bulkMap_id]

end Colour

section Compose

variable {P : Type*} {s t u : P → C} (φ : ∀ p, s p ⊗ t p ≅ u p)

/-- Two pairs of loops on an edge as one pair. -/
def compColourIso (l r : P) (X : C) :
    bulkEdge (s l) (s r) (bulkEdge (t l) (t r) X) ≅ bulkEdge (u l) (u r) X :=
  bulkComp (s l) (t l) (s r) (t r) X ≪≫ colourIso φ l r X

/-- Two loops beside a boundary edge as one loop. -/
def compBdryIso (p : P) (m : M) : s p ⊙ₗ t p ⊙ₗ m ≅ u p ⊙ₗ m :=
  (αₗ (s p) (t p) m).symm ≪≫
    { hom := (φ p).hom ⊵ₗ m
      inv := (φ p).inv ⊵ₗ m
      hom_inv_id := by rw [← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft]
      inv_hom_id := by rw [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft] }

/-- At a bulk vertex a resolved insertion followed by a second one is a resolved insertion of
the tensor products of the colours. -/
theorem bulkInsert_compose (split : Bool) {pa pb pM pq pr pR : P} (h₁ : pa = pb) (h₂ : pq = pM)
    (h₃ : pr = pR) {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : C}
    (r₀' : (Z₀ ⟶ bulkEdge (s pa) (s pR) Y₀) × (bulkEdge (s pa) (s pR) Y₀ ⟶ Z₀))
    (r₁' : (Z₁ ⟶ bulkEdge (s pb) (s pq) Y₁) × (bulkEdge (s pb) (s pq) Y₁ ⟶ Z₁))
    (r₂' : (Z₂ ⟶ bulkEdge (s pM) (s pr) Y₂) × (bulkEdge (s pM) (s pr) Y₂ ⟶ Z₂))
    (r₀ : (Y₀ ⟶ bulkEdge (t pa) (t pR) X₀) × (bulkEdge (t pa) (t pR) X₀ ⟶ Y₀))
    (r₁ : (Y₁ ⟶ bulkEdge (t pb) (t pq) X₁) × (bulkEdge (t pb) (t pq) X₁ ⟶ Y₁))
    (r₂ : (Y₂ ⟶ bulkEdge (t pM) (t pr) X₂) × (bulkEdge (t pM) (t pr) X₂ ⟶ Y₂)) :
    bulkSandwich k split r₀' r₁' r₂' ∘ₗ
        bulkInsert k split (congrArg s h₁) (congrArg s h₂) (congrArg s h₃) Y₀ Y₁ Y₂ ∘ₗ
          bulkSandwich k split r₀ r₁ r₂ ∘ₗ
            bulkInsert k split (congrArg t h₁) (congrArg t h₂) (congrArg t h₃) X₀ X₁ X₂ =
      bulkSandwich k split
          (r₀'.1 ≫ bulkMap (𝟙 _) (𝟙 _) r₀.1 ≫ (compColourIso φ pa pR X₀).hom,
            ((compColourIso φ pa pR X₀).inv ≫ bulkMap (𝟙 _) (𝟙 _) r₀.2) ≫ r₀'.2)
          (r₁'.1 ≫ bulkMap (𝟙 _) (𝟙 _) r₁.1 ≫ (compColourIso φ pb pq X₁).hom,
            ((compColourIso φ pb pq X₁).inv ≫ bulkMap (𝟙 _) (𝟙 _) r₁.2) ≫ r₁'.2)
          (r₂'.1 ≫ bulkMap (𝟙 _) (𝟙 _) r₂.1 ≫ (compColourIso φ pM pr X₂).hom,
            ((compColourIso φ pM pr X₂).inv ≫ bulkMap (𝟙 _) (𝟙 _) r₂.2) ≫ r₂'.2) ∘ₗ
        bulkInsert k split (congrArg u h₁) (congrArg u h₂) (congrArg u h₃) X₀ X₁ X₂ := by
  rw [← LinearMap.comp_assoc _ (bulkSandwich k split r₀ r₁ r₂), bulkInsert_sandwich,
    LinearMap.comp_assoc, bulkInsert_bulkInsert,
    bulkInsert_colour φ split h₁ h₂ h₃]
  simp only [← LinearMap.comp_assoc, bulkSandwich_comp, pairComp, compColourIso, Iso.trans_hom,
    Iso.trans_inv, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- At a boundary vertex a resolved insertion followed by a second one is a resolved insertion
of the tensor products of the colours. -/
theorem boundaryInsert_compose (split : Bool) {pl pr pB pA : P}
    (h₁ : pl = bif split then pB else pA) (h₂ : pr = bif split then pA else pB) {x y z : C}
    {m n m' n' m'' n'' : M}
    (r' : (z ⟶ bulkEdge (s pl) (s pr) y) × (bulkEdge (s pl) (s pr) y ⟶ z))
    (r₁' : (m'' ⟶ s pB ⊙ₗ m') × (s pB ⊙ₗ m' ⟶ m''))
    (r₂' : (n'' ⟶ s pA ⊙ₗ n') × (s pA ⊙ₗ n' ⟶ n''))
    (r : (y ⟶ bulkEdge (t pl) (t pr) x) × (bulkEdge (t pl) (t pr) x ⟶ y))
    (r₁ : (m' ⟶ t pB ⊙ₗ m) × (t pB ⊙ₗ m ⟶ m'))
    (r₂ : (n' ⟶ t pA ⊙ₗ n) × (t pA ⊙ₗ n ⟶ n')) :
    boundarySandwich k split r' r₁' r₂' ∘ₗ
        boundaryInsert k split (B := s pB) (A := s pA) (p := s pl) (q := s pr)
          (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) y m' n' ∘ₗ
          boundarySandwich k split r r₁ r₂ ∘ₗ
            boundaryInsert k split (B := t pB) (A := t pA) (p := t pl) (q := t pr)
              (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n =
      boundarySandwich k split
          (r'.1 ≫ bulkMap (𝟙 _) (𝟙 _) r.1 ≫ (compColourIso φ pl pr x).hom,
            ((compColourIso φ pl pr x).inv ≫ bulkMap (𝟙 _) (𝟙 _) r.2) ≫ r'.2)
          (r₁'.1 ≫ s pB ⊴ₗ r₁.1 ≫ (compBdryIso φ pB m).hom,
            ((compBdryIso φ pB m).inv ≫ s pB ⊴ₗ r₁.2) ≫ r₁'.2)
          (r₂'.1 ≫ s pA ⊴ₗ r₂.1 ≫ (compBdryIso φ pA n).hom,
            ((compBdryIso φ pA n).inv ≫ s pA ⊴ₗ r₂.2) ≫ r₂'.2) ∘ₗ
        boundaryInsert k split (B := u pB) (A := u pA) (p := u pl) (q := u pr)
          (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n := by
  rw [← LinearMap.comp_assoc _ (boundarySandwich k split r r₁ r₂), boundaryInsert_sandwich,
    LinearMap.comp_assoc, boundaryInsert_boundaryInsert,
    boundaryInsert_colour φ split h₁ h₂]
  simp only [← LinearMap.comp_assoc, boundarySandwich_comp, pairComp, compColourIso, compBdryIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]

end Compose

omit [Preadditive C] [MonoidalPreadditive C] in
omit [PivotalCategoryB C] in
/-- Two pairs of trivial loops along an edge are removed in either way. -/
theorem bulkComp_bulkUnit (X : C) :
    (bulkComp (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) X).hom ≫
        bulkMap (λ_ (𝟙_ C)).hom (λ_ (𝟙_ C)).inv (𝟙 X) ≫ (bulkUnit X).hom =
      (bulkUnit (bulkEdge (𝟙_ C) (𝟙_ C) X)).hom ≫ (bulkUnit X).hom := by
  let :  HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
  let :  HasRightDual (𝟙_ C ⊗ 𝟙_ C) := RightRigidCategory.rightDual _
  have hu : (rightDualUnitIso C).hom = (unitDualIso C).hom := rfl
  have key : (rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv)ᘁ =
      (unitDual C) ◁ (unitDualIso C).hom ≫ (ρ_ (unitDual C)).hom := by
    rw [← cancel_mono (ρ_ (unitDual C)).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, rightDualTensorIso_hom_left_unitality (𝟙_ C), hu,
      ← Category.assoc (((λ_ (𝟙_ C)).inv)ᘁ), ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id_assoc]
  simp only [bulkComp, bulkMap, bulkUnit, bulkEdge, Iso.trans_hom, whiskerLeftIso_hom,
    tensorHom_def, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv)ᘁ) ⊗≫
        X ◁ (unitDualIso C).hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [key]; monoidal

end StringNet
