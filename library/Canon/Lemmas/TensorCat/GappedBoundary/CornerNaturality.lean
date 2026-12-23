/-
Naturality of the insertion of plaquette loops at the vertices of a lattice with a boundary.
-/
import Canon.Lemmas.TensorCat.GappedBoundary.Corner
import Canon.TensorCat.ModuleCategory

/-!
# Naturality of the insertions at the corners of a vertex

The insertions of loops at the four kinds of vertices are natural in the labels of the edges and
dinatural in the colours of the plaquettes; loops coloured by the unit object do nothing; the
insertions are linear in the vertex.

* `TensorCat.GappedBoundary.splitInsert_naturality`, `mergeInsert_naturality`,
  `inInsert_naturality`, `outInsert_naturality`: morphisms of the labels and of the colours pass
  through an insertion; a morphism of the colour between two edges is moved to one of them.
* `TensorCat.GappedBoundary.outInsert_comp`: two insertions at a vertex where the bulk edge
  leaves the boundary are one.
* `TensorCat.GappedBoundary.bulkUnit`: the label of an edge between two plaquettes coloured by
  the unit object, and the insertions there.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat.GappedBoundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pair of strands inserted between the two legs of a vertex. -/
def cornerCup (s b c r : C) {P Q : C} (κ : 𝟙_ C ⟶ P ⊗ Q) :
    s ⊗ ((b ⊗ c) ⊗ r) ⟶ (s ⊗ (b ⊗ P)) ⊗ (Q ⊗ (c ⊗ r)) :=
  (𝟙 s ⊗ₘ ((((ρ_ b).inv ≫ (𝟙 b ⊗ₘ κ) ≫ (α_ b P Q).inv) ⊗ₘ 𝟙 c) ⊗ₘ 𝟙 r)) ≫
    (𝟙 s ⊗ₘ ((α_ (b ⊗ P) Q c).hom ⊗ₘ 𝟙 r)) ≫ (𝟙 s ⊗ₘ (α_ (b ⊗ P) (Q ⊗ c) r).hom) ≫
      (𝟙 s ⊗ₘ (𝟙 (b ⊗ P) ⊗ₘ (α_ Q c r).hom)) ≫ (α_ s (b ⊗ P) (Q ⊗ (c ⊗ r))).inv

/-- A pair of strands between the two legs of a vertex, capped. -/
def cornerCap (s b c r : C) {P Q : C} (κ : P ⊗ Q ⟶ 𝟙_ C) :
    (s ⊗ (b ⊗ P)) ⊗ (Q ⊗ (c ⊗ r)) ⟶ s ⊗ ((b ⊗ c) ⊗ r) :=
  (α_ s (b ⊗ P) (Q ⊗ (c ⊗ r))).hom ≫ (𝟙 s ⊗ₘ (𝟙 (b ⊗ P) ⊗ₘ (α_ Q c r).inv)) ≫
    (𝟙 s ⊗ₘ (α_ (b ⊗ P) (Q ⊗ c) r).inv) ≫ (𝟙 s ⊗ₘ ((α_ (b ⊗ P) Q c).inv ⊗ₘ 𝟙 r)) ≫
      (𝟙 s ⊗ₘ ((((α_ b P Q).hom ≫ (𝟙 b ⊗ₘ κ) ≫ (ρ_ b).hom) ⊗ₘ 𝟙 c) ⊗ₘ 𝟙 r))

/-- A commuting square in the right factor of a tensor product. -/
theorem slideRight {X X' A B A' B' : C} {a : A ⟶ B} {h : B ⟶ B'} {h₀ : A ⟶ A'} {a' : A' ⟶ B'}
    (f : X ⟶ X') (w : a ≫ h = h₀ ≫ a') :
    (𝟙 X ⊗ₘ a) ≫ (f ⊗ₘ h) = (f ⊗ₘ h₀) ≫ (𝟙 X' ⊗ₘ a') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w, Category.id_comp, Category.comp_id]

/-- A commuting square in the left factor of a tensor product. -/
theorem slideLeft {X X' A B A' B' : C} {a : A ⟶ B} {h : B ⟶ B'} {h₀ : A ⟶ A'} {a' : A' ⟶ B'}
    (f : X ⟶ X') (w : a ≫ h = h₀ ≫ a') :
    (a ⊗ₘ 𝟙 X) ≫ (h ⊗ₘ f) = (h₀ ⊗ₘ f) ≫ (a' ⊗ₘ 𝟙 X') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w, Category.id_comp, Category.comp_id]

/-- Morphisms pass through an inserted pair of strands. -/
theorem cornerCup_naturality {s s' b b' c c' r r' P P' Q Q' : C} (f : s ⟶ s') (hb : b ⟶ b')
    (p : P ⟶ P') (q : Q ⟶ Q') (hc : c ⟶ c') (g : r ⟶ r') (κ : 𝟙_ C ⟶ P ⊗ Q) :
    cornerCup s b c r κ ≫ ((f ⊗ₘ (hb ⊗ₘ p)) ⊗ₘ (q ⊗ₘ (hc ⊗ₘ g))) =
      (f ⊗ₘ ((hb ⊗ₘ hc) ⊗ₘ g)) ≫ cornerCup s' b' c' r' (κ ≫ (p ⊗ₘ q)) := by
  have h : ((ρ_ b).inv ≫ (𝟙 b ⊗ₘ κ) ≫ (α_ b P Q).inv) ≫ ((hb ⊗ₘ p) ⊗ₘ q) =
      hb ≫ (ρ_ b').inv ≫ (𝟙 b' ⊗ₘ κ ≫ (p ⊗ₘ q)) ≫ (α_ b' P' Q').inv := by
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality,
      rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, Category.comp_id]
  simp only [cornerCup, Category.assoc]
  rw [← associator_inv_naturality,
    reassoc_of% (slideRight f (slideRight (hb ⊗ₘ p) (associator_naturality q hc g).symm)),
    reassoc_of% (slideRight f (associator_naturality (hb ⊗ₘ p) (q ⊗ₘ hc) g).symm),
    reassoc_of% (slideRight f (slideLeft g (associator_naturality (hb ⊗ₘ p) q hc).symm)),
    reassoc_of% (slideRight f (slideLeft g (slideLeft hc h)))]

/-- Morphisms pass through a capped pair of strands. -/
theorem cornerCap_naturality {s s' b b' c c' r r' P P' Q Q' : C} (f : s ⟶ s') (hb : b ⟶ b')
    (p : P ⟶ P') (q : Q ⟶ Q') (hc : c ⟶ c') (g : r ⟶ r') (κ : P' ⊗ Q' ⟶ 𝟙_ C) :
    ((f ⊗ₘ (hb ⊗ₘ p)) ⊗ₘ (q ⊗ₘ (hc ⊗ₘ g))) ≫ cornerCap s' b' c' r' κ =
      cornerCap s b c r ((p ⊗ₘ q) ≫ κ) ≫ (f ⊗ₘ ((hb ⊗ₘ hc) ⊗ₘ g)) := by
  have h : ((α_ b P Q).hom ≫ (𝟙 b ⊗ₘ (p ⊗ₘ q) ≫ κ) ≫ (ρ_ b).hom) ≫ hb =
      ((hb ⊗ₘ p) ⊗ₘ q) ≫ (α_ b' P' Q').hom ≫ (𝟙 b' ⊗ₘ κ) ≫ (ρ_ b').hom := by
    rw [associator_naturality_assoc, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, Category.comp_id]
  simp only [cornerCap, Category.assoc]
  rw [associator_naturality_assoc,
    ← reassoc_of% (slideRight f (slideRight (hb ⊗ₘ p) (associator_inv_naturality q hc g).symm)),
    ← reassoc_of% (slideRight f (associator_inv_naturality (hb ⊗ₘ p) (q ⊗ₘ hc) g).symm),
    ← reassoc_of% (slideRight f (slideLeft g (associator_inv_naturality (hb ⊗ₘ p) q hc).symm)),
    ← slideRight f (slideLeft g (slideLeft hc h))]

variable [RightRigidCategory C]

/-- Maps of labels compose. -/
theorem bulkMap_comp {s s' s'' t t' t'' X X' X'' : C} (f : s ⟶ s') (f' : s' ⟶ s'') (g : t' ⟶ t)
    (g' : t'' ⟶ t') (h : X ⟶ X') (h' : X' ⟶ X'') :
    bulkMap f g h ≫ bulkMap f' g' h' = bulkMap (f ≫ f') (g' ≫ g) (h ≫ h') := by
  simp only [bulkMap, bulkEdge, tensorHom_comp_tensorHom, comp_rightAdjointMate]

/-- The identity of a label. -/
theorem bulkMap_id (s t X : C) : bulkMap (𝟙 s) (𝟙 t) (𝟙 X) = 𝟙 (bulkEdge s t X) := by
  simp [bulkMap, bulkEdge]

/-- The cap of a colour is dinatural in the colour. -/
theorem tensorHom_comp_evaluation {X X' Y : C} (h : X' ⟶ X) (k : Y ⟶ X') :
    ((hᘁ : (Xᘁ : C) ⟶ (X'ᘁ : C)) ⊗ₘ k) ≫ ε_ X' (X'ᘁ : C) =
      (𝟙 (Xᘁ : C) ⊗ₘ (k ≫ h)) ≫ ε_ X (Xᘁ : C) := by
  rw [id_tensorHom, whiskerLeft_comp, Category.assoc, ← rightAdjointMate_comp_evaluation,
    tensorHom_def', Category.assoc]

variable [PivotalCategoryB C]

/-- The cup of a colour is dinatural in the colour. -/
theorem pivotalCoevaluation_comp_tensorHom {X X' Y : C} (h : X' ⟶ X) (k : X ⟶ Y) :
    pivotalCoevaluation X ≫ ((hᘁ : (Xᘁ : C) ⟶ (X'ᘁ : C)) ⊗ₘ k) =
      pivotalCoevaluation X' ≫ (𝟙 (X'ᘁ : C) ⊗ₘ (h ≫ k)) := by
  rw [id_tensorHom, whiskerLeft_comp, tensorHom_def, ← Category.assoc,
    pivotalCoevaluation_dinatural, Category.assoc]

/-- The insertion at a splitting vertex as a cup between its legs. -/
theorem splitInsert_eq (sL sM sR : C) {a b c : C} (φ : a ⟶ b ⊗ c) :
    splitInsert sL sM sR φ =
      (𝟙 sL ⊗ₘ (φ ⊗ₘ 𝟙 (sRᘁ : C))) ≫ cornerCup sL b c _ (pivotalCoevaluation sM) := by
  dsimp only [splitInsert, cornerCup, bulkEdge]
  simp only [id_tensorHom, tensorHom_id]
  monoidal

omit [PivotalCategoryB C] in
/-- The insertion at a merging vertex as a cap between its legs. -/
theorem mergeInsert_eq (sL sM sR : C) {a b c : C} (φ : b ⊗ c ⟶ a) :
    mergeInsert sL sM sR φ =
      cornerCap sL b c _ (ε_ sM (sMᘁ : C)) ≫ (𝟙 sL ⊗ₘ (φ ⊗ₘ 𝟙 (sRᘁ : C))) := by
  dsimp only [mergeInsert, cornerCap, bulkEdge]
  simp only [id_tensorHom, tensorHom_id]
  monoidal

/-- **Naturality of the insertion at a splitting vertex**, in the labels and in the colours: a
morphism of the middle colour on the left leg is moved to the right leg. -/
theorem splitInsert_naturality {sL sL' sM sM' sM'' sR sR' a a' b b' c c' : C}
    {φ : a ⟶ b ⊗ c} {φ' : a' ⟶ b' ⊗ c'} (fL : sL ⟶ sL') (h : sM' ⟶ sM) (k : sM ⟶ sM'')
    (gR : sR' ⟶ sR) (ha : a ⟶ a') (hb : b ⟶ b') (hc : c ⟶ c')
    (w : φ ≫ (hb ⊗ₘ hc) = ha ≫ φ') :
    splitInsert sL sM sR φ ≫ (bulkMap fL h hb ⊗ₘ bulkMap k gR hc) =
      bulkMap fL gR ha ≫ splitInsert sL' sM' sR' φ' ≫
        (𝟙 (bulkEdge sL' sM' b') ⊗ₘ bulkMap (h ≫ k) (𝟙 sR') (𝟙 c')) := by
  have e : 𝟙 (bulkEdge sL' sM' b') = 𝟙 sL' ⊗ₘ (𝟙 b' ⊗ₘ 𝟙 (sM'ᘁ : C)) := by simp [bulkEdge]
  rw [splitInsert_eq, splitInsert_eq, e]
  simp only [bulkMap, rightAdjointMate_id, Category.assoc, cornerCup_naturality,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, pivotalCoevaluation_comp_tensorHom,
    Category.id_comp, Category.comp_id, w]
  simp only [id_tensorHom_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- **Naturality of the insertion at a merging vertex**, in the labels and in the colours: a
morphism of the middle colour on the left leg is moved to the right leg. -/
theorem mergeInsert_naturality {sL sL' sM sM' sM'' sR sR' a a' b b' c c' : C}
    {φ : b ⊗ c ⟶ a} {φ' : b' ⊗ c' ⟶ a'} (fL : sL ⟶ sL') (h : sM' ⟶ sM) (k : sM'' ⟶ sM')
    (gR : sR' ⟶ sR) (ha : a ⟶ a') (hb : b ⟶ b') (hc : c ⟶ c')
    (w : (hb ⊗ₘ hc) ≫ φ' = φ ≫ ha) :
    (bulkMap fL h hb ⊗ₘ bulkMap k gR hc) ≫ mergeInsert sL' sM' sR' φ' =
      (𝟙 (bulkEdge sL sM b) ⊗ₘ bulkMap (k ≫ h) (𝟙 sR) (𝟙 c)) ≫ mergeInsert sL sM sR φ ≫
        bulkMap fL gR ha := by
  have e : 𝟙 (bulkEdge sL sM b) = 𝟙 sL ⊗ₘ (𝟙 b ⊗ₘ 𝟙 (sMᘁ : C)) := by simp [bulkEdge]
  rw [mergeInsert_eq, mergeInsert_eq, e, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  simp only [bulkMap, rightAdjointMate_id, cornerCap_naturality, tensorHom_comp_evaluation,
    Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, w]
  simp only [id_tensorHom_id, Category.id_comp]

omit [PivotalCategoryB C] in
/-- The cap at a boundary vertex is dinatural. -/
theorem capAt_naturality {A A' B B' B'' x x' : C} (f : A ⟶ A') (h : B' ⟶ B) (k : B'' ⟶ B')
    (hx : x ⟶ x') :
    (bulkMap f h hx ⊗ₘ k) ≫ capAt A' B' x' =
      bulkEdge A B x ◁ (k ≫ h) ≫ capAt A B x ≫ (f ⊗ₘ hx) := by
  have hc : ∀ (A B x : C), capAt A B x = (α_ A (x ⊗ (Bᘁ : C)) B).hom ≫
      (𝟙 A ⊗ₘ (α_ x (Bᘁ : C) B).hom) ≫ (𝟙 A ⊗ₘ (𝟙 x ⊗ₘ ε_ B (Bᘁ : C))) ≫
        (𝟙 A ⊗ₘ (ρ_ x).hom) := fun A B x => by
    dsimp only [capAt, bulkEdge]
    simp only [id_tensorHom]
    monoidal
  have e : bulkEdge A B x ◁ (k ≫ h) = (𝟙 A ⊗ₘ (𝟙 x ⊗ₘ 𝟙 (Bᘁ : C))) ⊗ₘ (k ≫ h) := by
    simp [bulkEdge]
  have hr : (hx ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ x').hom = (ρ_ x).hom ≫ hx := by
    rw [tensorHom_id, rightUnitor_naturality]
  rw [hc, hc, e]
  simp only [bulkMap, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_evaluation, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [← hr]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- The cup at a boundary vertex is dinatural. -/
theorem cupAt_naturality {A A' A'' B B' x x' : C} (f : B ⟶ B') (h : A' ⟶ A) (k : A ⟶ A'')
    (hx : x ⟶ x') :
    cupAt B A x ≫ (bulkMap f h hx ⊗ₘ k) =
      (f ⊗ₘ hx) ≫ cupAt B' A' x' ≫ bulkEdge B' A' x' ◁ (h ≫ k) := by
  have hc : ∀ (B A x : C), cupAt B A x = (𝟙 B ⊗ₘ (ρ_ x).inv) ≫
      (𝟙 B ⊗ₘ (𝟙 x ⊗ₘ pivotalCoevaluation A)) ≫ (𝟙 B ⊗ₘ (α_ x (Aᘁ : C) A).inv) ≫
        (α_ B (x ⊗ (Aᘁ : C)) A).inv := fun B A x => by
    dsimp only [cupAt, bulkEdge]
    simp only [id_tensorHom]
    monoidal
  have e : bulkEdge B' A' x' ◁ (h ≫ k) = (𝟙 B' ⊗ₘ (𝟙 x' ⊗ₘ 𝟙 (A'ᘁ : C))) ⊗ₘ (h ≫ k) := by
    simp [bulkEdge]
  have hr : (ρ_ x).inv ≫ (hx ⊗ₘ 𝟙 (𝟙_ C)) = hx ≫ (ρ_ x').inv := by
    rw [tensorHom_id, rightUnitor_inv_naturality]
  rw [hc, hc, e]
  simp only [bulkMap, Category.assoc, ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
    pivotalCoevaluation_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← reassoc_of% hr]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

omit [PivotalCategoryB C] in
/-- **Naturality of the insertion at a boundary vertex where the bulk edge enters.** -/
theorem inInsert_naturality {A A' B B' B'' x x' : C} {m m' n n' : M} {φ : x ⊙ₗ m ⟶ n}
    {φ' : x' ⊙ₗ m' ⟶ n'} (f : A ⟶ A') (h : B' ⟶ B) (k : B'' ⟶ B') (hx : x ⟶ x') (hm : m ⟶ m')
    (hn : n ⟶ n') (w : (hx ⊙ₗₘ hm) ≫ φ' = φ ≫ hn) :
    (bulkMap f h hx ⊙ₗₘ (k ⊙ₗₘ hm)) ≫ inInsert A' B' φ' =
      bulkEdge A B x ⊴ₗ ((k ≫ h) ⊵ₗ m) ≫ inInsert A B φ ≫ (f ⊙ₗₘ hn) := by
  simp only [inInsert, Category.assoc, ← id_actionHom, ← actionHom_id]
  have key : (bulkEdge A B x ◁ (k ≫ h) ≫ capAt A B x ≫ (f ⊗ₘ hx)) ⊙ₗₘ hm =
      ((bulkEdge A B x ◁ (k ≫ h) ≫ capAt A B x) ⊙ₗₘ 𝟙 m) ≫ ((f ⊗ₘ hx) ⊙ₗₘ hm) := by
    rw [← actionHom_comp, Category.id_comp, Category.assoc]
  rw [reassoc_of% actionAssocIso_inv_naturality, reassoc_of% actionAssocIso_inv_naturality,
    ← actionHom_comp_assoc, ← actionHom_comp_assoc, capAt_naturality, id_tensorHom]
  simp only [Category.comp_id]
  rw [key, Category.assoc, reassoc_of% actionAssocIso_hom_naturality, ← actionHom_comp,
    ← actionHom_comp, w, Category.id_comp, Category.comp_id]

/-- **Naturality of the insertion at a boundary vertex where the bulk edge leaves.** -/
theorem outInsert_naturality {A A' A'' B B' x x' : C} {m m' n n' : M} {φ : m ⟶ x ⊙ₗ n}
    {φ' : m' ⟶ x' ⊙ₗ n'} (f : B ⟶ B') (h : A' ⟶ A) (k : A ⟶ A'') (hx : x ⟶ x') (hm : m ⟶ m')
    (hn : n ⟶ n') (w : φ ≫ (hx ⊙ₗₘ hn) = hm ≫ φ') :
    outInsert B A φ ≫ (bulkMap f h hx ⊙ₗₘ (k ⊙ₗₘ hn)) =
      (f ⊙ₗₘ hm) ≫ outInsert B' A' φ' ≫ bulkEdge B' A' x' ⊴ₗ ((h ≫ k) ⊵ₗ n') := by
  simp only [outInsert, Category.assoc, ← id_actionHom, ← actionHom_id]
  have key : ((f ⊗ₘ hx) ≫ cupAt B' A' x' ≫ bulkEdge B' A' x' ◁ (h ≫ k)) ⊙ₗₘ hn =
      ((f ⊗ₘ hx) ⊙ₗₘ hn) ≫ ((cupAt B' A' x' ≫ bulkEdge B' A' x' ◁ (h ≫ k)) ⊙ₗₘ 𝟙 n') := by
    rw [← actionHom_comp, Category.comp_id]
  rw [← actionAssocIso_hom_naturality, ← actionAssocIso_hom_naturality, ← actionHom_comp_assoc,
    ← actionHom_comp_assoc, cupAt_naturality, id_tensorHom]
  simp only [Category.comp_id, Category.id_comp]
  rw [key, Category.assoc, ← reassoc_of% actionAssocIso_inv_naturality, ← actionHom_comp_assoc,
    ← actionHom_comp_assoc, w, Category.id_comp, Category.comp_id]

/-- Two cups are one cup. -/
theorem cupAt_comp (B A B' A' x : C) :
    (α_ B B' x).hom ≫ B ◁ cupAt B' A' x ≫ (α_ B (bulkEdge B' A' x) A').inv ≫
        cupAt B A (bulkEdge B' A' x) ▷ A' ≫
          (α_ (bulkEdge B A (bulkEdge B' A' x)) A A').hom ≫
            (bulkComp B B' A A' x).hom ▷ (A ⊗ A') =
      cupAt (B ⊗ B') (A ⊗ A') x := by
  have hn : pivotalCoevaluation (A ⊗ A') = nestCorner (pivotalCoevaluation A')
      (pivotalCoevaluation A) ≫ (rightDualTensorIso A A').inv ▷ (A ⊗ A') := by
    rw [← pivotalCoevaluation_comp_rightDualTensorIso, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  dsimp only [cupAt, bulkComp, bulkEdge]
  rw [hn]
  dsimp only [nestCorner, insertCorner]
  monoidal

/-- Two insertions at a boundary vertex where the bulk edge leaves are one. -/
theorem outInsert_comp (B A B' A' : C) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    outInsert B A (outInsert B' A' φ) ≫ (bulkComp B B' A A' x).hom ⊵ₗ (A ⊙ₗ A' ⊙ₗ n) ≫
        _ ⊴ₗ (αₗ A A' n).inv =
      (αₗ B B' m).inv ≫ outInsert (B ⊗ B') (A ⊗ A') φ := by
  dsimp only [outInsert]
  rw [← cupAt_comp B A B' A' x]
  conv_lhs => rw [← action_exchange, actionHomLeft_action (bulkComp B B' A A' x).hom]
  generalize (bulkComp B B' A A' x).hom ▷ (A ⊗ A') = Y
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    associator_hom_actionHomLeft, associator_inv_actionHomLeft, tensor_actionHomRight B B',
    actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]

section Unit

/-- An edge between plaquettes coloured by the unit object keeps its label. -/
def bulkUnit (X : C) : bulkEdge (𝟙_ C) (𝟙_ C) X ≅ X :=
  λ_ _ ≪≫ whiskerLeftIso X (unitDualIso C) ≪≫ ρ_ X

/-- Loops coloured by the unit object do nothing at a splitting vertex. -/
theorem splitInsert_unit {a b c : C} (φ : a ⟶ b ⊗ c) :
    splitInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ ≫ ((bulkUnit b).hom ⊗ₘ (bulkUnit c).hom) =
      (bulkUnit a).hom ≫ φ := by
  have hc : pivotalCoevaluation (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C := by
    rw [← pivotalCoevaluation_unit, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  dsimp only [splitInsert, bulkEdge]
  rw [hc, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ φ ▷ (unitDual C) ⊗≫ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ c ▷
        (unitDual C) ⊗≫ b ◁ c ◁ (unitDualIso C).hom ⊗≫ 𝟙 _ := by
      simp only [bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ (φ ▷ (unitDual C) ≫ (b ⊗ c) ◁ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
      monoidal

omit [PivotalCategoryB C] in
/-- Loops coloured by the unit object do nothing at a merging vertex. -/
theorem mergeInsert_unit {a b c : C} (φ : b ⊗ c ⟶ a) :
    mergeInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ ≫ (bulkUnit a).hom =
      ((bulkUnit b).hom ⊗ₘ (bulkUnit c).hom) ≫ φ := by
  dsimp only [mergeInsert, bulkEdge]
  rw [← unitDualIso_hom_whiskerRight_comp, tensorHom_def]
  simp only [bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ b ◁ (unitDualIso C).hom ▷ (c ⊗ unitDual C) ⊗≫
        ((φ ▷ unitDual C) ≫ a ◁ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [PivotalCategoryB C] in
/-- A cap coloured by the unit object. -/
theorem capAt_unit (x : C) :
    capAt (𝟙_ C) (𝟙_ C) x ≫ (λ_ x).hom =
      (ρ_ (bulkEdge (𝟙_ C) (𝟙_ C) x)).hom ≫ (bulkUnit x).hom := by
  dsimp only [capAt, bulkEdge]
  rw [← unitDualIso_hom_whiskerRight_comp]
  simp only [bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
  monoidal

/-- A cup coloured by the unit object. -/
theorem cupAt_unit (x : C) :
    cupAt (𝟙_ C) (𝟙_ C) x ≫ (ρ_ (bulkEdge (𝟙_ C) (𝟙_ C) x)).hom ≫ (bulkUnit x).hom =
      (λ_ x).hom := by
  have hc : pivotalCoevaluation (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C := by
    rw [← pivotalCoevaluation_unit, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  simp only [cupAt, bulkEdge, bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
  rw [hc]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [PivotalCategoryB C] in
/-- Loops coloured by the unit object do nothing where a bulk edge enters. -/
theorem inInsert_unit {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    inInsert (𝟙_ C) (𝟙_ C) φ ≫ (λₗ n).hom =
      (bulkUnit x).hom ⊵ₗ (𝟙_ C ⊙ₗ m) ≫ x ⊴ₗ (λₗ m).hom ≫ φ := by
  have h := congrArg (· ⊵ₗ m) (capAt_unit x)
  simp only [comp_actionHomLeft, leftUnitor_actionHom] at h
  simp only [inInsert, Category.assoc, ← actionUnitIso_hom_naturality, ← action_exchange_assoc]
  rw [reassoc_of% h, rightUnitor_actionHom]
  simp

/-- Loops coloured by the unit object do nothing where a bulk edge leaves. -/
theorem outInsert_unit {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    outInsert (𝟙_ C) (𝟙_ C) φ ≫ (bulkUnit x).hom ⊵ₗ (𝟙_ C ⊙ₗ n) ≫ x ⊴ₗ (λₗ n).hom =
      (λₗ m).hom ≫ φ := by
  have h := congrArg (· ⊵ₗ n) (cupAt_unit x)
  simp only [comp_actionHomLeft, leftUnitor_actionHom, rightUnitor_actionHom, Category.assoc] at h
  simp only [outInsert, Category.assoc, ← action_exchange]
  rw [h]
  rw [Iso.inv_hom_id_assoc, ← actionUnitIso_hom_naturality]

end Unit

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The insertion at a splitting vertex is additive. -/
theorem splitInsert_add (sL sM sR : C) {a b c : C} (φ φ' : a ⟶ b ⊗ c) :
    splitInsert sL sM sR (φ + φ') = splitInsert sL sM sR φ + splitInsert sL sM sR φ' := by
  simp [splitInsert_eq, MonoidalPreadditive.tensor_add,
    Preadditive.add_comp]

/-- The insertion at a splitting vertex is linear. -/
theorem splitInsert_smul (sL sM sR : C) {a b c : C} (r : k) (φ : a ⟶ b ⊗ c) :
    splitInsert sL sM sR (r • φ) = r • splitInsert sL sM sR φ := by
  simp [splitInsert_eq, tensorHom_def]

omit [PivotalCategoryB C] in
/-- The insertion at a merging vertex is additive. -/
theorem mergeInsert_add (sL sM sR : C) {a b c : C} (φ φ' : b ⊗ c ⟶ a) :
    mergeInsert sL sM sR (φ + φ') = mergeInsert sL sM sR φ + mergeInsert sL sM sR φ' := by
  simp [mergeInsert_eq, MonoidalPreadditive.tensor_add,
    Preadditive.comp_add]

omit [PivotalCategoryB C] in
/-- The insertion at a merging vertex is linear. -/
theorem mergeInsert_smul (sL sM sR : C) {a b c : C} (r : k) (φ : b ⊗ c ⟶ a) :
    mergeInsert sL sM sR (r • φ) = r • mergeInsert sL sM sR φ := by
  simp [mergeInsert_eq, tensorHom_def]

variable [Preadditive M] [Linear k M] [ActionLinear k C M]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The insertion where a bulk edge enters is additive. -/
theorem inInsert_add (A B : C) {x : C} {m n : M} (φ φ' : x ⊙ₗ m ⟶ n) :
    inInsert A B (φ + φ') = inInsert A B φ + inInsert A B φ' := by
  simp [inInsert, ActionLinear.actionHomRight_add (k := k)]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The insertion where a bulk edge enters is linear. -/
theorem inInsert_smul (A B : C) {x : C} {m n : M} (r : k) (φ : x ⊙ₗ m ⟶ n) :
    inInsert A B (r • φ) = r • inInsert A B φ := by
  simp [inInsert, ActionLinear.actionHomRight_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The insertion where a bulk edge leaves is additive. -/
theorem outInsert_add (B A : C) {x : C} {m n : M} (φ φ' : m ⟶ x ⊙ₗ n) :
    outInsert B A (φ + φ') = outInsert B A φ + outInsert B A φ' := by
  simp [outInsert, ActionLinear.actionHomRight_add (k := k)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The insertion where a bulk edge leaves is linear. -/
theorem outInsert_smul (B A : C) {x : C} {m n : M} (r : k) (φ : m ⟶ x ⊙ₗ n) :
    outInsert B A (r • φ) = r • outInsert B A φ := by
  simp [outInsert, ActionLinear.actionHomRight_smul]

end Linear

end TensorCat.GappedBoundary
