import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.Monoidal.ClosedComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClassCategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.NestReading

/-!
# Closed sentences are powers of the circle

An interpretation of a computad in a symmetric monoidal bicategory whose generating 1-morphisms are
two elbows satisfying the zigzag equations up to isomorphism takes every sentence, read between
right-nested products, to a composite of exchanges and elbows in the category of isomorphism
classes. In particular every closed sentence names a power of the circle up to isomorphism.

## Main definitions

* `SymmetricMonoidalComputad.chart`: a word beside a nested product is the nested product.
* `SymmetricMonoidalComputad.endoPow`: powers of an endomorphism of the unit.

## Main results

* `SymmetricMonoidalComputad.exists_iso_endoPow`: closed sentences are powers of the circle.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory MonoidalCategory MonoidalElbows ClassCategory
open SymmetricMonoidalBicategoryData (tensorObj unit braiding zigzagFst zigzagSnd zigzagFlip)

universe w v u o

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two tensored morphisms act in turn on charts of their factors. -/
theorem tensor_conj {U U' V V' W N N' M M' : C} (f : U ⟶ U') (g : V ⟶ V') (i : V ⊗ W ≅ N)
    (i' : V' ⊗ W ≅ N') (j : U ⊗ N ≅ M) (j' : U' ⊗ N' ≅ M') :
    ((α_ U V W) ≪≫ whiskerLeftIso U i ≪≫ j).inv ≫ (f ⊗ₘ g) ▷ W ≫
        ((α_ U' V' W) ≪≫ whiskerLeftIso U' i' ≪≫ j').hom =
      j.inv ≫ U ◁ (i.inv ≫ g ▷ W ≫ i'.hom) ≫ f ▷ N' ≫ j'.hom := by
  simp [tensorHom_def', comp_whiskerRight, whisker_assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]

/-- The braiding of a product on the left acts in turn on its factors. -/
theorem braiding_conj_left [SymmetricCategory C] {U₁ U₂ V W N₂ N₁₂ M₁ M₂ P Q R : C}
    (i₂ : U₂ ⊗ W ≅ N₂) (k : V ⊗ W ≅ M₁) (i₁ : U₂ ⊗ M₁ ≅ P) (k₂ : V ⊗ N₂ ≅ M₂)
    (j : U₁ ⊗ P ≅ N₁₂) (j₂ : U₁ ⊗ M₂ ≅ Q) (i₃ : U₁ ⊗ N₂ ≅ R) {S : C} (k₃ : V ⊗ R ≅ S) :
    ((α_ (U₁ ⊗ U₂) V W) ≪≫ whiskerLeftIso _ k ≪≫ (α_ U₁ U₂ M₁) ≪≫ whiskerLeftIso U₁ i₁ ≪≫
          j).inv ≫ (β_ (U₁ ⊗ U₂) V).hom ▷ W ≫
        ((α_ V (U₁ ⊗ U₂) W) ≪≫
          whiskerLeftIso V ((α_ U₁ U₂ W) ≪≫ whiskerLeftIso U₁ i₂ ≪≫ i₃) ≪≫ k₃).hom =
      (j.inv ≫ U₁ ◁ (((α_ U₂ V W) ≪≫ whiskerLeftIso U₂ k ≪≫ i₁).inv ≫ (β_ U₂ V).hom ▷ W ≫
          ((α_ V U₂ W) ≪≫ whiskerLeftIso V i₂ ≪≫ k₂).hom) ≫ j₂.hom) ≫
        ((α_ U₁ V N₂) ≪≫ whiskerLeftIso U₁ k₂ ≪≫ j₂).inv ≫ (β_ U₁ V).hom ▷ N₂ ≫
          ((α_ V U₁ N₂) ≪≫ whiskerLeftIso V i₃ ≪≫ k₃).hom := by
  simp only [BraidedCategory.braiding_tensor_left_hom, Iso.trans_inv, Iso.trans_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [associator_inv_naturality_right_assoc U₁ V i₂.hom,
    whisker_exchange_assoc (β_ U₁ V).hom i₂.hom, associator_naturality_right_assoc]
  monoidal

/-- The braiding of a product on the right acts in turn on its factors. -/
theorem braiding_conj_right [SymmetricCategory C] {U V₁ V₂ W N N₂ M M₂ P Q R S : C}
    (k : V₂ ⊗ W ≅ N₂) (k₁ : V₁ ⊗ N₂ ≅ M) (j : U ⊗ M ≅ P) (i : U ⊗ N₂ ≅ R) (q : V₁ ⊗ R ≅ Q)
    (i₀ : U ⊗ W ≅ N) (k' : V₂ ⊗ N ≅ M₂) (q' : V₁ ⊗ M₂ ≅ S) :
    ((α_ U (V₁ ⊗ V₂) W) ≪≫ whiskerLeftIso U ((α_ V₁ V₂ W) ≪≫ whiskerLeftIso V₁ k ≪≫ k₁) ≪≫
          j).inv ≫ (β_ U (V₁ ⊗ V₂)).hom ▷ W ≫
        ((α_ (V₁ ⊗ V₂) U W) ≪≫ whiskerLeftIso _ i₀ ≪≫ (α_ V₁ V₂ N) ≪≫ whiskerLeftIso V₁ k' ≪≫
          q').hom =
      (((α_ U V₁ N₂) ≪≫ whiskerLeftIso U k₁ ≪≫ j).inv ≫ (β_ U V₁).hom ▷ N₂ ≫
          ((α_ V₁ U N₂) ≪≫ whiskerLeftIso V₁ i ≪≫ q).hom) ≫
        q.inv ≫ V₁ ◁ (((α_ U V₂ W) ≪≫ whiskerLeftIso U k ≪≫ i).inv ≫ (β_ U V₂).hom ▷ W ≫
          ((α_ V₂ U W) ≪≫ whiskerLeftIso V₂ i₀ ≪≫ k').hom) ≫ q'.hom := by
  simp only [BraidedCategory.braiding_tensor_right_hom, Iso.trans_inv, Iso.trans_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  monoidal

/-- Rebracketing is the identity on charts. -/
theorem associator_conj {U V W N P Q R : C} (i : W ⊗ N ≅ P) (j : V ⊗ P ≅ Q) (k : U ⊗ Q ≅ R) :
    ((α_ (U ⊗ V) W N) ≪≫ whiskerLeftIso _ i ≪≫ (α_ U V P) ≪≫ whiskerLeftIso U j ≪≫ k).inv ≫
        (α_ U V W).hom ▷ N ≫
          ((α_ U (V ⊗ W) N) ≪≫
            whiskerLeftIso U ((α_ V W N) ≪≫ whiskerLeftIso V i ≪≫ j) ≪≫ k).hom = 𝟙 R ∧
      ((α_ U (V ⊗ W) N) ≪≫
            whiskerLeftIso U ((α_ V W N) ≪≫ whiskerLeftIso V i ≪≫ j) ≪≫ k).inv ≫
        (α_ U V W).inv ▷ N ≫
          ((α_ (U ⊗ V) W N) ≪≫ whiskerLeftIso _ i ≪≫ (α_ U V P) ≪≫ whiskerLeftIso U j ≪≫
            k).hom = 𝟙 R := by
  constructor <;> simp

/-- A unit first factor is the identity on charts. -/
theorem leftUnitor_conj {U N R : C} (i : U ⊗ N ≅ R) :
    ((α_ (𝟙_ C) U N) ≪≫ whiskerLeftIso _ i ≪≫ λ_ R).inv ≫ (λ_ U).hom ▷ N ≫ i.hom = 𝟙 R ∧
      i.inv ≫ (λ_ U).inv ▷ N ≫ ((α_ (𝟙_ C) U N) ≪≫ whiskerLeftIso _ i ≪≫ λ_ R).hom = 𝟙 R := by
  constructor <;> simp

/-- A unit last factor is the identity on charts. -/
theorem rightUnitor_conj {U N R : C} (i : U ⊗ N ≅ R) :
    ((α_ U (𝟙_ C) N) ≪≫ whiskerLeftIso U (λ_ N) ≪≫ i).inv ≫ (ρ_ U).hom ▷ N ≫ i.hom = 𝟙 R ∧
      i.inv ≫ (ρ_ U).inv ▷ N ≫ ((α_ U (𝟙_ C) N) ≪≫ whiskerLeftIso U (λ_ N) ≪≫ i).hom = 𝟙 R := by
  constructor <;> simp

/-- The braiding past a unit last factor is the identity on charts. -/
theorem braiding_unit_conj [SymmetricCategory C] {U N R : C} (i : U ⊗ N ≅ R) :
    ((α_ U (𝟙_ C) N) ≪≫ whiskerLeftIso U (λ_ N) ≪≫ i).inv ≫ (β_ U (𝟙_ C)).hom ▷ N ≫
        ((α_ (𝟙_ C) U N) ≪≫ whiskerLeftIso _ i ≪≫ λ_ R).hom = 𝟙 R ∧
      ((α_ (𝟙_ C) U N) ≪≫ whiskerLeftIso _ i ≪≫ λ_ R).inv ≫ (β_ (𝟙_ C) U).hom ▷ N ≫
        ((α_ U (𝟙_ C) N) ≪≫ whiskerLeftIso U (λ_ N) ≪≫ i).hom = 𝟙 R := by
  constructor <;> simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- An endomorphism of the unit is itself on the empty chart. -/
theorem unit_conj (f : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = f := by
  monoidal

end Algebra

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {O : Type o}
  (obj : O → B)

/-- The values of the letters in the category of classes. -/
abbrev letterClass (x : O) : ClassCategory B := ⟨obj x⟩

/-- A word beside a nested product is the nested product of its letters before the others. -/
def chart : ∀ (w : Word O) (L : List O),
    (⟨w.eval obj⟩ : ClassCategory B) ⊗ nest (letterClass obj) L ≅
      nest (letterClass obj) (w.flatten L)
  | .unit, L => λ_ (nest (letterClass obj) L)
  | .of _, _ => Iso.refl _
  | .tensor u v, L => (α_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩ _) ≪≫
      whiskerLeftIso _ (chart v L) ≪≫ chart u (v.flatten L)

variable {a b : O}
  (e : letterClass obj a ⊗ letterClass obj b ⟶ 𝟙_ (ClassCategory B))
  (c : 𝟙_ (ClassCategory B) ⟶ letterClass obj a ⊗ letterClass obj b)

/-- A morphism between words, read between nested products, is a composite of elbows and
exchanges. -/
def IsLayered {v w : Word O} (f : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨w.eval obj⟩) : Prop :=
  ∀ L, IsComposite (letterClass obj) e c
    ((chart obj v L).inv ≫ f ▷ nest (letterClass obj) L ≫ (chart obj w L).hom)

variable {obj e c}

/-- An identity is layered. -/
theorem isLayered_id (v : Word O) : IsLayered obj e c (v := v) (w := v) (𝟙 _) := fun L => by
  simpa using IsComposite.exchange (IsExchange.id (obj := letterClass obj) (v.flatten L))

/-- A composite is layered. -/
theorem IsLayered.comp {u v w : Word O} {f : (⟨u.eval obj⟩ : ClassCategory B) ⟶ ⟨v.eval obj⟩}
    {g : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨w.eval obj⟩} (hf : IsLayered obj e c f)
    (hg : IsLayered obj e c g) : IsLayered obj e c (f ≫ g) := fun L => by
  simpa using (hf L).comp (hg L)

/-- A composite may be moved behind a word. -/
theorem isComposite_conj_word (u : Word O) {L L' : List O}
    {p : nest (letterClass obj) L ⟶ nest (letterClass obj) L'}
    (hp : IsComposite (letterClass obj) e c p) :
    IsComposite (letterClass obj) e c (L := u.flatten L) (L' := u.flatten L')
      ((chart obj u L).inv ≫ (⟨u.eval obj⟩ : ClassCategory B) ◁ p ≫ (chart obj u L').hom) := by
  induction u generalizing L L' with
  | unit =>
    have h : (chart obj .unit L).inv ≫ (𝟙_ (ClassCategory B)) ◁ p ≫ (chart obj .unit L').hom =
        p := by simp [chart]
    exact h.symm ▸ hp
  | of x =>
    have h : (chart obj (.of x) L).inv ≫ letterClass obj x ◁ p ≫ (chart obj (.of x) L').hom =
        letterClass obj x ◁ p := by simp [chart]
    exact h.symm ▸ hp.cons x
  | tensor u v ihu ihv =>
    have h : (chart obj (.tensor u v) L).inv ≫
        ((⟨u.eval obj⟩ : ClassCategory B) ⊗ ⟨v.eval obj⟩) ◁ p ≫
          (chart obj (.tensor u v) L').hom =
        (chart obj u _).inv ≫ (⟨u.eval obj⟩ : ClassCategory B) ◁ ((chart obj v L).inv ≫
          (⟨v.eval obj⟩ : ClassCategory B) ◁ p ≫ (chart obj v L').hom) ≫
            (chart obj u _).hom := by
      simp [chart]
    exact h.symm ▸ ihu (ihv hp)

/-- A tensor product is layered. -/
theorem IsLayered.tensor {u u' v v' : Word O}
    {f : (⟨u.eval obj⟩ : ClassCategory B) ⟶ ⟨u'.eval obj⟩}
    {g : (⟨v.eval obj⟩ : ClassCategory B) ⟶ ⟨v'.eval obj⟩} (hf : IsLayered obj e c f)
    (hg : IsLayered obj e c g) :
    IsLayered obj e c (v := .tensor u v) (w := .tensor u' v') (f ⊗ₘ g) := fun L => by
  have h := (isComposite_conj_word u (hg L)).comp (hf (v'.flatten L))
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
  exact (tensor_conj f g (chart obj v L) (chart obj v' L) (chart obj u _)
    (chart obj u' _)).symm ▸ h

/-- Rebracketing is layered. -/
theorem isLayered_associator (u v w : Word O) :
    IsLayered obj e c (v := .tensor (.tensor u v) w) (w := .tensor u (.tensor v w))
      (α_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩ ⟨w.eval obj⟩).hom ∧
    IsLayered obj e c (v := .tensor u (.tensor v w)) (w := .tensor (.tensor u v) w)
      (α_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩ ⟨w.eval obj⟩).inv :=
  ⟨fun L => (associator_conj (chart obj w L) (chart obj v _) (chart obj u _)).1.symm ▸
      .exchange (.id _),
    fun L => (associator_conj (chart obj w L) (chart obj v _) (chart obj u _)).2.symm ▸
      .exchange (.id _)⟩

/-- Dropping and inserting a unit first factor is layered. -/
theorem isLayered_leftUnitor (u : Word O) :
    IsLayered obj e c (v := .tensor .unit u) (w := u) (λ_ (⟨u.eval obj⟩ : ClassCategory B)).hom ∧
    IsLayered obj e c (v := u) (w := .tensor .unit u)
      (λ_ (⟨u.eval obj⟩ : ClassCategory B)).inv :=
  ⟨fun L => (leftUnitor_conj (chart obj u L)).1.symm ▸ .exchange (.id _),
    fun L => (leftUnitor_conj (chart obj u L)).2.symm ▸ .exchange (.id _)⟩

/-- Dropping and inserting a unit last factor is layered. -/
theorem isLayered_rightUnitor (u : Word O) :
    IsLayered obj e c (v := .tensor u .unit) (w := u) (ρ_ (⟨u.eval obj⟩ : ClassCategory B)).hom ∧
    IsLayered obj e c (v := u) (w := .tensor u .unit)
      (ρ_ (⟨u.eval obj⟩ : ClassCategory B)).inv :=
  ⟨fun L => (rightUnitor_conj (chart obj u L)).1.symm ▸ .exchange (.id _),
    fun L => (rightUnitor_conj (chart obj u L)).2.symm ▸ .exchange (.id _)⟩

/-- The braiding of a letter past a word is layered. -/
theorem isLayered_braiding_of (x : O) (v : Word O) :
    IsLayered obj e c (v := .tensor (.of x) v) (w := .tensor v (.of x))
      (β_ (letterClass obj x) (⟨v.eval obj⟩ : ClassCategory B)).hom := by
  induction v with
  | unit =>
    intro L
    exact (braiding_unit_conj (chart obj (.of x) L)).1.symm ▸ .exchange (.id _)
  | of y =>
    intro L
    have h : (chart obj (.tensor (.of x) (.of y)) L).inv ≫
        (β_ (letterClass obj x) (letterClass obj y)).hom ▷ _ ≫
          (chart obj (.tensor (.of y) (.of x)) L).hom =
        swap (letterClass obj x) (letterClass obj y) (nest (letterClass obj) L) := by
      simp [chart, swap]
    exact h.symm ▸ .exchange (.swap x y L)
  | tensor v₁ v₂ ih₁ ih₂ =>
    intro L
    have h := (ih₁ (v₂.flatten L)).comp (isComposite_conj_word v₁ (ih₂ L))
    exact (braiding_conj_right (chart obj v₂ L) (chart obj v₁ _) (chart obj (.of x) _)
      (chart obj (.of x) _) (chart obj v₁ _) (chart obj (.of x) L) (chart obj v₂ _)
      (chart obj v₁ _)).symm ▸ h

/-- The braiding of two words is layered. -/
theorem isLayered_braiding (u v : Word O) :
    IsLayered obj e c (v := .tensor u v) (w := .tensor v u)
      (β_ (⟨u.eval obj⟩ : ClassCategory B) ⟨v.eval obj⟩).hom := by
  induction u generalizing v with
  | unit =>
    intro L
    exact (braiding_unit_conj (chart obj v L)).2.symm ▸ .exchange (.id _)
  | of x => exact isLayered_braiding_of x v
  | tensor u₁ u₂ ih₁ ih₂ =>
    intro L
    have h := (isComposite_conj_word u₁ (ih₂ v L)).comp (ih₁ v (u₂.flatten L))
    exact (braiding_conj_left (chart obj u₂ L) (chart obj v L) (chart obj u₂ _) (chart obj v _)
      (chart obj u₁ _) (chart obj u₁ _) (chart obj u₁ _) (chart obj v _)).symm ▸ h

/-- The elbows are layered. -/
theorem isLayered_elbows :
    IsLayered obj e c (v := .tensor (.of a) (.of b)) (w := .unit) e ∧
      IsLayered obj e c (v := .unit) (w := .tensor (.of a) (.of b)) c := by
  constructor <;> intro L
  · have h : (chart obj (.tensor (.of a) (.of b)) L).inv ≫ e ▷ _ ≫ (chart obj .unit L).hom =
        evFirst e (nest (letterClass obj) L) := by
      simp [chart, evFirst]
    exact h.symm ▸ .ev L
  · have h : (chart obj .unit L).inv ≫ c ▷ _ ≫ (chart obj (.tensor (.of a) (.of b)) L).hom =
        coevFirst c (nest (letterClass obj) L) := by
      simp [chart, coevFirst]
    exact h.symm ▸ .coev L

/-- Elbows with invertible cusps satisfy the zigzag equations on classes. -/
theorem isZigzag_cls {x y : B} {e : tensorObj x y ⟶ unit} {c : unit ⟶ tensorObj x y}
    (h₁ : Nonempty (zigzagFst e (c ≫ braiding x y) ≅ 𝟙 x))
    (h₂ : Nonempty (zigzagSnd e (c ≫ braiding x y) ≅ 𝟙 y)) :
    IsZigzag (A := (⟨x⟩ : ClassCategory B)) (B := ⟨y⟩) (cls e) (cls c) :=
  ⟨h₁.elim fun i => cls_eq i, h₂.elim fun i => cls_eq i⟩

/-- Elbows unchanged by the braiding with one invertible cusp satisfy both zigzag equations on
classes. -/
theorem isZigzag_cls_of_symmetric {x : B} {e : tensorObj x x ⟶ unit}
    {c : unit ⟶ tensorObj x x} (he : braiding x x ≫ e ≅ e) (hc : c ≫ braiding x x ≅ c)
    (h : zigzagFst e c ≅ 𝟙 x) :
    IsZigzag (A := (⟨x⟩ : ClassCategory B)) (B := ⟨x⟩) (cls e) (cls c) := by
  have hce : cls c ≫ (β_ (⟨x⟩ : ClassCategory B) ⟨x⟩).hom = cls c := cls_eq hc
  constructor
  · rw [hce]; exact cls_eq h
  · exact cls_eq (Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _
      (Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso
        (SymmetricMonoidalBicategoryData.tensorIso (Iso.refl _) he.symm) _))) ≪≫
      zigzagFlip e c ≪≫ h)

/-- Powers of an endomorphism of the unit, the last factor last. -/
def endoPow {x : B} (f : x ⟶ x) : ℕ → (x ⟶ x)
  | 0 => 𝟙 x
  | n + 1 => endoPow f n ≫ f

omit [SymmetricMonoidalBicategory B] in
/-- The class of a power is the power of the class. -/
theorem cls_endoPow {x : B} (f : x ⟶ x) (n : ℕ) : cls (endoPow f n) = End.of (cls f) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [endoPow, cls_comp, ih, pow_succ', End.mul_def]

variable {G : SymmetricMonoidalComputad.{o}} (I : G.Interpretation B) {p q : G.Obj}
  (ev : I.evalObj (.tensor (.of p) (.of q)) ⟶ I.evalObj .unit)
  (coev : I.evalObj .unit ⟶ I.evalObj (.tensor (.of p) (.of q)))

/-- Every sentence is layered if the generating 1-morphisms are. -/
theorem isLayered_evalHom
    (hgen : ∀ {v w : Word G.Obj} (g : G.Hom v w),
      IsLayered I.obj (a := p) (b := q) (cls ev) (cls coev) (v := v) (w := w) (cls (I.hom g))) :
    ∀ {v w : Word G.Obj} (s : Sentence G.Hom v w),
      IsLayered I.obj (a := p) (b := q) (cls ev) (cls coev) (v := v) (w := w) (cls (I.evalHom s))
  | _, _, .of g => hgen g
  | _, _, .id v => isLayered_id v
  | _, _, .idInv v => isLayered_id v
  | _, _, .assoc u v w => (isLayered_associator u v w).1
  | _, _, .assocInv u v w => (isLayered_associator u v w).2
  | _, _, .leftUnitor u => (isLayered_leftUnitor u).1
  | _, _, .leftUnitorInv u => (isLayered_leftUnitor u).2
  | _, _, .rightUnitor u => (isLayered_rightUnitor u).2
  | _, _, .rightUnitorInv u => (isLayered_rightUnitor u).1
  | _, _, .braiding u v => isLayered_braiding u v
  | _, _, .braidingInv u v => isLayered_braiding v u
  | _, _, .comp f g => (isLayered_evalHom hgen f).comp (isLayered_evalHom hgen g)
  | _, _, .tensor f g => (isLayered_evalHom hgen f).tensor (isLayered_evalHom hgen g)

/-- Every closed sentence in two elbows with zigzags is a power of the circle, up to
isomorphism. -/
theorem exists_iso_endoPow
    (hz : IsZigzag (A := letterClass I.obj p) (B := letterClass I.obj q) (cls ev) (cls coev))
    (hturn : p = q → HEq (cls coev ≫ (β_ (letterClass I.obj p) (letterClass I.obj q)).hom)
      (cls coev))
    (hgen : ∀ {v w : Word G.Obj} (g : G.Hom v w),
      IsLayered I.obj (a := p) (b := q) (cls ev) (cls coev) (v := v) (w := w) (cls (I.hom g)))
    (s : Sentence G.Hom .unit .unit) :
    ∃ n, Nonempty (I.evalHom s ≅ endoPow (coev ≫ ev) n) := by
  obtain ⟨n, hn⟩ := (isLayered_evalHom I ev coev hgen s []).exists_eq_pow hz hturn
  refine ⟨n, ClassCategory.nonempty_iso ?_⟩
  rw [cls_endoPow, cls_comp]
  exact (unit_conj (C := ClassCategory B) (cls (I.evalHom s))).symm.trans hn

end Canon.SymmetricMonoidalComputad
