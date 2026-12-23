import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PulledProducts
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The values of words of labels

A word at a point `x` of a curve has `n + 1` labels: the label at `x` and `n` moving labels.
Functors `Q 0`, ..., `Q n` from the opposite of the labels take it to the product of their values.
If the functors are lax monoidal, then maps of words `a ⟶ b` give maps from the values of `b` to
those of `a`, over a map from the labels of `b` to those of `a`.

## Main definitions

* `MainEquivalence.LabelWord.Hom.labelMap`: the map of the labels.
* `MainEquivalence.LabelWord.factors`: the values of a word, with the maps
  `MainEquivalence.LabelWord.Hom.mapFactors`.
* `MainEquivalence.LabelWord.mulFactors`: a further factor of the label at `x`.

## Main results

* `MainEquivalence.LabelWord.Hom.mapFactors_comp_pullFactors`: maps of values are natural.
* `MainEquivalence.LabelWord.Hom.mapFactors_mul`: they commute with further factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞]

/-- Products whose first factors come together are natural. -/
theorem whiskerLeft_comp_joinFactors {a b b' c c' t t' : 𝒞} {m : a ⊗ b ⟶ c} {m' : a ⊗ b' ⟶ c'}
    {f : b ⟶ b'} {f' : c ⟶ c'} (h : a ◁ f ≫ m' = m ≫ f') (e : t ⟶ t') :
    a ◁ (f ⊗ₘ e) ≫ joinFactors m' t' = joinFactors m t ≫ (f' ⊗ₘ e) := by
  rw [joinFactors, joinFactors, ← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, id_tensorHom, h, Category.comp_id, Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp]

/-- Products whose first factors come together are natural in the other factors. -/
theorem whiskerLeft_whiskerLeft_comp_joinFactors {a b c t t' : 𝒞} (m : a ⊗ b ⟶ c) (e : t ⟶ t') :
    a ◁ b ◁ e ≫ joinFactors m t' = joinFactors m t ≫ c ◁ e := by
  rw [joinFactors, joinFactors, Category.assoc, ← whisker_exchange,
    associator_inv_naturality_right_assoc]

/-- Products whose first three factors come together over a monoidal functor. -/
theorem whiskerLeft_joinFactors_comp (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {a b c d : 𝒜} (u : b ⊗ c ⟶ d)
    (t : 𝒞) : F.obj a ◁ joinFactors (μ F b c ≫ F.map u) t ≫ joinFactors (μ F a d) t =
      joinFactors (μ F a b) (F.obj c ⊗ t) ≫
        joinFactors (μ F (a ⊗ b) c ≫ F.map ((α_ a b c).hom ≫ a ◁ u)) t := by
  have h : (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫ F.obj a ◁ (μ F b c ≫ F.map u) ≫ μ F a d =
      μ F a b ▷ F.obj c ≫ μ F (a ⊗ b) c ≫ F.map ((α_ a b c).hom ≫ a ◁ u) := by
    simp
  have h' := congrArg (fun m => (α_ (F.obj a) (F.obj b) (F.obj c ⊗ t)).inv ≫
    (α_ (F.obj a ⊗ F.obj b) (F.obj c) t).inv ≫ m ▷ t) h
  simp only [comp_whiskerRight] at h'
  simp only [joinFactors, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← h']
  simp

/-- Products whose first factors come together, over a monoidal functor. -/
theorem joinFactors_comp_μ (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {a₁ a₂ a b : 𝒜} {x₁ x₂ x y : 𝒞}
    {m : a₁ ⊗ a₂ ⟶ a} {m₀ : x₁ ⊗ x₂ ⟶ x} {d₁ : x₁ ⟶ F.obj a₁} {d₂ : x₂ ⟶ F.obj a₂} {d : x ⟶ F.obj a}
    (h : m₀ ≫ d = (d₁ ⊗ₘ d₂) ≫ μ F a₁ a₂ ≫ F.map m) (t : y ⟶ F.obj b) :
    joinFactors m₀ y ≫ (d ⊗ₘ t) ≫ μ F a b =
      ((d₁ ⊗ₘ (d₂ ⊗ₘ t) ≫ μ F a₂ b) ≫ μ F a₁ (a₂ ⊗ b)) ≫ F.map (joinFactors m b) := by
  have h₁ : (d₁ ⊗ₘ (d₂ ⊗ₘ t) ≫ μ F a₂ b) = (d₁ ⊗ₘ (d₂ ⊗ₘ t)) ≫ F.obj a₁ ◁ μ F a₂ b := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : m₀ ▷ y ≫ (d ⊗ₘ t) = ((d₁ ⊗ₘ d₂) ⊗ₘ t) ≫ (μ F a₁ a₂ ≫ F.map m) ▷ F.obj b := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  rw [h₁, joinFactors, joinFactors, Category.assoc, ← Category.assoc (m₀ ▷ y), h₂]
  simp

/-- A product whose other factors change, over a monoidal functor. -/
theorem whiskerLeft_comp_tensor (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {a b b' : 𝒜} {x y y' : 𝒞}
    (u : x ⟶ F.obj a) {m : b ⟶ b'} {m₀ : y ⟶ y'} {d : y ⟶ F.obj b} {d' : y' ⟶ F.obj b'}
    (h : m₀ ≫ d' = d ≫ F.map m) :
    x ◁ m₀ ≫ (u ⊗ₘ d') ≫ μ F a b' = ((u ⊗ₘ d) ≫ μ F a b) ≫ F.map (a ◁ m) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.assoc,
    ← μ_natural_right, tensorHom_comp_whiskerLeft_assoc]

/-- Neighbouring factors change back over a monoidal functor. -/
theorem inv_exchangeFactors_comp [BraidedCategory 𝒜] [BraidedCategory 𝒞] (F : 𝒜 ⥤ 𝒞)
    [F.Braided] {n : ℕ} (i : Fin n) {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → 𝒞}
    (k : ∀ j, b j ⟶ F.obj (a j)) :
    inv (exchangeFactors i b) ≫ tupleMap F k =
      tupleMap F (fun j => k (exchangeIndex i j)) ≫ F.map (inv (exchangeFactors i a)) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, exchangeFactors_comp_tupleMap, Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- The map from the moving labels of `b` to the labels of `a` for a map of words `a ⟶ b`. -/
def Hom.movingMap : {a b : LabelWord x 𝒱} → a.Hom b → Fin b.length → Fin (a.length + 1)
  | _, _, .map _ => Fin.succ
  | _, _, .exchange i _ _ _ _ => fun j => (exchangeIndex i j).succ
  | _, _, .move _ _ _ _ _ => id
  | _, _, .join _ _ _ _ _ _ => Fin.succ ∘ Fin.cons 0 id

/-- The map from the labels of `b` to those of `a` for a map of words `a ⟶ b`.  The label `0` stands
for the point `x`. -/
def Hom.labelMap {a b : LabelWord x 𝒱} (i : a.Hom b) : Fin (b.length + 1) → Fin (a.length + 1) :=
  Fin.cons 0 i.movingMap

theorem Hom.surjective_labelMap {a b : LabelWord x 𝒱} (i : a.Hom b) :
    Function.Surjective i.labelMap := by
  refine Fin.cases ⟨0, rfl⟩ fun j => ?_
  cases i with
  | map _ => exact ⟨j.succ, rfl⟩
  | exchange i _ _ _ _ =>
    refine ⟨(exchangeIndex i j).succ, ?_⟩
    change (exchangeIndex i (exchangeIndex i j)).succ = j.succ
    rw [exchangeIndex_eq_swap, Equiv.swap_apply_self]
  | move _ _ _ _ _ => exact ⟨j.succ.succ, rfl⟩
  | join _ _ _ _ _ _ => exact ⟨j.succ.succ, rfl⟩

/-- A further factor of the labels at `x`, on maps of words. -/
abbrev Hom.mul (K : 𝒱) {a b : LabelWord x 𝒱} (i : a.Hom b) :
    Hom (x := x) { a with labels := (K ⊗ a.labels.1, a.labels.2) }
      { b with labels := (K ⊗ b.labels.1, b.labels.2) } :=
  (LabelWord.mul K).map i

theorem Hom.labelMap_mul (K : 𝒱) {a b : LabelWord x 𝒱} (i : a.Hom b) :
    (i.mul K).labelMap = i.labelMap := by
  cases i <;> rfl

variable {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜] [Category* 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- **The values of a word**: the product of the values of its labels under given functors. -/
abbrev factors (a : LabelWord x 𝒱) (Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞) : 𝒞 :=
  (Q 0).obj (op a.labels.1) ⊗ tensorTuple fun j => (Q j.succ).obj (op (a.labels.2 j))

/-- **Maps of words give maps of their values.** -/
def Hom.mapFactors : {a b : LabelWord x 𝒱} → (i : a.Hom b) →
    (Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞) → [∀ j, (Q j).LaxMonoidal] →
      (b.factors (fun j => Q (i.labelMap j)) ⟶ a.factors Q)
  | _, _, .map f, Q, _ =>
    (Q 0).map f.1.1.op ⊗ₘ tensorTupleMap fun j => (Q j.succ).map (f.1.2 j).op
  | _, _, .exchange i _ U W _, Q, _ => (Q 0).obj (op U) ◁
      (inv (exchangeFactors i fun j => (Q j.succ).obj (op (W j))) :)
  | _, _, .move (U' := U') (W₀ := W₀) _ _ u _ _, Q, _ =>
    joinFactors (μ (Q 0) (op U') (op W₀) ≫ (Q 0).map u.op) _
  | _, _, .join _ _ U W₀ W _, Q, _ => (Q 0).obj (op U) ◁
      joinFactors (μ (Q (Fin.succ 0)) (op W₀) (op (W 0))) _

/-- Values under composites with a monoidal functor. -/
def pullFactors (a : LabelWord x 𝒱) (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal]
    {Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞} {Q' : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒜}
    (τ : ∀ j, Q j ⟶ Q' j ⋙ F) : a.factors Q ⟶ F.obj (a.factors Q') :=
  ((τ 0).app _ ⊗ₘ tupleMap F fun j => (τ j.succ).app (op (a.labels.2 j))) ≫ μ F _ _

/-- **Maps of values are natural.** -/
theorem Hom.mapFactors_comp_pullFactors {a b : LabelWord x 𝒱} (i : a.Hom b) (F : 𝒜 ⥤ 𝒞)
    [F.Braided] {Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞} {Q' : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒜}
    [∀ j, (Q j).LaxMonoidal] [∀ j, (Q' j).LaxMonoidal] (τ : ∀ j, Q j ⟶ Q' j ⋙ F)
    [∀ j, NatTrans.IsMonoidal (τ j)] : i.mapFactors Q ≫ a.pullFactors F τ =
      b.pullFactors F (fun j => τ (i.labelMap j)) ≫ F.map (i.mapFactors Q') := by
  have h (j) {A B C : 𝒱ᵒᵖ} (u : A ⊗ B ⟶ C) : (μ (Q j) A B ≫ (Q j).map u) ≫ (τ j).app C =
      ((τ j).app A ⊗ₘ (τ j).app B) ≫ μ F _ _ ≫ F.map (μ (Q' j) A B ≫ (Q' j).map u) := by
    have h := NatTrans.IsMonoidal.tensor (τ := τ j) A B
    simp only [comp_μ] at h
    simp [reassoc_of% h]
  cases i with
  | map f =>
    exact tensorHom_comp_μ F ((τ 0).naturality _)
      (tensorTupleMap_comp_tupleMap F fun j => (τ j.succ).naturality _)
  | exchange i _ U W _ => exact whiskerLeft_comp_tensor F _ (inv_exchangeFactors_comp F i _)
  | move _ _ u W _ => exact joinFactors_comp_μ F (h 0 u.op) _
  | join _ _ U W₀ W _ =>
    have h' := h (Fin.succ 0) (𝟙 (op W₀ ⊗ op (W 0)))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.comp_id] at h'
    exact whiskerLeft_comp_tensor F _ (joinFactors_comp_μ F h' _)

/-- **A further factor of the label at `x`** gives a further value. -/
abbrev mulFactors (K : 𝒱) (a : LabelWord x 𝒱) (Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞)
    [∀ j, (Q j).LaxMonoidal] : (Q 0).obj (op K) ⊗ a.factors Q ⟶
      LabelWord.factors (x := x) { a with labels := (K ⊗ a.labels.1, a.labels.2) } Q :=
  joinFactors (μ (Q 0) (op K) (op a.labels.1)) _

/-- **Further factors commute with maps of words.** -/
theorem Hom.mapFactors_mul (K : 𝒱) {a b : LabelWord x 𝒱} (i : a.Hom b)
    (Q : Fin (a.length + 1) → 𝒱ᵒᵖ ⥤ 𝒞) [∀ j, (Q j).LaxMonoidal] :
    (Q 0).obj (op K) ◁ i.mapFactors Q ≫ a.mulFactors K Q =
      b.mulFactors K (fun j => Q (i.labelMap j)) ≫
        eqToHom (congrArg (fun φ => LabelWord.factors (x := x)
          { b with labels := (K ⊗ b.labels.1, b.labels.2) } fun j => Q (φ j))
            (i.labelMap_mul K).symm) ≫ (i.mul K).mapFactors Q := by
  cases i with
  | map f =>
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact whiskerLeft_comp_joinFactors (μ_natural_right (Q 0) (op K) f.1.1.op) _
  | exchange i _ U W _ =>
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact whiskerLeft_whiskerLeft_comp_joinFactors _ _
  | move _ _ u W _ =>
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact whiskerLeft_joinFactors_comp (Q 0) u.op _
  | join _ _ U W₀ W _ =>
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact whiskerLeft_whiskerLeft_comp_joinFactors _ _

end MainEquivalence.LabelWord

end
