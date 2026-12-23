import Canon.Lemmas.MainEquivalence.Reducible.JoinedArrows

/-!
# Products of tuples of arrows between the values of two functors

Let `F : 𝒟 ⥤ 𝒵` and `Φ : 𝒯 ⥤ 𝒵` be monoidal functors. A tuple of arrows `F (a j) ⟶ Φ (c j)` has a
product, which is an arrow from the value of `F` at a tensor product to the value of `Φ` at one. It
is natural, two neighbouring factors may change places, and it restricts along maps of the functors.
Then the first factor may be split off, or split into two factors.

## Main definitions

* `SatakeTheory.MainEquivalence.joinTuple`: the product of a tuple of arrows.

## Main results

* `SatakeTheory.MainEquivalence.joinTuple_naturality`
* `SatakeTheory.MainEquivalence.restrictValue_exchangeTuple`: two neighbouring factors change places.
* `SatakeTheory.MainEquivalence.restrictValue_moveTuple`: a factor is split off.
* `SatakeTheory.MainEquivalence.restrictValue_splitTuple`: the first factor is split.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Join

variable {𝒟 𝒵 𝒯 : Type*} [Category* 𝒟] [Category* 𝒵] [Category* 𝒯] [MonoidalCategory 𝒟]
  [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] {F : 𝒟 ⥤ 𝒵} [F.OplaxMonoidal] {Φ : 𝒯 ⥤ 𝒵}
  [Φ.LaxMonoidal] {a a' a'' b b' : 𝒟} {c c' c'' d d' : 𝒯}

/-- Tensor products of arrows are natural. -/
theorem joinArrows_naturality {e : F.obj a ⟶ Φ.obj c} {e' : F.obj a' ⟶ Φ.obj c'}
    {f : F.obj b ⟶ Φ.obj d} {f' : F.obj b' ⟶ Φ.obj d'} {x : b ⟶ a} {x' : b' ⟶ a'} {y : d ⟶ c}
    {y' : d' ⟶ c'} (h : F.map x ≫ e = f ≫ Φ.map y) (h' : F.map x' ≫ e' = f' ≫ Φ.map y') :
    F.map (x ⊗ₘ x') ≫ joinArrows e e' = joinArrows f f' ≫ Φ.map (y ⊗ₘ y') := by
  rw [map_comp_joinArrows, joinArrows_comp_map, h, h']

/-- **One factor is split into two.** -/
theorem joinArrows_split {e : F.obj b ⟶ Φ.obj d} {f : F.obj a ⟶ Φ.obj c}
    {f' : F.obj a' ⟶ Φ.obj c'} {f'' : F.obj a'' ⟶ Φ.obj c''} {x : b ⟶ a ⊗ a'} {y : d ⟶ c ⊗ c'}
    (h : F.map x ≫ joinArrows f f' = e ≫ Φ.map y) :
    F.map (x ▷ a'' ≫ (α_ _ _ _).hom) ≫ joinArrows f (joinArrows f' f'') =
      joinArrows e f'' ≫ Φ.map (y ▷ c'' ≫ (α_ _ _ _).hom) := by
  have h₁ := joinArrows_naturality h (x' := 𝟙 a'') (y' := 𝟙 c'') (e' := f'') (f' := f'') (by simp)
  rw [tensorHom_id, tensorHom_id] at h₁
  rw [F.map_comp, Category.assoc, map_associator_comp_joinArrows, reassoc_of% h₁, Φ.map_comp]

end Join

section Tuples

variable {𝒜 ℬ 𝒵 𝒯 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒯]
  [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒵] [MonoidalCategory 𝒯]
  {F : 𝒜 × ℬ ⥤ 𝒵} [F.OplaxMonoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal]

/-- **The tensor product of a tuple of arrows.** -/
def joinTuple : {n : ℕ} → {a : Fin n → 𝒜} → {b : Fin n → ℬ} → {c : Fin n → 𝒯} →
    (∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)) → (F.obj (tensorTuple a, tensorTuple b) ⟶
      Φ.obj (tensorTuple c))
  | 0, _, _, _, _ => η F ≫ ε Φ
  | _ + 1, _, _, _, e => joinArrows (e 0) (joinTuple fun j => e j.succ)

/-- Products of tuples of arrows are natural. -/
theorem joinTuple_naturality {n : ℕ} {a a' : Fin n → 𝒜} {b b' : Fin n → ℬ} {c c' : Fin n → 𝒯}
    {e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)} {e' : ∀ j, F.obj (a' j, b' j) ⟶ Φ.obj (c' j)}
    {x : ∀ j, a' j ⟶ a j} {y : ∀ j, b' j ⟶ b j} {z : ∀ j, c' j ⟶ c j}
    (h : ∀ j, F.map (Prod.mkHom (x j) (y j)) ≫ e j = e' j ≫ Φ.map (z j)) :
    F.map (Prod.mkHom (tensorTupleMap x) (tensorTupleMap y)) ≫ joinTuple e =
      joinTuple e' ≫ Φ.map (tensorTupleMap z) := by
  induction n with
  | zero =>
    exact (congrArg (· ≫ _) (F.map_id _)).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Φ.map_id _)).trans (Category.comp_id _)).symm)
  | succ n ih => exact joinArrows_naturality (h 0) (ih fun j => h j.succ)

/-- **Two neighbouring factors change places.** -/
theorem map_exchange_comp_joinTuple [BraidedCategory 𝒜] [BraidedCategory ℬ] [BraidedCategory 𝒵]
    [BraidedCategory 𝒯] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxBraided]
    (hF : ∀ (a a' : 𝒜) (b b' : ℬ), F.map (Prod.mkHom (β_ a a').hom (β_ b b').hom) ≫
      δ F (a', b') (a, b) = δ F (a, b) (a', b') ≫ (β_ _ _).hom) {n : ℕ} (i : Fin n)
    {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} {c : Fin (n + 1) → 𝒯}
    (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)) :
    F.map (Prod.mkHom (exchangeFactors i a) (exchangeFactors i b)) ≫
      joinTuple (fun j => e (exchangeIndex i j)) = joinTuple e ≫ Φ.map (exchangeFactors i c) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · exact map_exchange_comp_joinArrows (e 0) (e 1) (joinTuple fun j => e j.succ.succ)
        (hF (a 0) (a 1) (b 0) (b 1))
    · have h₀ : F.map (𝟙 (a 0, b 0)) ≫ e 0 = e 0 ≫ Φ.map (𝟙 (c 0)) := by
        rw [F.map_id, Φ.map_id, Category.id_comp, Category.comp_id]
      have h := joinArrows_naturality h₀ (ih i fun j => e j.succ)
      rw [id_tensorHom, id_tensorHom] at h
      exact h

/-- Products of tuples of arrows, as arrows from tensor products of tuples. -/
theorem exists_joinTuple_eq {F : 𝒜 × ℬ ⥤ 𝒵} [F.Monoidal] {n : ℕ} {a : Fin n → 𝒜} {b : Fin n → ℬ}
    {c : Fin n → 𝒯} (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)) :
    ∃ i : F.obj (tensorTuple a, tensorTuple b) ≅ tensorTuple fun j => F.obj (a j, b j),
      joinTuple e = i.hom ≫ tupleMap Φ e := by
  induction n with
  | zero => exact ⟨(Functor.Monoidal.εIso F).symm, rfl⟩
  | succ n ih =>
    obtain ⟨i, h⟩ := ih fun j => e j.succ
    refine ⟨(Functor.Monoidal.μIso F (a 0, b 0) (tensorTuple fun j => a j.succ,
      tensorTuple fun j => b j.succ)).symm ≪≫ (Iso.refl _ ⊗ᵢ i), ?_⟩
    have h₁ := comp_arrowMul (F := Φ) (a := e 0) (b := tupleMap Φ fun j => e j.succ) (𝟙 _) i.hom
    rw [Category.id_comp, ← h] at h₁
    exact (congrArg (δ F _ _ ≫ ·) h₁).trans (Category.assoc _ _ _).symm

end Tuples

section Restriction

variable {𝒜 ℬ 𝒵 𝒯 𝒜' ℬ' 𝒵' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒯]
  [Category* 𝒜'] [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory 𝒜] [MonoidalCategory ℬ]
  [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] [MonoidalCategory 𝒜'] [MonoidalCategory ℬ']
  [MonoidalCategory 𝒵'] {F : 𝒜 × ℬ ⥤ 𝒵} [F.Monoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal] {l : 𝒜 ⥤ 𝒜'}
  [l.Monoidal] {s : ℬ ⥤ ℬ'} [s.Monoidal] {F' : 𝒜' × ℬ' ⥤ 𝒵'} [F'.Monoidal] {t : 𝒵 ⥤ 𝒵'}
  [t.LaxMonoidal] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxMonoidal] (κ : l.prod s ⋙ F' ⟶ F ⋙ t) (κ' : Φ ⋙ t ⟶ Φ')

/-- Restrictions of products of tuples. -/
theorem restrictValue_joinTuple [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] {n : ℕ}
    {a : Fin n → 𝒜} {b : Fin n → ℬ} {c : Fin n → 𝒯} {a' : Fin n → 𝒜'} {b' : Fin n → ℬ'}
    (x : ∀ j, a' j ⟶ l.obj (a j)) (y : ∀ j, b' j ⟶ s.obj (b j))
    (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)) :
    restrictValue (D := l.prod s) κ κ' (Prod.mkHom (tupleMap l x) (tupleMap s y)) (joinTuple e) =
      joinTuple fun j => restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (e j) := by
  induction n with
  | zero => exact restrictValue_unit (D := l.prod s) κ κ'
  | succ n ih =>
    refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom (x 0) (y 0))
      (Prod.mkHom (tupleMap l fun j => x j.succ) (tupleMap s fun j => y j.succ)) (e 0)
        (joinTuple fun j => e j.succ)).trans ?_
    rw [ih]
    rfl

variable [NatTrans.IsMonoidal κ] {n : ℕ} {A : 𝒜} {B : ℬ} {M : 𝒯} {e : F.obj (A, B) ⟶ Φ.obj M}
  {A₁ : 𝒜'} {B₁ : ℬ'} {p : A₁ ⟶ l.obj A} {p' : B₁ ⟶ s.obj B}

/-- **Two neighbouring factors change places**, and restrict. -/
theorem restrictValue_exchangeTuple [BraidedCategory 𝒜'] [BraidedCategory ℬ'] [BraidedCategory 𝒵']
    [BraidedCategory 𝒯] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxBraided] (κ' : Φ ⋙ t ⟶ Φ') [NatTrans.IsMonoidal κ']
    (hF : ∀ (a a' : 𝒜') (b b' : ℬ'), F'.map (Prod.mkHom (β_ a a').hom (β_ b b').hom) ≫
      δ F' (a', b') (a, b) = δ F' (a, b) (a', b') ≫ (β_ _ _).hom)
    {e₁ : F'.obj (A₁, B₁) ⟶ Φ'.obj M}
    (hp : restrictValue (D := l.prod s) κ κ' (Prod.mkHom p p') e = e₁) (i : Fin n)
    {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} {a' : Fin (n + 1) → 𝒜'} {b' : Fin (n + 1) → ℬ'}
    {c : Fin (n + 1) → 𝒯} {f : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c (exchangeIndex i j))}
    {f' : ∀ j, F'.obj (a' j, b' j) ⟶ Φ'.obj (c j)}
    {x : ∀ j, a' (exchangeIndex i j) ⟶ l.obj (a j)} {y : ∀ j, b' (exchangeIndex i j) ⟶ s.obj (b j)}
    (hx : ∀ j, restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (f j) =
      f' (exchangeIndex i j)) :
    restrictValue (D := l.prod s) κ κ' (Prod.mkHom
          (arrowMul l p (exchangeFactors i a' ≫ tupleMap l x))
          (arrowMul s p' (exchangeFactors i b' ≫ tupleMap s y)))
        (joinArrows (a := (A, B)) (a' := (tensorTuple a, tensorTuple b)) e (joinTuple f)) =
      joinArrows (a := (A₁, B₁)) (a' := (tensorTuple a', tensorTuple b')) e₁ (joinTuple f') ≫
        Φ'.map (M ◁ exchangeFactors i c) := by
  refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom p p')
    (Prod.mkHom (exchangeFactors i a' ≫ tupleMap l x) (exchangeFactors i b' ≫ tupleMap s y)) e
      (joinTuple f)).trans ?_
  have h₁ : restrictValue (D := l.prod s) κ κ' (Prod.mkHom (exchangeFactors i a' ≫ tupleMap l x)
      (exchangeFactors i b' ≫ tupleMap s y)) (joinTuple f) = _ :=
    restrictValue_comp κ κ' (Prod.mkHom (exchangeFactors i a') (exchangeFactors i b'))
      (Prod.mkHom (tupleMap l x) (tupleMap s y)) (joinTuple f)
  have h₂ := joinArrows_comp_map e₁ (joinTuple f') (𝟙 M) (exchangeFactors i c)
  rw [Φ'.map_id, Category.comp_id, id_tensorHom] at h₂
  rw [hp, h₁, restrictValue_joinTuple, funext hx, map_exchange_comp_joinTuple hF, h₂]

variable [NatTrans.IsMonoidal κ'] {e₁ : F'.obj (A₁, B₁) ⟶ Φ'.obj M}
  (hp : restrictValue (D := l.prod s) κ κ' (Prod.mkHom p p') e = e₁)

include hp

/-- **A factor is split off.** -/
theorem restrictValue_moveTuple {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} {c : Fin (n + 1) → 𝒯}
    {f : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)} {A₂ : 𝒜'} {B₂ : ℬ'} {q : A₂ ⟶ l.obj (a 0)}
    {q' : B₂ ⟶ s.obj (b 0)} {f₀ : F'.obj (A₂, B₂) ⟶ Φ'.obj (c 0)}
    (hq : restrictValue (D := l.prod s) κ κ' (Prod.mkHom q q') (f 0) = f₀) {a' : Fin n → 𝒜'}
    {b' : Fin n → ℬ'} {f' : ∀ j, F'.obj (a' j, b' j) ⟶ Φ'.obj (c j.succ)}
    {x : ∀ j, a' j ⟶ l.obj (a j.succ)} {y : ∀ j, b' j ⟶ s.obj (b j.succ)}
    (hx : ∀ j, restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (f j.succ) = f' j)
    {A₀ : 𝒜'} {B₀ : ℬ'} {M₀ : 𝒯} {e₀ : F'.obj (A₀, B₀) ⟶ Φ'.obj M₀} {d : A₀ ⟶ A₁ ⊗ A₂}
    {d' : B₀ ⟶ B₁ ⊗ B₂} {m : M₀ ⟶ M ⊗ c 0} (h : F'.map (Prod.mkHom d d') ≫
      joinArrows (a := (A₁, B₁)) (a' := (A₂, B₂)) e₁ f₀ = e₀ ≫ Φ'.map m) :
    restrictValue (D := l.prod s) κ κ'
        (Prod.mkHom (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul l p (arrowMul l q (tupleMap l x)))
          (d' ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul s p' (arrowMul s q' (tupleMap s y))))
        (joinArrows (a := (A, B)) (a' := (tensorTuple a, tensorTuple b)) e (joinTuple f)) =
      joinArrows (a := (A₀, B₀)) (a' := (tensorTuple a', tensorTuple b')) e₀ (joinTuple f') ≫
        Φ'.map (m ▷ _ ≫ (α_ _ _ _).hom) := by
  have h₁ := restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom p p')
    (Prod.mkHom (arrowMul l q (tupleMap l x)) (arrowMul s q' (tupleMap s y))) e (joinTuple f)
  have h₂ := restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom q q')
    (Prod.mkHom (tupleMap l x) (tupleMap s y)) (f 0) (joinTuple fun j => f j.succ)
  rw [hq, restrictValue_joinTuple, funext hx] at h₂
  rw [hp] at h₁
  have h₃ := joinArrows_split (F := F') (b := (A₀, B₀)) (a := (A₁, B₁)) (a' := (A₂, B₂))
    (a'' := (tensorTuple a', tensorTuple b')) (x := Prod.mkHom d d') (f'' := joinTuple f') h
  refine Eq.trans ?_ h₃
  refine (restrictValue_comp κ κ' (Prod.mkHom (d ▷ _) (d' ▷ _)) (Prod.mkHom _ _) _).trans ?_
  refine (congrArg (F'.map _ ≫ ·) ((restrictValue_comp κ κ'
    (Prod.mkHom (α_ _ _ _).hom (α_ _ _ _).hom) (Prod.mkHom _ _) _).trans
      (congrArg (F'.map _ ≫ ·) (h₁.trans (congrArg (joinArrows e₁) h₂))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (F'.map_comp _ _).symm)

/-- **The first factor is split into two.** -/
theorem restrictValue_splitTuple {a : Fin (n + 2) → 𝒜} {b : Fin (n + 2) → ℬ} {c : Fin (n + 2) → 𝒯}
    {f : ∀ j, F.obj (a j, b j) ⟶ Φ.obj (c j)} {A₂ : 𝒜'} {B₂ : ℬ'} {q : A₂ ⟶ l.obj (a 0)}
    {q' : B₂ ⟶ s.obj (b 0)} {f₀ : F'.obj (A₂, B₂) ⟶ Φ'.obj (c 0)}
    (hq : restrictValue (D := l.prod s) κ κ' (Prod.mkHom q q') (f 0) = f₀) {a' : Fin (n + 1) → 𝒜'}
    {b' : Fin (n + 1) → ℬ'} {f' : ∀ j, F'.obj (a' j, b' j) ⟶ Φ'.obj (c j.succ)}
    {x : ∀ j, a' j ⟶ l.obj (a j.succ)} {y : ∀ j, b' j ⟶ s.obj (b j.succ)}
    (hx : ∀ j, restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (f j.succ) = f' j)
    {A₀ : 𝒜'} {B₀ : ℬ'} {M₀ : 𝒯} {e₀ : F'.obj (A₀, B₀) ⟶ Φ'.obj M₀} {d : A₀ ⟶ A₂ ⊗ a' 0}
    {d' : B₀ ⟶ B₂ ⊗ b' 0} {m : M₀ ⟶ c 0 ⊗ c 1} (h : F'.map (Prod.mkHom d d') ≫
      joinArrows (a := (A₂, B₂)) (a' := (a' 0, b' 0)) f₀ (f' 0) = e₀ ≫ Φ'.map m) :
    restrictValue (D := l.prod s) κ κ'
        (Prod.mkHom (arrowMul l p (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul l q (tupleMap l x)))
          (arrowMul s p' (d' ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul s q' (tupleMap s y))))
        (joinArrows (a := (A, B)) (a' := (tensorTuple a, tensorTuple b)) e (joinTuple f)) =
      joinArrows (a := (A₁, B₁))
          (a' := (A₀ ⊗ tensorTuple fun j => a' j.succ, B₀ ⊗ tensorTuple fun j => b' j.succ)) e₁
            (joinArrows (a := (A₀, B₀)) (a' := (tensorTuple _, tensorTuple _)) e₀
              (joinTuple fun j => f' j.succ)) ≫
        Φ'.map (M ◁ (m ▷ _ ≫ (α_ _ _ _).hom)) := by
  have h₁ := restrictValue_moveTuple κ κ' hq (f := fun j => f j.succ) (q := x 0) (q' := y 0)
    (hx 0) (x := fun j => x j.succ) (y := fun j => y j.succ) (fun j => hx j.succ) h
  have h₂ := joinArrows_comp_map e₁ (joinArrows (a := (A₀, B₀))
    (a' := (tensorTuple _, tensorTuple _)) e₀ (joinTuple fun j => f' j.succ)) (𝟙 M)
      (m ▷ _ ≫ (α_ _ _ _).hom)
  rw [Φ'.map_id, Category.comp_id, id_tensorHom] at h₂
  refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom p p')
    (Prod.mkHom _ _) e (joinTuple f)).trans (Eq.trans ?_ h₂.symm)
  exact congrArg₂ joinArrows hp h₁

end Restriction

end SatakeTheory.MainEquivalence

end
