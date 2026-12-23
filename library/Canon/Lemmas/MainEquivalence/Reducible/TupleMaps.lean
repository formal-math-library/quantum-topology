import Canon.Lemmas.MainEquivalence.Reducible.FirstFactors
import Canon.Lemmas.MainEquivalence.Reducible.LabelMaps

/-!
# Maps of products of tuples of labels

Functors that agree on products of tuples of labels agree on all maps that are built from maps of
labels, exchanges of neighbours, labels that begin to move and labels that come together.  We
collect these maps, and show that they stay such maps when a label multiplies both tuples.

## Main definitions

* `SatakeTheory.MainEquivalence.LabelTuple`: a label at the point with a tuple of labels that move.
* `SatakeTheory.MainEquivalence.IsTupleMap`: the maps of products of tuples.

## Main results

* `SatakeTheory.MainEquivalence.AgreeOnTuples.exists_iso`: functors that agree on tuples agree on maps
  of tuples.
* `SatakeTheory.MainEquivalence.IsTupleMap.exists_mulFixed`,
  `SatakeTheory.MainEquivalence.IsTupleMap.exists_mulMoving`: maps of tuples times a label.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- A label at the point with a tuple of labels that move. -/
structure LabelTuple (𝒟 𝒲 : Type*) where
  /-- The label at the point. -/
  fixed : 𝒟
  /-- The number of labels that move. -/
  length : ℕ
  /-- The labels that move. -/
  moving : Fin length → 𝒲

variable {𝒟 𝒲 𝒥 𝒞 𝒰 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒰]

namespace LabelTuple

/-- The product of the labels of a tuple. -/
abbrev product (Ψ : 𝒟 ⥤ 𝒞) (C : 𝒲 ⥤ 𝒞) (x : LabelTuple 𝒟 𝒲) : 𝒞 :=
  Ψ.obj x.fixed ⊗ tensorTuple fun i => C.obj (x.moving i)

/-- A label at the point times a tuple. -/
abbrev mulFixed (K : 𝒟) (x : LabelTuple 𝒟 𝒲) : LabelTuple 𝒟 𝒲 :=
  ⟨K ⊗ x.fixed, x.length, x.moving⟩

/-- A label that moves times a tuple. -/
abbrev mulMoving (W : 𝒲) (x : LabelTuple 𝒟 𝒲) : LabelTuple 𝒟 𝒲 :=
  ⟨x.fixed, x.length + 1, Fin.cons W x.moving⟩

end LabelTuple

/-- The tensor product of a tuple of identities. -/
theorem tensorTupleMap_id {n : ℕ} (X : Fin n → 𝒞) :
    tensorTupleMap (fun i => 𝟙 (X i)) = 𝟙 (tensorTuple X) :=
  (tensorTuples 𝒞 n).map_id X

section Maps

variable [BraidedCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.OplaxMonoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal]
  {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} (ι : e ⋙ Ψ ⟶ j ⋙ C)

/-- **Maps of products of tuples**: they are built from maps of labels, exchanges of neighbours,
labels that begin to move, and moving labels that come together. -/
inductive IsTupleMap : ∀ {x y : LabelTuple 𝒟 𝒲}, (x.product Ψ C ⟶ y.product Ψ C) → Prop
  | comp {x y z : LabelTuple 𝒟 𝒲} {f : x.product Ψ C ⟶ y.product Ψ C}
      {g : y.product Ψ C ⟶ z.product Ψ C} (hf : IsTupleMap f) (hg : IsTupleMap g) :
      IsTupleMap (f ≫ g)
  | map {K K' : 𝒟} (f : K ⟶ K') {n : ℕ} {W W' : Fin n → 𝒲} (g : ∀ i, W i ⟶ W' i) :
      IsTupleMap (x := ⟨K, n, W⟩) (y := ⟨K', n, W'⟩)
        (Ψ.map f ⊗ₘ tensorTupleMap fun i => C.map (g i))
  | exchange (K : 𝒟) {n : ℕ} (W : Fin (n + 1) → 𝒲) (i : Fin n) :
      IsTupleMap (x := ⟨K, n + 1, W⟩) (y := ⟨K, n + 1, fun j => W (exchangeIndex i j)⟩)
        (Ψ.obj K ◁ exchangeFactors i fun j => C.obj (W j))
  | insert (K : 𝒟) (J : 𝒥) {n : ℕ} (W : Fin n → 𝒲) :
      IsTupleMap (x := ⟨K ⊗ e.obj J, n, W⟩) (y := ⟨K, n + 1, Fin.cons (j.obj J) W⟩)
        ((δ Ψ K (e.obj J) ≫ Ψ.obj K ◁ ι.app J) ▷ tensorTuple (fun i => C.obj (W i)) ≫
          (α_ _ _ _).hom)
  | join (K : 𝒟) (W₀ W₁ : 𝒲) {n : ℕ} (W : Fin n → 𝒲) :
      IsTupleMap (x := ⟨K, n + 1, Fin.cons (W₀ ⊗ W₁) W⟩)
        (y := ⟨K, n + 2, Fin.cons W₀ (Fin.cons W₁ W)⟩)
        (Ψ.obj K ◁ (δ C W₀ W₁ ▷ tensorTuple (fun i => C.obj (W i)) ≫ (α_ _ _ _).hom))

/-- **Functors that agree on tuples agree on maps of tuples.** -/
theorem AgreeOnTuples.exists_iso {ι : e ⋙ Ψ ⟶ j ⋙ C} {F F' : 𝒞 ⥤ 𝒰} (h : AgreeOnTuples ι F F') :
    ∃ φ : ∀ x : LabelTuple 𝒟 𝒲, F.obj (x.product Ψ C) ≅ F'.obj (x.product Ψ C),
      ∀ {x y} {f : x.product Ψ C ⟶ y.product Ψ C}, IsTupleMap ι f →
        F.map f ≫ (φ y).hom = (φ x).hom ≫ F'.map f := by
  obtain ⟨Φ, h₁, h₂, h₃⟩ := h
  refine ⟨fun x => (Φ x.length).app (x.fixed, x.moving), fun {x y f} hf => ?_⟩
  induction hf with
  | comp hf hg ih ih' =>
    rw [Functor.map_comp, Category.assoc, ih', ← Category.assoc, ih, Category.assoc,
      Functor.map_comp]
  | map f g => exact (Φ _).hom.naturality (X := (_, _)) (Y := (_, _)) (f, g)
  | exchange K W i => exact h₁ _ i K W
  | insert K J W => exact h₂ _ K J W
  | join K W₀ W₁ W => exact h₃ _ K W₀ W₁ W

/-- Maps of labels are maps of tuples. -/
theorem isTupleMap_cons {K K' : 𝒟} (f : K ⟶ K') {W₀ W₁ : 𝒲} (f₀ : W₀ ⟶ W₁) {n : ℕ}
    {W W' : Fin n → 𝒲} (g : ∀ i, W i ⟶ W' i) :
    IsTupleMap ι (x := ⟨K, n + 1, Fin.cons W₀ W⟩) (y := ⟨K', n + 1, Fin.cons W₁ W'⟩)
      (Ψ.map f ⊗ₘ C.map f₀ ⊗ₘ tensorTupleMap fun i => C.map (g i)) :=
  .map (W := Fin.cons W₀ W) (W' := Fin.cons W₁ W') f (Fin.cases f₀ g)

/-- Maps of the label at the point are maps of tuples. -/
theorem isTupleMap_fixed {K K' : 𝒟} (f : K ⟶ K') {n : ℕ} (W : Fin n → 𝒲) :
    IsTupleMap ι (x := ⟨K, n, W⟩) (y := ⟨K', n, W⟩)
      (Ψ.map f ▷ tensorTuple fun i => C.obj (W i)) := by
  have h : (Ψ.map f ⊗ₘ tensorTupleMap fun i => C.map (𝟙 (W i))) =
      Ψ.map f ▷ tensorTuple fun i => C.obj (W i) := by
    simp [tensorTupleMap_id]
  exact h ▸ IsTupleMap.map f fun i => 𝟙 (W i)

/-- Maps of the first label that moves are maps of tuples. -/
theorem isTupleMap_moving (K : 𝒟) {W₀ W₁ : 𝒲} (f : W₀ ⟶ W₁) {n : ℕ} (W : Fin n → 𝒲) :
    IsTupleMap ι (x := ⟨K, n + 1, Fin.cons W₀ W⟩) (y := ⟨K, n + 1, Fin.cons W₁ W⟩)
      (Ψ.obj K ◁ C.map f ▷ tensorTuple fun i => C.obj (W i)) := by
  have h : (Ψ.map (𝟙 K) ⊗ₘ C.map f ⊗ₘ tensorTupleMap fun i => C.map (𝟙 (W i))) =
      Ψ.obj K ◁ C.map f ▷ tensorTuple fun i => C.obj (W i) := by
    simp [tensorTupleMap_id]
  exact h ▸ isTupleMap_cons ι (𝟙 K) f fun i => 𝟙 (W i)

variable {ι}

/-- Maps to equal tuples. -/
theorem IsTupleMap.of_heq {x y y' : LabelTuple 𝒟 𝒲} (h : y = y')
    {f : x.product Ψ C ⟶ y.product Ψ C} {f' : x.product Ψ C ⟶ y'.product Ψ C}
    (hf : IsTupleMap ι f) (e : HEq f f') : IsTupleMap ι f' := by
  subst h
  exact eq_of_heq e ▸ hf

variable (ι)

/-- The first two labels that move change places. -/
theorem isTupleMap_swapFirst (K : 𝒟) (W₀ W₁ : 𝒲) {n : ℕ} (W : Fin n → 𝒲) :
    IsTupleMap ι (x := ⟨K, n + 2, Fin.cons W₀ (Fin.cons W₁ W)⟩)
      (y := ⟨K, n + 2, Fin.cons W₁ (Fin.cons W₀ W)⟩)
        (Ψ.obj K ◁ swapFirst (C.obj W₀) (C.obj W₁) (tensorTuple fun i => C.obj (W i))) :=
  .of_heq (congrArg (LabelTuple.mk K _) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (.exchange K (Fin.cons W₀ (Fin.cons W₁ W)) 0) HEq.rfl

/-- Neighbours behind the first label that moves change places. -/
theorem isTupleMap_exchange_cons (K : 𝒟) (W₀ : 𝒲) {n : ℕ} (W : Fin (n + 1) → 𝒲) (i : Fin n) :
    IsTupleMap ι (x := ⟨K, n + 2, Fin.cons W₀ W⟩)
      (y := ⟨K, n + 2, Fin.cons W₀ fun j => W (exchangeIndex i j)⟩)
        (Ψ.obj K ◁ C.obj W₀ ◁ exchangeFactors i fun j => C.obj (W j)) :=
  .of_heq (congrArg (LabelTuple.mk K _) (funext (Fin.cases rfl fun _ => rfl)))
    (.exchange K (Fin.cons W₀ W) i.succ) HEq.rfl

/-- The second and the third label that move change places. -/
theorem isTupleMap_swapSecond (K : 𝒟) (W₀ W₁ W₂ : 𝒲) {n : ℕ} (W : Fin n → 𝒲) :
    IsTupleMap ι (x := ⟨K, n + 3, Fin.cons W₀ (Fin.cons W₁ (Fin.cons W₂ W))⟩)
      (y := ⟨K, n + 3, Fin.cons W₀ (Fin.cons W₂ (Fin.cons W₁ W))⟩)
        (Ψ.obj K ◁ C.obj W₀ ◁ swapFirst (C.obj W₁) (C.obj W₂)
          (tensorTuple fun i => C.obj (W i))) :=
  .of_heq (congrArg (LabelTuple.mk K _)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
    (isTupleMap_exchange_cons ι K W₀ (Fin.cons W₁ (Fin.cons W₂ W)) 0) HEq.rfl

end Maps

section Products

variable [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal]
  {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C} {x y : LabelTuple 𝒟 𝒲}
  {f : x.product Ψ C ⟶ y.product Ψ C}

/-- **A label at the point times a map of tuples** is a map of tuples. -/
theorem IsTupleMap.exists_mulFixed (hf : IsTupleMap ι f) (K : 𝒟) :
    ∃ g : (x.mulFixed K).product Ψ C ⟶ (y.mulFixed K).product Ψ C, IsTupleMap ι g ∧
      Ψ.obj K ◁ f ≫ mulFirst Ψ K y.fixed _ = mulFirst Ψ K x.fixed _ ≫ g := by
  induction hf with
  | comp hf hg ih ih' =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := ih'
    exact ⟨a ≫ b, ha.comp hb, whiskerLeft_comp_square ha' hb'⟩
  | map f g => exact ⟨_, .map (K ◁ f) g, whiskerLeft_tensorHom_mulFirst ..⟩
  | exchange K' W i => exact ⟨_, .exchange (K ⊗ K') W i, whiskerLeft_whiskerLeft_mulFirst ..⟩
  | insert K' J W =>
    exact ⟨_, (isTupleMap_fixed ι (α_ _ _ _).inv W).comp (.insert (K ⊗ K') J W),
      whiskerLeft_cut_comp_mulFirst Ψ K K' (e.obj J) (ι.app J) _⟩
  | join K' W₀ W₁ W => exact ⟨_, .join (K ⊗ K') W₀ W₁ W, whiskerLeft_whiskerLeft_mulFirst ..⟩

/-- **A label that moves times a map of tuples** is a map of tuples. -/
theorem IsTupleMap.exists_mulMoving (hf : IsTupleMap ι f) (V : 𝒲) :
    ∃ g : (x.mulMoving V).product Ψ C ⟶ (y.mulMoving V).product Ψ C, IsTupleMap ι g ∧
      C.obj V ◁ f ≫ swapFirst (C.obj V) (Ψ.obj y.fixed) (tensorTuple fun i => C.obj (y.moving i)) =
        swapFirst (C.obj V) (Ψ.obj x.fixed) (tensorTuple fun i => C.obj (x.moving i)) ≫ g := by
  induction hf with
  | comp hf hg ih ih' =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := ih'
    exact ⟨a ≫ b, ha.comp hb, whiskerLeft_comp_square ha' hb'⟩
  | map f g =>
    refine ⟨_, isTupleMap_cons ι f (𝟙 V) g, (whiskerLeft_tensorHom_swapFirst ..).trans ?_⟩
    have h {T T' : 𝒞} (t : T ⟶ T') : C.obj V ◁ t = C.map (𝟙 V) ⊗ₘ t := by simp
    exact congrArg (fun a => _ ≫ (Ψ.map f ⊗ₘ a)) (h _)
  | exchange K W i =>
    exact ⟨_, isTupleMap_exchange_cons ι K V W i, whiskerLeft_whiskerLeft_swapFirst ..⟩
  | insert K J W =>
    exact ⟨_, .comp (.insert K J (Fin.cons V W)) (isTupleMap_swapFirst ι K _ _ W),
      whiskerLeft_cut_comp_swapFirst ..⟩
  | join K W₀ W₁ W =>
    exact ⟨_, (isTupleMap_swapFirst ι K V (W₀ ⊗ W₁) W).comp ((IsTupleMap.join K W₀ W₁
      (Fin.cons V W)).comp ((isTupleMap_swapSecond ι K W₀ W₁ V W).comp
        (isTupleMap_swapFirst ι K W₀ V (Fin.cons W₁ W)))),
      whiskerLeft_whiskerLeft_cut_comp_swapFirst ..⟩

end Products

end SatakeTheory.MainEquivalence

end
