import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Coordinates given by maps from the unit

A map from the unit of a monoidal category to an object `A` gives a coordinate of the maps from the
products of `A`, and a natural map from the internal homomorphisms from `A` to the identity.  This
file computes these natural maps on products, and finds objects for which maps from products of `A`
are given by arbitrary values of some coordinates.

## Main definitions

* `SatakeTheory.CoarseFunctor.coordAt`: the coordinate given by a map from the unit.
* `SatakeTheory.CoarseFunctor.evalAt`: the same as a natural map from internal homomorphisms.
* `SatakeTheory.CoarseFunctor.HasCoordinates`: maps that are given by arbitrary coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.evalAt_comp_evalAt`: iterated internal homomorphisms.
* `SatakeTheory.CoarseFunctor.hasCoordinates_of_isZero`: objects without coordinates.
* `SatakeTheory.CoarseFunctor.HasCoordinates.of_distinguished`: coordinates and triangles.
-/

universe w v

open CategoryTheory Limits MonoidalCategory Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type v} [Category.{w} D] [MonoidalCategory D] {A B C U : D}

/-- The coordinate of a map from a product along a map from the unit. -/
def coordAt (c : 𝟙_ D ⟶ A) {Y N : D} (g : A ⊗ Y ⟶ N) : Y ⟶ N :=
  (λ_ Y).inv ≫ c ▷ Y ≫ g

/-- Coordinates along a composite map. -/
theorem coordAt_comp (c : 𝟙_ D ⟶ A) (q : A ⟶ B) {Y N : D} (g : B ⊗ Y ⟶ N) :
    coordAt (c ≫ q) g = coordAt c (q ▷ Y ≫ g) := by
  simp [coordAt]

/-- Coordinates are natural. -/
theorem comp_coordAt (c : 𝟙_ D ⟶ A) {Y Y' N : D} (f : Y' ⟶ Y) (g : A ⊗ Y ⟶ N) :
    f ≫ coordAt c g = coordAt c (A ◁ f ≫ g) := by
  rw [coordAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, coordAt]

section Internal

variable [Closed A]

/-- A map from the unit evaluates internal homomorphisms. -/
def evalAt (c : 𝟙_ D ⟶ A) : ihom A ⟶ 𝟭 D where
  app N := coordAt c ((ihom.ev A).app N)
  naturality N N' f := by
    rw [comp_coordAt, ihom.ev_naturality]
    simp [coordAt]

/-- The evaluation of a map to internal homomorphisms. -/
theorem comp_evalAt_app (c : 𝟙_ D ⟶ A) {Y N : D} (f : Y ⟶ (ihom A).obj N) :
    f ≫ (evalAt c).app N = coordAt c (MonoidalClosed.uncurry f) :=
  comp_coordAt c f _

variable [Closed B]

/-- Evaluation after the restriction along a map. -/
theorem pre_comp_evalAt (s : B ⟶ A) (c : 𝟙_ D ⟶ B) :
    MonoidalClosed.pre s ≫ evalAt c = evalAt (c ≫ s) := by
  ext N
  refine (comp_evalAt_app c _).trans ?_
  rw [MonoidalClosed.uncurry_pre, ← coordAt_comp]
  rfl

variable (A B) in
/-- The evaluation of iterated internal homomorphisms. -/
def evTensor (N : D) : (B ⊗ A) ⊗ (ihom A).obj ((ihom B).obj N) ⟶ N :=
  (α_ _ _ _).hom ≫ B ◁ (ihom.ev A).app _ ≫ (ihom.ev B).app N

variable [Closed C]

/-- Iterated internal homomorphisms restrict along a map to the product. -/
def curryTensor (s : C ⟶ B ⊗ A) (N : D) : (ihom A).obj ((ihom B).obj N) ⟶ (ihom C).obj N :=
  MonoidalClosed.curry (s ▷ _ ≫ evTensor A B N)

/-- Iterated internal homomorphisms restrict along a map to the product, as a natural map. -/
def preTensor (s : C ⟶ B ⊗ A) : ihom B ⋙ ihom A ⟶ ihom C where
  app := curryTensor s
  naturality N N' f := by
    change (ihom A).map ((ihom B).map f) ≫ curryTensor s N' = curryTensor s N ≫ (ihom C).map f
    rw [curryTensor, curryTensor, ← MonoidalClosed.curry_natural_left,
      ← MonoidalClosed.curry_natural_right, whisker_exchange_assoc, Category.assoc]
    refine congrArg (fun g => MonoidalClosed.curry (_ ≫ g)) ?_
    rw [evTensor, evTensor, tensor_whiskerLeft]
    simp [← whiskerLeft_comp_assoc]

/-- The evaluation of iterated internal homomorphisms at a map to the product. -/
theorem preTensor_app_comp_evalAt (s : C ⟶ B ⊗ A) (c : 𝟙_ D ⟶ C) (N : D) :
    (preTensor s).app N ≫ (evalAt c).app N = coordAt (c ≫ s) (evTensor A B N) := by
  refine (comp_evalAt_app c _).trans ?_
  rw [coordAt_comp]
  exact congrArg _ (MonoidalClosed.uncurry_curry _)

/-- **Iterated evaluations** are evaluations at a map to the product. -/
theorem evalAt_comp_evalAt (a : 𝟙_ D ⟶ A) (b : 𝟙_ D ⟶ B) (N : D) :
    (evalAt a).app ((ihom B).obj N) ≫ (evalAt b).app N =
      coordAt ((λ_ (𝟙_ D)).inv ≫ (b ⊗ₘ a)) (evTensor A B N) := by
  have h : ((λ_ (𝟙_ D)).inv ≫ (b ⊗ₘ a)) ▷ (ihom A).obj ((ihom B).obj N) ≫ (α_ _ _ _).hom =
      (λ_ _).inv ≫ _ ◁ (a ▷ _) ≫ b ▷ _ := by
    rw [tensorHom_def']
    simp
  rw [coordAt, evTensor, reassoc_of% h]
  change ((λ_ _).inv ≫ a ▷ _ ≫ (ihom.ev A).app _) ≫ (λ_ _).inv ≫ b ▷ _ ≫ (ihom.ev B).app N = _
  rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

end Internal

section Linear

variable [Preadditive D]

/-- Coordinates are additive. -/
theorem coordAt_add (c : 𝟙_ D ⟶ A) {Y N : D} (g g' : A ⊗ Y ⟶ N) :
    coordAt c (g + g') = coordAt c g + coordAt c g' := by
  simp [coordAt]

/-- Coordinates of zero. -/
theorem coordAt_zero (c : 𝟙_ D ⟶ A) {Y N : D} : coordAt c (0 : A ⊗ Y ⟶ N) = 0 := by
  simp [coordAt]

variable [MonoidalPreadditive D]

/-- The evaluation at a sum. -/
theorem add_coordAt (c c' : 𝟙_ D ⟶ A) {Y N : D} (g : A ⊗ Y ⟶ N) :
    coordAt (c + c') g = coordAt c g + coordAt c' g := by
  simp [coordAt]

/-- The evaluation at a finite sum. -/
theorem sum_coordAt {ι : Type*} (F : Finset ι) (c : ι → (𝟙_ D ⟶ A)) {Y N : D} (g : A ⊗ Y ⟶ N) :
    coordAt (∑ i ∈ F, c i) g = ∑ i ∈ F, coordAt (c i) g :=
  map_sum (AddMonoidHom.mk' (fun c : 𝟙_ D ⟶ A => coordAt c g) fun c c' => add_coordAt c c' g) c F

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

variable (A) in
/-- The evaluation of internal homomorphisms is linear in the map from the unit. -/
def evalHom [Closed A] : (𝟙_ D ⟶ A) →ₗ[k] (ihom A ⟶ 𝟭 D) where
  toFun := evalAt
  map_add' c c' := by
    ext N
    exact add_coordAt _ _ _
  map_smul' a c := by
    ext N
    change coordAt (a • c) _ = a • coordAt c _
    simp [coordAt]

end Linear

variable {ι κ : Type*} {S : ObjectProperty D}

/-- Maps from the unit to an object are **coordinates** for the maps from its products to the
objects with a property. -/
def HasCoordinates (S : ObjectProperty D) (c : ι → (𝟙_ D ⟶ A)) : Prop :=
  ∀ N, S N → ∀ Y, Function.Bijective fun (g : A ⊗ Y ⟶ N) i => coordAt (c i) g

/-- Coordinates may be renamed. -/
theorem HasCoordinates.of_bijective {c : ι → (𝟙_ D ⟶ A)} {e : κ → ι} (he : Function.Bijective e)
    (h : HasCoordinates S fun i => c (e i)) : HasCoordinates S c := fun N hN Y =>
  (Function.Bijective.of_comp_iff' ((Equiv.ofBijective e he).arrowCongr
    (Equiv.refl (Y ⟶ N))).symm.bijective _).1 (h N hN Y)

/-- Coordinates of internal homomorphisms. -/
theorem HasCoordinates.bijective_comp_evalAt [Closed A] {c : ι → (𝟙_ D ⟶ A)}
    (h : HasCoordinates S c) {N : D} (hN : S N) (Y : D) :
    Function.Bijective fun (f : Y ⟶ (ihom A).obj N) i => f ≫ (evalAt (c i)).app N := by
  simp only [comp_evalAt_app]
  exact (h N hN Y).comp ((ihom.adjunction A).homEquiv _ _).symm.bijective

variable [Preadditive D]

/-- Maps with zero coordinates are zero. -/
theorem HasCoordinates.eq_zero {c : ι → (𝟙_ D ⟶ A)} (h : HasCoordinates S c) {N Y : D} (hN : S N)
    {g : A ⊗ Y ⟶ N} (hg : ∀ i, coordAt (c i) g = 0) : g = 0 :=
  (h N hN Y).1 (funext fun i => (hg i).trans (coordAt_zero _).symm)

/-- There are no internal homomorphisms iff there are no maps from products. -/
theorem isZero_ihom_iff_subsingleton [Closed A] {N : D} :
    IsZero ((ihom A).obj N) ↔ ∀ Y, Subsingleton (A ⊗ Y ⟶ N) := by
  refine ⟨fun h Y => ((ihom.adjunction A).homEquiv Y N).subsingleton_congr.2
    ⟨fun _ _ => h.eq_of_tgt _ _⟩, fun h => (IsZero.iff_id_eq_zero _).2 ?_⟩
  exact (((ihom.adjunction A).homEquiv _ N).subsingleton_congr.1 (h _)).elim _ _

/-- An object without internal homomorphisms has no coordinates. -/
theorem hasCoordinates_of_isZero [Closed A] [IsEmpty ι] (h : ∀ N, S N → IsZero ((ihom A).obj N))
    (c : ι → (𝟙_ D ⟶ A)) : HasCoordinates S c := fun N hN Y => by
  have := isZero_ihom_iff_subsingleton.1 (h N hN) Y
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Internal homomorphisms keep the objects without internal homomorphisms from `B`. -/
theorem isZero_ihom_ihom [BraidedCategory D] [Closed A] [Closed B] {N : D}
    (h : IsZero ((ihom B).obj N)) : IsZero ((ihom B).obj ((ihom A).obj N)) := by
  rw [isZero_ihom_iff_subsingleton] at h ⊢
  intro Y
  let e : A ⊗ B ⊗ Y ≅ B ⊗ A ⊗ Y :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ A B) Y ≪≫ α_ _ _ _
  exact (((ihom.adjunction A).homEquiv (B ⊗ Y) N).symm.trans e.homFromEquiv).subsingleton_congr.2
    (h (A ⊗ Y))

/-- A finite sum of copies of the unit has the obvious coordinates. -/
theorem hasCoordinates_biproduct [MonoidalPreadditive D] {ι : Type} [Finite ι]
    [HasBiproduct fun _ : ι => 𝟙_ D] :
    HasCoordinates S (biproduct.ι fun _ : ι => 𝟙_ D) := fun N _ Y => by
  classical
  have := Fintype.ofFinite ι
  let f : ι → D := fun _ => 𝟙_ D
  refine Function.bijective_iff_has_inverse.2
    ⟨fun b => ∑ i, biproduct.π f i ▷ Y ≫ (λ_ Y).hom ≫ b i, fun g => ?_, fun b => ?_⟩
  · have h (i : ι) : biproduct.π f i ▷ Y ≫ (λ_ Y).hom ≫ coordAt (biproduct.ι f i) g =
        (biproduct.π f i ≫ biproduct.ι f i) ▷ Y ≫ g := by
      simp [coordAt]
    refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
    have h' : ∑ i, biproduct.π f i ≫ biproduct.ι f i = 𝟙 _ := biproduct.total
    rw [← Preadditive.sum_comp, ← sum_whiskerRight, h', id_whiskerRight, Category.id_comp]
  · refine funext fun j => ?_
    beta_reduce
    rw [coordAt, Preadditive.comp_sum, Preadditive.comp_sum]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
    · simp [f, ← comp_whiskerRight_assoc]
    · simp [f, ← comp_whiskerRight_assoc, biproduct.ι_π_ne _ hi.symm]

/-- The objects without internal homomorphisms from an object are stable under shifts. -/
theorem isStableUnderShift_isZero_ihom [BraidedCategory D] [HasShift D ℤ]
    [∀ M : D, (tensorRight M).CommShift ℤ] (B : D) [Closed B] :
    ObjectProperty.IsStableUnderShift (fun N : D => IsZero ((ihom B).obj N)) ℤ where
  isStableUnderShiftBy a := ⟨fun N (h : IsZero ((ihom B).obj N)) => by
    change IsZero ((ihom B).obj (N⟦a⟧))
    rw [isZero_ihom_iff_subsingleton] at h ⊢
    intro Y
    let e : (B ⊗ Y)⟦-a⟧ ≅ B ⊗ Y⟦-a⟧ := (shiftFunctor D (-a)).mapIso (β_ B Y) ≪≫
      ((tensorRight B).commShiftIso (-a)).symm.app Y ≪≫ β_ _ _
    have : Subsingleton ((B ⊗ Y)⟦-a⟧ ⟶ N⟦a⟧⟦-a⟧) :=
      (e.homFromEquiv.trans (shiftShiftNeg N a).homToEquiv).subsingleton_congr.2 (h _)
    exact ⟨fun f g => (shiftFunctor D (-a)).map_injective (Subsingleton.elim _ _)⟩⟩

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

omit [MonoidalCategory D] in
/-- A map on the first object of a triangle extends to the second one if its shift vanishes on the
third one. -/
theorem exists_comp_eq_of_distinguished {δ : B ⟶ U⟦(1 : ℤ)⟧} {m : U ⟶ A} {q : A ⟶ B}
    (hT : Triangle.mk m q δ ∈ distTriang D) {N : D} (h : U ⟶ N) (hh : δ ≫ h⟦(1 : ℤ)⟧' = 0) :
    ∃ g : A ⟶ N, m ≫ g = h := by
  obtain ⟨g, hg⟩ : ∃ g : A⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧, h⟦(1 : ℤ)⟧' = -(m⟦(1 : ℤ)⟧' ≫ g) :=
    (Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ hh).imp fun g hg =>
      hg.trans (Preadditive.neg_comp _ _)
  obtain ⟨g, rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective g
  refine ⟨-g, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
  rw [hg, Preadditive.comp_neg, Functor.map_neg, Functor.map_comp]

variable [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]

/-- **Coordinates for the ends of a triangle** give coordinates for the object in the middle. -/
theorem HasCoordinates.of_distinguished [S.IsStableUnderShift ℤ] {a : ι → (𝟙_ D ⟶ U)}
    {c : κ → (𝟙_ D ⟶ A)} {m : U ⟶ A} {q : A ⟶ B} {δ : B ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk m q δ ∈ distTriang D) (ha : HasCoordinates S a)
    (hc : HasCoordinates S fun s => c s ≫ q) :
    HasCoordinates S (Sum.elim (fun i => a i ≫ m) c) := by
  intro N hN Y
  obtain ⟨δ', hT'⟩ : ∃ δ', Triangle.mk (m ▷ Y) (q ▷ Y) δ' ∈ distTriang D :=
    ⟨_, (tensorRight Y).map_distinguished _ hT⟩
  have hmq : m ▷ Y ≫ q ▷ Y = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  have hqδ : q ▷ Y ≫ δ' = 0 := comp_distTriang_mor_zero₂₃ _ hT'
  constructor
  · refine (injective_iff_map_eq_zero (AddMonoidHom.mk' (fun (g : A ⊗ Y ⟶ N) i =>
      coordAt (Sum.elim (fun i => a i ≫ m) c i) g) fun g g' => funext fun i =>
        coordAt_add _ g g')).2 fun g hg => ?_
    have h₁ : m ▷ Y ≫ g = 0 := ha.eq_zero hN fun i => by
      rw [← coordAt_comp]
      exact congrFun hg (.inl i)
    obtain ⟨g', rfl⟩ : ∃ g', g = q ▷ Y ≫ g' := Triangle.yoneda_exact₂ _ hT' g h₁
    have h₂ : g' = 0 := hc.eq_zero hN fun s => by
      rw [coordAt_comp]
      exact congrFun hg (.inr s)
    rw [h₂, comp_zero]
  · intro b
    obtain ⟨h, hh⟩ := (ha N hN Y).2 fun i => b (.inl i)
    obtain ⟨g, hg⟩ := exists_comp_eq_of_distinguished hT' h <|
      hc.eq_zero (S.le_shift (1 : ℤ) _ hN) fun s => by
        rw [coordAt_comp, reassoc_of% hqδ, zero_comp, coordAt_zero]
    obtain ⟨g', hg'⟩ := (hc N hN Y).2 fun s => b (.inr s) - coordAt (c s) g
    refine ⟨g + q ▷ Y ≫ g', funext fun i => ?_⟩
    obtain i | s := i
    · change coordAt (a i ≫ m) (g + q ▷ Y ≫ g') = _
      rw [coordAt_comp, Preadditive.comp_add, hg, reassoc_of% hmq, zero_comp, add_zero]
      exact congrFun hh i
    · change coordAt (c s) (g + q ▷ Y ≫ g') = _
      have h' : coordAt (c s ≫ q) g' = b (.inr s) - coordAt (c s) g := congrFun hg' s
      rw [coordAt_add, ← coordAt_comp, h', add_sub_cancel]

end SatakeTheory.CoarseFunctor

end
