/-
The tensorator that a family of isomorphisms between functionals gives.
-/
import Canon.Lemmas.StatementNotions.Functional.Words
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The tensorator of a family of functionals

In a category with duals a morphism is known from the functionals of the products of its target
with all letters.  Isomorphisms between the functionals of words therefore give an isomorphism
`G X ⊗ G Y ≅ G (X ⊗ Y)`, and a natural endomorphism of the identity functors that projects to the
unit shows that it corresponds to the identity on the functionals of every word.

## Main results

* `StatementNotions.Functional.eq_of_functionals`, `exists_iso_of_functionals`: functionals of
  products with letters determine a morphism.
* `StatementNotions.Functional.Family.corr_of_letters`: morphisms that correspond on the functionals
  of products with letters correspond.
* `StatementNotions.Functional.Family.exists_tensorator`: the tensorator.
-/

open CategoryTheory MonoidalCategory

universe v v₀ u u₀ w t

namespace StatementNotions.Functional

section Represent

variable {B : Type u₀} [Category.{v₀} B] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  (G : B ⥤ A)

/-- A morphism from its pairing with the dual of its target. -/
theorem eq_of_evaluation {a a' d : A} [ExactPairing d a] (f : a' ⟶ a) :
    (ρ_ a').inv ≫ a' ◁ η_ d a ≫ (α_ a' d a).inv ≫ (f ▷ d ≫ ε_ d a) ▷ a ≫ (λ_ a).hom = f := by
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- Functionals of a product with the letters of an essentially surjective functor detect the
first factor. -/
theorem eq_of_functionals [G.EssSurj] {a a' d : A} [ExactPairing d a] {j j' : a' ⟶ a}
    (h : ∀ (W : B) (φ : a ⊗ G.obj W ⟶ 𝟙_ A), j ▷ G.obj W ≫ φ = j' ▷ G.obj W ≫ φ) : j = j' := by
  let i := G.objObjPreimageIso d
  have h₁ := h (G.objPreimage d) (a ◁ i.hom ≫ ε_ d a)
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc] at h₁
  have h₂ := (cancel_epi (a' ◁ i.hom)).1 h₁
  rw [← eq_of_evaluation (d := d) j, ← eq_of_evaluation (d := d) j', h₂]

/-- A natural map of functionals of products with the letters of a full and essentially
surjective functor is given by a morphism of the first factors. -/
theorem exists_of_functionals [G.EssSurj] [G.Full] {a a' d : A} [ExactPairing d a]
    (N : ∀ W : B, (a ⊗ G.obj W ⟶ 𝟙_ A) → (a' ⊗ G.obj W ⟶ 𝟙_ A))
    (hN : ∀ {V W : B} (g : V ⟶ W) (φ : a ⊗ G.obj W ⟶ 𝟙_ A),
      N V (a ◁ G.map g ≫ φ) = a' ◁ G.map g ≫ N W φ) :
    ∃ j : a' ⟶ a, ∀ W φ, N W φ = j ▷ G.obj W ≫ φ := by
  let W₀ := G.objPreimage d
  let i : G.obj W₀ ≅ d := G.objObjPreimageIso d
  let κ : a' ⊗ d ⟶ 𝟙_ A := a' ◁ i.inv ≫ N W₀ (a ◁ i.hom ≫ ε_ d a)
  let j : a' ⟶ a := (ρ_ a').inv ≫ a' ◁ η_ d a ≫ (α_ a' d a).inv ≫ κ ▷ a ≫ (λ_ a).hom
  have hj : j ▷ d ≫ ε_ d a = κ := by
    refine Eq.trans ?_ ((tensorRightHomEquiv a' d a (𝟙_ A)).symm_apply_apply κ)
    change ((ρ_ a').inv ≫ a' ◁ η_ d a ≫ (α_ a' d a).inv ≫ κ ▷ a ≫ (λ_ a).hom) ▷ d ≫ ε_ d a =
      ((ρ_ a').inv ≫ a' ◁ η_ d a ≫ (α_ a' d a).inv ≫ κ ▷ a) ▷ d ≫ (α_ _ _ _).hom ≫
        𝟙_ A ◁ ε_ d a ≫ (ρ_ _).hom
    simp [← unitors_equal]
  refine ⟨j, fun W φ => ?_⟩
  -- every functional factors through the evaluation
  obtain ⟨g, hg⟩ : ∃ g : G.obj W ⟶ d, φ = a ◁ g ≫ ε_ d a := by
    refine ⟨tensorLeftHomEquiv (G.obj W) d a (𝟙_ A) φ ≫ (ρ_ d).hom, ?_⟩
    refine ((tensorLeftHomEquiv (G.obj W) d a (𝟙_ A)).symm_apply_apply φ).symm.trans ?_
    change a ◁ tensorLeftHomEquiv (G.obj W) d a (𝟙_ A) φ ≫ (α_ _ _ _).inv ≫ ε_ d a ▷ _ ≫
      (λ_ _).hom = _
    simp only [whiskerLeft_comp, Category.assoc, unitors_equal, rightUnitor_naturality]
    simp
  obtain ⟨g₀, hg₀⟩ := G.map_surjective (g ≫ i.inv)
  have hg₁ : g = G.map g₀ ≫ i.hom := by
    simp [hg₀]
  rw [hg, hg₁, whiskerLeft_comp, Category.assoc, hN g₀ (a ◁ i.hom ≫ ε_ d a)]
  have hκ : N W₀ (a ◁ i.hom ≫ ε_ d a) = a' ◁ i.hom ≫ κ := by
    simp [κ]
  rw [hκ, ← hj, ← whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- A natural bijection of functionals of products with the letters of a full and essentially
surjective functor is given by an isomorphism of the first factors. -/
theorem exists_iso_of_functionals [G.EssSurj] [G.Full] {a a' d d' : A} [ExactPairing d a]
    [ExactPairing d' a'] (N : ∀ W : B, (a ⊗ G.obj W ⟶ 𝟙_ A) ≃ (a' ⊗ G.obj W ⟶ 𝟙_ A))
    (hN : ∀ {V W : B} (g : V ⟶ W) (φ : a ⊗ G.obj W ⟶ 𝟙_ A),
      N V (a ◁ G.map g ≫ φ) = a' ◁ G.map g ≫ N W φ) :
    ∃ j : a' ≅ a, ∀ W φ, N W φ = j.hom ▷ G.obj W ≫ φ := by
  obtain ⟨j, hj⟩ := exists_of_functionals G (d := d) (fun W => N W) hN
  obtain ⟨j', hj'⟩ := exists_of_functionals G (d := d') (fun W => (N W).symm) fun {V W} g φ => by
    rw [Equiv.symm_apply_eq, hN, Equiv.apply_symm_apply]
  refine ⟨⟨j, j', eq_of_functionals G (d := d') fun W φ => ?_,
    eq_of_functionals G (d := d) fun W φ => ?_⟩, hj⟩
  · rw [comp_whiskerRight, Category.assoc, ← hj', ← hj, Equiv.apply_symm_apply, id_whiskerRight,
      Category.id_comp]
  · rw [comp_whiskerRight, Category.assoc, ← hj, ← hj', Equiv.symm_apply_apply, id_whiskerRight,
      Category.id_comp]

end Represent

section Letters

variable {k : Type w} [Field k]
  {B : Type u₀} [Category.{v₀} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {G : B ⥤ A} {e₀ : 𝟭 B ⟶ 𝟭 B} {e : 𝟭 A ⟶ 𝟭 A} (T : Family.{v, v₀, u, u₀, w, t} k G e₀ e)

variable (k) in
/-- A natural endomorphism of the identity whose values factor through sums of the unit object. -/
def FactorsThroughUnit (e : 𝟭 A ⟶ 𝟭 A) : Prop :=
  ∀ X : A, e.app X ∈ Submodule.span k {f : X ⟶ X | ∃ (a : X ⟶ 𝟙_ A) (b : 𝟙_ A ⟶ X), f = a ≫ b}

variable (k) in
/-- The endomorphisms of the object are the scalars. -/
def IsScalarObject (X : A) : Prop :=
  ∀ f : X ⟶ X, ∃ t : k, f = t • 𝟙 X

variable (k) in
/-- The object is a sum of scalar objects. -/
def IsScalarSum (R : A) : Prop :=
  𝟙 R ∈ Submodule.span k {f : R ⟶ R | ∃ (s : A) (p : R ⟶ s) (i : s ⟶ R),
    IsScalarObject k s ∧ f = p ≫ i}

variable [MonoidalPreadditive A] [MonoidalLinear k A]

omit [BraidedCategory A] in
/-- Copairings of a scalar object are multiples of the coevaluation. -/
theorem exists_smul_coevaluation {a d : A} [ExactPairing a d] (ha : IsScalarObject k a)
    (b : 𝟙_ A ⟶ a ⊗ d) : ∃ t : k, b = t • η_ a d := by
  obtain ⟨t, ht⟩ := ha ((λ_ a).inv ≫ (tensorRightHomEquiv (𝟙_ A) a d a).symm b)
  refine ⟨t, ?_⟩
  have h₁ : (tensorRightHomEquiv (𝟙_ A) a d a).symm b = t • (λ_ a).hom := by
    rw [← cancel_epi (λ_ a).inv, ht]
    simp
  rw [Equiv.symm_apply_eq] at h₁
  rw [h₁]
  change (ρ_ _).inv ≫ 𝟙_ A ◁ η_ a d ≫ (α_ _ _ _).inv ≫ (t • (λ_ a).hom) ▷ d = _
  rw [MonoidalLinear.smul_whiskerRight]
  simp [← unitors_inv_equal]

omit [BraidedCategory A] in
/-- The value at a scalar object and its dual of an endomorphism that factors through the unit. -/
theorem exists_eq_comp_coevaluation {a d : A} [ExactPairing a d] (ha : IsScalarObject k a)
    (he : FactorsThroughUnit k e) : ∃ ν : a ⊗ d ⟶ 𝟙_ A, e.app (a ⊗ d) = ν ≫ η_ a d := by
  have h : Submodule.span k {f : a ⊗ d ⟶ a ⊗ d | ∃ (x : a ⊗ d ⟶ 𝟙_ A) (b : 𝟙_ A ⟶ a ⊗ d),
      f = x ≫ b} ≤ LinearMap.range (Linear.rightComp k (a ⊗ d) (η_ a d)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, rfl⟩
    obtain ⟨t, rfl⟩ := exists_smul_coevaluation ha b
    exact ⟨t • x, by simp⟩
  obtain ⟨ν, hν⟩ := h (he (a ⊗ d))
  exact ⟨ν, hν.symm⟩

namespace Family

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
include T in
/-- With a scalar unit on one side, the unit on the other side is scalar. -/
theorem isScalarObject_unit [G.EssSurj] (hB : IsScalarObject k (𝟙_ B)) :
    IsScalarObject k (𝟙_ A) := by
  intro f
  let υ : G.obj (𝟙_ B) ⟶ 𝟙_ A := (T.map (T.of (𝟙_ B))).symm (𝟙 _)
  have hυ : T.map (T.of (𝟙_ B)) υ = 𝟙 _ := LinearEquiv.apply_symm_apply _ _
  obtain ⟨t, ht⟩ := hB (T.map (T.of (𝟙_ B)) (υ ≫ f))
  refine ⟨t, ?_⟩
  have h₁ : υ ≫ f = υ ≫ (t • 𝟙 _) := (T.map (T.of (𝟙_ B))).injective (by
    rw [ht, Linear.comp_smul, Category.comp_id, map_smul, hυ])
  let i : G.obj (G.objPreimage (𝟙_ A)) ≅ 𝟙_ A := G.objObjPreimageIso (𝟙_ A)
  have h₂ : ∀ g : 𝟙_ A ⟶ 𝟙_ A, υ ▷ _ ≫ (λ_ _).hom ≫ i.hom ≫ g =
      G.obj (𝟙_ B) ◁ i.hom ≫ (ρ_ _).hom ≫ υ ≫ g := fun g => by
    rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc, unitors_equal,
      rightUnitor_naturality_assoc]
  have h₃ := fun g : 𝟙_ A ⟶ 𝟙_ A =>
    T.map_mul (T.of (𝟙_ B)) (T.of (G.objPreimage (𝟙_ A))) υ (i.hom ≫ g)
  have h₄ := h₃ f
  rw [h₂, h₁, ← h₂, h₃, hυ, id_whiskerRight, Category.id_comp, Category.id_comp, cancel_epi] at h₄
  exact ((cancel_epi i.hom).1 ((T.map _).injective h₄)).symm

/-- A letter with scalar endomorphisms has a dual letter, along which an endomorphism of the
identity projects to the unit in both categories. -/
theorem exists_dual_letter [RightRigidCategory A] [G.EssSurj] (hB : IsScalarObject k (𝟙_ B))
    (he₀ : FactorsThroughUnit k e₀) (he : FactorsThroughUnit k e) (he₁ : e.app (𝟙_ A) ≠ 0) {c : B}
    (hc : IsScalarObject k (G.obj c)) (hc₀ : 𝟙 (G.obj c) ≠ 0) :
    ∃ (d : B) (_ : ExactPairing (G.obj c) (G.obj d)) (ν : G.obj c ⊗ G.obj d ⟶ 𝟙_ A)
      (b : 𝟙_ B ⟶ c ⊗ d), e.app (G.obj c ⊗ G.obj d) = ν ≫ η_ (G.obj c) (G.obj d) ∧
        b ≫ T.map (T.mul (T.of c) (T.of d)) ν = 𝟙 _ := by
  let d := G.objPreimage (G.obj c)ᘁ
  let _ : ExactPairing (G.obj c) (G.obj d) :=
    exactPairingCongrRight (G.objObjPreimageIso (G.obj c)ᘁ)
  obtain ⟨ν, hν⟩ := exists_eq_comp_coevaluation (d := G.obj d) hc he
  obtain ⟨s, hs⟩ := T.isScalarObject_unit hB (e.app (𝟙_ A))
  obtain ⟨t, ht⟩ := T.isScalarObject_unit hB (η_ (G.obj c) (G.obj d) ≫ ν)
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact he₁ (by rw [hs, zero_smul])
  have hη : η_ (G.obj c) (G.obj d) ≠ 0 := fun h => hc₀ <| by
    have := ExactPairing.evaluation_coevaluation (G.obj c) (G.obj d)
    rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at this
    rw [← cancel_epi (λ_ (G.obj c)).hom, ← cancel_mono (ρ_ (G.obj c)).inv]
    simpa using this.symm
  have hts : t = s := by
    have h := e.naturality (η_ (G.obj c) (G.obj d))
    rw [Functor.id_map, hν, hs, ← Category.assoc, ht, Linear.smul_comp,
      Linear.smul_comp] at h
    have h' : (t - s) • η_ (G.obj c) (G.obj d) = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa using h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hη)
  subst hts
  let m := T.map (T.mul (T.of c) (T.of d))
  have hT : e₀.app (c ⊗ d) ≫ m ν = t • m ν := by
    rw [← (T.corr_end (T.mul (T.of c) (T.of d))).map_comp, hν, Category.assoc, ht]
    simp [m]
  have hne : m ν ≠ 0 := fun h => by
    have h₁ : ν = 0 := m.injective (h.trans (map_zero _).symm)
    rw [h₁, Limits.comp_zero] at ht
    exact he₁ (hs.trans ht.symm)
  obtain ⟨b, hb⟩ : ∃ b : 𝟙_ B ⟶ c ⊗ d, b ≫ m ν ≠ 0 := by
    by_contra! hb
    have h : Submodule.span k {f : c ⊗ d ⟶ c ⊗ d | ∃ (x : c ⊗ d ⟶ 𝟙_ B) (b : 𝟙_ B ⟶ c ⊗ d),
        f = x ≫ b} ≤ LinearMap.ker (Linear.rightComp k (c ⊗ d) (m ν)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, b, rfl⟩
      simp [hb b]
    have h₀ : e₀.app (c ⊗ d) ≫ m ν = 0 := h (he₀ (c ⊗ d))
    exact hne ((smul_eq_zero.1 (hT.symm.trans h₀)).resolve_left hs₀)
  obtain ⟨u, hu⟩ := hB (b ≫ m ν)
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hb (by rw [hu, zero_smul])
  exact ⟨d, inferInstance, ν, u⁻¹ • b, hν, by
    rw [Linear.smul_comp, hu, smul_smul, inv_mul_cancel₀ hu₀, one_smul]⟩

omit [Preadditive A] [BraidedCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [Linear k A] in
/-- A product of functionals, the second of them the pairing with a morphism. -/
theorem whiskerLeft_comp_pairing (a : A) {z d c : A} (q : d ⊗ c ⟶ 𝟙_ A) (χ : a ⊗ z ⟶ 𝟙_ A) :
    a ◁ (α_ z d c).hom ≫ (α_ a z (d ⊗ c)).inv ≫ χ ▷ (d ⊗ c) ≫ (λ_ (d ⊗ c)).hom ≫ q =
      a ◁ ((α_ z d c).hom ≫ z ◁ q ≫ (ρ_ z).hom) ≫ χ := by
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality]
  monoidal

omit [Preadditive A] [BraidedCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [Linear k A] in
/-- A morphism from its pairing with the dual of its target, after a coevaluation. -/
theorem coevaluation_pairing {z d c : A} [ExactPairing z d] (p : c ⟶ z) :
    η_ z d ▷ c ≫ (α_ z d c).hom ≫ z ◁ (d ◁ p ≫ ε_ z d) ≫ (ρ_ z).hom = (λ_ c).hom ≫ p := by
  rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ExactPairing.evaluation_coevaluation_assoc]
  simp

variable {T} {a b c : A} {a₀ b₀ c₀ : B} {x : T.Word a a₀} {y : T.Word b b₀} {f : a ⟶ b}
  {f₀ : a₀ ⟶ b₀}

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- Morphisms that correspond on the functionals of products with a dualisable letter do so on the
functionals that factor through this letter. -/
theorem map_comp_of_factor {z d : B} [ExactPairing (G.obj z) (G.obj d)]
    {ν : G.obj z ⊗ G.obj d ⟶ 𝟙_ A} (hν : e.app (G.obj z ⊗ G.obj d) = ν ≫ η_ (G.obj z) (G.obj d))
    {u : 𝟙_ B ⟶ z ⊗ d} (hu : u ≫ T.map (T.mul (T.of z) (T.of d)) ν = 𝟙 _)
    (h : ∀ φ : b ⊗ G.obj z ⟶ 𝟙_ A, T.map (T.mul x (T.of z)) (f ▷ G.obj z ≫ φ) =
      f₀ ▷ z ≫ T.map (T.mul y (T.of z)) φ)
    (w : T.Word c c₀) (p : c ⟶ G.obj z) (χ : b ⊗ G.obj z ⟶ 𝟙_ A) :
    T.map (T.mul x w) (f ▷ c ≫ b ◁ p ≫ χ) = f₀ ▷ c₀ ≫ T.map (T.mul y w) (b ◁ p ≫ χ) := by
  let q : G.obj d ⊗ c ⟶ 𝟙_ A := G.obj d ◁ p ≫ ε_ (G.obj z) (G.obj d)
  let v := T.mul (T.of z) (T.of d)
  let K {a : A} (χ : a ⊗ G.obj z ⟶ 𝟙_ A) : a ⊗ ((G.obj z ⊗ G.obj d) ⊗ c) ⟶ 𝟙_ A :=
    a ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ χ ▷ _ ≫ (λ_ _).hom ≫ q
  have hK {a : A} {a₀ : B} (x : T.Word a a₀) (χ : a ⊗ G.obj z ⟶ 𝟙_ A) :
      T.map (T.mul x (T.mul v w)) (K χ) = a₀ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        T.map (T.mul x (T.of z)) χ ▷ _ ≫ (λ_ _).hom ≫ T.map (T.mul (T.of d) w) q := by
    rw [((T.corr_assoc (T.of z) (T.of d) w).whiskerLeft x).map_comp,
      (Corr.inv (f := α_ _ _ _) (f₀ := α_ _ _ _)
        (T.corr_assoc x (T.of z) (T.mul (T.of d) w))).map_comp, T.map_mul]
  have hE {a : A} {a₀ : B} (x : T.Word a a₀) (χ : a ⊗ G.obj z ⟶ 𝟙_ A) :
      a₀ ◁ (e₀.app (z ⊗ d) ▷ c₀) ≫ T.map (T.mul x (T.mul v w)) (K χ) =
        a₀ ◁ (T.map v ν ▷ c₀ ≫ (λ_ c₀).hom) ≫ T.map (T.mul x w) (a ◁ p ≫ χ) := by
    rw [← (((T.corr_end v).whiskerRight w).whiskerLeft x).map_comp, ← T.map_pairing]
    refine congrArg _ ?_
    simp only [K]
    rw [whiskerLeft_comp_pairing, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hν,
      comp_whiskerRight, Category.assoc, coevaluation_pairing, Category.assoc]
  have h₁ : a₀ ◁ (T.map v ν ▷ c₀ ≫ (λ_ c₀).hom) ≫ T.map (T.mul x w) (f ▷ c ≫ b ◁ p ≫ χ) =
      a₀ ◁ (T.map v ν ▷ c₀ ≫ (λ_ c₀).hom) ≫ f₀ ▷ c₀ ≫ T.map (T.mul y w) (b ◁ p ≫ χ) := by
    rw [← whisker_exchange_assoc, ← hE, hK, h, whisker_exchange_assoc, ← hE, hK]
    rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc]
    exact whisker_exchange_assoc _ _ _
  have h₂ : a₀ ◁ ((λ_ c₀).inv ≫ u ▷ c₀) ≫ a₀ ◁ (T.map v ν ▷ c₀ ≫ (λ_ c₀).hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Category.assoc, ← comp_whiskerRight_assoc, hu]
    simp
  have h₃ := congrArg (a₀ ◁ ((λ_ c₀).inv ≫ u ▷ c₀) ≫ ·) h₁
  simp only [← Category.assoc, h₂, Category.id_comp] at h₃
  simpa only [Category.assoc] using h₃

/-- **Morphisms that correspond on the functionals of products with letters correspond.** -/
theorem corr_of_letters [RightRigidCategory A] [G.EssSurj] (hB : IsScalarObject k (𝟙_ B))
    (he₀ : FactorsThroughUnit k e₀) (he : FactorsThroughUnit k e) (he₁ : e.app (𝟙_ A) ≠ 0)
    (hA : ∀ R : A, IsScalarSum k R) (h : ∀ (z : B) (φ : b ⊗ G.obj z ⟶ 𝟙_ A),
      T.map (T.mul x (T.of z)) (f ▷ G.obj z ≫ φ) = f₀ ▷ z ≫ T.map (T.mul y (T.of z)) φ) :
    T.Corr x y f f₀ := by
  intro c c₀ w φ
  suffices H : ∀ g ∈ Submodule.span k {g : c ⟶ c | ∃ (s : A) (p : c ⟶ s) (i : s ⟶ c),
      IsScalarObject k s ∧ g = p ≫ i},
      T.map (T.mul x w) (f ▷ c ≫ b ◁ g ≫ φ) = f₀ ▷ c₀ ≫ T.map (T.mul y w) (b ◁ g ≫ φ) by
    simpa using H _ (hA c)
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, p, i, hs, rfl⟩ := hg
    let z := G.objPreimage s
    let o : G.obj z ≅ s := G.objObjPreimageIso s
    by_cases hz₀ : 𝟙 (G.obj z) = 0
    · have : p ≫ i = 0 := by
        rw [← Category.id_comp i, ← o.inv_hom_id, ← Category.id_comp o.hom, hz₀]
        simp
      simp [this]
    · have hz : IsScalarObject k (G.obj z) := fun g => by
        obtain ⟨t, ht⟩ := hs (o.inv ≫ g ≫ o.hom)
        refine ⟨t, ?_⟩
        rw [← cancel_epi o.inv, ← cancel_mono o.hom, Category.assoc, ht]
        simp
      obtain ⟨d, hd, ν, u, hν, hu⟩ := T.exists_dual_letter hB he₀ he he₁ hz hz₀
      have h₁ := map_comp_of_factor hν hu (h z) w (p ≫ o.inv) (b ◁ (o.hom ≫ i) ≫ φ)
      rw [← whiskerLeft_comp_assoc] at h₁
      simpa using h₁
  | zero => simp
  | add g g' _ _ hg hg' =>
    simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      map_add, hg, hg']
  | smul t g _ hg =>
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, map_smul, hg]

variable (T) in
omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- **The tensorator** that a family of functionals gives, on the functionals of products with
letters. -/
theorem exists_tensorator [RightRigidCategory A] [G.EssSurj] [G.Full] (X Y : B) :
    ∃ j : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y), ∀ (z : B) (φ : G.obj (X ⊗ Y) ⊗ G.obj z ⟶ 𝟙_ A),
      T.map (T.mul (T.mul (T.of X) (T.of Y)) (T.of z)) (j.hom ▷ G.obj z ≫ φ) =
        𝟙 (X ⊗ Y) ▷ z ≫ T.map (T.mul (T.of (X ⊗ Y)) (T.of z)) φ := by
  let _ : ExactPairing (G.obj (X ⊗ Y))ᘁ (G.obj (X ⊗ Y)) := BraidedCategory.exactPairing_swap _ _
  let _ : ExactPairing (G.obj X ⊗ G.obj Y)ᘁ (G.obj X ⊗ G.obj Y) :=
    BraidedCategory.exactPairing_swap _ _
  let M (z : B) := T.map (T.mul (T.mul (T.of X) (T.of Y)) (T.of z))
  let N (z : B) := T.map (T.mul (T.of (X ⊗ Y)) (T.of z))
  obtain ⟨j, hj⟩ := exists_iso_of_functionals G (d := (G.obj (X ⊗ Y))ᘁ)
    (d' := (G.obj X ⊗ G.obj Y)ᘁ)
    (fun z => (N z ≪≫ₗ (M z).symm).toEquiv) fun {z z'} g φ => by
      change (M z).symm (N z _) = _ ◁ _ ≫ (M z').symm (N z' _)
      rw [((T.corr_letter g).whiskerLeft _).map_comp, LinearEquiv.symm_apply_eq]
      refine Eq.trans ?_ (((T.corr_letter g).whiskerLeft _).map_comp _).symm
      exact congrArg _ ((M z').apply_symm_apply _).symm
  refine ⟨j, fun z φ => ?_⟩
  rw [← hj, id_whiskerRight, Category.id_comp]
  exact (M z).apply_symm_apply _

end Family

end Letters

end StatementNotions.Functional
