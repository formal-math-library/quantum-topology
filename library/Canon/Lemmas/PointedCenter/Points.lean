import Canon.Lemmas.PointedCenter.GroupFamily
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# Conjugation of points by the half-braiding

Let `P` be a group family in a linear monoidal category `D` and let `Z` be an object of the
Drinfeld centre of `D`. The half-braiding of `Z` with the member `obj b` turns a point
`s : obj a ⟶ Z` into a point `t : obj (b⁻¹ * a * b) ⟶ Z`, its conjugate by `b`
(`GroupFamily.IsConj`). Conjugating by `b` and then by `c` is conjugating by `b * c`, up to a
product of associativity scalars (`GroupFamily.IsConj.trans`); this is the hexagon identity of
the half-braiding.
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] (P : GroupFamily k D G)

/-- Tensoring on the left with a member of a group family is an equivalence, with inverse
tensoring with the member of the inverse element. -/
def tensorLeftEquivalence (b : G) : D ≌ D :=
  CategoryTheory.Equivalence.mk (tensorLeft (P.obj b)) (tensorLeft (P.obj b⁻¹))
    (NatIso.ofComponents
      (fun X => (λ_ X).symm ≪≫
        whiskerRightIso (P.unitIso ≪≫ (P.mIso (inv_mul_cancel b)).symm) X ≪≫ α_ _ _ _)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc, whiskerRightIso_hom]
        rw [← associator_naturality_right, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc]))
    (NatIso.ofComponents
      (fun X => (α_ _ _ _).symm ≪≫
        whiskerRightIso (P.mIso (mul_inv_cancel b) ≪≫ P.unitIso.symm) X ≪≫ λ_ X)
      (by
        intro X Y f
        dsimp
        simp only [Category.assoc, whiskerRightIso_hom]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          leftUnitor_naturality]))

/-- Whiskering on the left with a member of a group family is injective on morphisms. -/
theorem whiskerLeft_injective (b : G) {X Y : D} {f g : X ⟶ Y}
    (h : P.obj b ◁ f = P.obj b ◁ g) : f = g :=
  (P.tensorLeftEquivalence b).functor.map_injective h

/-- Every morphism between objects tensored on the left with a member of a group family is
whiskered from a morphism between the objects. -/
theorem exists_whiskerLeft_eq (b : G) {X Y : D} (f : P.obj b ⊗ X ⟶ P.obj b ⊗ Y) :
    ∃ g : X ⟶ Y, P.obj b ◁ g = f :=
  (P.tensorLeftEquivalence b).functor.map_surjective f

/-- The point `t` is the conjugate by `b` of the point `s` of the object `Z` of the centre:
carrying `s` across the member `obj b` by the half-braiding of `Z` gives `t`. -/
def IsConj (Z : Center D) (b : G) {a a' : G} (s : P.obj a ⟶ Z.1) (t : P.obj a' ⟶ Z.1) : Prop :=
  ∃ h : b * a' = a * b,
    P.pt (rfl : a * b = a * b) s (𝟙 (P.obj b)) ≫ (Z.2.β (P.obj b)).hom = P.pt h (𝟙 (P.obj b)) t

variable {P} {Z : Center D}

/-- Every point has a conjugate by every group element. -/
theorem exists_isConj (P : GroupFamily k D G) (Z : Center D) (b : G) {a : G}
    (s : P.obj a ⟶ Z.1) : ∃ t : P.obj (b⁻¹ * a * b) ⟶ Z.1, P.IsConj Z b s t := by
  have h : b * (b⁻¹ * a * b) = a * b := by simp [mul_assoc]
  obtain ⟨t, ht⟩ := P.exists_whiskerLeft_eq b
    ((P.mIso h).hom ≫ P.pt (rfl : a * b = a * b) s (𝟙 (P.obj b)) ≫ (Z.2.β (P.obj b)).hom)
  refine ⟨t, h, ?_⟩
  have ht' : P.pt h (𝟙 (P.obj b)) t = (P.mIso h).inv ≫ (P.obj b ◁ t) := by
    rw [pt, id_tensorHom]
  rw [ht', ht, Iso.inv_hom_id_assoc]

namespace IsConj

variable {a a' a'' b c : G} {s : P.obj a ⟶ Z.1} {t : P.obj a' ⟶ Z.1}

/-- The index of a conjugate point. -/
theorem index_eq (h : P.IsConj Z b s t) : b * a' = a * b := h.1

/-- The conjugate of a point by a group element is unique. -/
theorem unique {t' : P.obj a' ⟶ Z.1} (h : P.IsConj Z b s t) (h' : P.IsConj Z b s t') :
    t = t' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  have := h.symm.trans h'
  rw [pt, pt, id_tensorHom, id_tensorHom, Iso.cancel_iso_inv_left] at this
  exact P.whiskerLeft_injective b this

/-- Carrying the product of two points of `Z` across the braiding of `Z` with itself swaps
them and conjugates the first by the index of the second. -/
theorem pt_comp_braiding (h : P.IsConj Z b s t) {q : G} (e : a * b = q) (s' : P.obj b ⟶ Z.1) :
    P.pt e s s' ≫ (Z.2.β Z.1).hom = P.pt (h.1.trans e) s' t := by
  subst e
  obtain ⟨e', h⟩ := h
  calc P.pt rfl s s' ≫ (Z.2.β Z.1).hom
      = P.pt rfl s (𝟙 _) ≫ (Z.1 ◁ s') ≫ (Z.2.β Z.1).hom := by
        rw [P.pt_comp_whiskerLeft_assoc, Category.id_comp]
    _ = (P.pt rfl s (𝟙 _) ≫ (Z.2.β (P.obj b)).hom) ≫ (s' ▷ Z.1) := by
        rw [HalfBraiding.naturality, Category.assoc]
    _ = P.pt e' s' t := by
        rw [h, P.pt_comp_whiskerRight, Category.id_comp]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Conjugation is linear. -/
theorem smul (h : P.IsConj Z b s t) (r : k) : P.IsConj Z b (r • s) (r • t) := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, by rw [P.smul_pt, Linear.smul_comp, h, P.pt_smul]⟩

/-- Conjugating by `b` and then by `c` is conjugating by `b * c`, up to associativity
scalars. -/
theorem trans {t' : P.obj a'' ⟶ Z.1} (h : P.IsConj Z b s t) (h' : P.IsConj Z c t t') :
    P.IsConj Z (b * c) s
      ((((P.ω a b c)⁻¹ * P.ω b a' c * (P.ω b c a'')⁻¹ : kˣ) : k) • t') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  have e₁ : a * b * c = a * (b * c) := mul_assoc a b c
  have e₂ : b * (a' * c) = a * (b * c) := by rw [← mul_assoc, e, mul_assoc]
  have e₃ : b * c * a'' = a * (b * c) := by rw [mul_assoc, e', e₂]
  refine ⟨e₃, ?_⟩
  have hid : 𝟙 (P.obj (b * c)) =
      P.pt (rfl : b * c = b * c) (𝟙 (P.obj b)) (𝟙 (P.obj c)) ≫ (P.mIso rfl).hom := by
    rw [P.pt_id_id, Iso.inv_hom_id]
  calc P.pt rfl s (𝟙 (P.obj (b * c))) ≫ (Z.2.β (P.obj (b * c))).hom
      = P.pt rfl s (P.pt (rfl : b * c = b * c) (𝟙 _) (𝟙 _)) ≫
          (Z.1 ◁ (P.mIso rfl).hom) ≫ (Z.2.β (P.obj (b * c))).hom := by
        rw [P.pt_comp_whiskerLeft_assoc, ← hid]
    _ = P.pt rfl s (P.pt (rfl : b * c = b * c) (𝟙 _) (𝟙 _)) ≫ (α_ _ _ _).inv ≫
          ((Z.2.β (P.obj b)).hom ▷ P.obj c) ≫ (α_ _ _ _).hom ≫
          (P.obj b ◁ (Z.2.β (P.obj c)).hom) ≫ (α_ _ _ _).inv ≫ ((P.mIso rfl).hom ▷ Z.1) := by
        rw [HalfBraiding.naturality, HalfBraiding.monoidal]
        simp only [Category.assoc]
    _ = (((P.ω a b c)⁻¹ : kˣ) : k) • P.pt e₁ (P.pt e (𝟙 _) t) (𝟙 _) ≫ (α_ _ _ _).hom ≫
          (P.obj b ◁ (Z.2.β (P.obj c)).hom) ≫ (α_ _ _ _).inv ≫ ((P.mIso rfl).hom ▷ Z.1) := by
        rw [← Category.assoc, P.pt_assoc_inv rfl rfl e₁ rfl, Linear.smul_comp,
          P.pt_comp_whiskerRight_assoc, h]
    _ = (((P.ω a b c)⁻¹ * P.ω b a' c : kˣ) : k) • P.pt e₂ (𝟙 _) (P.pt e' (𝟙 _) t') ≫
          (α_ _ _ _).inv ≫ ((P.mIso rfl).hom ▷ Z.1) := by
        rw [← Category.assoc, P.pt_assoc e rfl e₁ e₂, Linear.smul_comp, smul_smul,
          P.pt_comp_whiskerLeft_assoc, h', Units.val_mul]
    _ = P.pt e₃ (𝟙 _) ((((P.ω a b c)⁻¹ * P.ω b a' c * (P.ω b c a'')⁻¹ : kˣ) : k) • t') := by
        rw [← Category.assoc, P.pt_assoc_inv rfl e' e₃ e₂, Linear.smul_comp, smul_smul,
          P.pt_comp_whiskerRight, ← hid, P.pt_smul, ← Units.val_mul]

end IsConj

end GroupFamily

end PointedCenter

/-!
# Finite sets of points stable under braiding

A point of an object `X` (for a group family `P`) is a morphism from a member of the family to
`X`. This file builds, for an object `Z` of the centre generated by finitely many points and a
finite group `μ` of units containing the associativity scalars, finite sets of points of the
iterated tensor products of `Z` that are stable under the braid generators, and gives the
finiteness criterion: a group acting on an object through automorphisms that permute a finite
generating set of points acts through a finite quotient.
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] (P : GroupFamily k D G)

/-- A point of an object: a morphism to it from a member of the group family. -/
abbrev Pt (X : D) : Type (max w v) := Σ a : G, (P.obj a ⟶ X)

variable {P}

/-- The image of a point under a morphism. -/
def Pt.comp {X Y : D} (p : P.Pt X) (f : X ⟶ Y) : P.Pt Y := ⟨p.1, p.2 ≫ f⟩

@[simp]
theorem Pt.comp_id {X : D} (p : P.Pt X) : p.comp (𝟙 X) = p := by
  rcases p with ⟨a, s⟩
  simp [Pt.comp]

@[simp]
theorem Pt.comp_comp {X Y Z : D} (p : P.Pt X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (p.comp f).comp g = p.comp (f ≫ g) := by
  simp [Pt.comp]

variable (P)

/-- A set of points generates an object when the identity of the object is a finite sum of
morphisms, each factoring through a point of the set. -/
def Generating {X : D} (B : Set (P.Pt X)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → P.Pt X) (r : ∀ i, X ⟶ P.obj (p i).1),
    (∀ i, p i ∈ B) ∧ ∑ i, r i ≫ (p i).2 = 𝟙 X

variable {P}

theorem Generating.mono {X : D} {B B' : Set (P.Pt X)} (h : P.Generating B) (hBB' : B ⊆ B') :
    P.Generating B' := by
  obtain ⟨ι, _, p, r, hp, hsum⟩ := h
  exact ⟨ι, _, p, r, fun i => hBB' (hp i), hsum⟩

/-- Two morphisms out of an object that agree on a generating set of points are equal. -/
theorem Generating.hom_ext {X Y : D} {B : Set (P.Pt X)} (h : P.Generating B) {f g : X ⟶ Y}
    (hfg : ∀ p ∈ B, p.2 ≫ f = p.2 ≫ g) : f = g := by
  obtain ⟨ι, _, p, r, hp, hsum⟩ := h
  calc f = (∑ i, r i ≫ (p i).2) ≫ f := by rw [hsum, Category.id_comp]
    _ = ∑ i, r i ≫ (p i).2 ≫ f := by simp [Preadditive.sum_comp]
    _ = ∑ i, r i ≫ (p i).2 ≫ g := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hfg _ (hp i)]
    _ = (∑ i, r i ≫ (p i).2) ≫ g := by simp [Preadditive.sum_comp]
    _ = g := by rw [hsum, Category.id_comp]

variable (P)

/-- The products of the points of two sets, multiplied by the units of a subgroup `μ`. -/
def tensorPts (μ : Subgroup kˣ) {X Y : D} (B : Set (P.Pt X)) (B' : Set (P.Pt Y)) :
    Set (P.Pt (X ⊗ Y)) :=
  {p | ∃ (a b : G) (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (ζ : kˣ) (h : a * b = p.1),
    (⟨a, s⟩ : P.Pt X) ∈ B ∧ (⟨b, t⟩ : P.Pt Y) ∈ B' ∧ ζ ∈ μ ∧ p.2 = (ζ : k) • P.pt h s t}

variable {P} {μ : Subgroup kˣ}

theorem mem_tensorPts_iff {X Y : D} {B : Set (P.Pt X)} {B' : Set (P.Pt Y)} {c : G}
    {f : P.obj c ⟶ X ⊗ Y} :
    (⟨c, f⟩ : P.Pt (X ⊗ Y)) ∈ P.tensorPts μ B B' ↔
      ∃ (a b : G) (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (ζ : kˣ) (h : a * b = c),
        (⟨a, s⟩ : P.Pt X) ∈ B ∧ (⟨b, t⟩ : P.Pt Y) ∈ B' ∧ ζ ∈ μ ∧ f = (ζ : k) • P.pt h s t :=
  Iff.rfl

theorem tensorPts_finite [Finite μ] {X Y : D} {B : Set (P.Pt X)} {B' : Set (P.Pt Y)}
    (hB : B.Finite) (hB' : B'.Finite) : (P.tensorPts μ B B').Finite := by
  have hμ : (μ : Set kˣ).Finite := Set.toFinite _
  refine ((hB.prod hB').prod hμ).image
    (fun x : (P.Pt X × P.Pt Y) × kˣ =>
      (⟨x.1.1.1 * x.1.2.1, (x.2 : k) • P.pt rfl x.1.1.2 x.1.2.2⟩ : P.Pt (X ⊗ Y))) |>.subset ?_
  rintro ⟨c, f⟩ hp
  obtain ⟨a, b, s, t, ζ, h, hs, ht, hζ, hf⟩ := mem_tensorPts_iff.1 hp
  subst h hf
  exact ⟨((⟨a, s⟩, ⟨b, t⟩), ζ), ⟨⟨hs, ht⟩, hζ⟩, rfl⟩

variable [MonoidalPreadditive D] [MonoidalLinear k D]

omit [MonoidalLinear k D] in
theorem Generating.tensorPts {X Y : D} {B : Set (P.Pt X)} {B' : Set (P.Pt Y)}
    (h : P.Generating B) (h' : P.Generating B') : P.Generating (P.tensorPts μ B B') := by
  obtain ⟨ι, _, p, r, hp, hsum⟩ := h
  obtain ⟨ι', _, p', r', hp', hsum'⟩ := h'
  refine ⟨ι × ι', inferInstance,
    fun x => ⟨(p x.1).1 * (p' x.2).1, P.pt rfl (p x.1).2 (p' x.2).2⟩,
    fun x => (r x.1 ⊗ₘ r' x.2) ≫ (P.mIso rfl).hom, fun x => ?_, ?_⟩
  · exact ⟨_, _, (p x.1).2, (p' x.2).2, 1, rfl, hp x.1, hp' x.2, μ.one_mem, by simp⟩
  · have : ∀ x : ι × ι', ((r x.1 ⊗ₘ r' x.2) ≫ (P.mIso rfl).hom) ≫
        P.pt (rfl : (p x.1).1 * (p' x.2).1 = _) (p x.1).2 (p' x.2).2 =
        (r x.1 ≫ (p x.1).2) ⊗ₘ (r' x.2 ≫ (p' x.2).2) := by
      intro x
      simp [pt]
    simp only [this]
    rw [Fintype.sum_prod_type]
    simp only [← tensor_sum, ← sum_tensor, hsum, hsum']
    simp

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Whiskering with a morphism that preserves the second set preserves the set of products. -/
theorem tensorPts_comp_whiskerLeft {X Y : D} {B : Set (P.Pt X)} {B' : Set (P.Pt Y)} {f : Y ⟶ Y}
    (hf : ∀ q ∈ B', q.comp f ∈ B') {p : P.Pt (X ⊗ Y)} (hp : p ∈ P.tensorPts μ B B') :
    p.comp (X ◁ f) ∈ P.tensorPts μ B B' := by
  rcases p with ⟨c, g⟩
  obtain ⟨a, b, s, t, ζ, h, hs, ht, hζ, hpf⟩ := mem_tensorPts_iff.1 hp
  refine mem_tensorPts_iff.2 ⟨a, b, s, t ≫ f, ζ, h, hs, hf _ ht, hζ, ?_⟩
  rw [hpf, Linear.smul_comp, P.pt_comp_whiskerLeft]

variable (P μ)

/-- A set of points of an object of the centre is stable under conjugation when it contains
the conjugates of its points by all group elements. -/
def ConjStable (Z : Center D) (B : Set (P.Pt Z.1)) : Prop :=
  ∀ (a a' b : G) (s : P.obj a ⟶ Z.1) (t : P.obj a' ⟶ Z.1),
    (⟨a, s⟩ : P.Pt Z.1) ∈ B → P.IsConj Z b s t → (⟨a', t⟩ : P.Pt Z.1) ∈ B

/-- The points of a set together with the multiples, by units in `μ`, of all their
conjugates. -/
def conjPts (Z : Center D) (B : Set (P.Pt Z.1)) : Set (P.Pt Z.1) :=
  B ∪ {p | ∃ (a b : G) (s : P.obj a ⟶ Z.1) (t : P.obj p.1 ⟶ Z.1) (ζ : kˣ),
    (⟨a, s⟩ : P.Pt Z.1) ∈ B ∧ P.IsConj Z b s t ∧ ζ ∈ μ ∧ p.2 = (ζ : k) • t}

variable {P μ} {Z : Center D}

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem mem_conjPts_iff {B : Set (P.Pt Z.1)} {a' : G} {f : P.obj a' ⟶ Z.1} :
    (⟨a', f⟩ : P.Pt Z.1) ∈ P.conjPts μ Z B ↔ (⟨a', f⟩ : P.Pt Z.1) ∈ B ∨
      ∃ (a b : G) (s : P.obj a ⟶ Z.1) (t : P.obj a' ⟶ Z.1) (ζ : kˣ),
        (⟨a, s⟩ : P.Pt Z.1) ∈ B ∧ P.IsConj Z b s t ∧ ζ ∈ μ ∧ f = (ζ : k) • t :=
  Iff.rfl

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem subset_conjPts (B : Set (P.Pt Z.1)) : B ⊆ P.conjPts μ Z B :=
  Set.subset_union_left

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem conjPts_finite [Finite μ] [Finite G] {B : Set (P.Pt Z.1)} (hB : B.Finite) :
    (P.conjPts μ Z B).Finite := by
  classical
  have hμ : (μ : Set kˣ).Finite := Set.toFinite _
  refine (hB.union (((hB.prod (Set.toFinite (Set.univ : Set G))).prod hμ).image
    (fun x : (P.Pt Z.1 × G) × kˣ =>
      (⟨x.1.2⁻¹ * x.1.1.1 * x.1.2,
        (x.2 : k) • Classical.choose (P.exists_isConj Z x.1.2 x.1.1.2)⟩ : P.Pt Z.1)))).subset ?_
  rintro ⟨a', f⟩ hp
  rcases mem_conjPts_iff.1 hp with hp | ⟨a, b, s, t, ζ, hs, hst, hζ, hf⟩
  · exact Or.inl hp
  · have ha' : a' = b⁻¹ * a * b := by
      have := hst.index_eq
      rw [mul_assoc, ← this, inv_mul_cancel_left]
    subst ha' hf
    refine Or.inr ⟨((⟨a, s⟩, b), ζ), ⟨⟨hs, Set.mem_univ _⟩, hζ⟩, ?_⟩
    dsimp only
    rw [(Classical.choose_spec (P.exists_isConj Z b s)).unique hst]

/-- If the associativity scalars lie in `μ`, the set `conjPts` is stable under conjugation. -/
theorem conjStable_conjPts (hω : ∀ a b c, P.ω a b c ∈ μ) (B : Set (P.Pt Z.1)) :
    P.ConjStable Z (P.conjPts μ Z B) := by
  intro a a' b s t hs hst
  rcases mem_conjPts_iff.1 hs with hs | ⟨a₀, b₀, s₀, t₀, ζ, hs₀, h₀, hζ, hs⟩
  · exact Or.inr ⟨a, b, s, t, 1, hs, hst, μ.one_mem, by simp⟩
  · subst hs
    have h₁ : P.IsConj Z b t₀ ((((ζ⁻¹ : kˣ)) : k) • t) := by
      have := hst.smul (((ζ⁻¹ : kˣ)) : k)
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at this
    have h₂ := h₀.trans h₁
    refine Or.inr ⟨a₀, b₀ * b, s₀, _, ζ * ((P.ω a₀ b₀ b)⁻¹ * P.ω b₀ a b * (P.ω b₀ b a')⁻¹)⁻¹,
      hs₀, h₂, ?_, ?_⟩
    · exact μ.mul_mem hζ (μ.inv_mem (μ.mul_mem (μ.mul_mem (μ.inv_mem (hω _ _ _)) (hω _ _ _))
        (μ.inv_mem (hω _ _ _))))
    · rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right,
        mul_inv_cancel, Units.val_one, one_smul]

/-- The braiding of the first two factors preserves the set of triple products of points, when
the set of points of the braided object is stable under conjugation. -/
theorem tensorPts_comp_braid (hω : ∀ a b c, P.ω a b c ∈ μ) {B : Set (P.Pt Z.1)}
    (hB : P.ConjStable Z B) {W : D} {B' : Set (P.Pt W)} {p : P.Pt (Z.1 ⊗ (Z.1 ⊗ W))}
    (hp : p ∈ P.tensorPts μ B (P.tensorPts μ B B')) :
    p.comp ((α_ Z.1 Z.1 W).inv ≫ ((Z.2.β Z.1).hom ▷ W) ≫ (α_ Z.1 Z.1 W).hom) ∈
      P.tensorPts μ B (P.tensorPts μ B B') := by
  rcases p with ⟨q, f⟩
  obtain ⟨a, g, s, t₁, ζ, h, hs, ht₁, hζ, hpf⟩ := mem_tensorPts_iff.1 hp
  obtain ⟨b, c, s', r, ζ', h', hs', hr, hζ', ht₁⟩ := mem_tensorPts_iff.1 ht₁
  obtain ⟨t, hst⟩ := P.exists_isConj Z b s
  have h₃ : a * b * c = q := by rw [mul_assoc, h', h]
  have h₄ : b * (b⁻¹ * a * b * c) = q := by rw [← h₃]; simp [mul_assoc]
  refine mem_tensorPts_iff.2 ⟨b, b⁻¹ * a * b * c, s', P.pt rfl t r,
    ζ * ζ' * (P.ω a b c)⁻¹ * P.ω b (b⁻¹ * a * b) c, h₄, hs', ?_, ?_, ?_⟩
  · exact mem_tensorPts_iff.2
      ⟨_, c, t, r, 1, rfl, hB _ _ _ _ _ hs hst, hr, μ.one_mem, by simp⟩
  · exact μ.mul_mem (μ.mul_mem (μ.mul_mem hζ hζ') (μ.inv_mem (hω _ _ _))) (hω _ _ _)
  · rw [hpf, ht₁, P.pt_smul, Linear.smul_comp, Linear.smul_comp, ← Category.assoc,
      P.pt_assoc_inv rfl h' h₃ h, Linear.smul_comp, ← Category.assoc,
      P.pt_comp_whiskerRight, hst.pt_comp_braiding rfl s', P.pt_assoc _ rfl h₃ h₄]
    simp only [smul_smul, Units.val_mul, mul_assoc]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- A group acting on an object by automorphisms, whose generators map a finite generating set
of points into itself, acts through a finite group. -/
theorem finite_range_of_stable {H : Type*} [Group H] {W : D} (φ : H →* Aut W) (S : Set H)
    (hS : Subgroup.closure S = ⊤) {B : Set (P.Pt W)} (hfin : B.Finite) (hgen : P.Generating B)
    (hstab : ∀ h ∈ S, ∀ p ∈ B, p.comp (Iso.hom (φ h)) ∈ B) : (Set.range φ).Finite := by
  classical
  have hfinB : Finite B := hfin.to_subtype
  have hmul : ∀ x y : H, Iso.hom (φ (x * y)) = Iso.hom (φ y) ≫ Iso.hom (φ x) := fun x y => by
    rw [map_mul]; rfl
  have hone : Iso.hom (φ 1) = 𝟙 W := by rw [map_one]; rfl
  have hinv : ∀ x : H, Iso.hom (φ x) ≫ Iso.hom (φ x⁻¹) = 𝟙 W := fun x => by
    rw [← hmul, inv_mul_cancel, hone]
  -- the elements preserving the set of points form a subgroup
  let K : Subgroup H :=
    { carrier := {h | ∀ p ∈ B, p.comp (Iso.hom (φ h)) ∈ B}
      one_mem' := fun p hp => by rw [hone, Pt.comp_id]; exact hp
      mul_mem' := fun {x y} hx hy p hp => by
        have := hx _ (hy p hp)
        rwa [Pt.comp_comp, ← hmul] at this
      inv_mem' := fun {x} hx p hp => by
        let F : B → B := fun q => ⟨q.1.comp (Iso.hom (φ x)), hx _ q.2⟩
        have hF : Function.Injective F := by
          intro q q' hqq'
          have h1 : q.1.comp (Iso.hom (φ x)) = q'.1.comp (Iso.hom (φ x)) :=
            congrArg Subtype.val hqq'
          have h2 := congrArg (fun q => Pt.comp q (Iso.hom (φ x⁻¹))) h1
          simp only [Pt.comp_comp, hinv, Pt.comp_id] at h2
          exact Subtype.ext h2
        obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1 hF) ⟨p, hp⟩
        have h1 : q.1.comp (Iso.hom (φ x)) = p := congrArg Subtype.val hq
        have h2 : p.comp (Iso.hom (φ x⁻¹)) = q.1 := by
          rw [← h1, Pt.comp_comp, hinv, Pt.comp_id]
        rw [h2]
        exact q.2 }
  have hK : K = ⊤ := by
    apply top_unique
    rw [← hS]
    exact (Subgroup.closure_le K).2 hstab
  have hall : ∀ h : H, ∀ p ∈ B, p.comp (Iso.hom (φ h)) ∈ B := fun h => by
    have : h ∈ K := by rw [hK]; trivial
    exact this
  -- an automorphism in the range is determined by the permutation of the points
  rw [← Set.finite_coe_iff]
  let g : Set.range φ → (B → B) := fun x q =>
    ⟨q.1.comp (Iso.hom x.1), by obtain ⟨h, hh⟩ := x.2; rw [← hh]; exact hall h _ q.2⟩
  refine Finite.of_injective g ?_
  intro x y hxy
  apply Subtype.ext
  apply Iso.ext
  apply hgen.hom_ext
  intro p hp
  have := congrArg (fun F : B → B => (F ⟨p, hp⟩).1) hxy
  simp only [g, Pt.comp] at this
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

end GroupFamily

end PointedCenter

/-!
# Transport of group families

A fully faithful linear monoidal functor carries a group family to a group family
(`GroupFamily.map`), and objects generated by points to objects generated by points
(`GroupFamily.generating_map`). A group family of the monoidal opposite of a category, indexed
by `G`, is a group family of the category indexed by the opposite group
(`GroupFamily.unmop`).
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

namespace GroupFamily

universe w v v' u u' u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {E : Type u'} [Category.{v'} E] [MonoidalCategory E]
  [Preadditive E] [Linear k E] {G : Type w} [Group G]

section map

variable (P : GroupFamily k D G) (F : D ⥤ E) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
  [F.Faithful]

/-- The image of a group family under a fully faithful linear monoidal functor. -/
@[reducible]
def map : GroupFamily k E G where
  obj g := F.obj (P.obj g)
  mulIso a b := Functor.Monoidal.μIso F (P.obj a) (P.obj b) ≪≫ F.mapIso (P.mulIso a b)
  unitIso := Functor.Monoidal.εIso F ≪≫ F.mapIso P.unitIso
  exists_smul a f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨c, hc⟩ := P.exists_smul a g
    exact ⟨c, by rw [hc, F.map_smul, F.map_id]⟩
  id_ne_zero a h := P.id_ne_zero a (F.map_injective (by rw [F.map_id, h, F.map_zero]))

@[simp]
theorem map_obj (g : G) : (P.map F).obj g = F.obj (P.obj g) := rfl

/-- An object isomorphic to the image of an object generated by points is generated by points
of the image family. -/
theorem generating_map {X : D} (h : P.Generating (Set.univ : Set (P.Pt X))) {Y : E}
    (e : Y ≅ F.obj X) : (P.map F).Generating (Set.univ : Set ((P.map F).Pt Y)) := by
  obtain ⟨ι, _, p, r, -, hsum⟩ := h
  refine ⟨ι, inferInstance, fun i => ⟨(p i).1, F.map (p i).2 ≫ e.inv⟩,
    fun i => e.hom ≫ F.map (r i), fun _ => Set.mem_univ _, ?_⟩
  have : ∀ i, (e.hom ≫ F.map (r i)) ≫ F.map (p i).2 ≫ e.inv =
      e.hom ≫ F.map (r i ≫ (p i).2) ≫ e.inv := fun i => by simp
  change ∑ i, (e.hom ≫ F.map (r i)) ≫ F.map (p i).2 ≫ e.inv = 𝟙 Y
  simp only [this]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← F.map_sum, hsum, F.map_id,
    Category.id_comp, Iso.hom_inv_id]

end map

section unmop

variable [Preadditive Eᴹᵒᵖ] [Linear k Eᴹᵒᵖ] (Q : GroupFamily k Eᴹᵒᵖ G)
  (hzero : ∀ X Y : Eᴹᵒᵖ, (0 : X ⟶ Y).unmop = 0)
  (hsmul : ∀ (c : k) {X Y : Eᴹᵒᵖ} (f : X ⟶ Y), (c • f).unmop = c • f.unmop)

/-- A group family of the monoidal opposite of `E` indexed by `G` is a group family of `E`
indexed by the opposite group. The hypotheses say that the linear structure of the monoidal
opposite is that of `E`. -/
@[reducible]
def unmop : GroupFamily k E Gᵐᵒᵖ where
  obj g := (Q.obj g.unop).unmop
  mulIso a b := (Q.mulIso b.unop a.unop).unmop
  unitIso := Q.unitIso.unmop
  exists_smul a f := by
    obtain ⟨c, hc⟩ := Q.exists_smul a.unop f.mop
    refine ⟨c, ?_⟩
    have := congrArg Quiver.Hom.unmop hc
    rwa [hsmul] at this
  id_ne_zero a h := Q.id_ne_zero a.unop (Quiver.Hom.unmop_inj (by rw [hzero]; exact h))

include hzero hsmul in
/-- An object of `E` whose monoidal opposite is generated by points is generated by points of
the family `unmop`. -/
theorem generating_unmop (hadd : ∀ {X Y : Eᴹᵒᵖ} (f g : X ⟶ Y), (f + g).unmop = f.unmop + g.unmop)
    {X : Eᴹᵒᵖ} (h : Q.Generating (Set.univ : Set (Q.Pt X))) :
    (Q.unmop hzero hsmul).Generating (Set.univ : Set ((Q.unmop hzero hsmul).Pt X.unmop)) := by
  classical
  obtain ⟨ι, _, p, r, -, hsum⟩ := h
  refine ⟨ι, inferInstance, fun i => ⟨MulOpposite.op (p i).1, (p i).2.unmop⟩,
    fun i => (r i).unmop, fun _ => Set.mem_univ _, ?_⟩
  have hsumF : ∀ (s : Finset ι) (f : ι → (X ⟶ X)),
      (∑ i ∈ s, f i).unmop = ∑ i ∈ s, (f i).unmop := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hzero X X
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have := congrArg Quiver.Hom.unmop hsum
  rw [hsumF] at this
  exact this

end unmop

end GroupFamily

end PointedCenter
