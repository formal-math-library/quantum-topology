import Canon.Lemmas.TensorCat.CrossedDualCoend
import Canon.TensorCat.CoendPairing
import Canon.TensorCat.DualCoendMul
import Mathlib.Data.Fintype.Perm

/-!
# The Hopf algebra structure of the coend `∫ X ⊗ X∨` of crossed sets

The coend `∫ X ⊗ X∨` of the crossed sets of a group `G` is a Hopf algebra in this braided category,
whose braiding is not symmetric.  On the pairs `(s, c)` of elements of `G`

* the product of `(s₁, c₁)` and `(s₂, c₂)` is `(s₂ s₁, c₁)` when `c₂ = s₁ c₁ s₁⁻¹`, and the unit
  consists of the pairs `(1, c)`;
* the coproduct of `(s, c)` consists of the pairs of `(c₂ s c₂⁻¹, c₁)` and `(s, c₂)` with
  `c₁ c₂ = c`, and the counit is defined on the pairs `(s, 1)`;
* the antipode carries `(s, c)` to `(c s⁻¹ c⁻¹, c s c⁻¹ s⁻¹ c⁻¹)`.

For the inverse braiding the coend has another product, which carries `(s, 1)` and `(t, 1)` to
`(s t, 1)`.
-/

namespace CategoryTheory.CrossedRel

open MonoidalCategory

variable {G : Type} [Group G]

/-- The exchange of the two middle factors of a product of four crossed sets, by the braiding. -/
theorem rel_tensorμ (X₁ X₂ Y₁ Y₂ : CrossedRel G) (p : (X₁.α × X₂.α) × (Y₁.α × Y₂.α))
    (q : (X₁.α × Y₁.α) × (X₂.α × Y₂.α)) :
    Hom.rel (tensorμ X₁ X₂ Y₁ Y₂) p q ↔
      ((p.1.1, X₂.deg p.1.2 • p.2.1), (p.1.2, p.2.2)) = q := by
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ := p
  simp only [tensorμ, rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, h⟩, _, _, _, _, ⟨rfl, h', rfl⟩, _, _, _, _, ⟨rfl, h''⟩, rfl⟩
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj h''
    rw [h₂]
  · rintro rfl
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, _, _, _, _, ⟨rfl, rfl, rfl⟩, _, _, _, _, ⟨rfl, rfl⟩, rfl⟩

/-- The unit of the coend of crossed sets: the pairs `(1, c)`. -/
def leftCoendOne : 𝟙_ (CrossedRel G) ⟶ leftCoend G :=
  (⟨fun _ p => p.base = 1, fun {_ p} h => by
      change 1 = p.move * p.base * p.move⁻¹ * p.base⁻¹
      rw [h]
      group,
    fun g _ p h => by
      change g * p.base * g⁻¹ = 1
      rw [h]
      group⟩ : Hom (𝟙_ (CrossedRel G)) (leftCoend G))

/-- The counit of the coend of crossed sets, defined on the pairs `(s, 1)`. -/
def leftCoendCounit : leftCoend G ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun p _ => p.move = 1, fun {p _} h => by
      change p.move * p.base * p.move⁻¹ * p.base⁻¹ = 1
      rw [h]
      group,
    fun g p _ h => by
      change g * p.move * g⁻¹ = 1
      rw [h]
      group⟩ : Hom (leftCoend G) (𝟙_ (CrossedRel G)))

/-- The coproduct of the coend of crossed sets: `(s, c)` is related to the pairs of
`(c₂ s c₂⁻¹, c₁)` and `(s, c₂)` with `c₁ c₂ = c`. -/
def leftCoendComul : leftCoend G ⟶ leftCoend G ⊗ leftCoend G :=
  (⟨fun p q => q.1.move * q.2.move = p.move ∧
      q.1.base = q.2.move * p.base * q.2.move⁻¹ ∧ q.2.base = p.base,
    fun {p q} ⟨h₁, h₂, h₃⟩ => by
      change p.move * p.base * p.move⁻¹ * p.base⁻¹ =
        q.1.move * q.1.base * q.1.move⁻¹ * q.1.base⁻¹ *
          (q.2.move * q.2.base * q.2.move⁻¹ * q.2.base⁻¹)
      rw [← h₁, h₂, h₃]
      group,
    fun g p q ⟨h₁, h₂, h₃⟩ => by
      refine ⟨?_, ?_, ?_⟩
      · change g * q.1.move * g⁻¹ * (g * q.2.move * g⁻¹) = g * p.move * g⁻¹
        rw [← h₁]
        group
      · change g * q.1.base * g⁻¹ =
          g * q.2.move * g⁻¹ * (g * p.base * g⁻¹) * (g * q.2.move * g⁻¹)⁻¹
        rw [h₂]
        group
      · change g * q.2.base * g⁻¹ = g * p.base * g⁻¹
        rw [h₃]⟩ : Hom (leftCoend G) (leftCoend G ⊗ leftCoend G))

/-- The antipode of the coend of crossed sets: `(s, c) ↦ (c s⁻¹ c⁻¹, c s c⁻¹ s⁻¹ c⁻¹)`. -/
def leftCoendAntipode : leftCoend G ⟶ leftCoend G :=
  (⟨fun p q => q = ⟨p.move * p.base⁻¹ * p.move⁻¹,
      p.move * p.base * p.move⁻¹ * p.base⁻¹ * p.move⁻¹⟩,
    fun {p q} h => by
      change p.move * p.base * p.move⁻¹ * p.base⁻¹ = q.move * q.base * q.move⁻¹ * q.base⁻¹
      rw [h]
      group,
    fun g p q h => by
      rw [h]
      refine CoendPt.ext ?_ ?_
      · simp only [CoendPt.smul_base, CoendPt.smul_move]
        group
      · simp only [CoendPt.smul_base, CoendPt.smul_move]
        group⟩ : Hom (leftCoend G) (leftCoend G))

/-- The unit of the coend of crossed sets on points. -/
theorem rel_leftCoendOne (u : PUnit) (p : CoendPt G) :
    Hom.rel (leftCoendOne (G := G)) u p ↔ p.base = 1 := Iff.rfl

/-- The counit of the coend of crossed sets on points. -/
theorem rel_leftCoendCounit (p : CoendPt G) (u : PUnit) :
    Hom.rel (leftCoendCounit (G := G)) p u ↔ p.move = 1 := Iff.rfl

/-- The coproduct of the coend of crossed sets on points. -/
theorem rel_leftCoendComul (p q₁ q₂ : CoendPt G) :
    Hom.rel (leftCoendComul (G := G)) p ((q₁, q₂) : CoendPt G × CoendPt G) ↔
      q₁.move * q₂.move = p.move ∧ q₁.base = q₂.move * p.base * q₂.move⁻¹ ∧ q₂.base = p.base :=
  Iff.rfl

/-- The antipode of the coend of crossed sets on points. -/
theorem rel_leftCoendAntipode (p q : CoendPt G) :
    Hom.rel (leftCoendAntipode (G := G)) p q ↔ q = ⟨p.move * p.base⁻¹ * p.move⁻¹,
      p.move * p.base * p.move⁻¹ * p.base⁻¹ * p.move⁻¹⟩ := Iff.rfl

/-- The coend `∫ X ⊗ X∨` of crossed sets is an algebra. -/
instance : MonObj (leftCoend G) where
  one := leftCoendOne
  mul := leftCoendMul
  one_mul := hom_ext fun p q => by
    obtain ⟨u, p⟩ := p
    simp only [rel_comp, rel_whiskerRight, rel_leftUnitor_hom, exists_tensor, rel_leftCoendMul,
      rel_leftCoendOne]
    constructor
    · rintro ⟨p₁, _, ⟨h, rfl⟩, h₁, rfl⟩
      refine CoendPt.ext ?_ ?_
      · change p.base = p.base * p₁.base
        rw [h, mul_one]
      · change p.move = p₁.move
        change p.move = _ at h₁
        rw [h₁, h]
        group
    · rintro rfl
      refine ⟨⟨1, p.move⟩, p, ⟨rfl, rfl⟩, ?_, CoendPt.ext ?_ rfl⟩
      · group
      · group
  mul_one := hom_ext fun p q => by
    obtain ⟨p, u⟩ := p
    simp only [rel_comp, rel_whiskerLeft, rel_rightUnitor_hom, exists_tensor, rel_leftCoendMul,
      rel_leftCoendOne]
    constructor
    · rintro ⟨_, p₂, ⟨rfl, h⟩, h₁, rfl⟩
      refine CoendPt.ext ?_ rfl
      change p.base = p₂.base * p.base
      rw [h, one_mul]
    · rintro rfl
      exact ⟨p, ⟨1, p.base * p.move * p.base⁻¹⟩, ⟨rfl, rfl⟩, rfl, CoendPt.ext (one_mul _).symm rfl⟩
  mul_assoc := hom_ext fun p q => by
    obtain ⟨⟨p₁, p₂⟩, p₃⟩ := p
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, exists_tensor,
      exists_eq_left', rel_leftCoendMul]
    constructor
    · rintro ⟨_, _, ⟨⟨h₁, rfl⟩, rfl⟩, h₂, rfl⟩
      change p₃.move = p₂.base * p₁.base * p₁.move * (p₂.base * p₁.base)⁻¹ at h₂
      refine ⟨p₁, ⟨p₃.base * p₂.base, p₂.move⟩, ⟨rfl, ?_, rfl⟩, h₁, CoendPt.ext ?_ rfl⟩
      · rw [h₂, h₁]
        group
      · exact (mul_assoc _ _ _).symm
    · rintro ⟨_, _, ⟨rfl, h₁, rfl⟩, h₂, rfl⟩
      change p₂.move = p₁.base * p₁.move * p₁.base⁻¹ at h₂
      refine ⟨⟨p₂.base * p₁.base, p₁.move⟩, p₃, ⟨⟨h₂, rfl⟩, rfl⟩, ?_, CoendPt.ext ?_ rfl⟩
      · change p₃.move = p₂.base * p₁.base * p₁.move * (p₂.base * p₁.base)⁻¹
        rw [h₁, h₂]
        group
      · exact mul_assoc _ _ _

/-- The coend `∫ X ⊗ X∨` of crossed sets is a coalgebra. -/
instance : ComonObj (leftCoend G) where
  counit := leftCoendCounit
  comul := leftCoendComul
  counit_comul := hom_ext fun p q => by
    obtain ⟨u, q⟩ := q
    simp only [rel_comp, rel_whiskerRight, rel_leftUnitor_inv, exists_tensor, rel_leftCoendComul,
      rel_leftCoendCounit]
    constructor
    · rintro ⟨q₁, _, ⟨h₁, h₂, h₃⟩, h, rfl⟩
      refine Prod.ext rfl (CoendPt.ext h₃.symm ?_)
      rw [h, one_mul] at h₁
      exact h₁.symm
    · rintro h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨p.move * p.base * p.move⁻¹, 1⟩, p, ⟨one_mul _, rfl, rfl⟩, rfl, rfl⟩
  comul_counit := hom_ext fun p q => by
    obtain ⟨q, u⟩ := q
    simp only [rel_comp, rel_whiskerLeft, rel_rightUnitor_inv, exists_tensor, rel_leftCoendComul,
      rel_leftCoendCounit]
    constructor
    · rintro ⟨_, q₂, ⟨h₁, h₂, h₃⟩, rfl, h⟩
      refine Prod.ext (CoendPt.ext ?_ ?_) rfl
      · change p.base = _
        rw [h₂, h]
        group
      · rw [h, mul_one] at h₁
        exact h₁.symm
    · rintro h
      obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ⟨p, ⟨p.base, 1⟩, ⟨mul_one _, by group, rfl⟩, rfl, rfl⟩
  comul_assoc := hom_ext fun p q => by
    obtain ⟨q₁, q₂, q₃⟩ := q
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, exists_tensor,
      rel_leftCoendComul]
    constructor
    · rintro ⟨x, y, ⟨h₁, h₂, h₃⟩, rfl, h₄, h₅, h₆⟩
      refine ⟨⟨q₃.move * p.base * q₃.move⁻¹, x.move * q₂.move⟩, q₃, ⟨?_, rfl, h₆.trans h₃⟩,
        x, q₂, q₃, ⟨⟨rfl, ?_, ?_⟩, rfl⟩, rfl⟩
      · rw [← h₁, ← h₄, mul_assoc]
      · rw [h₂, ← h₄]
        group
      · rw [h₅, h₃]
    · rintro ⟨x, z, ⟨h₁, h₂, h₃⟩, y₁, y₂, _, ⟨⟨h₄, h₅, h₆⟩, rfl⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨y₁, ⟨p.base, y₂.move * z.move⟩, ⟨?_, ?_, rfl⟩, rfl, rfl, ?_, h₃⟩
      · rw [← h₁, ← h₄, mul_assoc]
      · rw [h₅, h₂]
        group
      · rw [h₆, h₂]

/-- The coend `∫ X ⊗ X∨` of crossed sets is a bialgebra. -/
instance : BimonObj (leftCoend G) where
  mul_comul := hom_ext fun p q => by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    change Hom.rel (leftCoendMul ≫ leftCoendComul) _ _ ↔
      Hom.rel ((leftCoendComul ⊗ₘ leftCoendComul) ≫ tensorμ _ _ _ _ ≫
        (leftCoendMul ⊗ₘ leftCoendMul)) _ _
    simp only [rel_comp, rel_tensorHom, exists_tensor, rel_leftCoendComul, rel_leftCoendMul,
      rel_tensorμ, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, h₁, h₂, h₃⟩
      change q₁.move * q₂.move = p₁.move at h₁
      change q₁.base = q₂.move * (p₂.base * p₁.base) * q₂.move⁻¹ at h₂
      change q₂.base = p₂.base * p₁.base at h₃
      refine ⟨⟨q₂.move * p₁.base * q₂.move⁻¹, q₁.move⟩, ⟨p₁.base, q₂.move⟩,
        ⟨p₁.base * q₂.move * p₁.base⁻¹ * p₂.base * (p₁.base * q₂.move * p₁.base⁻¹)⁻¹,
          p₁.base * q₁.move * p₁.base⁻¹⟩, ⟨p₂.base, p₁.base * q₂.move * p₁.base⁻¹⟩,
        ⟨⟨h₁, rfl, rfl⟩, ?_, rfl, rfl⟩, _, _, _, _, ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
        ⟨?_, CoendPt.ext ?_ rfl⟩, rfl, CoendPt.ext h₃ rfl⟩
      · rw [h, ← h₁]
        group
      · simp only [CoendPt.smul_move]
        group
      · rw [h₂]
        simp only [CoendPt.smul_base]
        group
    · rintro ⟨x, y, x', y', ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, _, _, _, _, ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
        ⟨h₇, rfl⟩, h₈, rfl⟩
      rw [CoendPt.smul_move, ← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq, h₂, h₃] at h₇
      refine ⟨_, ⟨?_, rfl⟩, h₁, ?_, congrArg₂ _ h₆ h₃⟩
      · rw [← h₄, ← h₁, h₇, h₈, h₃]
        group
      · change (_ • x').base * x.base = y.move * (p₂.base * p₁.base) * y.move⁻¹
        rw [CoendPt.smul_base, h₅, h₂, h₃, h₈, h₃]
        group
  one_comul := hom_ext fun p q => by
    obtain ⟨q₁, q₂⟩ := q
    change Hom.rel (leftCoendOne ≫ leftCoendComul) _ _ ↔
      Hom.rel ((λ_ (𝟙_ (CrossedRel G))).inv ≫ (leftCoendOne ⊗ₘ leftCoendOne)) _ _
    simp only [rel_comp, rel_tensorHom, exists_tensor, rel_leftCoendComul, rel_leftCoendOne,
      rel_leftUnitor_inv]
    constructor
    · rintro ⟨y, h, h₁, h₂, h₃⟩
      refine ⟨_, _, rfl, ?_, h₃.trans h⟩
      rw [h₂, h]
      group
    · rintro ⟨_, _, _, h₁, h₂⟩
      refine ⟨⟨1, q₁.move * q₂.move⟩, rfl, rfl, ?_, h₂⟩
      rw [h₁]
      group
  mul_counit := hom_ext fun p q => by
    obtain ⟨p₁, p₂⟩ := p
    change Hom.rel (leftCoendMul ≫ leftCoendCounit) _ _ ↔
      Hom.rel ((leftCoendCounit ⊗ₘ leftCoendCounit) ≫ (λ_ (𝟙_ (CrossedRel G))).hom) _ _
    simp only [rel_comp, rel_tensorHom, exists_tensor, rel_leftCoendCounit, rel_leftCoendMul,
      rel_leftUnitor_hom]
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, h₁⟩
      refine ⟨q, q, ⟨h₁, ?_⟩, rfl⟩
      change p₁.move = 1 at h₁
      rw [h, h₁]
      group
    · rintro ⟨_, _, ⟨h₁, h₂⟩, _⟩
      refine ⟨_, ⟨?_, rfl⟩, h₁⟩
      rw [h₁, h₂]
      group
  one_counit := hom_ext fun p q => by
    change Hom.rel (leftCoendOne ≫ leftCoendCounit) _ _ ↔ _
    simp only [rel_comp, rel_leftCoendCounit, rel_leftCoendOne]
    exact ⟨fun _ => rfl, fun _ => ⟨⟨1, 1⟩, rfl, rfl⟩⟩

/-- The coend `∫ X ⊗ X∨` of crossed sets is a Hopf algebra. -/
instance : HopfObj (leftCoend G) where
  antipode := leftCoendAntipode
  antipode_left := hom_ext fun p q => by
    change Hom.rel (leftCoendComul ≫ leftCoendAntipode ▷ _ ≫ leftCoendMul) _ _ ↔
      Hom.rel (leftCoendCounit ≫ leftCoendOne) _ _
    simp only [rel_comp, rel_whiskerRight, exists_tensor, rel_leftCoendComul, rel_leftCoendMul,
      rel_leftCoendAntipode, rel_leftCoendCounit, rel_leftCoendOne]
    constructor
    · rintro ⟨x, y, ⟨h₁, h₂, h₃⟩, _, _, ⟨rfl, rfl⟩, h₄, rfl⟩
      have h : y.move = x.move⁻¹ := by
        rw [h₄]
        group
      refine ⟨PUnit.unit, ?_, ?_⟩
      · rw [← h₁, h, mul_inv_cancel]
      · change y.base * (x.move * x.base⁻¹ * x.move⁻¹) = 1
        rw [h₂, h₃, h]
        group
    · rintro ⟨_, h₁, h₂⟩
      refine ⟨⟨p.base⁻¹ * q.move * p.base * p.base * (p.base⁻¹ * q.move * p.base)⁻¹,
        p.base⁻¹ * q.move⁻¹ * p.base⟩, ⟨p.base, p.base⁻¹ * q.move * p.base⟩,
        ⟨?_, rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ?_, CoendPt.ext ?_ ?_⟩
      · rw [h₁]
        group
      · group
      · rw [h₂]
        group
      · group
  antipode_right := hom_ext fun p q => by
    change Hom.rel (leftCoendComul ≫ _ ◁ leftCoendAntipode ≫ leftCoendMul) _ _ ↔
      Hom.rel (leftCoendCounit ≫ leftCoendOne) _ _
    simp only [rel_comp, rel_whiskerLeft, exists_tensor, rel_leftCoendComul, rel_leftCoendMul,
      rel_leftCoendAntipode, rel_leftCoendCounit, rel_leftCoendOne]
    constructor
    · rintro ⟨x, y, ⟨h₁, h₂, h₃⟩, _, _, ⟨rfl, rfl⟩, h₄, rfl⟩
      refine ⟨PUnit.unit, ?_, ?_⟩
      · change y.move * y.base * y.move⁻¹ * y.base⁻¹ * y.move⁻¹ = x.base * x.move * x.base⁻¹ at h₄
        rw [eq_mul_inv_iff_mul_eq, ← inv_mul_eq_iff_eq_mul, h₂, h₃] at h₄
        rw [← h₁, ← h₄]
        group
      · change y.move * y.base⁻¹ * y.move⁻¹ * x.base = 1
        rw [h₂, h₃]
        group
    · rintro ⟨_, h₁, h₂⟩
      refine ⟨⟨q.move⁻¹ * p.base * q.move, q.move⟩, ⟨p.base, q.move⁻¹⟩,
        ⟨?_, ?_, rfl⟩, _, _, ⟨rfl, rfl⟩, ?_, CoendPt.ext ?_ rfl⟩
      · rw [h₁, mul_inv_cancel]
      · group
      · group
      · rw [h₂]
        group

/-- The morphism `X ⊗ coev_X ⊗ X∨` of crossed sets on points: it inserts a pair of equal points. -/
theorem rel_coendComulLeg (X : CrossedRel G) (p : X.α × X.α) (q : (X.α × X.α) × (X.α × X.α)) :
    Hom.rel (TensorCat.coendComulLeg X) p q ↔
      q.1.1 = p.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 := by
  obtain ⟨v, d⟩ := p
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := q
  simp only [TensorCat.coendComulLeg, rel_comp, rel_whiskerLeft, rel_whiskerRight,
    rel_associator_hom, rel_associator_inv, rel_rightUnitor_inv, exists_tensor]
  constructor
  · rintro ⟨_, _, _, ⟨h₁, rfl⟩, _, _, _, _, ⟨⟨rfl, h₂⟩, rfl⟩, _, _, _, _, ⟨h₃, rfl⟩, h₄⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨h₅, rfl⟩ := Prod.mk.inj h₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₅
    obtain ⟨h₆, h₇⟩ := Prod.mk.inj h₄
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₆
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₇
    exact ⟨rfl, h₂, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, _, ⟨rfl, rfl⟩, _, _, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, _, _, ⟨rfl, rfl⟩, rfl⟩

/-- The coproduct is that of the coend. -/
theorem leftCoendι_comp_comul (X : CrossedRel G) :
    leftCoendι X ≫ leftCoendComul =
      TensorCat.coendComulLeg X ≫ (leftCoendι X ⊗ₘ leftCoendι X) := by
  refine hom_ext fun p q => ?_
  obtain ⟨v, d⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [rel_comp, rel_tensorHom, exists_tensor, rel_leftCoendComul, rel_coendComulLeg]
  constructor
  · rintro ⟨y, ⟨hb, hm⟩, h₁, h₂, h₃⟩
    refine ⟨v, q₂.move • (d : X.α), q₂.move • (d : X.α), d, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩,
      h₃.trans hb, rfl⟩
    · rw [h₂, hb]
      exact (X.deg_smul _ _).symm
    · change v = q₁.move • q₂.move • (d : X.α)
      rw [← mul_smul, h₁]
      exact hm
  · rintro ⟨v, w, _, d, ⟨rfl, rfl, rfl⟩, ⟨hb, hm⟩, hb', hm'⟩
    change v = q₁.move • (w : X.α) at hm
    change q₁.base = X.deg w at hb
    change w = q₂.move • (d : X.α) at hm'
    refine ⟨⟨X.deg d, q₁.move * q₂.move⟩, ⟨rfl, ?_⟩, rfl, ?_, hb'⟩
    · change v = (q₁.move * q₂.move) • (d : X.α)
      rw [hm, hm', mul_smul]
    · rw [hb, hm', X.deg_smul]

/-- The counit is that of the coend. -/
theorem leftCoendι_comp_counit (X : CrossedRel G) :
    leftCoendι X ≫ leftCoendCounit = ε_ (ᘁX : CrossedRel G) X := by
  refine hom_ext fun p u => ?_
  obtain ⟨v, d⟩ := p
  simp only [rel_comp, rel_leftCoendCounit, rel_leftEvaluation]
  constructor
  · rintro ⟨q, ⟨-, h⟩, h₁⟩
    change v = q.move • d at h
    rwa [h₁, one_smul] at h
  · intro h
    exact ⟨⟨X.deg d, 1⟩, ⟨rfl, h.trans (one_smul G d).symm⟩, rfl⟩

/-- The inverse braiding of crossed sets carries `(x, y)` to `(y, |y|⁻¹ • x)`. -/
theorem rel_reverseBraiding_hom (X Y : CrossedRel G) (p : X.α × Y.α) (q : Y.α × X.α) :
    Hom.rel ((reverseBraiding (CrossedRel G)).braiding X Y).hom p q ↔
      (p.2, (Y.deg p.2)⁻¹ • p.1) = q := Iff.rfl

open TensorCat in
/-- The product of the coend of crossed sets for the inverse braiding carries `(s, 1)` and `(t, 1)`
to `(s t, 1)`. -/
theorem base_of_isDualCoendMul_reverseBraiding (m : leftCoend G ⊗ leftCoend G ⟶ leftCoend G)
    (h : letI : BraidedCategory (CrossedRel G) := reverseBraiding (CrossedRel G)
      IsDualCoendMul (𝟭 (CrossedRel G)) isDualCoend_leftCoend m) {s t : G} {q : CoendPt G}
    (hq : Hom.rel m ((⟨s, 1⟩, ⟨t, 1⟩) : CoendPt G × CoendPt G) q) : q.base = s * t := by
  have h₁ := (h (orbit s) (orbit t)).1
  simp only [Functor.LaxMonoidal.id_μ, Functor.id_map, Functor.id_obj, Category.id_comp] at h₁
  rw [← rel_leftCoendι_tensorHom_comp] at hq
  erw [h₁] at hq
  simp only [dualCoendBraidLM, rel_comp, rel_whiskerLeft, rel_associator_hom,
    rel_associator_inv, rel_leftDualTensorIso_inv, exists_tensor, rel_reverseBraiding_hom,
    exists_eq_left'] at hq
  obtain ⟨_, _, _, ⟨_, _, _, _, ⟨rfl, e⟩, _, _, _, _, ⟨rfl, e₁⟩, e₂, rfl⟩, hb, -⟩ := hq
  obtain ⟨e₃, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₃
  obtain ⟨rfl, e₄⟩ := Prod.mk.inj e₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₄
  rw [hb]
  change (orbit s).deg (((orbit t).deg 1 * ((orbit t).deg 1)⁻¹)⁻¹ • (1 : G)) * (orbit t).deg 1 = _
  simp only [mul_inv_cancel, inv_one, one_smul, one_mul, mul_one]

open TensorCat in
/-- For the symmetric group on three letters, the product of the coend of crossed sets is not that
for the inverse braiding. -/
theorem not_isDualCoendMul_reverseBraiding :
    letI : BraidedCategory (CrossedRel (Equiv.Perm (Fin 3))) := reverseBraiding _
    ¬ IsDualCoendMul (𝟭 (CrossedRel (Equiv.Perm (Fin 3)))) isDualCoend_leftCoend leftCoendMul := by
  intro h
  have e := base_of_isDualCoendMul_reverseBraiding leftCoendMul h (s := Equiv.swap 0 1)
    (t := Equiv.swap 1 2) (q := ⟨Equiv.swap 1 2 * Equiv.swap 0 1, 1⟩) ⟨by decide, rfl⟩
  revert e
  decide

end CategoryTheory.CrossedRel
