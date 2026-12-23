/-
Multifusion categories whose centre has scalar endomorphisms of the unit object are connected.
-/
import Canon.Lemmas.TensorCat.Column.Centre
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentralRetract
import Canon.TensorCat.ModuleCategory

/-!
# Connected multifusion categories

Let `C` be a multifusion category in whose Drinfeld centre the unit object has only scalar
endomorphisms.

* `TensorCat.exists_unitMul_ne_zero`: for nonzero endomorphisms `g` and `h` of the unit object
  some object is not killed by `g` on the left followed by `h` on the right.
* `TensorCat.unitMul_tensorObj_ne_zero`, `TensorCat.unitMul_dual_ne_zero`: joining components by
  objects is transitive and symmetric.
* `TensorCat.eq_zero_of_actionHomLeft_eq_zero`: the endomorphisms of the unit object act
  faithfully on every nonzero module category.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left multiplication on a product is that on the first factor. -/
theorem unitLeftMul_tensorObj (e : 𝟙_ C ⟶ 𝟙_ C) (x y : C) :
    unitLeftMul e (x ⊗ y) = unitLeftMul e x ▷ y := by
  simp only [unitLeftMul, comp_whiskerRight]
  monoidal

/-- The right multiplication on a product is that on the second factor. -/
theorem unitRightMul_tensorObj (e : 𝟙_ C ⟶ 𝟙_ C) (x y : C) :
    unitRightMul e (x ⊗ y) = x ◁ unitRightMul e y := by
  simp only [unitRightMul, MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- Inside a product, right multiplication of the first factor is left multiplication of the
second. -/
theorem unitRightMul_whiskerRight (e : 𝟙_ C ⟶ 𝟙_ C) (x y : C) :
    unitRightMul e x ▷ y = x ◁ unitLeftMul e y :=
  (whiskerLeft_leftUnitor_conj e x y).symm

/-- On the unit object left multiplication is the endomorphism itself. -/
theorem unitLeftMul_tensorUnit (e : 𝟙_ C ⟶ 𝟙_ C) : unitLeftMul e (𝟙_ C) = e := by
  simp [unitLeftMul, unitors_equal, unitors_inv_equal]

/-- On the unit object right multiplication is the endomorphism itself. -/
theorem unitRightMul_tensorUnit (e : 𝟙_ C ⟶ 𝟙_ C) : unitRightMul e (𝟙_ C) = e := by
  simp [unitRightMul, ← unitors_equal, ← unitors_inv_equal]

/-- Left multiplications compose. -/
theorem unitLeftMul_comp (e e' : 𝟙_ C ⟶ 𝟙_ C) (x : C) :
    unitLeftMul (e ≫ e') x = unitLeftMul e x ≫ unitLeftMul e' x := by
  simp [unitLeftMul]

/-- Right multiplications compose. -/
theorem unitRightMul_comp (e e' : 𝟙_ C ⟶ 𝟙_ C) (x : C) :
    unitRightMul (e ≫ e') x = unitRightMul e x ≫ unitRightMul e' x := by
  simp [unitRightMul]

/-- The coevaluation followed by left multiplication of the first factor is that endomorphism of
the unit object followed by the coevaluation. -/
theorem coevaluation_unitLeftMul (e : 𝟙_ C ⟶ 𝟙_ C) (x x' : C) [ExactPairing x x'] :
    η_ x x' ≫ unitLeftMul e x ▷ x' = e ≫ η_ x x' := by
  rw [← unitLeftMul_tensorObj, ← unitLeftMul_naturality, unitLeftMul_tensorUnit]

/-- The coevaluation followed by right multiplication of the second factor is that endomorphism
of the unit object followed by the coevaluation. -/
theorem coevaluation_unitRightMul (e : 𝟙_ C ⟶ 𝟙_ C) (x x' : C) [ExactPairing x x'] :
    η_ x x' ≫ x ◁ unitRightMul e x' = e ≫ η_ x x' := by
  rw [← unitRightMul_tensorObj, ← unitRightMul_naturality, unitRightMul_tensorUnit]

end Monoidal

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Left multiplication is additive in the endomorphism. -/
theorem unitLeftMul_sum {J : Type*} (s : Finset J) (e : J → (𝟙_ C ⟶ 𝟙_ C)) (x : C) :
    unitLeftMul (∑ j ∈ s, e j) x = ∑ j ∈ s, unitLeftMul (e j) x := by
  simp [unitLeftMul, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Right multiplication is additive in the endomorphism. -/
theorem unitRightMul_sum {J : Type*} (s : Finset J) (e : J → (𝟙_ C ⟶ 𝟙_ C)) (x : C) :
    unitRightMul (∑ j ∈ s, e j) x = ∑ j ∈ s, unitRightMul (e j) x := by
  simp [unitRightMul, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- An endomorphism that the coevaluation kills is zero. -/
theorem eq_zero_of_coevaluation_whiskerLeft (x' x : C) [ExactPairing x' x] (p : x ⟶ x)
    (h : η_ x' x ≫ x' ◁ p = 0) : p = 0 := by
  have hz : p = (ρ_ x).inv ≫ x ◁ (η_ x' x ≫ x' ◁ p) ≫ (α_ x x' x).inv ≫
      ε_ x' x ▷ x ≫ (λ_ x).hom := by
    symm
    calc _ = 𝟙 _ ⊗≫ x ◁ η_ x' x ⊗≫ ((x ⊗ x') ◁ p ≫ ε_ x' x ▷ x) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (x ◁ η_ x' x ⊗≫ ε_ x' x ▷ x) ⊗≫ p := by
          rw [whisker_exchange]; monoidal
      _ = p := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [hz, h, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- An endomorphism that the coevaluation kills is zero. -/
theorem eq_zero_of_coevaluation_whiskerRight (x x' : C) [ExactPairing x x'] (p : x ⟶ x)
    (h : η_ x x' ≫ p ▷ x' = 0) : p = 0 := by
  have hz : p = (λ_ x).inv ≫ (η_ x x' ≫ p ▷ x') ▷ x ≫ (α_ x x' x).hom ≫
      x ◁ ε_ x x' ≫ (ρ_ x).hom := by
    symm
    calc _ = 𝟙 _ ⊗≫ η_ x x' ▷ x ⊗≫ (p ▷ (x' ⊗ x) ≫ x ◁ ε_ x x') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ x x' ▷ x ⊗≫ x ◁ ε_ x x') ⊗≫ p := by
          rw [← whisker_exchange]; monoidal
      _ = p := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [hz, h, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

end Preadditive

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- A nonzero morphism out of the unit object that an idempotent of a component fixes has a left
inverse on that component. -/
theorem exists_comp_eq_idem [IsMultifusion k C] [IsAlgClosed k] (c : UnitComponent C) {Y : C}
    (m : 𝟙_ C ⟶ Y) (hc : c.idem ≫ m = m) (hm : m ≠ 0) : ∃ r, m ≫ r = c.idem := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k m
  obtain ⟨t, ht⟩ := Column.exists_comp_idem_eq_smul k c (m ≫ g)
  have h1 : m ≫ g ≫ c.idem = t • c.idem := by rw [← ht, Category.assoc]
  have ht0 : t ≠ 0 := by
    intro h0
    apply hm
    have hcm : c.idem ≫ (m ≫ g) = (m ≫ g) ≫ c.idem := unit_end_comm _ _
    calc m = (c.idem ≫ (m ≫ g)) ≫ m := by
          rw [← Category.assoc c.idem, hc, Category.assoc, hg]
      _ = 0 := by rw [hcm, ht, h0, zero_smul, zero_comp]
  refine ⟨t⁻¹ • (g ≫ c.idem), ?_⟩
  rw [Linear.comp_smul, h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]

omit [MonoidalLinear k C] in
include k in
/-- Joining components is transitive. -/
theorem unitMul_tensorObj_ne_zero [IsAlgClosed k] [IsMultifusion k C] (i j l : UnitComponent C)
    {d x : C} (hp : unitLeftMul i.idem d ≫ unitRightMul j.idem d ≠ 0)
    (hq : unitLeftMul j.idem x ≫ unitRightMul l.idem x ≠ 0) :
    unitLeftMul i.idem (d ⊗ x) ≫ unitRightMul l.idem (d ⊗ x) ≠ 0 := by
  intro h0
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let p := unitLeftMul i.idem d ≫ unitRightMul j.idem d
  let q := unitLeftMul j.idem x ≫ unitRightMul l.idem x
  have hpq : p ▷ x ≫ d ◁ q = 0 := by
    have hjj : d ◁ (unitLeftMul j.idem x ≫ unitLeftMul j.idem x) =
        d ◁ unitLeftMul j.idem x := by
      rw [← unitLeftMul_comp, j.idem_comp_idem]
    simp only [p, q, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      unitRightMul_whiskerRight]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← unitLeftMul_comp, j.idem_comp_idem,
      ← unitRightMul_whiskerRight, ← unitLeftMul_tensorObj, ← unitRightMul_tensorObj,
      unitRightMul_whiskerRight]
    rw [unitLeftMul_naturality_assoc, h0, comp_zero]
  let m : 𝟙_ C ⟶ (ᘁd : C) ⊗ d := η_ (ᘁd : C) d ≫ (ᘁd : C) ◁ p
  have hm0 : m ≠ 0 := fun h => hp (eq_zero_of_coevaluation_whiskerLeft _ _ p h)
  have hjm : j.idem ≫ m = m := by
    have hp' : p ≫ unitRightMul j.idem d = p := by
      simp only [p, Category.assoc, ← unitRightMul_comp, j.idem_comp_idem]
    have h1 : m ≫ unitRightMul j.idem ((ᘁd : C) ⊗ d) = m := by
      rw [unitRightMul_tensorObj]
      simp only [m, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hp']
    rw [← unitRightMul_naturality, unitRightMul_tensorUnit] at h1
    exact h1
  obtain ⟨r, hr⟩ := exists_comp_eq_idem k j m hjm hm0
  have hqm : m ▷ x ≫ ((ᘁd : C) ⊗ d) ◁ q = 0 := by
    have : m ▷ x ≫ ((ᘁd : C) ⊗ d) ◁ q =
        η_ (ᘁd : C) d ▷ x ≫ (α_ _ _ _).hom ≫ (ᘁd : C) ◁ (p ▷ x ≫ d ◁ q) ≫
          (α_ _ _ _).inv := by
      simp only [m]
      monoidal
    rw [this, hpq, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, comp_zero]
  apply hq
  have hqq : q = q ≫ unitLeftMul j.idem x := by
    simp only [q, Category.assoc]
    rw [unitRightMul_naturality, ← Category.assoc, ← unitLeftMul_comp, j.idem_comp_idem]
  calc q = (λ_ x).inv ≫ 𝟙_ C ◁ q ≫ (m ≫ r) ▷ x ≫ (λ_ x).hom := by
        rw [hr]
        conv_lhs => rw [hqq]
        simp [unitLeftMul]
    _ = (λ_ x).inv ≫ (m ▷ x ≫ ((ᘁd : C) ⊗ d) ◁ q) ≫ r ▷ x ≫ (λ_ x).hom := by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc, Category.assoc]
    _ = 0 := by rw [hqm, zero_comp, comp_zero]

omit [Linear k C] [MonoidalLinear k C] in
/-- Joining components is symmetric. -/
theorem unitMul_dual_ne_zero (i j : UnitComponent C) {d' d : C} [ExactPairing d' d]
    (hp : unitLeftMul i.idem d ≫ unitRightMul j.idem d ≠ 0) :
    unitLeftMul j.idem d' ≫ unitRightMul i.idem d' ≠ 0 := by
  intro h0
  refine hp (eq_zero_of_coevaluation_whiskerLeft d' d _ ?_)
  have h1 : η_ d' d ≫ d' ◁ (unitLeftMul i.idem d ≫ unitRightMul j.idem d) =
      η_ d' d ≫ (unitLeftMul j.idem d' ≫ unitRightMul i.idem d') ▷ d := by
    rw [comp_whiskerRight, reassoc_of% coevaluation_unitLeftMul j.idem d' d,
      unitRightMul_whiskerRight, unitLeftMul_naturality, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc j.idem, ← coevaluation_unitRightMul j.idem d' d, Category.assoc]
  rw [h1, h0, MonoidalPreadditive.zero_whiskerRight, comp_zero]

variable [IsAlgClosed k] [IsMultifusion k C]
  (hC : ∀ f : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C), ∃ t : k, f = t • 𝟙 _)

include hC in
omit [IsAlgClosed k] [IsMultifusion k C] in
/-- A central endomorphism of the unit object is a scalar. -/
theorem exists_eq_smul_of_isCentralUnitEnd {r : 𝟙_ C ⟶ 𝟙_ C} (hr : IsCentralUnitEnd r) :
    ∃ t : k, r = t • 𝟙 _ := by
  let f : 𝟙_ (Center C) ⟶ 𝟙_ (Center C) :=
    { f := r
      comm := fun U => by
        change r ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ r
        have h := hr U
        simp only [unitLeftMul, unitRightMul] at h
        rw [← cancel_epi (λ_ U).inv, ← cancel_mono (ρ_ U).hom]
        simpa using h }
  obtain ⟨t, ht⟩ := hC f
  exact ⟨t, congrArg Center.Hom.f ht⟩

include hC in
/-- In a connected multifusion category any two components of the unit object are joined. -/
theorem exists_idem_unitMul_ne_zero (a b : UnitComponent C) :
    ∃ d : C, unitLeftMul a.idem d ≫ unitRightMul b.idem d ≠ 0 := by
  classical
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := C)
  obtain ⟨a', ha⟩ := hall a
  obtain ⟨b', hb⟩ := hall b
  let J : Fin n → Prop := fun i => ∃ d : C,
    unitLeftMul a.idem d ≫ unitRightMul (c i).idem d ≠ 0
  let S : Finset (Fin n) := Finset.univ.filter J
  have haa : a' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, 𝟙_ C, by
    rw [← ha, unitLeftMul_tensorUnit, unitRightMul_tensorUnit, (c a').idem_comp_idem]
    exact (c a').idem_ne_zero⟩
  -- what is joined to `a` is not joined to the rest
  have hout : ∀ i ∈ S, ∀ j ∉ S, ∀ x : C,
      unitLeftMul (c i).idem x ≫ unitRightMul (c j).idem x = 0 ∧
        unitLeftMul (c j).idem x ≫ unitRightMul (c i).idem x = 0 := by
    intro i hi j hj x
    obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨by_contra fun hne => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, d ⊗ x,
        unitMul_tensorObj_ne_zero k a (c i) (c j) hd hne⟩), by_contra fun hne => hj
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, d ⊗ (ᘁx : C), unitMul_tensorObj_ne_zero k a (c i) (c j) hd
            (unitMul_dual_ne_zero _ _ hne)⟩)⟩
  let r : 𝟙_ C ⟶ 𝟙_ C := ∑ i ∈ S, (c i).idem
  have hrc : IsCentralUnitEnd r := by
    intro x
    have h1 : 𝟙 x = unitRightMul (∑ i, (c i).idem) x := by rw [hsum]; simp [unitRightMul]
    have h2 : 𝟙 x = unitLeftMul (∑ i, (c i).idem) x := by rw [hsum]; simp [unitLeftMul]
    calc unitLeftMul r x = unitLeftMul r x ≫ unitRightMul (∑ i, (c i).idem) x := by
          rw [← h1, Category.comp_id]
      _ = ∑ i ∈ S, ∑ j ∈ S, unitLeftMul (c i).idem x ≫ unitRightMul (c j).idem x := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => (hout i hi j hj x).1).symm
      _ = unitLeftMul (∑ i, (c i).idem) x ≫ unitRightMul r x := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => (hout j hj i hi x).2
      _ = unitRightMul r x := by rw [← h2, Category.id_comp]
  obtain ⟨t, ht⟩ := exists_eq_smul_of_isCentralUnitEnd k hC hrc
  have hra : r ≫ (c a').idem = (c a').idem := by
    simp only [r, Preadditive.sum_comp]
    rw [Finset.sum_eq_single_of_mem a' haa fun i _ hi => horth i a' hi, (c a').idem_comp_idem]
  have ht1 : t = 1 := by
    rw [ht, Linear.smul_comp, Category.id_comp] at hra
    by_contra hne
    apply (c a').idem_ne_zero
    have : (t - 1) • (c a').idem = 0 := by rw [sub_smul, hra, one_smul, sub_self]
    exact (smul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 this
  by_contra hnone
  push Not at hnone
  have hbS : b' ∉ S := fun hb' => by
    obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hb').2
    exact hd (hb ▸ hnone d)
  apply (c b').idem_ne_zero
  have : r ≫ (c b').idem = 0 := by
    simp only [r, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i hi => horth i b' fun e => hbS (e ▸ hi)
  rwa [ht, ht1, one_smul, Category.id_comp] at this

include hC in
/-- In a connected multifusion category, for nonzero endomorphisms `g` and `h` of the unit
object some object is not killed by `g` on the left followed by `h` on the right. -/
theorem exists_unitMul_ne_zero {g h : 𝟙_ C ⟶ 𝟙_ C} (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ d : C, unitLeftMul g d ≫ unitRightMul h d ≠ 0 := by
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := C)
  have key : ∀ {e : 𝟙_ C ⟶ 𝟙_ C}, e ≠ 0 → ∃ (i : Fin n) (t : k), t ≠ 0 ∧
      e ≫ (c i).idem = t • (c i).idem := by
    intro e he
    by_contra! hne
    apply he
    rw [← Category.comp_id e, ← hsum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨t, ht⟩ := Column.exists_comp_idem_eq_smul k (c i) e
    rcases eq_or_ne t 0 with h0 | h0
    · rw [ht, h0, zero_smul]
    · exact absurd ht (hne i t h0)
  obtain ⟨i, s, hs, his⟩ := key hg
  obtain ⟨j, t, ht, hjt⟩ := key hh
  obtain ⟨d, hd⟩ := exists_idem_unitMul_ne_zero k hC (c i) (c j)
  refine ⟨d, fun h0 => hd ?_⟩
  have hst : (s * t) • (unitLeftMul (c i).idem d ≫ unitRightMul (c j).idem d) = 0 := by
    have h1 : unitLeftMul (g ≫ (c i).idem) d ≫ unitRightMul (h ≫ (c j).idem) d = 0 := by
      rw [unitLeftMul_comp, unitRightMul_comp, Category.assoc,
        unitLeftMul_naturality_assoc, reassoc_of% h0, zero_comp, comp_zero]
    rw [his, hjt] at h1
    simpa [unitLeftMul, unitRightMul, smul_smul, mul_comm] using h1
  exact (smul_eq_zero_iff_right (mul_ne_zero hs ht)).1 hst

include hC in
/-- The endomorphisms of the unit object of a connected multifusion category act faithfully on a
nonzero module category. -/
theorem eq_zero_of_actionHomLeft_eq_zero {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] (hM : ∃ m : M, ¬ IsZero m)
    {h : 𝟙_ C ⟶ 𝟙_ C} (h0 : ∀ n : M, h ⊵ₗ n = 0) : h = 0 := by
  by_contra hne
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨m, hm⟩ := hM
  apply hm
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  have key : ∀ i, (c i).idem ⊵ₗ m = 0 := by
    intro i
    obtain ⟨d, hd⟩ := exists_unitMul_ne_zero k hC (c i).idem_ne_zero hne
    let p := unitLeftMul (c i).idem d ≫ unitRightMul h d
    let μ : 𝟙_ C ⟶ d ⊗ dᘁ := η_ d dᘁ ≫ p ▷ dᘁ
    have hcμ : (c i).idem ≫ μ = μ := by
      have hp : unitLeftMul (c i).idem d ≫ p = p := by
        simp only [p]
        rw [← Category.assoc, ← unitLeftMul_comp, (c i).idem_comp_idem]
      simp only [μ]
      rw [← reassoc_of% coevaluation_unitLeftMul (c i).idem d dᘁ, ← comp_whiskerRight, hp]
    obtain ⟨r, hr⟩ := exists_comp_eq_idem k (c i) μ hcμ
      fun h1 => hd (eq_zero_of_coevaluation_whiskerRight d dᘁ p h1)
    have hz : (unitRightMul h d ▷ dᘁ) ⊵ₗ m = 0 := by
      have hu : unitLeftMul h dᘁ ⊵ₗ m = 0 := by
        simp only [unitLeftMul, comp_actionHomLeft, whiskerRight_actionHomLeft, h0,
          Category.assoc]
        simp
      rw [unitRightMul_whiskerRight, whiskerLeft_actionHomLeft, hu,
        ActionLinear.actionHomRight_zero k, zero_comp, comp_zero]
    rw [← hr]
    simp only [μ, p, comp_whiskerRight, comp_actionHomLeft, hz, zero_comp, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  have hid : (∑ i, (c i).idem) ⊵ₗ m = 0 := by
    have : (actionRight C m).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
    exact ((actionRight C m).map_sum _ _).trans (Finset.sum_eq_zero fun i _ => key i)
  rw [hsum, id_actionHomLeft] at hid
  rw [← (λₗ[C] m).inv_hom_id, ← Category.id_comp (λₗ[C] m).hom, hid, zero_comp, comp_zero]

end TensorCat
