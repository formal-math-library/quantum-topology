import Canon.Other.Proofs.CharacterVariety.BassSerreTree
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Normal forms of lattices in the plane over a discrete valuation ring

Every lattice in `F²` is a multiple of exactly one kind of lattice: for a primitive vector `e`
and `n : ℕ`, the integral vectors `x` with `det (e, x) ∈ π ^ n O`.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F}

theorem coe_smul_vec (r : O) (x : Fin 2 → F) : r • x = (r : F) • x := rfl

/-- The determinant of two vectors of the plane. -/
def planeDet (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

theorem planeDet_mulVec (g : SL(2, F)) (x y : Fin 2 → F) :
    planeDet ((g : Matrix (Fin 2) (Fin 2) F).mulVec x) ((g : Matrix (Fin 2) (Fin 2) F).mulVec y) =
      planeDet x y := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  simp only [planeDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (x 0 * y 1 - x 1 * y 0) * h

theorem planeDet_smul_smul (a b : F) (x y : Fin 2 → F) :
    planeDet (a • x) (b • y) = a * b * planeDet x y := by
  simp [planeDet]; ring

theorem planeDet_add_right (x y z : Fin 2 → F) :
    planeDet x (y + z) = planeDet x y + planeDet x z := by
  simp [planeDet]; ring

theorem planeDet_smul_right (a : F) (x y : Fin 2 → F) :
    planeDet x (a • y) = a * planeDet x y := by
  simp [planeDet]; ring

/-- A vector with coordinates in `O`. -/
def IsIntegralVec (O : ValuationSubring F) (x : Fin 2 → F) : Prop := ∀ i, x i ∈ O

/-- An integral vector one of whose coordinates is a unit. -/
def IsPrimitiveVec (O : ValuationSubring F) (e : Fin 2 → F) : Prop :=
  IsIntegralVec O e ∧ ∃ i, (e i)⁻¹ ∈ O ∧ e i ≠ 0

theorem IsIntegralVec.planeDet_mem {x y : Fin 2 → F} (hx : IsIntegralVec O x)
    (hy : IsIntegralVec O y) : planeDet x y ∈ O :=
  sub_mem (mul_mem (hx 0) (hy 1)) (mul_mem (hx 1) (hy 0))

theorem isIntegralVec_vec {a b : F} (ha : a ∈ O) (hb : b ∈ O) : IsIntegralVec O ![a, b] := by
  intro i; fin_cases i <;> simpa

theorem IsPrimitiveVec.exists_partner {e : Fin 2 → F} (he : IsPrimitiveVec O e) :
    ∃ f, IsIntegralVec O f ∧ planeDet e f = 1 := by
  obtain ⟨-, i, hi, hne⟩ := he
  fin_cases i
  · exact ⟨![0, (e 0)⁻¹], isIntegralVec_vec (zero_mem O) hi, by
      simp only [Fin.zero_eta] at hne
      simp [planeDet, hne]⟩
  · exact ⟨![-(e 1)⁻¹, 0], isIntegralVec_vec (neg_mem hi) (zero_mem O), by
      simp only [Fin.mk_one] at hne
      simp [planeDet, hne]⟩

theorem IsPrimitiveVec.mem_of_smul {e : Fin 2 → F} (he : IsPrimitiveVec O e) {c : F}
    (hc : IsIntegralVec O (c • e)) : c ∈ O := by
  obtain ⟨-, i, hi, hne⟩ := he
  have h := mul_mem (hc i) hi
  rwa [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one] at h

theorem eq_add_smul {e f : Fin 2 → F} (h : planeDet e f = 1) (x : Fin 2 → F) :
    x = planeDet x f • e + planeDet e x • f := by
  ext i
  simp only [planeDet] at h ⊢
  fin_cases i
  · simp; linear_combination -(x 0) * h
  · simp; linear_combination -(x 1) * h

/-- For a vector `e` and an element `c` of `O`, the integral vectors `x` with
`det (e, x) ∈ c O`. -/
def detLattice (e : Fin 2 → F) (c : O) : Submodule O (Fin 2 → F) where
  carrier := {x | IsIntegralVec O x ∧ ∃ r : O, planeDet e x = (c : F) * r}
  zero_mem' := ⟨fun _ => zero_mem O, 0, by simp [planeDet]⟩
  add_mem' := by
    rintro x y ⟨hx, r, hr⟩ ⟨hy, s, hs⟩
    exact ⟨fun i => add_mem (hx i) (hy i), r + s, by
      rw [planeDet_add_right, hr, hs]; push_cast; ring⟩
  smul_mem' := by
    rintro a x ⟨hx, r, hr⟩
    refine ⟨fun i => mul_mem a.2 (hx i), a * r, ?_⟩
    rw [coe_smul_vec, planeDet_smul_right, hr]
    push_cast; ring

theorem self_mem_detLattice {e : Fin 2 → F} (he : IsPrimitiveVec O e) (c : O) :
    e ∈ detLattice e c :=
  ⟨he.1, 0, by simp [planeDet, mul_comm]⟩

theorem smul_mem_detLattice {e x : Fin 2 → F} (he : IsPrimitiveVec O e) (hx : IsIntegralVec O x)
    (c : O) : (c : F) • x ∈ detLattice e c :=
  ⟨fun i => mul_mem c.2 (hx i), ⟨planeDet e x, he.1.planeDet_mem hx⟩, by
    simp [planeDet]; ring⟩

/-- A lattice containing `e` and an integral vector `z` with `det (e, z)` of the exact size `c`
contains `detLattice e c`. -/
theorem detLattice_le {e z : Fin 2 → F} {c : O} {u : Oˣ} {S : Submodule O (Fin 2 → F)}
    (he : IsPrimitiveVec O e) (heS : e ∈ S) (hzS : z ∈ S) (hz : IsIntegralVec O z)
    (hd : planeDet e z = (c : F) * (u : O)) : detLattice e c ≤ S := by
  rintro x ⟨hx, r, hr⟩
  obtain ⟨f, hf, hef⟩ := he.exists_partner
  set t : O := r * ↑u⁻¹
  have ht : planeDet e x = (t : F) * planeDet e z := by
    rw [hr, hd]
    have : ((↑u⁻¹ : O) : F) * ((↑u : O) : F) = 1 := by
      rw [← Subring.coe_mul]; simp
    show _ = ((r * ↑u⁻¹ : O) : F) * _
    push_cast
    linear_combination -(c : F) * (r : F) * this
  have hmem : planeDet x f - (t : F) * planeDet z f ∈ O :=
    sub_mem (hx.planeDet_mem hf) (mul_mem t.2 (hz.planeDet_mem hf))
  have hxeq : x = (⟨_, hmem⟩ : O) • e + t • z := by
    calc x = planeDet x f • e + planeDet e x • f := eq_add_smul hef x
      _ = (planeDet x f - (t : F) * planeDet z f) • e +
          (t : F) • (planeDet z f • e + planeDet e z • f) := by
        simp only [smul_add, smul_smul, ht, sub_smul]
        abel
      _ = _ := by
        rw [← eq_add_smul hef z]
        rfl
  rw [hxeq]
  exact add_mem (S.smul_mem _ heS) (S.smul_mem _ hzS)

theorem exists_partner_mem {e : Fin 2 → F} (he : IsPrimitiveVec O e) (c : O) :
    ∃ z ∈ detLattice e c, IsIntegralVec O z ∧ planeDet e z = (c : F) := by
  obtain ⟨f, hf, hef⟩ := he.exists_partner
  exact ⟨(c : F) • f, smul_mem_detLattice he hf c, fun i => mul_mem c.2 (hf i), by
    rw [show planeDet e ((c : F) • f) = (c : F) * planeDet e f by simp [planeDet]; ring, hef,
      mul_one]⟩

theorem detLattice_eq_of_mem {e e' : Fin 2 → F} {c : O} (he : IsPrimitiveVec O e)
    (he' : IsPrimitiveVec O e') (h : e' ∈ detLattice e c) :
    detLattice e' c = detLattice e c := by
  obtain ⟨r, hr⟩ := h.2
  obtain ⟨z, hz, hzi, hdz⟩ := exists_partner_mem he c
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨f, hf, hef⟩ := he'.exists_partner
    obtain ⟨s, hs⟩ := hx.2
    rw [eq_add_smul hef x, hs]
    refine add_mem ((detLattice e c).smul_mem ⟨_, hx.1.planeDet_mem hf⟩ h) ?_
    rw [mul_smul]
    exact smul_mem_detLattice he (fun i => mul_mem s.2 (hf i)) c
  · intro x hx
    obtain ⟨s, hs⟩ := hx.2
    refine ⟨hx.1, ?_⟩
    obtain ⟨f, hf, hef⟩ := he.exists_partner
    refine ⟨⟨planeDet e' f, he'.1.planeDet_mem hf⟩ * s -
      r * ⟨planeDet x f, hx.1.planeDet_mem hf⟩, ?_⟩
    conv_lhs => rw [eq_add_smul hef x, hs]
    have hee : planeDet e' e = -((c : F) * r) := by rw [← hr]; simp [planeDet]; ring
    rw [planeDet_add_right]
    have h1 : planeDet e' (planeDet x f • e) = planeDet x f * planeDet e' e := by
      simp [planeDet]; ring
    have h2 : planeDet e' (((c : F) * s) • f) = (c : F) * s * planeDet e' f := by
      simp [planeDet]; ring
    rw [h1, h2, hee]
    push_cast
    ring

theorem isLattice_detLattice [IsDiscreteValuationRing O] {e : Fin 2 → F} {c : O}
    (he : IsPrimitiveVec O e) (hc : c ≠ 0) : Submodule.IsLattice F (detLattice e c) where
  fg := by
    classical
    let std : Submodule O (Fin 2 → F) := Submodule.span O (Set.range fun i => Pi.single i (1 : F))
    have hle : detLattice e c ≤ std := by
      intro x hx
      have : x = ∑ i, (⟨x i, hx.1 i⟩ : O) • Pi.single i (1 : F) := by
        ext j
        simp [Finset.sum_apply, coe_smul_vec, Pi.single_apply]
      rw [this]
      exact sum_mem fun i _ => std.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have : IsNoetherian O std :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
    have := isNoetherian_of_le hle
    exact Module.Finite.iff_fg.1 inferInstance
  span_eq_top := by
    obtain ⟨z, hz, -, hdz⟩ := exists_partner_mem he c
    obtain ⟨f, hf, hef⟩ := he.exists_partner
    rw [eq_top_iff]
    intro x _
    rw [eq_add_smul hef x]
    have hcf : (c : F) ≠ 0 := by simpa using hc
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (self_mem_detLattice he c))) ?_
    rw [show planeDet e x • f = (planeDet e x * (c : F)⁻¹) • ((c : F) • f) by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcf, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (smul_mem_detLattice he hf c))

theorem mem_of_smul_pow_eq {π : O} (hπ : Irreducible π) {a : F} {m n : ℕ}
    (h : (π : F) ^ m = a * (π : F) ^ n) (ha : a ∈ O) : n ≤ m := by
  have h' : π ^ m = ⟨a, ha⟩ * π ^ n := Subtype.ext (by push_cast; exact h)
  exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).1 ⟨⟨a, ha⟩, by rw [h', mul_comm]⟩

theorem mem_and_inv_mem_of_smul_eq {e e' : Fin 2 → F} {c c' : O} (he : IsPrimitiveVec O e)
    (he' : IsPrimitiveVec O e') {a : Fˣ} (h : a • detLattice e c = detLattice e' c') :
    (a : F) ∈ O ∧ ((a⁻¹ : Fˣ) : F) ∈ O := by
  constructor
  · have : (a : F) • e ∈ detLattice e' c' :=
      h ▸ Submodule.smul_mem_pointwise_smul e a _ (self_mem_detLattice he c)
    exact he.mem_of_smul this.1
  · have : ((a⁻¹ : Fˣ) : F) • e' ∈ detLattice e c := by
      have h' : detLattice e c = a⁻¹ • detLattice e' c' := by rw [← h, inv_smul_smul]
      rw [h']
      exact Submodule.smul_mem_pointwise_smul e' a⁻¹ _ (self_mem_detLattice he' c')
    exact he'.mem_of_smul this.1

theorem smul_units_eq_self {S : Submodule O (Fin 2 → F)} {a : Fˣ} (ha : (a : F) ∈ O)
    (ha' : ((a⁻¹ : Fˣ) : F) ∈ O) : a • S = S := by
  have key : ∀ b : Fˣ, (b : F) ∈ O → b • S ≤ S := by
    intro b hb x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact S.smul_mem ⟨_, hb⟩ hy
  refine le_antisymm (key a ha) ?_
  conv_lhs => rw [← smul_inv_smul a S]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Submodule.smul_mem_pointwise_smul y a _ (key a⁻¹ ha' hy)

/-- Homothetic normal forms are equal and have the same exponent. -/
theorem detLattice_unique {π : O} (hπ : Irreducible π) {e e' : Fin 2 → F} {n n' : ℕ}
    (he : IsPrimitiveVec O e) (he' : IsPrimitiveVec O e') {a : Fˣ}
    (h : a • detLattice e (π ^ n) = detLattice e' (π ^ n')) :
    n = n' ∧ detLattice e (π ^ n) = detLattice e' (π ^ n') := by
  obtain ⟨ha, ha'⟩ := mem_and_inv_mem_of_smul_eq he he' h
  rw [smul_units_eq_self ha ha'] at h
  have key : ∀ {d d' : Fin 2 → F} {k k' : ℕ}, IsPrimitiveVec O d → IsPrimitiveVec O d' →
      detLattice d (π ^ k) = detLattice d' (π ^ k') → k' ≤ k := by
    intro d d' k k' hd hd' hh
    obtain ⟨f, hf, hdf⟩ := hd'.exists_partner
    have hmem : ((π ^ k : O) : F) • f ∈ detLattice d' (π ^ k') :=
      hh ▸ smul_mem_detLattice hd hf _
    obtain ⟨r, hr⟩ := hmem.2
    rw [show planeDet d' (((π ^ k : O) : F) • f) = ((π ^ k : O) : F) * planeDet d' f by
      simp [planeDet]; ring, hdf, mul_one] at hr
    push_cast at hr
    exact mem_of_smul_pow_eq hπ (by rw [hr, mul_comm]) r.2
  exact ⟨le_antisymm (key he' he h.symm) (key he he' h), h⟩

/-- Every lattice is a multiple of a normal form. -/
theorem exists_smul_eq_detLattice [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π)
    (L : PlaneLattice O) : ∃ (a : Fˣ) (e : Fin 2 → F) (n : ℕ),
      IsPrimitiveVec O e ∧ a • L.1 = detLattice e (π ^ n) := by
  classical
  obtain ⟨s, hs⟩ := L.2.fg
  have hne : ∃ p ∈ s ×ˢ (Finset.univ : Finset (Fin 2)), p.1 p.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : Submodule.span F (L.1 : Set (Fin 2 → F)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro x hx
      rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => ext i; exact hcon (x, i) (Finset.mk_mem_product hx (Finset.mem_univ _))
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul _ _ _ h₁ => simp [h₁]
    rw [L.2.span_eq_top] at h0
    exact top_ne_bot h0
  obtain ⟨p, hp, hpne⟩ := hne
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (s ×ˢ (Finset.univ : Finset (Fin 2)))
    (fun r => O.valuation (r.1 r.2)) ⟨p, hp⟩
  have hqne : q.1 q.2 ≠ 0 := by
    intro h0
    have := hmax p hp
    simp only [h0, map_zero, le_zero_iff, map_eq_zero] at this
    exact hpne this
  set b : Fˣ := (Units.mk0 _ hqne)⁻¹
  have hb : ∀ x ∈ L.1, IsIntegralVec O ((b : F) • x) := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro i
      rw [← ValuationSubring.valuation_le_one_iff]
      have := hmax (x, i) (Finset.mk_mem_product hx (Finset.mem_univ _))
      simp only [b, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul, map_mul,
        map_inv₀]
      rwa [inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hqne))]
    | zero => intro i; simp
    | add _ _ _ _ h₁ h₂ => intro i; simpa [mul_add] using add_mem (h₁ i) (h₂ i)
    | smul r _ _ h₁ =>
      intro i
      simpa [coe_smul_vec, mul_left_comm] using mul_mem r.2 (h₁ i)
  set S : Submodule O (Fin 2 → F) := b • L.1
  have hS : ∀ x ∈ S, IsIntegralVec O x := by
    rintro _ ⟨y, hy, rfl⟩; exact hb y hy
  set e : Fin 2 → F := (b : F) • q.1
  have heS : e ∈ S := Submodule.smul_mem_pointwise_smul _ b _
    (hs ▸ Submodule.subset_span (Finset.mem_product.1 hq).1)
  have he1 : e q.2 = 1 := by simp [e, b, hqne]
  have he : IsPrimitiveVec O e := ⟨hS e heS, q.2, by rw [he1, inv_one]; exact one_mem O,
    by rw [he1]; exact one_ne_zero⟩
  let I : Ideal O :=
    { carrier := {r | ∃ x ∈ S, planeDet e x = (r : F)}
      zero_mem' := ⟨0, zero_mem S, by simp [planeDet]⟩
      add_mem' := by
        rintro r t ⟨x, hx, hr⟩ ⟨y, hy, ht⟩
        exact ⟨x + y, add_mem hx hy, by rw [planeDet_add_right, hr, ht]; push_cast; rfl⟩
      smul_mem' := by
        rintro t r ⟨x, hx, hr⟩
        exact ⟨t • x, S.smul_mem t hx, by
          rw [smul_eq_mul]; push_cast; rw [← hr, coe_smul_vec, planeDet_smul_right]⟩ }
  have hI : I ≠ ⊥ := by
    intro hbot
    obtain ⟨f, hf, hef⟩ := he.exists_partner
    have hall : ∀ x ∈ L.1, planeDet e x = 0 := by
      intro x hx
      have hx' : (b : F) • x ∈ S := Submodule.smul_mem_pointwise_smul x b _ hx
      have : (⟨planeDet e ((b : F) • x), (hS e heS).planeDet_mem (hS _ hx')⟩ : O) ∈ I :=
        ⟨_, hx', rfl⟩
      rw [hbot, Ideal.mem_bot, Subtype.ext_iff] at this
      have h2 : (b : F) * planeDet e x = 0 := by
        simpa [planeDet_smul_right] using this
      simpa using h2
    have hfe : f ∈ Submodule.span F (L.1 : Set (Fin 2 → F)) := by
      rw [L.2.span_eq_top]; trivial
    have : planeDet e f = 0 := by
      clear hef hf
      induction hfe using Submodule.span_induction with
      | mem x hx => exact hall x hx
      | zero => simp [planeDet]
      | add _ _ _ _ h₁ h₂ => rw [planeDet_add_right, h₁, h₂, add_zero]
      | smul r x _ h₁ =>
        rw [show planeDet e (r • x) = r * planeDet e x by simp [planeDet]; ring, h₁, mul_zero]
    rw [hef] at this
    exact one_ne_zero this
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ
  refine ⟨b, e, n, he, le_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨hS x hx, ?_⟩
    have : (⟨planeDet e x, (hS e heS).planeDet_mem (hS x hx)⟩ : O) ∈ I := ⟨x, hx, rfl⟩
    rw [hn, Ideal.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    exact ⟨r, congrArg Subtype.val hr⟩
  · obtain ⟨z, hz, hdz⟩ : π ^ n ∈ I := hn ▸ Ideal.mem_span_singleton_self _
    exact detLattice_le (u := 1) he heS hz (hS z hz) (by simpa using hdz)

end Canon.BassSerreTree
