import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumCharacter
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dual systems of lattices over power series

Let `K` be like Laurent series over `R` in the variable `T`, and `A` like the power series.  A free
module over `K` carries the residue of a form whose matrix in a basis is invertible over `A`.  The
lattice of the basis then has dual systems that reach any given vectors, where the deep parts are
the multiples of the lattice by powers of `T`.

## Main results

* `SatakeTheory.exists_isDualSystem_of_polar`: vectors dual to those of an isotropic submodule are
  made isotropic.
* `SatakeTheory.exists_isDualSystem_of_basis`: the dual systems of the lattice.
-/

open QuadraticMap
open scoped Pointwise

namespace SatakeTheory

/-- Vectors dual to those of an isotropic submodule become isotropic by the addition of vectors of
the submodule. -/
theorem exists_isDualSystem_of_polar {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] {Q : QuadraticForm R V} {L : Submodule R V}
    (hL : ∀ x ∈ L, Q x = 0) {n : ℕ} {e f : Fin n → V} (he : ∀ i, e i ∈ L)
    (hef : ∀ i j, polar Q (e i) (f j) = if i = j then 1 else 0) :
    ∃ f' : Fin n → V, IsDualSystem Q L e f' ∧ ∀ i, f i - f' i ∈ L := by
  let s (i : Fin n) : V := ∑ j, (⅟(2 : R) * polar Q (f i) (f j)) • e j
  have hs (i : Fin n) : s i ∈ L := sum_mem fun j _ => L.smul_mem _ (he j)
  have hps (x : V) (i : Fin n) :
      polar Q x (s i) = ∑ j, ⅟(2 : R) * polar Q (f i) (f j) * polar Q x (e j) :=
    (map_sum (polarBilin Q x) _ _).trans (Finset.sum_congr rfl fun _ _ => polar_smul_right Q _ _ _)
  have hff (i j : Fin n) : polar Q (f i - s i) (f j - s j) = 0 := by
    rw [polar_sub_left, polar_sub_right, polar_sub_right,
      polar_eq_zero_of_isotropic hL (hs i) (hs j), polar_comm Q (s i), hps, hps]
    simp only [polar_comm Q (f _) (e _), hef, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, polar_comm Q (f j) (f i), sub_zero]
    rw [sub_sub, ← add_mul, invOf_two_add_invOf_two, one_mul, sub_self]
  refine ⟨fun i => f i - s i, ⟨he, fun i => ?_, hff, fun i j => ?_⟩, fun i => ?_⟩
  · have h := hff i i
    rw [polar_self, two_nsmul, ← two_mul] at h
    exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.1 h
  · rw [polar_sub_right, polar_eq_zero_of_isotropic hL (he i) (hs j), sub_zero, hef]
  · rw [sub_sub_cancel]
    exact hs i

section Series

variable {R A K : Type*} [CommRing R] [CommRing A] [CommRing K] [Algebra R A] [Algebra A K]
  [Algebra R K] [IsScalarTower R A K] {T : A} {w : K} (hw : w * algebraMap A K T = 1)
  (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y) {u : A}

include hw

/-- Powers of the variable cancel against those of its inverse. -/
theorem pow_mul_algebraMap_pow (m : ℕ) (x : A) :
    w ^ m * algebraMap A K (T ^ m * x) = algebraMap A K x := by
  rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]

include hT

/-- A series whose first coefficients are zero is a multiple of a power of the variable. -/
theorem exists_eq_pow_mul_of_res {res : K →ₗ[R] R} (hres : ∀ a : A, res (algebraMap A K a) = 0)
    (hres' : ∀ a b : ℕ, res (algebraMap A K (u * T ^ b) * w ^ (a + 1)) = if a = b then 1 else 0)
    {m : ℕ} {x : A} (hx : ∀ a < m, res (algebraMap A K (u * x) * w ^ (a + 1)) = 0) :
    ∃ y, x = T ^ m * y := by
  induction m with
  | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
  | succ m ih =>
    obtain ⟨y, rfl⟩ := ih fun a ha => hx a (ha.trans m.lt_succ_self)
    obtain ⟨r, z, rfl⟩ := hT y
    have h : algebraMap A K (u * (T ^ m * (algebraMap R A r + T * z))) * w ^ (m + 1) =
        r • (algebraMap A K (u * T ^ m) * w ^ (m + 1)) + algebraMap A K (u * z) := by
      rw [← pow_mul_algebraMap_pow hw (m + 1) (u * z), Algebra.smul_def,
        IsScalarTower.algebraMap_apply R A K]
      simp only [map_mul, map_add, map_pow]
      ring
    have h₁ := hx m m.lt_succ_self
    rw [h, map_add, map_smul, hres, hres', if_pos rfl, smul_eq_mul, mul_one, add_zero] at h₁
    exact ⟨z, by rw [h₁, map_zero, zero_add, pow_succ, mul_assoc]⟩

/-- Laurent series with a pole of bounded order are series up to finitely many powers. -/
theorem exists_sub_mem_span_pow (hu : IsUnit u) {M m : ℕ} (hm : m ≤ M) (x : A) :
    ∃ y, w ^ m * algebraMap A K x - algebraMap A K y ∈
      Submodule.span R (Set.range fun a : Fin M => algebraMap A K u * w ^ (a + 1 : ℕ)) := by
  induction m generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_mul, sub_self]; exact zero_mem _⟩
  | succ m ih =>
    obtain ⟨x, rfl⟩ : ∃ x', u * x' = x := hu.dvd.imp fun _ h => h.symm
    obtain ⟨r, z, rfl⟩ := hT x
    obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hm) (u * z)
    refine ⟨y, ?_⟩
    have h : w ^ (m + 1) * algebraMap A K (u * (algebraMap R A r + T * z)) - algebraMap A K y =
        r • (algebraMap A K u * w ^ (m + 1)) +
          (w ^ m * algebraMap A K (u * z) - algebraMap A K y) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K]
      simp only [map_mul, map_add]
      linear_combination w ^ m * algebraMap A K u * algebraMap A K z * hw
    rw [h]
    exact add_mem (Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)) hy

end Series

/-- **Dual systems of the lattice with a basis** over the functions on a disc: they reach any given
vectors, and their deep part is a multiple of the lattice by a power of the variable. -/
theorem exists_isDualSystem_of_basis {R A K V : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [Invertible (2 : R)]
    {T : A} {w : K} (hw : w * algebraMap A K T = 1)
    (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y)
    (hK : ∀ z : K, ∃ (m : ℕ) (a : A), z = w ^ m * algebraMap A K a) {res : K →ₗ[R] R}
    (hres : ∀ a : A, res (algebraMap A K a) = 0) {u : A} (hu : IsUnit u)
    (hres' : ∀ a b : ℕ, res (algebraMap A K (u * T ^ b) * w ^ (a + 1)) = if a = b then 1 else 0)
    [AddCommGroup V] [Module R V] [Module A V] [Module K V] [IsScalarTower R A V]
    [IsScalarTower A K V] [IsScalarTower R K V] {B : LinearMap.BilinForm K V} (hB : B.IsSymm)
    {Q : QuadraticForm R V} (hQ : ∀ x, 2 * Q x = res (B x x)) {d : ℕ}
    (b : Module.Basis (Fin d) K V) {β : Matrix (Fin d) (Fin d) A} (hβ : IsUnit β.det)
    (hb : ∀ i j, B (b i) (b j) = algebraMap A K (β i j)) (F : Finset V) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ ∃ e f : Fin (m * d) → V,
      IsDualSystem Q ((Submodule.span A (Set.range b)).restrictScalars R) e f ∧
      (∀ x ∈ F, x ∈ (Submodule.span A (Set.range b)).restrictScalars R ⊔
        Submodule.span R (Set.range f)) ∧
      deepPart Q ((Submodule.span A (Set.range b)).restrictScalars R) f =
        (Ideal.span {T} ^ m • Submodule.span A (Set.range b)).restrictScalars R := by
  classical
  set L := Submodule.span A (Set.range b)
  have hBs (x y : V) : B x y = B y x := (hB.eq y x).symm
  have hpol (x y : V) : polar Q x y = res (B x y) := by
    refine (isUnit_of_invertible (2 : R)).mul_left_cancel ?_
    rw [polar, mul_sub, mul_sub, hQ, hQ, hQ, map_add B, LinearMap.add_apply, map_add (B x),
      map_add (B y), hBs y x, map_add, map_add, map_add]
    ring
  -- the vectors of the lattice
  have hmem {x : V} (hx : x ∈ L) : ∃ c : Fin d → A, x = ∑ i, algebraMap A K (c i) • b i := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hx
    exact ⟨c, Finset.sum_congr rfl fun i _ => (algebraMap_smul K _ _).symm⟩
  have hLQ (x : V) (hx : x ∈ L.restrictScalars R) : Q x = 0 := by
    obtain ⟨c, rfl⟩ := hmem hx
    refine (isUnit_of_invertible (2 : R)).mul_right_eq_zero.1 ((hQ _).trans ?_)
    have h : B (∑ i, algebraMap A K (c i) • b i) (∑ i, algebraMap A K (c i) • b i) =
        algebraMap A K (∑ i, c i * ∑ j, c j * β j i) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hb, map_mul,
        smul_eq_mul]
    rw [h, hres]
  -- the dual basis
  let b' (j : Fin d) : V := ∑ l, algebraMap A K (β⁻¹ j l) • b l
  have hb'L (j : Fin d) : b' j ∈ L := sum_mem fun l _ => by
    rw [algebraMap_smul]
    exact L.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  have hBb' (x : V) (j : Fin d) : B x (b' j) = b.repr x j := by
    suffices B.flip (b' j) = b.coord j from LinearMap.congr_fun this x
    refine b.ext fun i => ?_
    have h : B (b i) (b' j) = algebraMap A K ((β⁻¹ * β) j i) := by
      rw [Matrix.mul_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hBs, hb, smul_eq_mul, map_mul]
    rw [LinearMap.flip_apply, h, Matrix.nonsing_inv_mul β hβ, Matrix.one_apply, b.coord_apply,
      b.repr_self, Finsupp.single_apply, apply_ite (algebraMap A K), map_one, map_zero]
    exact if_congr eq_comm rfl rfl
  have hsum (x : V) : x = ∑ j, B x (b j) • b' j := by
    have h : B (x - ∑ j, B x (b j) • b' j) = 0 := b.ext fun i => by
      rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, hBs (b' _), hBb', b.repr_self]
      simp [Finsupp.single_apply]
    rw [← sub_eq_zero]
    refine b.ext_elem fun j => ?_
    rw [← hBb', h, map_zero]
    rfl
  -- the order of the poles
  choose m a hma using fun p : V × Fin d => hK (B p.1 (b p.2))
  let M := max m₀ ((F ×ˢ Finset.univ).sup m)
  have hM {x : V} (hx : x ∈ F) (j : Fin d) : m (x, j) ≤ M :=
    (Finset.le_sup (f := m) (Finset.mem_product.2 ⟨hx, Finset.mem_univ j⟩)).trans (le_max_right _ _)
  -- the system
  let σ : Fin (M * d) ≃ Fin M × Fin d := finProdFinEquiv.symm
  let e (I : Fin (M * d)) : V := algebraMap A K (T ^ ((σ I).1 : ℕ)) • b (σ I).2
  let f (I : Fin (M * d)) : V := (algebraMap A K u * w ^ ((σ I).1 + 1 : ℕ)) • b' (σ I).2
  have hpf (x : V) (I : Fin (M * d)) : polar Q x (f I) =
      res (algebraMap A K u * w ^ ((σ I).1 + 1 : ℕ) * b.repr x (σ I).2) := by
    rw [hpol, map_smul, hBb', smul_eq_mul]
  have heL (I : Fin (M * d)) : e I ∈ L.restrictScalars R := by
    change algebraMap A K _ • b _ ∈ L
    rw [algebraMap_smul]
    exact L.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨f', h, hff'⟩ := exists_isDualSystem_of_polar hLQ heL (f := f) fun I J => by
    rw [hpf, map_smul, b.repr_self, Finsupp.smul_single, Finsupp.single_apply, smul_eq_mul, mul_one,
      mul_ite, mul_zero, mul_right_comm, ← map_mul, apply_ite res, map_zero, hres', ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [← σ.injective.eq_iff, Prod.ext_iff, Fin.ext_iff, and_comm, eq_comm (a := ((σ J).1 : ℕ))]
    exact and_congr_left' Fin.ext_iff.symm
  have hff (x : V) (hx : x ∈ L.restrictScalars R) (I : Fin (M * d)) :
      polar Q x (f' I) = polar Q x (f I) := by
    rw [← sub_eq_zero, ← polar_sub_right, ← neg_sub, polar_neg_right,
      polar_eq_zero_of_isotropic hLQ hx (hff' I), neg_zero]
  refine ⟨M, le_max_left _ _, e, f', h, fun x hx => ?_, ?_⟩
  · rw [hsum x]
    refine sum_mem fun j _ => ?_
    obtain ⟨y, hy⟩ := exists_sub_mem_span_pow hw hT hu (hM hx j) (a (x, j))
    have h₁ : Submodule.span R (Set.range fun a : Fin M => algebraMap A K u * w ^ (a + 1 : ℕ)) ≤
        (L.restrictScalars R ⊔ Submodule.span R (Set.range f')).comap
          ((LinearMap.toSpanSingleton K V (b' j)).restrictScalars R) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      have h₂ : (algebraMap A K u * w ^ (c + 1 : ℕ)) • b' j = f (σ.symm (c, j)) := by
        simp only [f, Equiv.apply_symm_apply]
      change (algebraMap A K u * w ^ (c + 1 : ℕ)) • b' j ∈
        L.restrictScalars R ⊔ Submodule.span R (Set.range f')
      rw [h₂, ← sub_add_cancel (f _) (f' (σ.symm (c, j)))]
      exact add_mem (Submodule.mem_sup_left (hff' _))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩))
    have h₂ : (w ^ m (x, j) * algebraMap A K (a (x, j)) - algebraMap A K y) • b' j ∈
        L.restrictScalars R ⊔ Submodule.span R (Set.range f') := h₁ hy
    rw [← hma, sub_smul, algebraMap_smul] at h₂
    exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left
      (show y • b' j ∈ L.restrictScalars R from L.smul_mem y (hb'L j)))).1 h₂
  · ext x
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    change (x ∈ L ∧ _) ↔ x ∈ T ^ M • L
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨hx, hxf⟩
      obtain ⟨c, hc⟩ := hmem hx
      have hcj (j : Fin d) : b.repr x j = algebraMap A K (c j) := by
        rw [hc, b.repr_sum_self]
      have h₁ (j : Fin d) : ∃ y, c j = T ^ M * y :=
        exists_eq_pow_mul_of_res hw hT hres hres' fun a ha => by
          have h₂ := hxf (σ.symm (⟨a, ha⟩, j))
          rw [hff x hx, hpf, Equiv.apply_symm_apply, hcj] at h₂
          rwa [map_mul (algebraMap A K), mul_right_comm]
      choose y hy using h₁
      refine ⟨∑ j, y j • b j, sum_mem fun j _ => L.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      rw [hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← hy, algebraMap_smul]
    · rintro ⟨y, hy, rfl⟩
      have hx := L.smul_mem (T ^ M) hy
      refine ⟨hx, fun I => ?_⟩
      obtain ⟨c, rfl⟩ := hmem hy
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (σ I).1.isLt
      rw [hff _ hx, hpf, ← algebraMap_smul K (T ^ M), map_smul, Finsupp.smul_apply, b.repr_sum_self]
      have h₁ : algebraMap A K u * w ^ ((σ I).1 + 1 : ℕ) *
          algebraMap A K (T ^ M) • algebraMap A K (c (σ I).2) =
            algebraMap A K (u * (T ^ k * c (σ I).2)) := by
        rw [map_mul, ← pow_mul_algebraMap_pow hw ((σ I).1 + 1) (T ^ k * c (σ I).2), smul_eq_mul,
          ← map_mul, ← mul_assoc (T ^ _) (T ^ k), ← pow_add, ← Nat.succ_eq_add_one, ← hk, mul_assoc]
      rw [h₁, hres]

end SatakeTheory
