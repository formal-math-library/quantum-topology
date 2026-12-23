/-
Gauge transformations of a family of elements with the invariants of a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Invariant
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Eigenvectors
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily
import Canon.Lemmas.StatementNotions.Transporter.Value

/-!
# Gauge transformations

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group `G`,
and let `κ` be a polynomial family that starts at `e` and has the invariants of the points
`e + j v`, for a linear map `j`.  Then a polynomial family in `G` carries `κ v` to `e + j v`, up to
any given order at the origin.

## Main results

* `StatementNotions.baseChange_differential_mem`: polynomial functions to first order.
* `StatementNotions.exists_adjoint_eq`: polynomial families in `G` to first order.
* `StatementNotions.exists_gauge`: the gauge transformation.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Ideal

variable {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] {I J : Ideal R} {c c' m : M}

/-- Brackets multiply ideals. -/
theorem lie_mem_smul_top (hc : c ∈ I • (⊤ : Submodule R M)) (hm : m ∈ J • (⊤ : Submodule R M)) :
    ⁅c, m⁆ ∈ (I * J) • (⊤ : Submodule R M) := by
  rw [Submodule.mul_smul]
  refine Submodule.smul_induction_on hc (fun p hp x _ ↦ ?_) fun x y hx hy ↦ ?_
  · rw [smul_lie]
    exact Submodule.smul_mem_smul hp (Submodule.smul_top_le_comap_smul_top J (ad R M x) hm)
  · rw [add_lie]
    exact add_mem hx hy

variable (hIJ : I * I ≤ J) (hc : c ∈ I • (⊤ : Submodule R M)) (hc' : c' ∈ I • (⊤ : Submodule R M))

include hIJ hc hc'

/-- Two brackets. -/
theorem lie_lie_mem_smul_top (m : M) : ⁅c, ⁅c', m⁆⁆ ∈ J • (⊤ : Submodule R M) := by
  have h := lie_mem_smul_top hc' (J := ⊤) (m := m) (by rw [Submodule.top_smul]; trivial)
  rw [Ideal.mul_top] at h
  exact Submodule.smul_mono_left hIJ (lie_mem_smul_top hc h)

/-- First terms add up. -/
theorem sub_sub_lie_add_mem {m₁ m₂ : M} (h : m₁ - m - ⁅c, m⁆ ∈ J • (⊤ : Submodule R M))
    (h' : m₂ - m₁ - ⁅c', m₁⁆ ∈ J • (⊤ : Submodule R M)) :
    m₂ - m - ⁅c + c', m⁆ ∈ J • (⊤ : Submodule R M) := by
  have h1 : ⁅c', m₁ - m - ⁅c, m⁆⁆ ∈ J • (⊤ : Submodule R M) :=
    Submodule.smul_top_le_comap_smul_top J (ad R M c') h
  convert add_mem (add_mem (add_mem h' h) h1) (lie_lie_mem_smul_top hIJ hc' hc m) using 1
  simp only [add_lie, lie_sub]
  abel

end Ideal

section Order

variable {K V L : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]

/-- A linear form on the values of a polynomial map. -/
theorem evalAt_baseChange (v : V) (l : Dual K L) (m : FunctionRing K V ⊗[K] L) :
    evalAt v (l.baseChange (FunctionRing K V) m) = l (valueAt v m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => simp only [map_add, h, h']
  | tmul p x => simp [mul_comm]

/-- A polynomial map that vanishes at the origin. -/
theorem mem_originIdeal_smul_top [FiniteDimensional K L] {m : FunctionRing K V ⊗[K] L}
    (hm : valueAt 0 m = 0) : m ∈ originIdeal K V •
      (⊤ : Submodule (FunctionRing K V) (FunctionRing K V ⊗[K] L)) := by
  rw [← ((finBasis K L).baseChange (FunctionRing K V)).sum_repr m]
  refine sum_mem fun i _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [originIdeal, RingHom.mem_ker]
  exact (repr_valueAt _ _ _ _).symm.trans (by rw [hm, map_zero, Finsupp.zero_apply])

/-- **Polynomial functions to first order.**  If a polynomial function does not feel the terms of
order `n` of a polynomial map, its differential kills their values. -/
theorem baseChange_differential_mem [Infinite K] {n : ℕ} (hn : n ≠ 0)
    {x q : FunctionRing K V ⊗[K] L} (hq : q ∈ originIdeal K V ^ n •
      (⊤ : Submodule (FunctionRing K V) (FunctionRing K V ⊗[K] L)))
    {P : L → K} (hP : P ∈ polynomialFunctions K L)
    (h : ∀ v, P (valueAt v (x + q)) = P (valueAt v x)) :
    (differential P (valueAt 0 x)).baseChange (FunctionRing K V) q ∈ originIdeal K V ^ (n + 1) := by
  have hl : ∀ l : Dual K L, l.baseChange (FunctionRing K V) q ∈ originIdeal K V ^ n := fun l ↦ by
    have := Submodule.smul_top_le_comap_smul_top _ (l.baseChange (FunctionRing K V)) hq
    rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at this
  have hle : originIdeal K V ^ n ≤ originIdeal K V := Ideal.pow_le_self hn
  suffices key : ∃ a b : FunctionRing K V,
      (∀ v, evalAt v a = P (valueAt v x)) ∧ (∀ v, evalAt v b = P (valueAt v (x + q))) ∧
      b - a - (differential P (valueAt 0 x)).baseChange (FunctionRing K V) q ∈
        originIdeal K V ^ (n + 1) by
    obtain ⟨a, b, ha, hb, hab⟩ := key
    rw [ext_evalAt fun v ↦ (hb v).trans ((h v).trans (ha v).symm), sub_self, zero_sub] at hab
    exact neg_mem_iff.1 hab
  clear h
  refine differential_induction (p := fun P D ↦ ∃ a b : FunctionRing K V,
      (∀ v, evalAt v a = P (valueAt v x)) ∧ (∀ v, evalAt v b = P (valueAt v (x + q))) ∧
      b - a - (D (valueAt 0 x)).baseChange (FunctionRing K V) q ∈ originIdeal K V ^ (n + 1))
    (fun l ↦ ⟨l.baseChange _ x, l.baseChange _ (x + q), fun v ↦ evalAt_baseChange v l x,
      fun v ↦ evalAt_baseChange v l _, by simp⟩)
    (fun r ↦ ⟨algebraMap K _ r, algebraMap K _ r, fun v ↦ AlgHom.commutes _ r,
      fun v ↦ AlgHom.commutes _ r, by simp⟩)
    (fun P D P' D' ⟨a, b, ha, hb, hab⟩ ⟨a', b', ha', hb', hab'⟩ ↦ ⟨a + a', b + b',
      fun v ↦ by rw [map_add, ha, ha']; rfl, fun v ↦ by rw [map_add, hb, hb']; rfl, by
        convert add_mem hab hab' using 1
        simp only [Pi.add_apply, map_add, LinearMap.add_apply]
        ring⟩)
    (fun P D P' D' ⟨a, b, ha, hb, hab⟩ ⟨a', b', ha', hb', hab'⟩ ↦ ⟨a * a', b * b',
      fun v ↦ by rw [map_mul, ha, ha']; rfl, fun v ↦ by rw [map_mul, hb, hb']; rfl, ?_⟩) hP
  have h0 : ∀ {P : L → K} {a : FunctionRing K V}, (∀ v, evalAt v a = P (valueAt v x)) →
      a - algebraMap K _ (P (valueAt 0 x)) ∈ originIdeal K V := fun {P} _ ha ↦ by
    rw [originIdeal, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 ((ha 0).trans (AlgHom.commutes (evalAt 0) (P (valueAt 0 x))).symm)
  set δ := (D (valueAt 0 x)).baseChange (FunctionRing K V) q
  set δ' := (D' (valueAt 0 x)).baseChange (FunctionRing K V) q
  have e1 : b * b' - a * a' - (P (valueAt 0 x) • D' (valueAt 0 x) +
      P' (valueAt 0 x) • D (valueAt 0 x)).baseChange (FunctionRing K V) q =
      (a - algebraMap K _ (P (valueAt 0 x))) * δ' +
        (a' - algebraMap K _ (P' (valueAt 0 x))) * δ + δ * δ' + (b - a - δ) * b' +
        (a + δ) * (b' - a' - δ') := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Algebra.smul_def]
    ring
  rw [e1]
  have h1 := Ideal.mul_mem_mul (h0 ha) (hl (D' (valueAt 0 x)))
  have h2 := Ideal.mul_mem_mul (h0 ha') (hl (D (valueAt 0 x)))
  have h3 := Ideal.mul_mem_mul (hle (hl (D (valueAt 0 x)))) (hl (D' (valueAt 0 x)))
  rw [← pow_succ'] at h1 h2 h3
  exact add_mem (add_mem (add_mem (add_mem h1 h2) h3) (Ideal.mul_mem_right _ _ hab))
    (Ideal.mul_mem_left _ _ hab')

end Order

/-- The bracket with `e` has a partial inverse, up to linear forms that represent elements of the
centraliser. -/
theorem exists_eq_lie_add_sum {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] (e : L) :
    ∃ (Y : L →ₗ[K] L) (z : Fin (finrank K L) → L), (∀ i, ⁅e, z i⁆ = 0) ∧
      ∀ w, w = ⁅e, Y w⁆ + ∑ i, killingForm K L (z i) w • finBasis K L i := by
  obtain ⟨s, hs⟩ := (ad K L e).rangeRestrict.exists_rightInverse_of_surjective
    (ad K L e).range_rangeRestrict
  obtain ⟨Y, hY⟩ := LinearMap.exists_extend s
  have hY' : ∀ y, ⁅e, Y ⁅e, y⁆⁆ = ⁅e, y⁆ := fun y ↦ by
    have h1 := LinearMap.congr_fun hY ((ad K L e).rangeRestrict y)
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ((ad K L e).rangeRestrict y))
    rw [LinearMap.comp_apply] at h1
    exact (congrArg (fun y ↦ ⁅e, y⁆) h1).trans h2
  let φ := (killingForm K L).toDual (IsKilling.killingForm_nondegenerate K L)
  let z : Fin (finrank K L) → L := fun i ↦
    φ.symm ((finBasis K L).coord i ∘ₗ (LinearMap.id - ad K L e ∘ₗ Y))
  have hz : ∀ i w, killingForm K L (z i) w = (finBasis K L).coord i (w - ⁅e, Y w⁆) := fun i w ↦
    LinearMap.BilinForm.apply_toDual_symm_apply _ _
  refine ⟨Y, z, fun i ↦ ?_, fun w ↦ ?_⟩
  · refine (IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_
    rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply, hz, hY',
      sub_self, map_zero, neg_zero]
  · simp only [hz]
    exact (add_sub_cancel ⁅e, Y w⁆ w).symm.trans
      (congrArg _ ((finBasis K L).sum_repr (w - ⁅e, Y w⁆)).symm)

/-- A linear map on the values of a polynomial map. -/
theorem valueAt_baseChange {K V L L' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L'] (v : V) (Y : L →ₗ[K] L')
    (m : FunctionRing K V ⊗[K] L) :
    valueAt v (Y.baseChange (FunctionRing K V) m) = Y (valueAt v m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => simp only [map_add, h, h']
  | tmul p x => simp

/-- A bracket removes the terms of lowest order that are orthogonal to the centraliser. -/
theorem add_lie_baseChange_mem {K V L : Type*} [Field K] [AddCommGroup V] [Module K V] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] {e : L} {Y : L →ₗ[K] L} {z : Fin (finrank K L) → L}
    (hY : ∀ w, w = ⁅e, Y w⁆ + ∑ i, killingForm K L (z i) w • finBasis K L i) {n : ℕ}
    {x q : FunctionRing K V ⊗[K] L} (hx : valueAt 0 x = e) (hq : q ∈ originIdeal K V ^ (n + 1) •
      (⊤ : Submodule (FunctionRing K V) (FunctionRing K V ⊗[K] L)))
    (hz : ∀ i, Dual.baseChange (FunctionRing K V) (killingForm K L (z i)) q ∈
      originIdeal K V ^ (n + 1 + 1)) :
    q + ⁅Y.baseChange (FunctionRing K V) q, x + q⁆ ∈ originIdeal K V ^ (n + 1 + 1) •
      (⊤ : Submodule (FunctionRing K V) (FunctionRing K V ⊗[K] L)) := by
  have h1 : x - (1 : FunctionRing K V) ⊗ₜ[K] e + q ∈ originIdeal K V •
      (⊤ : Submodule (FunctionRing K V) (FunctionRing K V ⊗[K] L)) :=
    add_mem (mem_originIdeal_smul_top (by simp [hx]))
      (Submodule.smul_mono_left (Ideal.pow_le_self n.succ_ne_zero) hq)
  have h2 := lie_mem_smul_top (Submodule.smul_top_le_comap_smul_top _
    (Y.baseChange (FunctionRing K V)) hq) h1
  rw [← pow_succ] at h2
  have h3 : q + ⁅Y.baseChange (FunctionRing K V) q, x + q⁆ =
      ⁅Y.baseChange (FunctionRing K V) q, x - (1 : FunctionRing K V) ⊗ₜ[K] e + q⁆ +
        ∑ i, Dual.baseChange (FunctionRing K V) (killingForm K L (z i)) q •
          ((1 : FunctionRing K V) ⊗ₜ[K] finBasis K L i) := by
    refine ext_valueAt fun v ↦ ?_
    have h := hY (valueAt v q)
    simp only [map_add, valueAt_lie, map_sub, map_sum, valueAt_smul, valueAt_tmul, map_one,
      one_smul, valueAt_baseChange, evalAt_baseChange, lie_add, lie_sub]
    nth_rw 1 [h]
    rw [← lie_skew e]
    abel
  rw [h3]
  exact add_mem h2 (sum_mem fun i _ ↦ Submodule.smul_mem_smul (hz i) trivial)

section Group

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {H : Type*} [CommRing H]
  [HopfAlgebra k H]

/-- The values of iterated brackets. -/
theorem valueAt_ad_pow {L : Type*} [LieRing L] [LieAlgebra k L] (v : V)
    (c m : FunctionRing k V ⊗[k] L) (j : ℕ) :
    valueAt v ((ad (FunctionRing k V) (FunctionRing k V ⊗[k] L) c ^ j) m) =
      (ad k L (valueAt v c) ^ j) (valueAt v m) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ad_apply,
      ad_apply, valueAt_lie, ih]

/-- The polynomial maps `c` to the Lie algebra that are, up to order `n`, the first term of a
polynomial family in the group. -/
private def IsFirstTerm (n : ℕ) (c : FunctionRing k V ⊗[k] PointDerivation k H) : Prop :=
  ∀ m, ∃ g : V → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
    ∃ m', (∀ v, lieAdjointRepresentation k H (g v) (valueAt v m) = valueAt v m') ∧
      m' - m - ⁅c, m⁆ ∈ originIdeal k V ^ (n + 1) •
        (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H))

private theorem tmul_mem {I : Ideal (FunctionRing k V)} {p : FunctionRing k V} (hp : p ∈ I)
    (x : PointDerivation k H) : p ⊗ₜ[k] x ∈
      I • (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)) := by
  rw [← mul_one p, ← smul_eq_mul, ← TensorProduct.smul_tmul']
  exact Submodule.smul_mem_smul hp trivial

private theorem isFirstTerm_zero (n : ℕ) :
    IsFirstTerm n (0 : FunctionRing k V ⊗[k] PointDerivation k H) := fun m ↦
  ⟨fun _ ↦ 1, isPolynomialFamily_one, m, fun v ↦ by rw [map_one, Module.End.one_apply], by simp⟩

variable {n : ℕ} (hn : n ≠ 0)

include hn

variable (k V) in
private theorem pow_mul_pow_le :
    originIdeal k V ^ n * originIdeal k V ^ n ≤ originIdeal k V ^ (n + 1) := by
  rw [← pow_add]
  exact Ideal.pow_le_pow_right (by omega)

private theorem IsFirstTerm.add {c c' : FunctionRing k V ⊗[k] PointDerivation k H}
    (hc : c ∈ originIdeal k V ^ n •
      (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)))
    (hc' : c' ∈ originIdeal k V ^ n •
      (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)))
    (h : IsFirstTerm n c) (h' : IsFirstTerm n c') : IsFirstTerm n (c + c') := fun m ↦ by
  obtain ⟨g, hg, m₁, hm₁, h1⟩ := h m
  obtain ⟨g', hg', m₂, hm₂, h2⟩ := h' m₁
  exact ⟨fun v ↦ g' v * g v, hg'.mul hg, m₂, fun v ↦ by
    rw [map_mul, Module.End.mul_apply, hm₁, hm₂],
    sub_sub_lie_add_mem (pow_mul_pow_le k V hn) hc hc' h1 h2⟩

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]

private theorem isFirstTerm_tmul {d x : PointDerivation k H} {a : k} (ha : a ≠ 0)
    (hx : ⁅d, x⁆ = a • x) {p : FunctionRing k V} (hp : p ∈ originIdeal k V ^ n) :
    IsFirstTerm n (p ⊗ₜ[k] x) := fun m ↦ by
  have hcn := tmul_mem hp x
  set c : FunctionRing k V ⊗[k] PointDerivation k H := p ⊗ₜ[k] x with hc
  have hd : ∀ v, ⁅d, valueAt v c⁆ = a • valueAt v c := fun v ↦ by
    rw [hc, valueAt_tmul, lie_smul, hx, smul_comm]
  refine ⟨_, isPolynomialFamily_expPoint ha (isPolynomialMap_valueAt c) hd,
    ∑ j ∈ Finset.range (2 + finrank k (PointDerivation k H)), (j.factorial : k)⁻¹ •
      (ad (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H) c ^ j) m,
    fun v ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := isNilpotent_ad_and_adjoint_expPoint ha (hd v)
    rw [h2, expAd_eq_sum (N := 2 + finrank k (PointDerivation k H))
      (by rw [pow_add, ad_pow_finrank_eq_zero h1, mul_zero]), map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, valueAt_ad_pow, LinearMap.smul_apply]
  · rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
      pow_one, Module.End.one_apply, ad_apply]
    rw [sub_sub, add_sub_cancel_left]
    refine sum_mem fun j _ ↦ Submodule.smul_of_tower_mem _ _ ?_
    rw [pow_add _ 2 j, pow_two, Module.End.mul_apply, Module.End.mul_apply]
    exact lie_lie_mem_smul_top (pow_mul_pow_le k V hn) hcn hcn _

/-- **Polynomial families in the group to first order.**  A polynomial map to the Lie algebra of
order `n` is the first term of a polynomial family in the group. -/
theorem exists_adjoint_eq (htop : eigenvectorSpan k (PointDerivation k H) = ⊤)
    {c : FunctionRing k V ⊗[k] PointDerivation k H} (hc : c ∈ originIdeal k V ^ n •
      (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)))
    (m : FunctionRing k V ⊗[k] PointDerivation k H) :
    ∃ g : V → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
      ∃ m', (∀ v, lieAdjointRepresentation k H (g v) (valueAt v m) = valueAt v m') ∧
        m' - m - ⁅c, m⁆ ∈ originIdeal k V ^ (n + 1) •
          (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)) := by
  have hpure : ∀ x ∈ eigenvectorSpan k (PointDerivation k H), ∀ p ∈ originIdeal k V ^ n,
      IsFirstTerm n (p ⊗ₜ[k] x) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, a, ha, hx⟩ := hx
      exact fun p hp ↦ isFirstTerm_tmul hn ha hx hp
    | zero => exact fun p _ ↦ by rw [TensorProduct.tmul_zero]; exact isFirstTerm_zero n
    | add x y _ _ hx hy =>
      intro p hp
      rw [TensorProduct.tmul_add]
      exact (hx p hp).add hn (tmul_mem hp x) (tmul_mem hp y) (hy p hp)
    | smul a x _ hx =>
      intro p hp
      rw [← TensorProduct.smul_tmul]
      exact hx _ (Submodule.smul_of_tower_mem _ _ hp)
  refine Submodule.smul_induction_on' hc (p := fun c _ ↦ IsFirstTerm n c) (fun p hp x hx ↦ ?_)
    (fun c hc c' hc' h h' ↦ h.add hn hc hc' h') m
  clear m hc hx
  suffices h : p • x ∈ originIdeal k V ^ n •
      (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)) ∧
      IsFirstTerm n (p • x) from h.2
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨by simp, by rw [smul_zero]; exact isFirstTerm_zero n⟩
  | add x y hx hy =>
    rw [smul_add]
    exact ⟨add_mem hx.1 hy.1, hx.2.add hn hx.1 hy.1 hy.2⟩
  | tmul q x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    have hpq := Ideal.mul_mem_right q _ hp
    exact ⟨tmul_mem hpq x, hpure x (htop ▸ trivial) _ hpq⟩

end Group

section Slice

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- The elements of the centraliser of `e` represent the differentials of invariants. -/
theorem exists_differential_eq {x : PointDerivation k H} (hx : ⁅e, x⁆ = 0) :
    ∃ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions,
      differential P e = killingForm k (PointDerivation k H) x := by
  have h1 := eq_gradient_of_lie_eq_zero t he (lie_zero f) (x := x) (by rw [add_zero, hx])
  rw [add_zero] at h1
  refine ⟨_, sliceInvariant_mem t he (killingForm k _ x), LinearMap.ext fun w ↦ ?_⟩
  rw [← killingForm_gradient, ← h1]

/-- **Gauge transformations.**  A polynomial family `κ` that starts at `e` and has the invariants
of `e + j v`, for a linear map `j`, is conjugate to `e + j v` up to any order at the origin. -/
theorem exists_gauge {V : Type*} [AddCommGroup V] [Module k V]
    {κ : V → PointDerivation k H} (hκ : IsPolynomialMap k κ) (h0 : κ 0 = e)
    (j : V →ₗ[k] PointDerivation k H)
    (hP : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ v,
      P (κ v) = P (e + j v)) (n : ℕ) :
    ∃ g : V → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
      ∃ q ∈ originIdeal k V ^ n •
        (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)),
        ∀ v, lieAdjointRepresentation k H (g v) (κ v) = e + j v + valueAt v q := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, -, y, rfl, -⟩ := exists_isPrincipalFrame t he
  obtain ⟨x, hx⟩ := exists_valueAt_eq ((isPolynomialMap_const e).add (isPolynomialMap_linear j))
  have hx0 : valueAt 0 x = e := by rw [hx, map_zero, add_zero]
  obtain ⟨Y, z, hz, hY⟩ := exists_eq_lie_add_sum (K := k) e
  suffices key : ∀ n, ∃ g : V → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
      ∃ q ∈ originIdeal k V ^ (n + 1) •
        (⊤ : Submodule (FunctionRing k V) (FunctionRing k V ⊗[k] PointDerivation k H)),
        ∀ v, lieAdjointRepresentation k H (g v) (κ v) = valueAt v (x + q) by
    obtain ⟨g, hg, q, hq, h⟩ := key n
    exact ⟨g, hg, q, Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) hq, fun v ↦ by
      rw [h, map_add, hx]⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨m, hm⟩ := exists_valueAt_eq hκ
    refine ⟨fun _ ↦ 1, isPolynomialFamily_one, m - x, ?_, fun v ↦ by
      rw [map_one, Module.End.one_apply, add_sub_cancel, hm]⟩
    rw [zero_add, pow_one]
    exact mem_originIdeal_smul_top (by rw [map_sub, hm, h0, hx0, sub_self])
  | succ n ih =>
    obtain ⟨g, hg, q, hq, hgq⟩ := ih
    have hzq := add_lie_baseChange_mem hY hx0 hq fun i ↦ by
      obtain ⟨P, hPi, h1⟩ := exists_differential_eq t he (hz i)
      rw [← h1, ← hx0]
      exact baseChange_differential_mem n.succ_ne_zero hq hPi.1 fun v ↦ by
        rw [← hgq, hPi.2, hP _ hPi, hx]
    obtain ⟨g', hg', m, hm, hmq⟩ := exists_adjoint_eq n.succ_ne_zero (eigenvectorSpan_eq_top F)
      (Submodule.smul_top_le_comap_smul_top _ (Y.baseChange _) hq) (x + q)
    refine ⟨fun v ↦ g' v * g v, hg'.mul hg, m - x, ?_, fun v ↦ by
      rw [map_mul, Module.End.mul_apply, hgq, hm, add_sub_cancel]⟩
    convert add_mem hmq hzq using 1
    abel

end Slice

end StatementNotions
