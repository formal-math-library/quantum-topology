import Canon.Lemmas.RingTheory.Derivation.Connection
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.LocalProperties.Projective

/-!
# Modules that are flat over dual numbers

A derivation of an algebra and a point give a map to the dual numbers over the point.  A finite
module over a smooth algebra in characteristic zero is projective if its base changes along these
maps, for all points with values in finite local algebras, are flat over the dual numbers: elements
that are independent at a point are then independent to all orders, by an Euler field.

## Main result

* `Module.projective_of_dualNumber`
-/

open TensorProduct
open scoped DualNumber Pointwise

universe u

namespace Ideal

variable {R : Type*} [CommRing R] (m : Ideal R) [m.IsMaximal] {s : ℕ} (hs : s ≠ 0)

/-- The maximal ideals of the quotient by a power of a maximal ideal. -/
theorem comap_mk_pow_eq {P : Ideal (R ⧸ m ^ s)} (hP : P.IsPrime) :
    P.comap (Ideal.Quotient.mk (m ^ s)) = m := by
  have h : m ≤ P.comap (Ideal.Quotient.mk (m ^ s)) := by
    have := hP.comap (Ideal.Quotient.mk (m ^ s))
    refine IsPrime.le_of_pow_le (n := s) fun x hx => ?_
    rw [mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact P.zero_mem
  exact (IsMaximal.eq_of_le ‹_› (hP.comap _).ne_top h).symm

include hs

/-- The quotient by a power of a maximal ideal is local. -/
theorem isLocalRing_quotient_pow : IsLocalRing (R ⧸ m ^ s) := by
  have : Nontrivial (R ⧸ m ^ s) := Ideal.Quotient.nontrivial_iff.2
    fun h => IsMaximal.ne_top ‹m.IsMaximal› (top_le_iff.1 (h.ge.trans (pow_le_self hs)))
  obtain ⟨P, hP⟩ := exists_maximal (R ⧸ m ^ s)
  refine .of_unique_max_ideal ⟨P, hP, fun Q hQ => ?_⟩
  exact comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    ((m.comap_mk_pow_eq hQ.isPrime).trans (m.comap_mk_pow_eq hP.isPrime).symm)

/-- The quotient of an algebra of finite type by a power of a maximal ideal is finite. -/
theorem module_finite_quotient_pow (k : Type*) [Field k] [Algebra k R] [Algebra.FiniteType k R] :
    Module.Finite k (R ⧸ m ^ s) := by
  have := m.isLocalRing_quotient_pow hs
  have := Algebra.FiniteType.isNoetherianRing k R
  have : IsArtinianRing (R ⧸ m ^ s) := by
    refine (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨s, ?_⟩
    have h := m.comap_mk_pow_eq (IsLocalRing.maximalIdeal.isMaximal (R ⧸ m ^ s)).isPrime
    rw [← map_comap_of_surjective (Ideal.Quotient.mk (m ^ s)) Ideal.Quotient.mk_surjective
      (IsLocalRing.maximalIdeal _), h, ← Ideal.map_pow, map_quotient_self]
    rfl
  exact Module.finite_of_isArtinianRing k _

end Ideal

namespace Derivation

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (δ : Derivation k R R)

/-- The map to dual numbers given by a map and a derivation. -/
def toDualNumber {A : Type*} [CommRing A] [Algebra k A] (π : R →ₐ[k] A) : R →ₐ[k] A[ε] where
  toFun f := .inl (π f) + .inr (π (δ f))
  map_one' := by simp
  map_mul' f g := by ext <;> simp [mul_comm]
  map_zero' := by simp
  map_add' f g := by ext <;> simp
  commutes' r := by
    rw [TrivSqZeroExt.algebraMap_eq_inl', δ.map_algebraMap, map_zero, TrivSqZeroExt.inr_zero,
      add_zero, π.commutes]

/-- Derivations lower the order at an ideal by at most one. -/
theorem map_mem_pow (I : Ideal R) (s : ℕ) {f : R} (hf : f ∈ I ^ (s + 1)) : δ f ∈ I ^ s := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [pow_succ] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, pow_succ' I s]
      exact add_mem (pow_succ' I s ▸ Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_mul hy (ih hx))
    | add x _ y _ hx hy => exact map_add δ x y ▸ add_mem hx hy

end Derivation

namespace Module

/-- The coefficients of a relation over a flat deformation. -/
theorem sum_smul_mem_of_deformation {R M B : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing B] [Algebra R B] {I J : Ideal R} (p : B →ₗ[R] R ⧸ I) {e : B}
    (hp : ∀ b, p (e * b) = 0) (hB : ∀ x : B ⊗[R] M, e • x = 0 → ∃ y, e • y = x)
    (hJ : ∀ j ∈ J, algebraMap R B j = 0) {ι : Type*} [Fintype ι] {w : ι → M} {v c : ι → R}
    {d : ι → B} (hd : ∀ i, algebraMap R B (v i) = e * d i)
    (hc : ∀ i, p (d i) = Ideal.Quotient.mk I (c i))
    (h : ∑ i, v i • w i ∈ J • (⊤ : Submodule R M)) :
    ∑ i, c i • w i ∈ I • (⊤ : Submodule R M) := by
  have h0 (z : M) (hz : z ∈ J • (⊤ : Submodule R M)) : (1 : B) ⊗ₜ[R] z = 0 := by
    induction hz using Submodule.smul_induction_on' with
    | smul j hj z _ => rw [← smul_tmul, Algebra.smul_def, hJ j hj, zero_mul, zero_tmul]
    | add x _ y _ hx hy => rw [tmul_add, hx, hy, add_zero]
  obtain ⟨y, hy⟩ := hB (∑ i, d i ⊗ₜ w i) (by
    rw [Finset.smul_sum, ← h0 _ h, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, ← hd, ← smul_tmul, Algebra.smul_def, mul_one])
  have h1 (y : B ⊗[R] M) : p.rTensor M (e • y) = 0 := by
    induction y with
    | zero => simp
    | tmul b z => rw [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, hp, zero_tmul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
  have h2 := congrArg (quotTensorEquivQuotSMul M I) ((congrArg (p.rTensor M) hy).symm.trans (h1 y))
  rw [map_zero, map_sum, map_sum] at h2
  simp only [LinearMap.rTensor_tmul, hc, quotTensorEquivQuotSMul_mk_tmul] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 ((map_sum (I • (⊤ : Submodule R M)).mkQ _ _).trans h2)

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {M : Type*} [AddCommGroup M] [Module R M]
  (h : ∀ (A : Type u) [CommRing A] [Algebra k A] [IsLocalRing A] [Module.Finite k A]
      [Algebra R A[ε]] [IsScalarTower k R A[ε]] (x : A[ε] ⊗[R] M), (ε : A[ε]) • x = 0 →
        ∃ y, (ε : A[ε]) • y = x)

include h

/-- Elements that are independent at a point are so to all orders. -/
theorem mem_pow_of_sum_smul_mem {m : Ideal R} [m.IsMaximal] {ι : Type*} [Fintype ι] {w : ι → M}
    (hw : ∀ v : ι → R, ∑ i, v i • w i ∈ m • (⊤ : Submodule R M) → ∀ i, v i ∈ m) (s : ℕ)
    {v : ι → R} (hv : ∑ i, v i • w i ∈ m ^ s • (⊤ : Submodule R M)) (i : ι) : v i ∈ m ^ s := by
  induction s generalizing v i with
  | zero => simp
  | succ s ih =>
    obtain rfl | hs := eq_or_ne s 0
    · simpa using hw v (by simpa using hv) i
    have hv' (i) : v i ∈ m ^ s :=
      ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right s.le_succ) hv) i
    obtain ⟨A, _, _, _, _, π, q, hπ, hq⟩ : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
        (_ : IsLocalRing A) (_ : Module.Finite k A) (π : R →ₐ[k] A) (q : A →+* R ⧸ m ^ s),
        (∀ r ∈ m ^ s, π r = 0) ∧ ∀ r, q (π r) = Ideal.Quotient.mk _ r :=
      ⟨R ⧸ m ^ s, inferInstance, inferInstance, m.isLocalRing_quotient_pow hs,
        m.module_finite_quotient_pow hs k, Ideal.Quotient.mkₐ k _, RingHom.id _,
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 hr, fun _ => rfl⟩
    have key (δ : Derivation k R R) (i) : δ (v i) ∈ m ^ s := by
      let f := δ.toDualNumber π
      let : Algebra R A[ε] := f.toRingHom.toAlgebra
      have : IsScalarTower k R A[ε] := .of_algebraMap_eq fun r => (f.commutes r).symm
      let p : A[ε] →ₗ[R] R ⧸ m ^ s :=
        { toFun := fun b => q b.fst
          map_add' := fun b b' => by simp
          map_smul' := fun r b => by
            have : (r • b).fst = π r * b.fst := by
              rw [Algebra.smul_def]
              change ((TrivSqZeroExt.inl (π r) + TrivSqZeroExt.inr (π (δ r))) * b).fst = _
              simp
            rw [this, map_mul, hq]
            rfl }
      refine ih (sum_smul_mem_of_deformation (J := m ^ (s + 1)) p (e := ε) (fun b => ?_) (h A)
        (fun j hj => ?_) (d := fun i => .inl (π (δ (v i)))) (fun i => ?_) (fun i => hq _) hv) i
      · change q ((ε : A[ε]) * b).fst = 0
        simp
      · change TrivSqZeroExt.inl (π j) + TrivSqZeroExt.inr (π (δ j)) = 0
        rw [hπ j (Ideal.pow_le_pow_right s.le_succ hj), hπ _ (δ.map_mem_pow m s hj)]
        simp
      · change TrivSqZeroExt.inl (π (v i)) + TrivSqZeroExt.inr (π (δ (v i))) = _
        rw [hπ _ (hv' i)]
        ext <;> simp
    obtain ⟨φ, hφ⟩ := m.exists_eulerField (k := k)
    have h₁ := Ideal.map_D_mem_mul (fun δ => key δ i) φ
    have h₂ := (m ^ (s + 1)).sub_mem (pow_succ m s ▸ h₁) (Ideal.eulerField_sub_mem hφ s (hv' i))
    rw [sub_sub_cancel] at h₂
    have hk : v i = algebraMap k R (s : k)⁻¹ * (s • v i) := by
      rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hs), map_one, one_mul]
    rw [hk]
    exact Ideal.mul_mem_left _ _ h₂

/-- **Modules that are flat over dual numbers** at all finite first order families of points are
projective. -/
theorem projective_of_dualNumber [Module.Finite R M] : Module.Projective R M := by
  have := Algebra.FiniteType.isNoetherianRing k R
  have := Module.finitePresentation_of_finite R M
  refine Module.projective_of_localization_maximal fun m hm => ?_
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let b := Module.finBasis (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M))
  choose w hw using fun i => Submodule.Quotient.mk_surjective _ (b i)
  let π := Fintype.linearCombination R w
  have hπ (v) : Submodule.Quotient.mk (p := m • (⊤ : Submodule R M)) (π v) =
      ∑ i, Ideal.Quotient.mk m (v i) • b i := by
    rw [← Submodule.mkQ_apply, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hw i ▸ rfl
  obtain ⟨r, hr, h₁⟩ : ∃ r : R, r - 1 ∈ m ∧ r • (⊤ : Submodule R M) ≤ LinearMap.range π := by
    refine Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup Module.Finite.fg_top le_rfl
      fun x _ => ?_
    choose v hv using fun i => Ideal.Quotient.mk_surjective (b.repr (Submodule.Quotient.mk x) i)
    refine Submodule.mem_sup.2 ⟨π v, ⟨v, rfl⟩, x - π v, ?_, add_sub_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hπ, sub_eq_zero]
    simp only [hv, b.sum_repr]
  have h₂ (v) (hv : π v = 0) : ∃ r : m, (r : R) • v = v := by
    refine (m.mem_iInf_smul_pow_eq_bot_iff v).1 ((Submodule.mem_iInf _).2 fun s => ?_)
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul
      (mem_pow_of_sum_smul_mem h (w := w) (fun v hv i => ?_) s ?_ i) trivial
    · have := (Submodule.Quotient.mk_eq_zero _).2 hv
      exact Ideal.Quotient.eq_zero_iff_mem.1
        (Fintype.linearIndependent_iff.1 b.linearIndependent _ ((hπ v).symm.trans this) i)
    · exact (Fintype.linearCombination_apply R w v).symm.trans hv ▸ Submodule.zero_mem _
  let l := LocalizedModule.mkLinearMap m.primeCompl M
  have hr' : r ∈ m.primeCompl := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2
    (by simpa using m.sub_mem h hr))
  have : IsLocalizedModule m.primeCompl (l ∘ₗ π) :=
    { map_units := IsLocalizedModule.map_units l
      surj := fun y => by
        obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj m.primeCompl l y
        obtain ⟨v, hv⟩ := h₁ ⟨x, trivial, rfl⟩
        refine ⟨⟨v, ⟨r, hr'⟩ * s⟩, ?_⟩
        rw [mul_smul, hx]
        exact ((l.map_smul r x).symm.trans (congrArg l hv.symm))
      exists_of_eq := fun {v v'} hv => by
        obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := m.primeCompl) (f := l) hv
        obtain ⟨a, ha⟩ := h₂ ((c : R) • (v - v')) (by
          rw [map_smul, map_sub, smul_sub, sub_eq_zero]
          exact hc)
        have ha' : 1 - (a : R) ∈ m.primeCompl := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2
          (by simpa using m.add_mem h a.2))
        refine ⟨⟨_, ha'⟩ * c, sub_eq_zero.1 ?_⟩
        rw [← smul_sub, mul_smul]
        change (1 - (a : R)) • (c : R) • (v - v') = 0
        rw [sub_smul, ha, one_smul, sub_self] }
  have := Module.free_of_isLocalizedModule (Rₛ := Localization.AtPrime m) m.primeCompl (l ∘ₗ π)
  infer_instance

end Module
