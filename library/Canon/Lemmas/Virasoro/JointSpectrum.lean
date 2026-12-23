import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Joint generalised eigenspaces of two operators

For two endomorphisms `f`, `g` of a complex vector space that are diagonal in one basis, the joint
generalised eigenspaces are spanned by basis vectors, their dimensions count basis vectors, and
a sum over the joint spectrum weighted by these dimensions is a sum over the basis
(`Module.End.tsum_finrank_maxGenEigenspace_inf_mul`).  For two commuting endomorphisms `A`, `B`
the joint generalised eigenspaces of `A + B` and `A - B` are those of `A` and `B`
(`Module.End.maxGenEigenspace_add_sub_smul_inf`).  For two scalar operators the sum has one term
(`Module.End.tsum_finrank_maxGenEigenspace_inf_smul_one`).
-/

namespace Module.End

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section Basis

variable {ι : Type*} (b : Basis ι ℂ V) {f g : End ℂ V} {x y : ι → ℂ}

/-- If `f` is diagonal in the basis `b` with eigenvalues `x`, the powers of `f - μ` multiply the
coordinates by the powers of `x i - μ`. -/
theorem repr_sub_smul_pow_apply (hf : ∀ i, f (b i) = x i • b i) (μ : ℂ) (k : ℕ) (v : V)
    (i : ι) : b.repr (((f - μ • (1 : End ℂ V)) ^ k) v) i = (x i - μ) ^ k * b.repr v i := by
  have hb : ∀ j, ((f - μ • (1 : End ℂ V)) ^ k) (b j) = (x j - μ) ^ k • b j := by
    intro j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, hf, ← sub_smul, map_smul, ih, smul_smul, pow_succ']
  have key : (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ ((f - μ • (1 : End ℂ V)) ^ k) =
      (x i - μ) ^ k • (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.smul_apply, hb, map_smul, Basis.repr_self, smul_eq_mul]
    by_cases hij : j = i
    · rw [hij]
    · rw [Finsupp.single_eq_of_ne' hij, mul_zero, mul_zero]
  exact LinearMap.congr_fun key v

/-- If `f` is diagonal in the basis `b` with eigenvalues `x`, a vector lies in the generalised
eigenspace of `μ` exactly when its coordinates vanish outside the indices with `x i = μ`. -/
theorem mem_maxGenEigenspace_iff_of_basis (hf : ∀ i, f (b i) = x i • b i) (μ : ℂ) (v : V) :
    v ∈ f.maxGenEigenspace μ ↔ ∀ i, b.repr v i ≠ 0 → x i = μ := by
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩ i hi
    have h := repr_sub_smul_pow_apply b hf μ k v i
    rw [hk, map_zero, Finsupp.zero_apply] at h
    have h2 : (x i - μ) ^ k = 0 := by
      rcases mul_eq_zero.1 h.symm with h3 | h3
      · exact h3
      · exact absurd h3 hi
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)
  · intro h
    refine ⟨1, ?_⟩
    apply b.repr.injective
    ext i
    rw [repr_sub_smul_pow_apply b hf, map_zero, Finsupp.zero_apply, pow_one]
    by_cases hi : b.repr v i = 0
    · rw [hi, mul_zero]
    · rw [h i hi, sub_self, zero_mul]

/-- The joint generalised eigenspace of two operators that are diagonal in the basis `b` is
spanned by the basis vectors with the given pair of eigenvalues. -/
theorem maxGenEigenspace_inf_eq_span_of_basis (hf : ∀ i, f (b i) = x i • b i)
    (hg : ∀ i, g (b i) = y i • b i) (p q : ℂ) :
    f.maxGenEigenspace p ⊓ g.maxGenEigenspace q =
      Submodule.span ℂ (b '' {i | x i = p ∧ y i = q}) := by
  ext v
  rw [Submodule.mem_inf, mem_maxGenEigenspace_iff_of_basis b hf,
    mem_maxGenEigenspace_iff_of_basis b hg, Basis.mem_span_image]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    have h := Finsupp.mem_support_iff.1 hi
    exact ⟨h1 i h, h2 i h⟩
  · intro h
    exact ⟨fun i hi => (h (Finsupp.mem_support_iff.2 hi)).1,
      fun i hi => (h (Finsupp.mem_support_iff.2 hi)).2⟩

/-- The dimension of the joint generalised eigenspace of two operators that are diagonal in the
basis `b` is the number of basis vectors with the given pair of eigenvalues (and `0` if there
are infinitely many). -/
theorem finrank_maxGenEigenspace_inf_of_basis (hf : ∀ i, f (b i) = x i • b i)
    (hg : ∀ i, g (b i) = y i • b i) (p q : ℂ) :
    finrank ℂ ↥(f.maxGenEigenspace p ⊓ g.maxGenEigenspace q) =
      Nat.card {i // x i = p ∧ y i = q} := by
  rw [maxGenEigenspace_inf_eq_span_of_basis b hf hg]
  have hli : LinearIndepOn ℂ id (b '' {i | x i = p ∧ y i = q}) :=
    b.linearIndependent.linearIndepOn_id.mono (Set.image_subset_range _ _)
  have h := rank_span_set hli
  unfold Module.finrank
  rw [h]
  exact Nat.card_image_of_injective b.injective _

/-- A sum over the joint spectrum of two operators that are diagonal in the basis `b`, weighted
by the dimensions of the joint generalised eigenspaces, is the sum over the basis. -/
theorem tsum_finrank_maxGenEigenspace_inf_mul (hf : ∀ i, f (b i) = x i • b i)
    (hg : ∀ i, g (b i) = y i • b i) (w : ℂ × ℂ → ℂ) (hw : Summable fun i => w (x i, y i)) :
    ∑' p : ℂ × ℂ, (finrank ℂ ↥(f.maxGenEigenspace p.1 ⊓ g.maxGenEigenspace p.2) : ℂ) * w p =
      ∑' i, w (x i, y i) := by
  let φ : ι → ℂ × ℂ := fun i => (x i, y i)
  let e := Equiv.sigmaFiberEquiv φ
  have h1 : ∑' i, w (φ i) = ∑' s : (Σ p, {i // φ i = p}), w (φ (e s)) :=
    (e.tsum_eq fun i => w (φ i)).symm
  have hs : Summable fun s : (Σ p, {i // φ i = p}) => w (φ (e s)) :=
    (e.summable_iff (f := fun i => w (φ i))).2 hw
  change _ = ∑' i, w (φ i)
  rw [h1, hs.tsum_sigma' fun p => hs.sigma_factor p]
  refine tsum_congr fun p => ?_
  have hc : ∀ c : {i // φ i = p}, w (φ (e ⟨p, c⟩)) = w p := fun c => by
    rw [show φ (e ⟨p, c⟩) = p from c.2]
  simp_rw [hc]
  rw [tsum_const, finrank_maxGenEigenspace_inf_of_basis b hf hg, nsmul_eq_mul]
  have hcard : Nat.card {i // x i = p.1 ∧ y i = p.2} = Nat.card {i // φ i = p} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i => by
      change x i = p.1 ∧ y i = p.2 ↔ (x i, y i) = p
      rw [Prod.ext_iff])
  rw [hcard]

/-- For two scalar operators the sum over the joint spectrum has a single term, at the pair of
the two scalars, with the dimension of the space as multiplicity. -/
theorem tsum_finrank_maxGenEigenspace_inf_smul_one (V : Type*) [AddCommGroup V] [Module ℂ V]
    (a c : ℂ) (w : ℂ × ℂ → ℂ) :
    ∑' p : ℂ × ℂ, (finrank ℂ ↥((a • (1 : End ℂ V)).maxGenEigenspace p.1 ⊓
      (c • (1 : End ℂ V)).maxGenEigenspace p.2) : ℂ) * w p = (finrank ℂ V : ℂ) * w (a, c) := by
  let e := Basis.ofVectorSpace ℂ V
  have hf : ∀ i, (a • (1 : End ℂ V)) (e i) = (fun _ => a) i • e i := fun i => rfl
  have hg : ∀ i, (c • (1 : End ℂ V)) (e i) = (fun _ => c) i • e i := fun i => rfl
  rw [tsum_eq_single (a, c)]
  · rw [finrank_maxGenEigenspace_inf_of_basis e hf hg, finrank_eq_nat_card_basis e]
    simp
  · intro p hp
    rw [finrank_maxGenEigenspace_inf_of_basis e hf hg]
    have hemp : IsEmpty {i : Basis.ofVectorSpaceIndex ℂ V // a = p.1 ∧ c = p.2} :=
      ⟨fun i => hp (Prod.ext i.2.1.symm i.2.2.symm)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]

end Basis

section Commute

variable {A B : End ℂ V}

/-- A vector killed by powers of two commuting operators is killed by a power of their sum. -/
theorem exists_add_pow_apply_eq_zero (h : Commute A B) {v : V} (hA : ∃ k : ℕ, (A ^ k) v = 0)
    (hB : ∃ k : ℕ, (B ^ k) v = 0) : ∃ k : ℕ, ((A + B) ^ k) v = 0 := by
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hB
  refine ⟨m + n, ?_⟩
  rw [h.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
  rcases le_or_gt m k with hk | hk
  · have h2 : (A ^ k * B ^ (m + n - k)) v = 0 := by
      rw [(h.pow_pow k (m + n - k)).eq, Module.End.mul_apply,
        show k = (k - m) + m by omega, pow_add, Module.End.mul_apply, hm, map_zero, map_zero]
    rw [h2, smul_zero]
  · have h2 : (A ^ k * B ^ (m + n - k)) v = 0 := by
      rw [Module.End.mul_apply, show m + n - k = (m - k) + n by omega, pow_add,
        Module.End.mul_apply, hn, map_zero, map_zero]
    rw [h2, smul_zero]

/-- For commuting operators `A`, `B` the joint generalised eigenspace of `A + B - γ` and
`A - B - δ` for the pair `(a + b - γ, a - b - δ)` is that of `A` and `B` for `(a, b)`. -/
theorem maxGenEigenspace_add_sub_smul_inf (h : Commute A B) (a b γ δ : ℂ) :
    (A + B - γ • (1 : End ℂ V)).maxGenEigenspace (a + b - γ) ⊓
        (A - B - δ • (1 : End ℂ V)).maxGenEigenspace (a - b - δ) =
      A.maxGenEigenspace a ⊓ B.maxGenEigenspace b := by
  have hc : Commute (A - a • (1 : End ℂ V)) (B - b • (1 : End ℂ V)) :=
    (h.sub_left ((Commute.one_left B).smul_left a)).sub_right
      ((Commute.one_right (A - a • (1 : End ℂ V))).smul_right b)
  have e1 : A + B - γ • (1 : End ℂ V) - (a + b - γ) • (1 : End ℂ V) =
      (A - a • (1 : End ℂ V)) + (B - b • (1 : End ℂ V)) := by module
  have e2 : A - B - δ • (1 : End ℂ V) - (a - b - δ) • (1 : End ℂ V) =
      (A - a • (1 : End ℂ V)) + -(B - b • (1 : End ℂ V)) := by module
  have hneg : ∀ (T : End ℂ V) (k : ℕ) (v : V), (T ^ k) v = 0 → ((-T) ^ k) v = 0 := by
    intro T k v hv
    rw [neg_pow, Module.End.mul_apply, hv, map_zero]
  have hhalf : ∀ (T : End ℂ V) (k : ℕ) (v : V), (T ^ k) v = 0 →
      (((1 / 2 : ℂ) • T) ^ k) v = 0 := by
    intro T k v hv
    rw [smul_pow, LinearMap.smul_apply, hv, smul_zero]
  ext v
  simp only [Submodule.mem_inf, mem_maxGenEigenspace]
  rw [e1, e2]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hcs : Commute ((1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + (B - b • (1 : End ℂ V))))
        ((1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + -(B - b • (1 : End ℂ V)))) := by
      refine (Commute.smul_left ?_ _).smul_right _
      exact ((Commute.refl _).add_left hc.symm).add_right
        ((hc.neg_right).add_left (Commute.refl (B - b • (1 : End ℂ V))).neg_right)
    have hcs' : Commute ((1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + (B - b • (1 : End ℂ V))))
        (-((1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + -(B - b • (1 : End ℂ V))))) :=
      hcs.neg_right
    have hX := hhalf _ k v hk
    have hY := hhalf _ l v hl
    have hA := exists_add_pow_apply_eq_zero hcs ⟨k, hX⟩ ⟨l, hY⟩
    have hB := exists_add_pow_apply_eq_zero hcs' ⟨k, hX⟩ ⟨l, hneg _ l v hY⟩
    have eA : (1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + (B - b • (1 : End ℂ V))) +
        (1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + -(B - b • (1 : End ℂ V))) =
          A - a • (1 : End ℂ V) := by module
    have eB : (1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + (B - b • (1 : End ℂ V))) +
        -((1 / 2 : ℂ) • ((A - a • (1 : End ℂ V)) + -(B - b • (1 : End ℂ V)))) =
          B - b • (1 : End ℂ V) := by module
    rw [eA] at hA
    rw [eB] at hB
    exact ⟨hA, hB⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    exact ⟨exists_add_pow_apply_eq_zero hc ⟨k, hk⟩ ⟨l, hl⟩,
      exists_add_pow_apply_eq_zero hc.neg_right ⟨k, hk⟩ ⟨l, hneg _ l v hl⟩⟩

end Commute

end Module.End
