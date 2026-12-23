/-
Supercommutative superalgebras as graded algebras.
-/
import Canon.Supergeometry.Supermanifold
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Supercommutative superalgebras as graded algebras

A supercommutative superalgebra is given by its parity involution.  Its even and its odd part are a
grading of the algebra by `ℤ/2` for which homogeneous elements commute up to the sign
`(-1) ^ (i j)`, and every such grading arises in this way from exactly one involution.

## Main results

* `SuperCommAlgebra.existsUnique_parity_iff`: involutions and gradings.
-/

universe u

namespace SuperCommAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A]

/-- Two subspaces with the degrees in `ℤ/2` decompose the algebra exactly when they are
complementary. -/
theorem isInternal_iff_isCompl (𝒜 : ZMod 2 → Submodule ℝ A) :
    DirectSum.IsInternal 𝒜 ↔ IsCompl (𝒜 0) (𝒜 1) :=
  DirectSum.isInternal_submodule_iff_isCompl 𝒜 zero_ne_one
    (Set.eq_univ_of_forall fun i => (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i).symm

/-- For a grading by `ℤ/2` every element is the sum of an even and an odd one. -/
theorem exists_even_add_odd (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜] (a : A) :
    ∃ b ∈ 𝒜 0, ∃ c ∈ 𝒜 1, b + c = a :=
  Submodule.mem_sup.1 <| ((isInternal_iff_isCompl 𝒜).1
    (DirectSum.Decomposition.isInternal 𝒜)).sup_eq_top ▸ Submodule.mem_top

/-- **Supercommutative superalgebras are the algebras graded by `ℤ/2` with the sign rule.**  Two
subspaces `𝒜 0`, `𝒜 1` of a real algebra `A` are a grading of the algebra by `ℤ/2` for which
`a b = (-1) ^ (i j) b a` for all `a` of degree `i` and `b` of degree `j` if and only if they are the
even and the odd part of a supercommutative superalgebra with the underlying algebra `A`, and then
of only one. -/
theorem existsUnique_parity_iff (𝒜 : ZMod 2 → Submodule ℝ A) :
    (Nonempty (GradedAlgebra 𝒜) ∧ ∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j,
      a * b = (-1 : ℝ) ^ (i.val * j.val) • (b * a)) ↔
    ∃! p : A ≃ₐ[ℝ] A, ∃ (h : ∀ a, p (p a) = a) (h₀ : ∀ a b, p a = a → a * b = b * a)
      (h₁ : ∀ a b, p a = -a → a * b = p b * a),
      (∀ a, a ∈ 𝒜 0 ↔ (⟨A, p, h, h₀, h₁⟩ : SuperCommAlgebra).parity a = a) ∧
        ∀ a, a ∈ 𝒜 1 ↔ (⟨A, p, h, h₀, h₁⟩ : SuperCommAlgebra).parity a = -a := by
  have half : ∀ a : A, a = -a → a = 0 := fun a h => by
    have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  constructor
  · rintro ⟨⟨_⟩, hc⟩
    have hdec := exists_even_add_odd 𝒜
    let L : A →ₗ[ℝ] A := (2 : ℝ) • GradedAlgebra.proj 𝒜 0 - LinearMap.id
    have L0 : ∀ a ∈ 𝒜 0, L a = a := fun a ha => by
      have : GradedAlgebra.proj 𝒜 0 a = a := by
        rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, this, two_smul, LinearMap.id_apply,
        add_sub_cancel_right]
    have L1 : ∀ a ∈ 𝒜 1, L a = -a := fun a ha => by
      have : GradedAlgebra.proj 𝒜 0 a = 0 := by
        rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 ha (by decide)]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, this, smul_zero, LinearMap.id_apply, zero_sub]
    have LL : ∀ a, L (L a) = a := fun a => by
      obtain ⟨b, hb, c, hc, rfl⟩ := hdec a
      rw [map_add, L0 b hb, L1 c hc, map_add, map_neg, L0 b hb, L1 c hc, neg_neg]
    have Lmul : ∀ a a', L (a * a') = L a * L a' := fun a a' => by
      obtain ⟨b, hb, c, hc, rfl⟩ := hdec a
      obtain ⟨b', hb', c', hc', rfl⟩ := hdec a'
      have h00 := L0 _ (SetLike.mul_mem_graded hb hb')
      have h01 := L1 _ (SetLike.mul_mem_graded hb hc')
      have h10 := L1 _ (SetLike.mul_mem_graded hc hb')
      have h11 := L0 _ (SetLike.mul_mem_graded hc hc')
      simp only [add_mul, mul_add, map_add, L0 b hb, L0 b' hb', L1 c hc, L1 c' hc', h00, h01, h10,
        h11]
      simp only [mul_neg, neg_mul, neg_neg]
    have Lone : L 1 = 1 := L0 1 (SetLike.one_mem_graded 𝒜)
    let φ : A →ₐ[ℝ] A := AlgHom.ofLinearMap L Lone Lmul
    let p : A ≃ₐ[ℝ] A := AlgEquiv.ofAlgHom φ φ (AlgHom.ext LL) (AlgHom.ext LL)
    have m0 : ∀ a, a ∈ 𝒜 0 ↔ p a = a := fun a => by
      refine ⟨L0 a, fun h => ?_⟩
      obtain ⟨b, hb, c, hc, rfl⟩ := hdec a
      have h' : L (b + c) = b + c := h
      rw [map_add, L0 b hb, L1 c hc, add_right_inj] at h'
      rwa [half c h'.symm, add_zero]
    have m1 : ∀ a, a ∈ 𝒜 1 ↔ p a = -a := fun a => by
      refine ⟨L1 a, fun h => ?_⟩
      obtain ⟨b, hb, c, hc, rfl⟩ := hdec a
      have h' : L (b + c) = -(b + c) := h
      rw [map_add, L0 b hb, L1 c hc, neg_add, add_left_inj] at h'
      rwa [half b h', zero_add]
    refine ⟨p, ⟨LL, fun a b ha => ?_, fun a b ha => ?_, m0, m1⟩, ?_⟩
    · obtain ⟨b₀, h₀, b₁, h₁, rfl⟩ := hdec b
      have e0 := hc 0 0 a ((m0 a).2 ha) b₀ h₀
      have e1 := hc 0 1 a ((m0 a).2 ha) b₁ h₁
      simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul] at e0 e1
      rw [mul_add, add_mul, e0, e1]
    · obtain ⟨b₀, h₀, b₁, h₁, rfl⟩ := hdec b
      have e0 := hc 1 0 a ((m1 a).2 ha) b₀ h₀
      have e1 := hc 1 1 a ((m1 a).2 ha) b₁ h₁
      simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
        neg_smul] at e0 e1
      rw [map_add, (m0 b₀).1 h₀, (m1 b₁).1 h₁, mul_add, add_mul, e0, e1, neg_mul]
    · rintro q ⟨_, _, _, q0, q1⟩
      refine AlgEquiv.ext fun a => ?_
      obtain ⟨b, hb, c, hc, rfl⟩ := hdec a
      rw [map_add, map_add, (m0 b).1 hb, (m1 c).1 hc]
      exact congrArg₂ (· + ·) ((q0 b).1 hb) ((q1 c).1 hc)
  · rintro ⟨p, ⟨h, h₀, h₁, q0, q1⟩, -⟩
    have m0 : ∀ a, a ∈ 𝒜 0 ↔ p a = a := q0
    have m1 : ∀ a, a ∈ 𝒜 1 ↔ p a = -a := q1
    have cases2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    have hgr : SetLike.GradedMonoid 𝒜 :=
      { one_mem := (m0 1).2 (map_one p)
        mul_mem := fun i j a b ha hb => by
          rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl
          · exact (m0 _).2 (by rw [map_mul, (m0 a).1 ha, (m0 b).1 hb])
          · exact (m1 _).2 (by rw [map_mul, (m0 a).1 ha, (m1 b).1 hb, mul_neg])
          · exact (m1 _).2 (by rw [map_mul, (m1 a).1 ha, (m0 b).1 hb, neg_mul])
          · exact (m0 _).2 (by rw [map_mul, (m1 a).1 ha, (m1 b).1 hb, neg_mul_neg]) }
    have hcompl : IsCompl (𝒜 0) (𝒜 1) := by
      refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun a ha hb => ?_,
        codisjoint_iff.2 (eq_top_iff.2 fun a _ => ?_)⟩
      · exact half a (((m0 a).1 ha).symm.trans ((m1 a).1 hb))
      · refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℝ) • (a + p a), (m0 _).2 ?_, (2⁻¹ : ℝ) • (a - p a),
          (m1 _).2 ?_, ?_⟩
        · rw [map_smul, map_add, h, add_comm]
        · rw [map_smul, map_sub, h, ← smul_neg, neg_sub]
        · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ a, smul_smul,
            inv_mul_cancel₀ two_ne_zero, one_smul]
    refine ⟨⟨{ hgr, ((isInternal_iff_isCompl 𝒜).2 hcompl).chooseDecomposition with }⟩,
      fun i j a ha b hb => ?_⟩
    rcases cases2 i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
      exact h₀ a b ((m0 a).1 ha)
    · rcases cases2 j with rfl | rfl
      · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul]
        exact (h₀ b a ((m0 b).1 hb)).symm
      · rw [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul, h₁ a b ((m1 a).1 ha),
          (m1 b).1 hb, neg_mul]

end SuperCommAlgebra
