import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightSymmetry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coweights of torus vectors

The trace form of a representation bounds the length of dominant coweights, and gives the rational
directions of a torus vector.

## Main results

* `HopfAlgebra.WeightRep.sum_exps_sq_le`: dominant coweights below a dominant one are not longer.
* `HopfAlgebra.WeightRep.exists_coweight`: rational directions of a torus vector.
-/

noncomputable section

universe u v w

open Matrix

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base)

/-- The trace form of a sum of positive coroots and a dominant coweight is not negative. -/
theorem sum_exps_mul_nonneg {η y : Y} (hη : η ∈ b.corootCone) (hy : b.IsDominantCoweight y) :
    0 ≤ ∑ l, V.exps y l * V.exps η l := by
  induction hη using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    have h := V.two_mul_sum_exps_mul i y
    have := mul_nonneg (hy i hi) (Finset.sum_nonneg (s := Finset.univ)
      fun l _ ↦ mul_self_nonneg (V.exps (D.P.coroot i) l))
    omega
  | zero => simp [exps]
  | add a a' _ _ h h' =>
    rw [V.exps_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_nonneg h h'

/-- Dominant coweights below a dominant coweight are not longer. -/
theorem sum_exps_sq_le {l m : Y} (hl : b.IsDominantCoweight l) (hm : b.IsDominantCoweight m)
    (h : l - m ∈ b.corootCone) : ∑ i, V.exps m i ^ 2 ≤ ∑ i, V.exps l i ^ 2 := by
  have h1 := V.sum_exps_mul_nonneg b h hl
  have h2 := V.sum_exps_mul_nonneg b h hm
  have h3 : V.exps l = V.exps (l - m) + V.exps m := by rw [← V.exps_add, sub_add_cancel]
  have h4 : ∑ i, V.exps l i ^ 2 = ∑ i, V.exps m i ^ 2 + ∑ i, V.exps l i * V.exps (l - m) i +
      ∑ i, V.exps m i * V.exps (l - m) i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := congrFun h3 i
    simp only [Pi.add_apply] at this
    rw [this]
    ring
  omega

/-- The bilinear form of the representation on coweights. -/
theorem sum_exps_mul_comm (y z : Y) :
    ∑ l, V.exps y l * V.exps z l = ∑ l, V.exps z l * V.exps y l :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [Finite ι] [D.P.IsReduced]

include b

/-- A coweight of length zero vanishes. -/
theorem eq_zero_of_sum_exps_mul (hsurj : Function.Surjective D.torus) {z : Y}
    (hz : ∑ l, V.exps z l * V.exps z l = 0) : z = 0 :=
  V.exps_injective b hsurj (funext fun l ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_self_nonneg _)).1 hz l
      (Finset.mem_univ l)
    simpa [exps] using mul_self_eq_zero.1 this)

/-- The Gram matrix of the simple coroots is not degenerate. -/
theorem det_gram_ne_zero [DecidableEq b.support] (hsurj : Function.Surjective D.torus) :
    (Matrix.of fun i j : b.support ↦
      ∑ l, V.exps (D.P.coroot i) l * V.exps (D.P.coroot j) l).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hexps (l) : V.exps (∑ j, v j • D.P.coroot j) l = ∑ j, v j * V.exps (D.P.coroot j) l := by
    simp [exps]
  have hq : ∑ l, V.exps (∑ j, v j • D.P.coroot j) l * V.exps (∑ j, v j • D.P.coroot j) l = 0 := by
    simp only [hexps, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := congrArg (v i * ·) (congrFun hv0 i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_mul,
      Finset.mul_sum] at h
    rw [← h, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hv (funext (Fintype.linearIndependent_iff.1 b.linearIndepOn_coroot v
    (V.eq_zero_of_sum_exps_mul b hsurj hq)))

/-- **A coweight that is orthogonal to the central ones has a multiple in the lattice of
coroots.** -/
theorem exists_smul_mem_corootLattice (hsurj : Function.Surjective D.torus) {y : Y}
    (hy : ∀ z : Y, (∀ i, D.P.root' i z = 0) → ∑ l, V.exps z l * V.exps y l = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ b.corootLattice := by
  classical
  set G : Matrix b.support b.support ℤ :=
    Matrix.of fun i j ↦ ∑ l, V.exps (D.P.coroot i) l * V.exps (D.P.coroot j) l with hG
  set r : b.support → ℤ := fun i ↦ ∑ l, V.exps (D.P.coroot i) l * V.exps y l with hr
  set u := G.adjugate *ᵥ r with hu
  set c := ∑ j, u j • D.P.coroot j with hc
  refine ⟨G.det, V.det_gram_ne_zero b hsurj, ?_⟩
  have hexps (l) : V.exps (G.det • y - c) l =
      G.det * V.exps y l - ∑ j, u j * V.exps (D.P.coroot j) l := by
    simp [exps, hc]
  have hsum (f : Fin n → ℤ) : ∑ l, f l * V.exps (G.det • y - c) l =
      G.det * ∑ l, f l * V.exps y l - ∑ j, u j * ∑ l, f l * V.exps (D.P.coroot j) l := by
    simp only [hexps, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg₂ _ (Finset.sum_congr rfl fun l _ ↦ by ring)
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)
  have horth (i : b.support) : ∑ l, V.exps (D.P.coroot i) l * V.exps (G.det • y - c) l = 0 := by
    have h : (G *ᵥ u) i = G.det * r i := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hsum, sub_eq_zero, ← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hroot (i) : D.P.root' i (G.det • y - c) = 0 := by
    have hb (j) (hj : j ∈ b.support) : D.P.root' j (G.det • y - c) = 0 := by
      have h := V.two_mul_sum_exps_mul j (G.det • y - c)
      rw [V.sum_exps_mul_comm, horth ⟨j, hj⟩, mul_zero, eq_comm, mul_eq_zero] at h
      exact h.resolve_right fun h0 ↦ D.P.flip.ne_zero j (V.eq_zero_of_sum_exps_mul b hsurj h0)
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
    rw [RootPairing.root', hf, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [map_zsmul, LinearMap.smul_apply]
      exact (congrArg _ (hb j hj)).trans (smul_zero _)
  have hz : G.det • y - c = 0 := V.eq_zero_of_sum_exps_mul b hsurj (by
    rw [hsum, hy _ hroot, mul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [V.sum_exps_mul_comm, horth, mul_zero])
  rw [sub_eq_zero.1 hz]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **A rational direction of a torus vector.** Let `s` be a nonzero vector of the torus with values
in a field, orthogonal to the central coweights. An additive map to `ℚ` sends it to a nonzero member
of the lattice of coroots. -/
theorem exists_coweight [Module.Finite ℤ X] (hsurj : Function.Surjective D.torus) {K : Type*}
    [Field K] [CharZero K] {s : X →+ K} (hs : s ≠ 0) (hcent : ∀ z : Y, (∀ i, D.P.root' i z = 0) →
      ∑ l, V.exps z l * s (V.χ l) = 0) :
    ∃ (f : K →+ ℚ) (y : Y), y ≠ 0 ∧ y ∈ b.corootLattice ∧ ∀ x, f (s x) = D.P.toLinearMap x y := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.1 hs
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ K, f (s x₀) ≠ 0 := by
    by_contra! h
    exact hx₀ ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : Module.IsTorsionFree ℤ X := inferInstance
  let e := Module.Free.chooseBasis ℤ X
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ
    fun i ↦ f (s (e i))
  choose c hc using fun i ↦ hN i (Finset.mem_univ i)
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right (p := D.P.toLinearMap)).2 (e.constr ℤ c)
  have hy' (x) : (D.P.toLinearMap x y : ℚ) = N * f (s x) := by
    have h : (Int.castAddHom ℚ).toIntLinearMap ∘ₗ e.constr ℤ c =
        (N : ℤ) • ((f : K →+ ℚ).comp s).toIntLinearMap :=
      e.ext fun i ↦ by simpa using hc i
    have h' := LinearMap.congr_fun h x
    rw [← hy] at h'
    simpa using h'
  have hN0 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  obtain ⟨m, hm, hmy⟩ := V.exists_smul_mem_corootLattice b hsurj (y := y) fun z hz ↦ by
    have h := congrArg (fun a ↦ (N : ℚ) * f a) (hcent z hz)
    simp only [map_sum, map_zero, mul_zero, Finset.mul_sum] at h
    rw [← Int.cast_eq_zero (α := ℚ), ← h, Int.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Int.cast_mul, ← zsmul_eq_mul (s (V.χ l)), map_zsmul, zsmul_eq_mul, exps, exps, hy']
    ring
  refine ⟨(m * N : ℤ) • (f : K →+ ℚ), m • y, fun h0 ↦ ?_, hmy, fun x ↦ ?_⟩
  · have h := congrArg (fun z ↦ (D.P.toLinearMap x₀ z : ℚ)) h0
    simp only [map_smul, smul_eq_mul, Int.cast_mul, hy', map_zero, Int.cast_zero, mul_eq_zero,
      Int.cast_eq_zero, hm, hN0, hf, or_self] at h
  · rw [map_zsmul, AddMonoidHom.smul_apply]
    simp [hy', mul_assoc]

end HopfAlgebra.WeightRep
