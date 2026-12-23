import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightSymmetry

/-!
# Norms of coweights

The trace form of a faithful representation makes the lattice of coweights a Euclidean lattice.
Dominant coweights become longer as they grow.  A vector of the torus over a field of characteristic
zero becomes a coweight under an additive map to the rational numbers.

## Main results

* `HopfAlgebra.WeightRep.sum_exps_sq_le`: norms of dominant coweights.
* `RootPairing.exists_coweight_eq`: the coweight of a vector of the torus.
-/

noncomputable section

universe u v w

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) {b : D.P.Base}

/-- A dominant coweight has a nonnegative product with sums of positive coroots. -/
theorem sum_exps_mul_nonneg {m η : Y} (hm : b.IsDominantCoweight m) (hη : η ∈ b.corootCone) :
    0 ≤ ∑ i, V.exps m i * V.exps η i := by
  induction hη using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    have h := V.two_mul_sum_exps_mul i m
    have := mul_nonneg (hm i hi) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      mul_self_nonneg (V.exps (D.P.coroot i) l))
    omega
  | zero => simp [exps]
  | add a a' _ _ h h' =>
    rw [V.exps_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_nonneg h h'

/-- **Norms of dominant coweights grow with the coweight.** -/
theorem sum_exps_sq_le {m l : Y} (hm : b.IsDominantCoweight m) (h : l - m ∈ b.corootCone) :
    ∑ i, V.exps m i ^ 2 ≤ ∑ i, V.exps l i ^ 2 := by
  have h0 := V.sum_exps_mul_nonneg hm h
  have hl (i) : V.exps l i = V.exps m i + V.exps (l - m) i := by
    rw [← Pi.add_apply, ← V.exps_add, add_sub_cancel]
  have : ∑ i, V.exps l i ^ 2 = ∑ i, V.exps m i ^ 2 + 2 * ∑ i, V.exps m i * V.exps (l - m) i +
      ∑ i, V.exps (l - m) i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hl]; ring
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (V.exps (l - m) i)
  omega

end HopfAlgebra.WeightRep

/-- **The coweight of a vector of the torus.** A nonzero vector of the torus over a field of
characteristic zero becomes a nonzero coweight under an additive map to the rational numbers. -/
theorem RootPairing.exists_coweight_eq {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) [Module.Finite ℤ X] [Field K] [CharZero K] {s : X →+ K}
    (hs : s ≠ 0) : ∃ (ℓ : K →+ ℚ) (l : Y), l ≠ 0 ∧ ∀ x, ℓ (s x) = P.toLinearMap x l := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, s x ≠ 0 := by
    by_contra h
    exact hs (AddMonoidHom.ext fun x ↦ by_contra fun hx ↦ h ⟨x, hx⟩)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ K, f (s x₀) ≠ 0 := by
    by_contra h
    exact hx₀ ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f ↦ by_contra fun hf ↦ h ⟨f, hf⟩)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S.image fun x ↦ f (s x))
  have hint (x : X) : ∃ m : ℤ, (m : ℚ) = (N : ℤ) * f (s x) := by
    have hx : x ∈ Submodule.span ℤ (S : Set X) := hS.ge trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := hN _ (Finset.mem_image_of_mem _ hx)
      exact ⟨m, by simpa [Submonoid.smul_def] using hm⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨m, hm⟩, m', hm'⟩ := hx, hy
      exact ⟨m + m', by simp [hm, hm', mul_add]⟩
    | smul a x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨a * m, by rw [Int.cast_mul, hm, map_zsmul, map_zsmul, zsmul_eq_mul, mul_left_comm]⟩
  choose g hg using hint
  let g' : Module.Dual ℤ X := (AddMonoidHom.mk' g fun x y ↦ by
    have : ((g (x + y) : ℤ) : ℚ) = (g x + g y : ℤ) := by simp [hg, mul_add]
    exact_mod_cast this).toIntLinearMap
  obtain ⟨l, hl⟩ := (LinearMap.IsPerfPair.bijective_right P.toLinearMap).2 g'
  have hl (x : X) : ((P.toLinearMap x l : ℤ) : ℚ) = (N : ℤ) * f (s x) := by
    rw [← hg]
    exact congrArg _ (LinearMap.congr_fun hl x)
  refine ⟨(N : ℤ) • (f : K →+ ℚ), l, ?_, fun x ↦ by simp [hl]⟩
  rintro rfl
  have h := hl x₀
  rw [map_zero, Int.cast_zero, zero_eq_mul] at h
  exact h.elim (fun h ↦ nonZeroDivisors.ne_zero N.2 (by exact_mod_cast h)) hf
