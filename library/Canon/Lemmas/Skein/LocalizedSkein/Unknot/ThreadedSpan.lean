/-
Modules over an algebra with a threaded family: the span of the powers of one threaded element.
-/
import Canon.Lemmas.Skein.TorusAlgebraUnique

/-!
# Threaded families acting on a module

Let `t : ℤ × ℤ → K` be a threaded family in an algebra `K` acting on a module `N`, and let `v` be
a vector of `N` on which `t (0, 1)` acts by a scalar and `t (1, 1)` by a multiple of `t (1, 0)`.
Then every `t w` sends `v` into the span of the vectors `t (1, 0) ^ j • v`. This is the algebra
behind the computation of the skein module of a solid torus from the skein algebra of its
boundary: there `v` is the empty link, `(0, 1)` bounds a disc and `(1, 1)` is isotopic to `(1, 0)`.

## Main results

* `Skein.TorusProductToSum.IsThreadedFamily.apply_apply`: the product-to-sum formula applied to a
  vector.
* `Skein.TorusProductToSum.IsThreadedFamily.apply_mem_span_pow`: the statement above.
-/

namespace Skein
namespace TorusProductToSum

variable {R K N : Type*} [CommRing R] [Ring K] [Algebra R K] [AddCommGroup N] [Module R N]

/-- Induction on the integers along a two-term recurrence that can be run in both directions. -/
theorem int_induction_two {P : ℤ → Prop} (h0 : P 0) (h1 : P 1)
    (up : ∀ n, P (n - 1) → P n → P (n + 1)) (down : ∀ n, P (n + 1) → P n → P (n - 1)) (n : ℤ) :
    P n := by
  have hup : ∀ k : ℕ, P k ∧ P (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have h := up (k + 1) (by simpa using ih.1) ih.2
      simpa using h
  have hdown : ∀ k : ℕ, P (-k) ∧ P (-k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      have h := down (-k) ih.2 ih.1
      refine ⟨?_, ?_⟩
      · convert h using 1
        push_cast
        ring
      · convert ih.1 using 1
        push_cast
        ring
  rcases le_total 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (hup k).1
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat h
    exact (hdown k).1

/-- Either term of `p = z ^ d • x + z ^ (-d) • y` is recovered from `p` and the other one. -/
theorem eq_of_eq_zp_smul_add {z : Rˣ} {d : ℤ} {x y p : N}
    (h : p = zp z d • x + zp z (-d) • y) :
    x = zp z (-d) • (p - zp z (-d) • y) ∧ y = zp z d • (p - zp z d • x) := by
  subst h
  constructor
  · rw [add_sub_cancel_right, smul_smul, zp_mul, neg_add_cancel, zp_zero, one_smul]
  · rw [add_sub_cancel_left, smul_smul, zp_mul, add_neg_cancel, zp_zero, one_smul]

/-- The product-to-sum formula of a threaded family, applied to a vector of a module. -/
theorem IsThreadedFamily.apply_apply {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    (φ : K →ₐ[R] Module.End R N) (v : N) (u w : ℤ × ℤ) :
    φ (t u) (φ (t w) v) =
      zp z (det u w) • φ (t (u + w)) v + zp z (-det u w) • φ (t (u - w)) v := by
  rw [← Module.End.mul_apply, ← map_mul, ht.2.2, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]

/-- In a module over an algebra with a threaded family, if `(0, 1)` acts on `v` by a scalar and
`(1, 1)` by a multiple of `(1, 0)`, every threaded element sends `v` into the span of the powers
of `(1, 0)` applied to `v`. -/
theorem IsThreadedFamily.apply_mem_span_pow {z : Rˣ} {t : ℤ × ℤ → K}
    (ht : IsThreadedFamily z t) (φ : K →ₐ[R] Module.End R N) (v : N) {a c : R}
    (h1 : φ (t (0, 1)) v = a • v) (h2 : φ (t (1, 1)) v = c • φ (t (1, 0)) v) (w : ℤ × ℤ) :
    φ (t w) v ∈ Submodule.span R (Set.range fun j : ℕ => (φ (t (1, 0)) ^ j) v) := by
  set μ : Module.End R N := φ (t (1, 0)) with hμ
  set W : Submodule R N := Submodule.span R (Set.range fun j : ℕ => (μ ^ j) v) with hW
  have hv : v ∈ W := Submodule.subset_span ⟨0, by simp⟩
  have hμv : μ v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hstab : ∀ x ∈ W, μ x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j + 1, by simp [pow_succ']⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact W.add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact W.smul_mem r hx
  -- the elements `(0, q)` act on `v` by scalars
  have hA : ∀ q : ℤ, ∃ b : R, φ (t (0, q)) v = b • v := by
    have key : ∀ q : ℤ, ∀ b : R, φ (t (0, q)) v = b • v →
        a • b • v = φ (t (0, q + 1)) v + φ (t (0, q - 1)) v := by
      intro q b hb
      have h := ht.apply_apply φ v (0, q) (0, 1)
      have hd : det (0, q) (0, 1) = 0 := by simp [det]
      have e1 : ((0 : ℤ), q) + (0, 1) = (0, q + 1) := by ext <;> simp
      have e2 : ((0 : ℤ), q) - (0, 1) = (0, q - 1) := by ext <;> simp
      rw [hd, neg_zero, zp_zero, one_smul, one_smul, h1, map_smul, hb, e1, e2] at h
      exact h
    refine int_induction_two ⟨2, ?_⟩ ⟨a, h1⟩ ?_ ?_
    · have h0 : ((0 : ℤ), (0 : ℤ)) = 0 := rfl
      rw [h0, ht.1, two_smul, ← one_add_one_eq_two, map_add, map_one, LinearMap.add_apply,
        Module.End.one_apply]
    · rintro q ⟨b', hb'⟩ ⟨b, hb⟩
      refine ⟨a * b - b', ?_⟩
      rw [sub_smul, mul_smul, key q b hb, hb', add_sub_cancel_right]
    · rintro q ⟨b', hb'⟩ ⟨b, hb⟩
      refine ⟨a * b - b', ?_⟩
      rw [sub_smul, mul_smul, key q b hb, hb', add_sub_cancel_left]
  -- the elements `(1, q)` send `v` to multiples of `μ v`
  have hB : ∀ q : ℤ, ∃ b : R, φ (t (1, q)) v = b • μ v := by
    have key : ∀ q : ℤ, ∀ b : R, φ (t (1, q)) v = b • μ v →
        a • b • μ v = zp z 1 • φ (t (1, q + 1)) v + zp z (-1) • φ (t (1, q - 1)) v := by
      intro q b hb
      have h := ht.apply_apply φ v (1, q) (0, 1)
      have hd : det (1, q) (0, 1) = 1 := by simp [det]
      have e1 : ((1 : ℤ), q) + (0, 1) = (1, q + 1) := by ext <;> simp
      have e2 : ((1 : ℤ), q) - (0, 1) = (1, q - 1) := by ext <;> simp
      rw [hd, h1, map_smul, hb, e1, e2] at h
      exact h
    refine int_induction_two ⟨1, (one_smul R _).symm⟩ ⟨c, h2⟩ ?_ ?_
    · rintro q ⟨b', hb'⟩ ⟨b, hb⟩
      have h := (eq_of_eq_zp_smul_add (key q b hb)).1
      rw [hb'] at h
      refine ⟨zp z (-1) * (a * b - zp z (-1) * b'), ?_⟩
      rw [h, mul_smul, sub_smul, mul_smul, mul_smul]
    · rintro q ⟨b', hb'⟩ ⟨b, hb⟩
      have h := (eq_of_eq_zp_smul_add (key q b hb)).2
      rw [hb'] at h
      refine ⟨zp z 1 * (a * b - zp z 1 * b'), ?_⟩
      rw [h, mul_smul, sub_smul, mul_smul, mul_smul]
  -- the recurrence in the first coordinate
  have hC : ∀ q p : ℤ, φ (t (p, q)) v ∈ W := by
    intro q
    have key : ∀ p : ℤ, μ (φ (t (p, q)) v) =
        zp z q • φ (t (p + 1, q)) v + zp z (-q) • φ (t (p - 1, q)) v := by
      intro p
      have h := ht.apply_apply φ v (1, 0) (p, q)
      have hd : det (1, 0) (p, q) = q := by simp [det]
      have e1 : ((1 : ℤ), (0 : ℤ)) + (p, q) = (p + 1, q) := by ext <;> simp [add_comm]
      have e2 : ((1 : ℤ), (0 : ℤ)) - (p, q) = -(p - 1, q) := by ext <;> simp
      rw [hd, e1, e2, ht.2.1] at h
      exact h
    refine int_induction_two ?_ ?_ ?_ ?_
    · obtain ⟨b, hb⟩ := hA q
      rw [hb]
      exact W.smul_mem b hv
    · obtain ⟨b, hb⟩ := hB q
      rw [hb]
      exact W.smul_mem b hμv
    · intro p hp' hp
      rw [(eq_of_eq_zp_smul_add (key p)).1]
      exact W.smul_mem _ (W.sub_mem (hstab _ hp) (W.smul_mem _ hp'))
    · intro p hp' hp
      rw [(eq_of_eq_zp_smul_add (key p)).2]
      exact W.smul_mem _ (W.sub_mem (hstab _ hp) (W.smul_mem _ hp'))
  exact hC w.2 w.1

end TorusProductToSum
end Skein
