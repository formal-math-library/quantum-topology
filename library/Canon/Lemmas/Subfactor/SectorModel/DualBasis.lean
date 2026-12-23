import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual family of the basis of the algebraic model of a subfactor

Let `ι : N₀ → R₀` be an inclusion of complex star-algebras with levels `Nl n` and `Rl n`, the
latter finite-dimensional, `τ` a faithful trace of `R₀` and `e : R₀ → N₀` an expectation that
preserves it and the late levels. If `q` is a finite family with coordinates `coord`, so that
`x = ∑ j, q j * ι (coord j x)` with coordinates linear over `N₀` on the right and preserving the
late levels, then the coordinates are given by a dual family `p` of `R₀`:
`coord j x = e (star (p j) * x)`. This applies to the data `Subfactor.SectorPreModel` that a
fusion category supplies for its algebraic model, once its expectation is known to preserve the
trace (`Subfactor.SectorPreModel.exists_dual_family`).

## Main results

* `Subfactor.exists_forall_trace_mul_eq`: duality on a finite-dimensional star-subalgebra with a
  faithful trace.
* `Subfactor.exists_dual_family`: the dual family.
-/

namespace Subfactor

variable {N₀ R₀ : Type*} [Ring N₀] [StarRing N₀] [Algebra ℂ N₀] [StarModule ℂ N₀] [Ring R₀]
  [StarRing R₀] [Algebra ℂ R₀] [StarModule ℂ R₀] {τ : R₀ →ₗ[ℂ] ℂ}

/-- Duality on a finite-dimensional star-subalgebra `V` for a faithful trace `τ`: every linear
functional of `V` is `x ↦ τ (y * x)` for some `y` in `V`. -/
theorem exists_forall_trace_mul_eq (hcomm : ∀ x y, τ (x * y) = τ (y * x))
    (hfaith : ∀ x, τ (star x * x) = 0 → x = 0) (V : StarSubalgebra ℂ R₀)
    [FiniteDimensional ℂ V] (φ : Module.Dual ℂ V) : ∃ y : V, ∀ x : V, τ ((y : R₀) * x) = φ x := by
  let f : V →ₗ[ℂ] Module.Dual ℂ V :=
    LinearMap.mk₂ ℂ (fun y x : V => τ ((y : R₀) * x))
      (fun y y' x => by simp only [AddMemClass.coe_add, map_add, add_mul])
      (fun r y x => by simp only [SetLike.val_smul, map_smul, smul_mul_assoc])
      (fun y x x' => by simp only [AddMemClass.coe_add, map_add, mul_add])
      (fun r y x => by simp only [SetLike.val_smul, map_smul, mul_smul_comm])
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h : τ ((y : R₀) * (star y : V)) = 0 := LinearMap.congr_fun hy (star y)
    rw [StarMemClass.coe_star, hcomm] at h
    exact Subtype.ext (hfaith _ h)
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hf
  obtain ⟨y, hy⟩ := hs φ
  exact ⟨y, fun x => LinearMap.congr_fun hy x⟩

/-- **The dual family.** Let `τ` be a faithful trace of `R₀`, let the levels `Rl n` of `R₀` be
finite-dimensional, increasing and exhaustive and contain the images of the levels `Nl n` of `N₀`,
and let `e : R₀ → N₀` be linear over `N₀` on the right, preserve the trace and carry `Rl n` into
`Nl n` for large `n`. If every `x` is `∑ j, q j * ι (coord j x)` for coordinates that are linear
over `N₀` on the right and carry `Rl n` into `Nl n` for large `n`, there is a family `p` of `R₀`
with `e (star (p j) * x) = coord j x`: at a late level, `star (p j)` represents the functional
`x ↦ τ (ι (coord j x))` of the level. -/
theorem exists_dual_family {ι : N₀ →⋆ₐ[ℂ] R₀} (hι : Function.Injective ι)
    (hcomm : ∀ x y, τ (x * y) = τ (y * x)) (hfaith : ∀ x, τ (star x * x) = 0 → x = 0)
    {Nl : ℕ → StarSubalgebra ℂ N₀} {Rl : ℕ → StarSubalgebra ℂ R₀} (hmono : Monotone Rl)
    (hex : ∀ x, ∃ n, x ∈ Rl n) (hfin : ∀ n, FiniteDimensional ℂ (Rl n))
    (hmem : ∀ n, ∀ x ∈ Nl n, ι x ∈ Rl n) {e : R₀ →ₗ[ℂ] N₀}
    (e_mul : ∀ x b, e (x * ι b) = e x * b)
    (e_level : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Rl n, e x ∈ Nl n)
    (hτe : ∀ x b, τ (ι (e x) * ι b) = τ (x * ι b)) {J : Type*} [Fintype J] {q : J → R₀}
    {coord : J → R₀ →ₗ[ℂ] N₀} (coord_mul : ∀ j x b, coord j (x * ι b) = coord j x * b)
    (coord_level : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Rl n, ∀ j, coord j x ∈ Nl n)
    (hexp : ∀ x, ∑ j, q j * ι (coord j x) = x) :
    ∃ p : J → R₀, ∀ j x, e (star (p j) * x) = coord j x := by
  obtain ⟨n₁, hn₁⟩ := e_level
  obtain ⟨n₂, hn₂⟩ := coord_level
  choose m hm using fun k => hex (q k)
  set n := max n₁ (max n₂ (Finset.univ.sup m))
  have hq : ∀ k, q k ∈ Rl n := fun k =>
    hmono ((Finset.le_sup (Finset.mem_univ k)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (hm k)
  have hp : ∀ j, ∃ y : Rl n, ∀ x : Rl n, τ ((y : R₀) * x) = τ (ι (coord j x)) := fun j =>
    exists_forall_trace_mul_eq hcomm hfaith (Rl n)
      ((τ ∘ₗ ι.toAlgHom.toLinearMap ∘ₗ coord j) ∘ₗ (Rl n).subtype.toAlgHom.toLinearMap)
  choose y hy using hp
  refine ⟨fun j => star (y j : R₀), fun j x => ?_⟩
  have hlev : ∀ j, ∀ x ∈ Rl n, e ((y j : R₀) * x) = coord j x := by
    intro j x hx
    have hd : e ((y j : R₀) * x) - coord j x ∈ Nl n :=
      sub_mem (hn₁ n (le_max_left _ _) _ (mul_mem (y j).2 hx))
        (hn₂ n ((le_max_left _ _).trans (le_max_right _ _)) x hx j)
    have h0 : ∀ b ∈ Nl n, τ (ι (e ((y j : R₀) * x) - coord j x) * ι b) = 0 := by
      intro b hb
      rw [map_sub, sub_mul, map_sub, hτe, ← map_mul ι, ← coord_mul, mul_assoc]
      exact sub_eq_zero.mpr (hy j ⟨x * ι b, mul_mem hx (hmem n b hb)⟩)
    have h1 := h0 _ (star_mem hd)
    rw [map_star, hcomm] at h1
    exact sub_eq_zero.mp (hι ((hfaith _ h1).trans (map_zero ι).symm))
  rw [star_star]
  calc e ((y j : R₀) * x) = e (∑ k, (y j : R₀) * q k * ι (coord k x)) := by
        conv_lhs => rw [← hexp x, Finset.mul_sum]
        simp only [mul_assoc]
    _ = ∑ k, coord j (q k) * coord k x := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [e_mul, hlev j _ (hq k)]
    _ = coord j (∑ k, q k * ι (coord k x)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => (coord_mul j _ _).symm
    _ = coord j x := by rw [hexp]

end Subfactor
