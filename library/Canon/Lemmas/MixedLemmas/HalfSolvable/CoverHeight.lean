/-
Heights on an infinite cyclic covering of a space with infinite cyclic first homology.
-/
import Canon.Lemmas.Covering.CircleFibreProductConverse
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Topology.InfiniteCyclicCovering

/-!
# Heights on an infinite cyclic covering

Let `W` be a compact space with infinite cyclic first homology.  On an infinite cyclic covering of
`W` there is a height, which the generating covering transformation raises by one, and every map of
`W` to the circle has a continuous logarithm, which it raises by a fixed number of turns.

## Main results

* `MixedLemmas.HalfSolvable.exists_coverHeight`
-/

open Bruschlinsky CategoryTheory SingularHomology

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- A homomorphism of an infinite cyclic group vanishes where a nonzero one does. -/
theorem addMonoidHom_apply_eq_zero {A : Type*} [AddCommGroup A] (e : A ≃+ ℤ) {f g : A →+ ℤ}
    (hf : f ≠ 0) {x : A} (hx : f x = 0) : g x = 0 := by
  have h : ∀ (k : A →+ ℤ) y, k y = e y * k (e.symm 1) := fun k y => by
    rw [← smul_eq_mul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one, e.symm_apply_apply]
  have h1 : f (e.symm 1) ≠ 0 := fun h0 => hf (AddMonoidHom.ext fun y => by
    rw [h, h0, mul_zero, AddMonoidHom.zero_apply])
  rw [h, (mul_eq_zero.1 ((h f x).symm.trans hx)).resolve_right h1, zero_mul]

/-- The powers of a transformation that adds a number to a function. -/
theorem apply_zpow_eq_add {E : Type*} [TopologicalSpace E] {t : E ≃ₜ E} {g : E → ℝ} {c : ℝ}
    (hg : ∀ x, g (t x) = g x + c) (n : ℤ) (x : E) : g ((t ^ n) x) = g x + n * c := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, hg]
    push_cast
    ring
  | pred k ih =>
    have h := hg (t⁻¹ x)
    rw [← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply] at h
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, h]
    push_cast
    ring

/-- **Heights on an infinite cyclic covering.**  The generating transformation `t` raises `u` by
one, and `h` is a logarithm of the given map to the circle. -/
theorem exists_coverHeight {E W : Type} [TopologicalSpace E] [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [PathConnectedSpace W] [LocallyPathConnectedSpace W] (e : integralH1 W ≃+ ℤ)
    {p : E → W} {t : E ≃ₜ E} (hp : IsInfiniteCyclicCovering p t) (F : C(W, Circle)) :
    ∃ (u h : C(E, ℝ)) (d : ℤ), (∀ (n : ℤ) x, u ((t ^ n) x) = u x + n * 1) ∧
      (∀ x, F (p x) = Circle.exp (h x)) ∧
      ∀ (n : ℤ) x, h ((t ^ n) x) = h x + n * (d * (2 * Real.pi)) := by
  obtain ⟨hc, hs, hconn, hfib, hfree⟩ := hp
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  have := hc.isLocalHomeomorph.locallyPathConnectedSpace
  have hpt : ∀ x, p (t x) = p x := fun x => ((hfib x (t x)).2 ⟨1, by rw [zpow_one]⟩).symm
  obtain ⟨φ, Ψ, hΨ, hΨt⟩ := hc.exists_pullback_homeomorph hs hfib fun n hn =>
    hfree n x₀ (by rw [hn, Homeomorph.one_apply])
  let u : C(E, ℝ) := ⟨fun x => (Ψ x).1.2, by fun_prop⟩
  have hu : ∀ x, u (t x) = u x + 1 := fun x => by
    show (Ψ (t x)).1.2 = (Ψ x).1.2 + 1
    rw [hΨt, AddCircle.pullbackShift_apply]
  let G : C(W, Circle) := ⟨fun w => AddCircle.toCircle (φ w), by fun_prop⟩
  let q : C(E, W) := ⟨p, hc.continuous⟩
  have hG : ∀ x, G (p x) = Circle.exp (2 * Real.pi * u x) := fun x => by
    show AddCircle.toCircle (φ (p x)) = _
    rw [← hΨ, show φ (Ψ x).fst = (u x : AddCircle (1 : ℝ)) from (Ψ x).2,
      AddCircle.toCircle_apply_mk, div_one]
  -- the winding numbers given by the height are not all zero
  have hG0 : loopDegreeAb (p x₀) G ≠ 0 := fun h0 => by
    obtain ⟨g, hg⟩ := isNull_of_loopDegree_eq_one (p x₀) (u := G) (MonoidHom.ext fun γ =>
      Multiplicative.toAdd.injective (DFunLike.congr_fun h0 (Additive.ofMul (Abelianization.of γ))))
    obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun x => 2 * Real.pi * u x)
      (G := fun x => g (p x)) (by fun_prop) (g.continuous.comp hc.continuous)
      fun x => (hG x).symm.trans (hg _)
    have h1 := hk (t x₀)
    simp only [hu, hpt, mul_add, hk x₀] at h1
    linarith [Real.pi_pos]
  -- so the map to the circle has a logarithm on the covering
  obtain ⟨h, hh⟩ : IsNull (F.comp q) := by
    refine isNull_of_loopDegree_eq_one x₀ (MonoidHom.ext fun γ =>
      Multiplicative.toAdd.injective ?_)
    have key : ∀ u : C(W, Circle), loopDegreeAb (p x₀) u (Additive.ofMul (Abelianization.of
        (FundamentalGroup.map q x₀ γ))) = Multiplicative.toAdd (loopDegree x₀ (u.comp q) γ) :=
      fun u => by
        rw [loopDegree_apply, FundamentalGroup.map_comp_apply]
        rfl
    refine (key F).symm.trans (addMonoidHom_apply_eq_zero
      ((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (p x₀)).trans e) hG0 ((key G).trans ?_))
    rw [loopDegree_eq_one_of_isNull x₀ ⟨(2 * Real.pi) • u, fun x => hG x⟩]
    rfl
  obtain ⟨d, hd⟩ := Circle.exists_int_of_exp_eq (F := fun x => h (t x)) (G := h) (by fun_prop)
    (by fun_prop) fun x => by rw [← hh, ← hh, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      show q (t x) = q x from hpt x]
  exact ⟨u, h, d, apply_zpow_eq_add hu, hh, apply_zpow_eq_add hd⟩

end MixedLemmas.HalfSolvable
