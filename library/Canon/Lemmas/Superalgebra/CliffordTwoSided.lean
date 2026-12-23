/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Superalgebra.CliffordCentralSimple

/-!
# A Clifford algebra as a module from both sides

Let `Q'` be a quadratic form that is the difference of the pullbacks of a form `Q` by two linear
maps `f` and `g`.  Then the Clifford algebra of `Q'` acts on that of `Q`: a vector `v` acts by
multiplication with `f v` from the left and, after the grade involution, with `g v` from the right.

## Main definitions

* `CliffordAlgebra.twoSided`: this action.

## Main results

* `CliffordAlgebra.injective_twoSided`: the action is faithful if the Clifford algebra of `Q'` is a
  central simple superalgebra.
-/

noncomputable section

namespace CliffordAlgebra

variable {K : Type*} {M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] {Q : QuadraticForm K M} {Q' : QuadraticForm K M'} {f g : M' →ₗ[K] M}

/-- The action of a vector `v` on the Clifford algebra of `Q` by `f v` from the left and by `g v`
from the right. -/
def twoSidedVector (Q : QuadraticForm K M) (f g : M' →ₗ[K] M) :
    M' →ₗ[K] Module.End K (CliffordAlgebra Q) :=
  LinearMap.mk₂ K (fun v w => ι Q (f v) * w + involute w * ι Q (g v))
    (fun v v' w => by simp only [map_add, add_mul, mul_add]; abel)
    (fun c v w => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun v w w' => by simp only [map_add, add_mul, mul_add]; abel)
    (fun c v w => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])

theorem twoSidedVector_apply (v : M') (w : CliffordAlgebra Q) :
    twoSidedVector Q f g v w = ι Q (f v) * w + involute w * ι Q (g v) :=
  rfl

/-- **The two-sided action** of the Clifford algebra of a form `Q'` on that of `Q`, if `Q'` is the
difference of the pullbacks of `Q` by `f` and `g`. -/
def twoSided (h : ∀ v, Q' v = Q (f v) - Q (g v)) :
    CliffordAlgebra Q' →ₐ[K] Module.End K (CliffordAlgebra Q) :=
  lift Q' ⟨twoSidedVector Q f g, fun v => LinearMap.ext fun w => by
    have h₁ : ι Q (f v) * (ι Q (f v) * w) = Q (f v) • w := by
      rw [← mul_assoc, ι_sq_scalar, Algebra.smul_def]
    have h₂ : w * ι Q (g v) * ι Q (g v) = Q (g v) • w := by
      rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, Algebra.smul_def]
    simp only [Module.End.mul_apply, twoSidedVector_apply, map_add, map_mul, involute_ι,
      involute_involute, Module.algebraMap_end_apply, h v, sub_smul, h₁,
      mul_neg, neg_mul, h₂, mul_assoc (ι Q (f v))]
    abel⟩

theorem twoSided_ι (h : ∀ v, Q' v = Q (f v) - Q (g v)) (v : M') (w : CliffordAlgebra Q) :
    twoSided h (ι Q' v) w = ι Q (f v) * w + involute w * ι Q (g v) := by
  rw [twoSided, lift_ι_apply]
  rfl

/-- The action is graded. -/
theorem involute_twoSided (h : ∀ v, Q' v = Q (f v) - Q (g v)) (a : CliffordAlgebra Q')
    (w : CliffordAlgebra Q) :
    involute (twoSided h a w) = twoSided h (involute a) (involute w) := by
  induction a using CliffordAlgebra.induction generalizing w with
  | algebraMap r => simp
  | ι v => simp [twoSided_ι, add_comm]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, map_mul]; rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Even elements preserve the grade involution, odd ones change its sign. -/
theorem involute_twoSided_of_mem (h : ∀ v, Q' v = Q (f v) - Q (g v)) {i : ZMod 2}
    {a : CliffordAlgebra Q'} (ha : a ∈ evenOdd Q' i) (w : CliffordAlgebra Q) :
    involute (twoSided h a w) = (-1 : K) ^ i.val • twoSided h a (involute w) := by
  rw [involute_twoSided]
  obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  · rw [involute_eq_of_mem_even ha, ZMod.val_zero, pow_zero, one_smul]
  · rw [involute_eq_of_mem_odd ha, map_neg, LinearMap.neg_apply, ZMod.val_one, pow_one,
      neg_one_smul]

end CliffordAlgebra

namespace CliffordAlgebra

variable {K M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] {Q : QuadraticForm K M} {Q' : QuadraticForm K M'}

/-- The maps of Clifford algebras preserve the grade involution. -/
theorem map_involute (g : Q →qᵢ Q') (a : CliffordAlgebra Q) :
    map g (involute a) = involute (map g a) :=
  DFunLike.congr_fun (hom_ext (f := (map g).comp involute) (g := involute.comp (map g))
    (LinearMap.ext fun v => by simp)) a

/-- The maps of Clifford algebras are compatible with multiplication by vectors from both sides. -/
theorem map_ι_mul_add (g : Q →qᵢ Q') (v v' : M) (a : CliffordAlgebra Q) :
    map g (ι Q v * a + involute a * ι Q v') =
      ι Q' (g v) * map g a + involute (map g a) * ι Q' (g v') := by
  rw [map_add, map_mul, map_mul, map_involute, map_apply_ι, map_apply_ι]

end CliffordAlgebra

namespace CliffordAlgebra

variable {K M M' : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] {Q : QuadraticForm K M} {Q' : QuadraticForm K M'} {f g : M' →ₗ[K] M}

/-- **The action is faithful** if the Clifford algebra of `Q'` is a central simple superalgebra. -/
theorem injective_twoSided (h2 : (2 : K) ≠ 0) (h : ∀ v, Q' v = Q (f v) - Q (g v))
    (hQ' : BrauerWall.IsCentralSimple (evenOdd Q')) [Nontrivial (CliffordAlgebra Q)] :
    Function.Injective (twoSided h) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hinv : ∀ a ∈ RingHom.ker (twoSided h), involute a ∈ RingHom.ker (twoSided h) := by
    intro a ha
    refine LinearMap.ext fun w => ?_
    have e := involute_twoSided h a (involute w)
    rw [involute_involute, (RingHom.mem_ker).1 ha] at e
    rw [← e]
    simp
  refine (RingHom.injective_iff_ker_eq_bot _).2
    ((hQ'.2.2.1 _ inferInstance fun i x hx => ?_).resolve_right fun ht => ?_)
  · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((evenOdd_isCompl Q').sup_eq_top ▸ Submodule.mem_top (x := x))
    have h₁ := hinv _ hx
    rw [map_add, involute_eq_of_mem_even ha, involute_eq_of_mem_odd hc] at h₁
    have ha' : a ∈ RingHom.ker (twoSided h) := by
      have := Ideal.mul_mem_left _ (algebraMap K _ (⅟2)) (Ideal.add_mem _ hx h₁)
      rwa [show a + c + (a + -c) = algebraMap K _ 2 * a by
        rw [map_ofNat, two_mul]; abel, ← mul_assoc, ← map_mul, invOf_mul_self, map_one,
        one_mul] at this
    have hc' : c ∈ RingHom.ker (twoSided h) := by
      simpa using Ideal.sub_mem _ hx ha'
    rw [DirectSum.decompose_add, DirectSum.decompose_of_mem _ ha, DirectSum.decompose_of_mem _ hc,
      DirectSum.add_apply]
    obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
    · rwa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]
    · rwa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add]
  · have h1 : (1 : CliffordAlgebra Q') ∈ RingHom.ker (twoSided h) := ht ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero (congrArg (fun T : Module.End K (CliffordAlgebra Q) => T 1) h1)

end CliffordAlgebra

end
