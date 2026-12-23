/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.TensorCat.PointedCyclicModular
import Canon.ReshetikhinTuraev.Refined

/-!
# Graded evaluations in a cyclic pointed category

In a cyclic pointed category with twists `ξ ^ (x²)` the evaluation of a framed link coloured by
parts of prescribed degrees of the Kirby colour is the sum of `ξ ^ (xᵀ A x)` over the colours `x`
of these degrees, for the linking matrix `A`.

## Main statements

* `ReshetikhinTuraev.isGradedEvaluation_cyclic_iff`: this formula, for links with any number of
  components.
* `ReshetikhinTuraev.exists_isGradedEvaluation_hopf`: with two lines of twists `1`, `i` the Hopf
  link with framings `1` and `0` has the evaluation `i` for the degrees `(1, 0)` and `1` for
  `(0, 1)`, and for the degrees `(1, 1)` the evaluation `-i`.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [HasFiniteBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} {N : ℕ}
  [NeZero N] {V : ZMod N → C} {ξ : ℂ}

open Classical in
/-- **The evaluation by parts of the Kirby colour in a cyclic pointed category**: a number is the
evaluation of a framed link, its `i`th component coloured by the part of degree `d i`, if and only
if it is the sum over the colours `x` of these degrees of `ξ ^ (xᵀ A x)`, `A` being the linking
matrix with the framings on the diagonal. -/
theorem isGradedEvaluation_cyclic_iff (hP : IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar ℂ θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) {G : Type*} (deg : SimpleClass C → G)
    (degV : ZMod N → G) (hdeg : ∀ a x, Nonempty (a.out ≅ V x) → deg a = degV x) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → G) (F : ℂ) :
    IsGradedEvaluation ℂ θ deg L d F ↔
      F = ∑ x : Fin m → ZMod N, if ∀ i, degV (x i) = d i then
        ξ ^ (∑ i, ∑ j, ((x i).val : ℤ) * L.toLink.linkingMatrix L.framing i j * (x j).val)
        else 0 := by
  have hsimple : ∀ a : SimpleClass C, Simple a.out := SimpleClass.simple_out
  choose σ hσ hσu using fun a : SimpleClass C => hu a.out (hsimple a)
  have hbij : Function.Bijective σ := by
    refine ⟨fun a b h => SimpleClass.eq_of_nonempty_out_iso ?_, fun x => ?_⟩
    · exact ⟨(hσ a).some ≪≫ eqToIso (by rw [h]) ≪≫ (hσ b).some.symm⟩
    · obtain ⟨a, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out (V x) (hs x)
      exact ⟨a, (hσu a x ⟨e.symm⟩).symm⟩
  let Φ : SimpleClass C ≃ ZMod N := Equiv.ofBijective σ hbij
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
      {d' : Component w → G} [Fintype (SimpleClass C)]
      [HasBiproduct fun a : SimpleClass C => a.out],
      Braid.IsFramedClosure w L e → (∀ i, d' (e i) = d i) →
      braidClosureValue.gradedKirbySum ℂ θ (fun a : SimpleClass C => a.out) deg w d' =
        ∑ x : Fin m → ZMod N, if ∀ i, degV (x i) = d i then
          ξ ^ (∑ i, ∑ j, ((x i).val : ℤ) * L.toLink.linkingMatrix L.framing i j * (x j).val)
          else 0 := by
    intro n w e d' _ _ he hd'
    let E := Equiv.ofBijective e he.bijective
    unfold braidClosureValue.gradedKirbySum
    refine Fintype.sum_equiv (Equiv.arrowCongr E.symm Φ) _ _ fun col => ?_
    have hx : ∀ i, (Equiv.arrowCongr E.symm Φ col) i = σ (col (e i)) := fun i => rfl
    have hT : braidClosureValue.colouredTrace θ (fun a : SimpleClass C => a.out) w col =
        braidClosureValue.colouredTrace θ V w (Φ ∘ col) := by
      rw [colouredTrace_eq_cutTrace, colouredTrace_eq_cutTrace,
        cutTrace_congr_retract θ w (fun c => (col c).out) _ _
          (fun c => biproduct.ι_π_self _ _)
          (fun c => (hσ (col c)).some.hom ≫ biproduct.ι V (Φ (col c)))
          (fun c => biproduct.π V (Φ (col c)) ≫ (hσ (col c)).some.inv) fun c => by simp [Φ]]
      exact congrArg _ (funext fun c => by simp [Φ])
    refine if_congr ?_ ?_ rfl
    · rw [E.surjective.forall]
      refine forall_congr' fun i => ?_
      rw [hx, ← hdeg (col (e i)) (σ (col (e i))) (hσ _), ← hd' i]
      rfl
    · rw [Finset.prod_eq_one fun c _ => hd _ (hsimple _), one_mul,
        hT, endScalar_colouredTrace_of_cyclic hP hd hs hu hadd htw h₁ h₂ w (Φ ∘ col)]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, he.linkingMatrix_apply, hx]
      rw [← E.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← E.sum_comp]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  constructor
  · rintro ⟨n, w, e, d', he, hd', _, _, rfl⟩
    exact key he hd'
  · intro hF
    obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
    let _ : Fintype (SimpleClass C) := Fintype.ofEquiv _ Φ.symm
    let E := Equiv.ofBijective e he.bijective
    exact ⟨n, w, e, fun c => d (E.symm c), he, fun i => congrArg d (E.symm_apply_apply i),
      inferInstance, inferInstance, hF.trans (key he fun i => congrArg d (E.symm_apply_apply i)).symm⟩

/-- **The Hopf link tells the parts apart**: in a category with two lines of twists `1` and `i`,
graded by the line, the Hopf link with framings `1` and `0` has for the degrees `(1, 0)`, `(0, 1)`
and `(1, 1)` the evaluations `i`, `1` and `-i` only. -/
theorem exists_isGradedEvaluation_hopf :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (deg : SimpleClass C → ZMod 2), IsPremodular ℂ θ ∧
      ∀ (d : Fin 2 → ZMod 2) (F : ℂ),
        IsGradedEvaluation ℂ θ deg
          (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere,
            ![1, 0]⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) d F ↔
          F = Complex.I ^ (((d 0).val : ℤ) * (d 0).val + 2 * (d 0).val * (d 1).val) := by
  have hI₁ : Complex.I ^ (2 * 2) = 1 := Complex.I_pow_four
  obtain ⟨C, _, _, _, _, _, _, _, θ, V, hP, hd, hs, hu, hadd, htw⟩ := exists_cyclic hI₁ hI₁
  choose σ hσ hσu using fun a : SimpleClass C => hu a.out (SimpleClass.simple_out a)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, θ, σ, hP, fun d F => ?_⟩
  rw [isGradedEvaluation_cyclic_iff hP (fun S h => (hd S h).2) hs hu hadd htw hI₁ hI₁ σ id
    (fun a x h => (hσu a x h).symm) _ d F, Finset.sum_eq_single d]
  · simp only [id_eq, implies_true, if_true]
    refine Eq.to_iff (congrArg (F = ·) (congrArg (Complex.I ^ ·) ?_))
    have hA : ∀ a b : Fin 2, (Braid.ClosedBraid.closedBraid _ id
        Braid.existsUnique_sameCycle_sq).toSphere.linkingMatrix ![1, 0] a b =
          if a = b then ![1, 0] a else 1 := fun a b => by
      change (if a = b then _ else _) = _
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab]
      · rw [if_neg hab, if_neg hab]
        have := (Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq).linkingMatrix_apply a b
        rw [Braid.linkingMatrix_sq, if_neg hab] at this
        simpa [Knot.Link.linkingMatrix, hab] using this
    simp only [Fin.sum_univ_two, hA]
    simp
    ring
  · exact fun x _ hx => if_neg fun h => hx (funext h)
  · exact fun h => absurd (Finset.mem_univ d) h

end ReshetikhinTuraev
