/-
Tensor products at generic shifts and their images under the functor.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet

/-!
# Tensor products at generic shifts

For almost every shift the tensor product of two non-congruent modules exists, is non-congruent,
and its image under the functor is the tensor product of the images.

## Main results

* `QuantumGroup.GTL.eventually_isNonCongruent_isDrinfeldTensor`
* `QuantumGroup.GTL.eventually_exists_gammaTensor`
-/

noncomputable section

open CategoryTheory Filter Topology TensorProduct Finset
open scoped ModuleCat Matrix.Norms.Operator

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}

section Poles

variable (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- For almost every shift the poles of the tensor product are non-congruent node by node. -/
theorem eventually_isNonCongruent_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∀ᶠ s in codiscrete ℂ, ∀ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C ħ s e → ∀ i, Complex.IsNonCongruent (xiPoles C ħ U i) := by
  obtain ⟨P, Q, K, hVb, hWb, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  filter_upwards [eventually_isGenericShift P Q,
    eventually_all.2 fun i => eventually_isNonCongruent_union (P i) (Q i)
      (isNonCongruent_mono (hV i) (hP i)) (isNonCongruent_mono (hW i) (hQ i))] with s hs
          hnc U e he i
  exact isNonCongruent_mono (hnc i) (xiPoles_subset_of_isDrinfeldTensor hħ hVb hWb hs he i)

/-- For almost every shift the poles of all nodes of the tensor product are non-congruent. -/
theorem eventually_isNonCongruent_iUnion_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : Complex.IsNonCongruent (⋃ i, xiPoles C ħ V i))
    (hW : Complex.IsNonCongruent (⋃ i, xiPoles C ħ W i)) :
    ∀ᶠ s in codiscrete ℂ, ∀ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C ħ s e → Complex.IsNonCongruent (⋃ i, xiPoles C ħ U i) := by
  classical
  obtain ⟨P, Q, K, hVb, hWb, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  have hsub : ∀ {X : I → Set ℂ} {S : I → Finset ℂ}, (∀ i, (S i : Set ℂ) ⊆ X i) →
      ((univ.biUnion S : Finset ℂ) : Set ℂ) ⊆ ⋃ i, X i := fun h x hx => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, h i hi⟩
  filter_upwards [eventually_isGenericShift P Q,
    eventually_isNonCongruent_union (univ.biUnion P) (univ.biUnion Q)
      (isNonCongruent_mono hV (hsub hP)) (isNonCongruent_mono hW (hsub hQ))] with s hs hnc U e he
  refine isNonCongruent_mono hnc (Set.iUnion_subset fun i =>
    (xiPoles_subset_of_isDrinfeldTensor hħ hVb hWb hs he i).trans ?_)
  exact mod_cast union_subset_union
    (image_subset_image (subset_biUnion_of_mem P (mem_univ i)))
    (subset_biUnion_of_mem Q (mem_univ i))

/-- For almost every shift the tensor product exists. -/
theorem eventually_exists_isDrinfeldTensor (hħ : ħ ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, ∃ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C ħ s e := by
  obtain ⟨P, Q, K, hVb, hWb, -, -⟩ := exists_isPoleBound_pair hħ V W
  filter_upwards [eventually_isGenericShift P Q,
    eventually_disjoint_poleSet (C := C) (ħ := ħ) (V := V) (W := W)] with s hs hd
  exact exists_isDrinfeldTensor hħ hVb hWb hs hd

variable {q : ℂˣ} {c : Bool → I → ℂ} {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **For almost every shift the functor takes the tensor product to the tensor product of the
images**, up to an isomorphism. -/
theorem eventually_exists_gammaTensor [DecidableEq I] (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∀ᶠ s in codiscrete ℂ, ∀ (GV GW : ModuleCat.{v} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV)
      (gW : W ≃ₗ[ℂ] GW),
      IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
      ∃ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U)
        (GU : ModuleCat.{v} (QuantumAffine C q)) (gU : U ≃ₗ[ℂ] GU) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] GU),
        IsDrinfeldTensor C ħ s e ∧ IsGTLAction (q := q) C ħ c gU ∧
          QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t := by
  have hħ0 := ne_zero_of_irrational hħ
  obtain ⟨P, K, -, -, hsh⟩ :=
    exists_eventually_isTensorShift (l := l) (c := cT) hω V W hV hW
  obtain ⟨GV₀, gV₀, hgV₀⟩ := exists_isGTLAction (q := q) hq hħ hc V hV
  obtain ⟨GW₀, gW₀, hgW₀⟩ := exists_isGTLAction (q := q) hq hħ hc W hW
  filter_upwards [hsh, eventually_exists_isDrinfeldTensor V W hħ0,
    eventually_isNonCongruent_isDrinfeldTensor V W hħ0 hV hW,
    eventually_disjoint_loopPoleSet hgV₀ hgW₀]
    with s hs ⟨U, e, he⟩ hnc hd GV GW gV gW hgV hgW
  have : FiniteDimensional ℂ U := Module.Finite.equiv e
  obtain ⟨GU, gU, hgU⟩ := exists_isGTLAction hq hħ hc U (hnc U e he)
  obtain ⟨t, ht, -⟩ := hs.exists_isDrinfeldTensor_gamma hħ hq hc hcT
    (mul_ne_zero (Nat.cast_ne_zero.2 hcT.1.ne') hħ0) hω he hgV hgW hgU (hd GV GW gV gW hgV hgW)
  exact ⟨U, e, GU, gU, t, he, hgU, ht⟩

end Poles

end QuantumGroup.GTL

end
