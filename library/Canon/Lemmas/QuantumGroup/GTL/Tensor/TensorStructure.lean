/-
The twists form a meromorphic tensor structure.
-/
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GenericShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Hexagon
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPairMap
import Canon.Lemmas.QuantumGroup.Yangian.MeromorphicTensorClauses
import Canon.QuantumGroup.Yangian.MeromorphicTensor

/-!
# The meromorphic tensor structure given by the twist

`twistStructure C ħ l c σ` is the family of the twists of sign `σ`.  It is a meromorphic tensor
structure on the functor for every class of finite-dimensional modules with non-congruent poles,
and the tensor products of the images exist for almost every shift.

## Main results

* `QuantumGroup.GTL.isMeromorphicTensorStructureOn_twistStructure`,
  `QuantumGroup.GTL.isMeromorphicTensorStructure_twistStructure`
* `QuantumGroup.GTL.eventually_exists_loopTensor`
-/

noncomputable section

open CategoryTheory Filter Topology TensorProduct Finset
open scoped ModuleCat Matrix.Norms.Operator

namespace QuantumGroup.GTL

open Yangian

universe u v

section Shift

variable {ħ : ℂ} {l : ℕ}

/-- The step avoids the nonpositive reals when `ħ` is not real. -/
theorem stepShift_ne_of_im (hl : 0 < l) (hħ : ħ.im ≠ 0) (σ : Bool) (t : ℝ) :
    stepShift ħ l σ ≠ t := fun e => by
  have := congrArg Complex.im e
  cases σ <;> simp [stepShift, sgn, hl.ne', hħ] at this

/-- Some step avoids the nonpositive reals when `ħ` is not zero. -/
theorem stepShift_ne_of_ne_zero (hl : 0 < l) (hħ : ħ ≠ 0) (t : ℝ) (ht : t ≤ 0) :
    stepShift ħ l (decide (0 < ħ.re)) ≠ t := by
  by_cases him : ħ.im = 0
  · intro e
    have hre : ħ.re ≠ 0 := fun h => hħ (Complex.ext h him)
    have := congrArg Complex.re e
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    by_cases h : 0 < ħ.re
    · simp [stepShift, sgn, h] at this
      nlinarith [mul_pos hl' h]
    · simp [stepShift, sgn, h] at this
      nlinarith [mul_pos hl' (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hre))]
  · exact stepShift_ne_of_im hl him _ t

end Shift

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}

section Poles

variable (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {q : ℂˣ} {c : Bool → I → ℂ} {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **For almost every shift the tensor product of the loop modules exists.** -/
theorem eventually_exists_loopTensor [DecidableEq I] (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∀ᶠ s in codiscrete ℂ, ∀ (GV GW : ModuleCat.{v} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV)
      (gW : W ≃ₗ[ℂ] GW),
      IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
      ∃ (T : ModuleCat.{v} (QuantumAffine C q)) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
        QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t := by
  filter_upwards [eventually_exists_gammaTensor V W hħ hq hc hcT hω hV hW]
    with s hs GV GW gV gW hgV hgW
  obtain ⟨-, -, GU, -, t, -, -, ht⟩ := hs GV GW gV gW hgV hgW
  exact ⟨GU, t, ht⟩

end Poles

open Classical in
variable (C ħ) in
/-- The twists of sign `σ` of the pairs of finite-dimensional modules, and the identity on the
other pairs. -/
def twistStructure (l : ℕ) (cT : I → I → LaurentPolynomial ℤ) (σ : Bool)
    (V W : ModuleCat.{v} (Yangian C ħ)) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  if h : FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W then
    haveI := h.1
    haveI := h.2
    twistOp C ħ V W l cT σ s
  else 1

variable {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- On finite-dimensional modules it is the twist. -/
theorem twistStructure_eq (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (s : ℂ) :
    twistStructure C ħ l cT σ V W s = twistOp C ħ V W l cT σ s :=
  dif_pos ⟨‹_›, ‹_›⟩

/-- **The twist with a trivial factor is the identity.** -/
theorem twistStructure_eq_one (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (h : IsTrivialModule C ħ V ∨ IsTrivialModule C ħ W) (s : ℂ) :
    twistStructure C ħ l cT σ V W s = 1 := by
  rw [twistStructure_eq, twistOp, RepPair.twistElt_ofModules_eq_one h s]
  simp

/-- The commutative R-matrices of the Yangian agree outside a discrete set. -/
theorem eventually_eq_of_isCommutativeRMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {ħ : ℂ}
    {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
    [IsScalarTower ℂ (Yangian C ħ) W]
    {R R' : ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (h : IsCommutativeRMatrix C ħ l c σ R) (h' : IsCommutativeRMatrix C ħ l c σ R') :
    ∀ᶠ s in codiscrete ℂ, R s = R' s := by
  filter_upwards [h.tendsto_product, h'.tendsto_product] with s hs hs'
  exact LinearMap.ext fun t =>
      sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    rw [map_sub, tendsto_nhds_unique (hs φ t) (hs' φ t), sub_self])

section Structure

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {c : Bool → I → ℂ} {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **The twists are a meromorphic tensor structure on the functor.** -/
theorem isMeromorphicTensorStructureOn_twistStructure (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)))
    (hP : ∀ V, P V → FiniteDimensional ℂ V ∧ ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i)) :
    IsMeromorphicTensorStructureOn C ħ q c P (twistStructure C ħ l cT σ) :=
  ⟨hħ,
   hq,
   hc,
   fun V hV => by
    have := (hP V hV).1
    obtain ⟨G, g, hg⟩ := exists_isGTLAction hq hħ hc V (hP V hV).2
    exact hg.nonCongruent,
   fun V W hV hW φ t => by
    have := (hP V hV).1
    have := (hP W hW).1
    simpa only [twistStructure_eq] using meromorphicOn_twistOp hω φ t,
   fun V V' W W' hV hV' hW hW' f g => by
    have := (hP V hV).1
    have := (hP V' hV').1
    have := (hP W hW).1
    have := (hP W' hW').1
    obtain ⟨Q, K, hQ⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
    obtain ⟨Q', K', hQ'⟩ := RepPair.exists_isPoleBound_ofModules C ħ V' W'
    filter_upwards [RepPair.eventually_twistElt_natural (c := cT) hQ hQ' hω
      (f.hom.restrictScalars ℂ) (fun a x => map_smul f.hom a x) (g.hom.restrictScalars ℂ)
      (fun a x => map_smul g.hom a x)] with s hs t
    simpa only [twistStructure_eq, twistOp, LinearMap.comp_apply] using
      (LinearMap.congr_fun hs t).symm,
   fun V W hV hW => by
    have := (hP V hV).1
    have := (hP W hW).1
    simpa only [twistStructure_eq] using eventually_isUnit_twistOp hω,
   fun V W hV hW => by
    have := (hP V hV).1
    have := (hP W hW).1
    obtain ⟨Q, K, -, -, hsh⟩ :=
      exists_eventually_isTensorShift (l := l) (c := cT) hω V W (hP V hV).2 (hP W hW).2
    filter_upwards [hsh] with s hs U e GV GW GU T gV gW gU t he _ hgV hgW hgU ht a x
    have : FiniteDimensional ℂ GV := Module.Finite.equiv gV
    have : FiniteDimensional ℂ GW := Module.Finite.equiv gW
    obtain ⟨t', ht', htx⟩ := hs.exists_isDrinfeldTensor_gamma hħ hq hc hcT
      (mul_ne_zero (Nat.cast_ne_zero.2 hcT.1.ne') (ne_zero_of_irrational hħ)) hω he hgV hgW hgU
      ht.disjoint_poleSet
    simp only [twistStructure_eq, ← htx]
    have := isDrinfeldTensor_unique (fun i => qPow_sub_inv_ne_zero hq hħ i) ht ht' a (t.symm x)
    rw [t.apply_symm_apply] at this
    rw [this, t'.apply_symm_apply],
   fun U V W hU hV hW => by
    have := (hP U hU).1
    have := (hP V hV).1
    have := (hP W hW).1
    filter_upwards [eventually_twistOp_hexagon (c := cT) U V W (ne_zero_of_irrational hħ) hω]
      with s₁ h₁
    filter_upwards [h₁] with s₂ h₂ UV VW e₁ e₂ he₁ he₂ _ _ x
    have : FiniteDimensional ℂ UV := Module.Finite.equiv e₁
    have : FiniteDimensional ℂ VW := Module.Finite.equiv e₂
    simpa only [twistStructure_eq] using h₂ UV VW e₁ e₂ he₁ he₂ x⟩

/-- **The twists are a meromorphic tensor structure on all non-congruent modules.** -/
theorem isMeromorphicTensorStructure_twistStructure (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    IsMeromorphicTensorStructure C ħ q c (twistStructure C ħ l cT σ) :=
  isMeromorphicTensorStructureOn_twistStructure hħ hq hc hcT hω _ fun _ h =>
    ⟨h.1, isNonCongruent_xiPoles (ne_zero_of_irrational hħ) h⟩

end Structure

end QuantumGroup.GTL

end
