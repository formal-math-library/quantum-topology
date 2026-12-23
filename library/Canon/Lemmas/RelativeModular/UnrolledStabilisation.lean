/-
Circles coloured by Kirby colours around a strand coloured by any weight module of a
non-integral degree of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.ModifiedTrace.Encircle
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledTwist
import Canon.QuantumGroup.UnrolledTwist

/-!
# The stabilisation coefficients of the unrolled quantum group of `sl(2)`

At `q = e^{iπ/r}`, a circle with framing `±1` coloured by the Kirby colour `Ω_α`, `α` not an
integer, acts on a strand coloured by a module `V_β` of the degree of `α` as `Δ_± θ^{∓1}`
(`Canon.Lemmas.CGP.KirbyColor`).  A weight module of that degree is a direct sum of such
modules, and the circles are natural in the strand, so the same holds for every weight module
of the degree of `α`.

* `QuantumGroup.UnrolledSl2.WeightModuleB.sum_weightSet_smul_rightPartialTrace_inv`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.sum_weightSet_smul_rightPartialTrace_hom`: the two
  identities for a strand coloured by any weight module of the degree of `α`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.kirbySet`: the set of the modules `V_{α + k}`,
  `k ∈ H_r`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.stabilisation_kirbySet`: the same for the sums over
  the sets `kirbySet r (s g)`, for a section `s` of the degrees.
* `QuantumGroup.UnrolledSl2.WeightModuleB.smul_inv_app_typicalModule_injective`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.smul_hom_app_typicalModule_injective`: the twist of
  `V_γ` and its inverse have no scalar multiple equal to another.
* `QuantumGroup.UnrolledSl2.WeightModuleB.not_mem_range_intCast`: the degree of a complex
  number that is not an integer is not the class of an integer.
* `CGP.deltaPlus_ne_zero_of_not_four_dvd`, `CGP.deltaMinus_ne_zero_of_not_four_dvd`,
  `CGP.deltaPlus_three_ne_deltaMinus_three`: the constants `Δ₊`, `Δ₋` do not vanish for `r` not
  divisible by `4`, and they differ at `r = 3`.
-/

open CategoryTheory MonoidalCategory

namespace CGP

open QuantumGroup UnrolledSl2

/-- For `r` not divisible by `4` the constant `Δ₊` is not zero. -/
theorem deltaPlus_ne_zero_of_not_four_dvd {r : ℕ} (h4 : ¬ 4 ∣ r) : deltaPlus r ≠ 0 :=
  right_ne_zero_of_mul (lambda_mul_deltaPlus_ne_zero h4)

/-- For `r` not divisible by `4` the constant `Δ₋` is not zero. -/
theorem deltaMinus_ne_zero_of_not_four_dvd {r : ℕ} (h4 : ¬ 4 ∣ r) : deltaMinus r ≠ 0 := by
  intro h
  apply deltaPlus_ne_zero_of_not_four_dvd h4
  rw [deltaPlus_eq_conj_deltaMinus, h, map_zero]

/-- At `r = 3` the constants `Δ₊` and `Δ₋` are different. -/
theorem deltaPlus_three_ne_deltaMinus_three : deltaPlus 3 ≠ deltaMinus 3 := by
  have h3 : deltaMinus 3 = -(((3 : ℕ) : ℂ) * (Real.sqrt ((3 : ℕ) : ℝ) : ℂ) * Complex.I) := by
    have h := deltaMinus_four_mul_add_three 0
    have hq : qPow 3 (3 / 2) = Complex.I := by
      have := WeightModuleB.qPow_cast_self_div_two (r := 3) (by norm_num)
      simpa using this
    simpa [hq] using h
  rw [deltaPlus_eq_conj_deltaMinus, h3]
  intro h
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have him := congrArg Complex.im h
  simp at him
  linarith

end CGP

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The class modulo `2ℤ` of a complex number that is not an integer is not the class of an
integer. -/
theorem not_mem_range_intCast {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq] at hn
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hn
  rw [zsmul_eq_mul] at hm
  refine hα (n + 2 * m) ?_
  push_cast
  linear_combination -hm

/-- A complex number whose class modulo `2ℤ` is not the class of an integer is not an
integer. -/
theorem ne_intCast_of_not_mem_range {α : ℂ}
    (h : ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (n : ℤ) :
    α ≠ n := by
  rintro rfl
  exact h ⟨n, rfl⟩

/-- The parameter of a module `V_γ` of the degree of `α` is `α + 1 - r + 2 m` for an integer
`m`. -/
theorem exists_eq_of_hasDegree_typicalModule {α γ : ℂ}
    (h : hasDegree r ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (typicalModule r γ)) :
    ∃ m : ℤ, γ = α + (1 - r + 2 * m) := by
  have h1 := (WeightModuleB.hasDegree_typicalModule_iff γ _).1 h
  rw [QuotientAddGroup.eq] at h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  rw [zsmul_eq_mul] at hn
  refine ⟨-n, ?_⟩
  push_cast
  linear_combination hn

/-- **The coefficient `Δ₊` on every module of the degree.**  A circle with framing `+1` coloured
by the Kirby colour `Ω_α`, `α` not an integer, and clasped with the inverse braidings around a
strand coloured by a weight module `V` of the degree of `α` acts on the strand as `Δ₊` times
the inverse of the twist of `V`. -/
theorem sum_weightSet_smul_rightPartialTrace_inv
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightModuleB r}
    (hV : hasDegree r ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    (∑ k ∈ CGP.weightSet r, CGP.modifiedDim r (α + k) •
      ModifiedTrace.rightPartialTrace θ (typicalModule r (α + k))
        ((β_ (typicalModule r (α + k)) V).inv ≫ (β_ V (typicalModule r (α + k))).inv ≫
          V ◁ θ.hom.app (typicalModule r (α + k)))) = CGP.deltaPlus r • θ.inv.app V := by
  obtain ⟨n, γ, ι, π, -, -, h3, h4⟩ := exists_typicalModule_decomposition V
    (ne_intCast_of_hasDegree (not_mem_range_intCast hα) hV)
  refine ModifiedTrace.eq_of_sum_comp_eq_id ι π h3
    (fun i => CGP.deltaPlus r • θ.inv.app (typicalModule r (γ i))) (fun i => ?_) (fun i => ?_)
  · obtain ⟨x, hx, hH⟩ := (h4 i).2
    obtain ⟨m, hm⟩ := exists_eq_of_hasDegree_typicalModule
      (hasDegree_typicalModule_of_apply hV hx hH)
    have htyp := kirbyColor_sum_smul_rightPartialTrace_inv_eq_deltaPlus_smul θ hθ hα m hm
    rw [CGP.kirbyColor_sum (r := r) α
      (fun (U : WeightModuleB r) (c : ℂ) => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ U (typicalModule r (γ i))).inv ≫ (β_ (typicalModule r (γ i)) U).inv ≫
          typicalModule r (γ i) ◁ θ.hom.app U))
      (fun U => zero_smul ℂ _) (fun U c₁ c₂ => add_smul c₁ c₂ _)] at htyp
    rw [← htyp, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Linear.comp_smul, Linear.smul_comp, ModifiedTrace.comp_rightPartialTrace_braiding_inv]
  · rw [Linear.comp_smul, Linear.smul_comp]
    congr 1
    exact θ.inv.naturality (ι i)

/-- **The coefficient `Δ₋` on every module of the degree.**  A circle with framing `-1` coloured
by the Kirby colour `Ω_α`, `α` not an integer, around a strand coloured by a weight module `V`
of the degree of `α` acts on the strand as `Δ₋` times the twist of `V`. -/
theorem sum_weightSet_smul_rightPartialTrace_hom
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightModuleB r}
    (hV : hasDegree r ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    (∑ k ∈ CGP.weightSet r, CGP.modifiedDim r (α + k) •
      ModifiedTrace.rightPartialTrace θ (typicalModule r (α + k))
        ((β_ V (typicalModule r (α + k))).hom ≫ (β_ (typicalModule r (α + k)) V).hom ≫
          V ◁ θ.inv.app (typicalModule r (α + k)))) = CGP.deltaMinus r • θ.hom.app V := by
  obtain ⟨n, γ, ι, π, -, -, h3, h4⟩ := exists_typicalModule_decomposition V
    (ne_intCast_of_hasDegree (not_mem_range_intCast hα) hV)
  refine ModifiedTrace.eq_of_sum_comp_eq_id ι π h3
    (fun i => CGP.deltaMinus r • θ.hom.app (typicalModule r (γ i))) (fun i => ?_) (fun i => ?_)
  · obtain ⟨x, hx, hH⟩ := (h4 i).2
    obtain ⟨m, hm⟩ := exists_eq_of_hasDegree_typicalModule
      (hasDegree_typicalModule_of_apply hV hx hH)
    have htyp := kirbyColor_sum_smul_rightPartialTrace_eq_deltaMinus_smul θ hθ hα m hm
    rw [CGP.kirbyColor_sum (r := r) α
      (fun (U : WeightModuleB r) (c : ℂ) => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ (typicalModule r (γ i)) U).hom ≫ (β_ U (typicalModule r (γ i))).hom ≫
          typicalModule r (γ i) ◁ θ.inv.app U))
      (fun U => zero_smul ℂ _) (fun U c₁ c₂ => add_smul c₁ c₂ _)] at htyp
    rw [← htyp, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Linear.comp_smul, Linear.smul_comp, ModifiedTrace.comp_rightPartialTrace_braiding_hom]
  · rw [Linear.comp_smul, Linear.smul_comp]
    congr 1
    exact θ.hom.naturality (ι i)

/-- The modules `V_{α + k}` for different integers `k` are different objects. -/
theorem typicalModule_add_intCast_injective (α : ℂ) :
    Function.Injective fun k : ℤ => typicalModule r (α + k) := by
  intro k l h
  have h1 := typicalModule_injective (NeZero.ne r) h
  exact_mod_cast add_left_cancel h1

/-- The set of the `r` modules `V_{α + k}`, `k ∈ H_r = {1 - r, 3 - r, …, r - 1}`: the modules
that enter the Kirby colour `Ω_α`. -/
noncomputable def kirbySet (r : ℕ) [NeZero r] (α : ℂ) : Finset (WeightModuleB r) :=
  (CGP.weightSet r).map
    ⟨fun k : ℤ => typicalModule r (α + k), typicalModule_add_intCast_injective α⟩

/-- A sum over the set of the modules `V_{α + k}`, `k ∈ H_r`, is the sum over `k`. -/
theorem sum_kirbySet (α : ℂ) {M : Type*} [AddCommMonoid M] (f : WeightModuleB r → M) :
    ∑ U ∈ kirbySet r α, f U = ∑ k ∈ CGP.weightSet r, f (typicalModule r (α + k)) :=
  Finset.sum_map _ _ _

/-- **The stabilisation identities for a section of the degrees.**  Let `d` be a function on the
weight modules with the value `d(β)` on `V_β`, `β` not an integer, and let `s` choose a complex
number in every class modulo `2ℤ`.  For every degree `g` that is not the class of an integer and
every weight module `V` of degree `g`, the circles with framing `±1` coloured by the sum of the
modules `V_{s(g) + k}`, `k ∈ H_r`, with the coefficients `d`, act on a strand coloured `V` as
`Δ₊ θ_V⁻¹` (inverse braidings, twist on the circle) and as `Δ₋ θ_V` (braidings, inverse twist
on the circle). -/
theorem stabilisation_kirbySet (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (d : WeightModuleB r → ℂ)
    (hd : ∀ β : ℂ, (∀ n : ℤ, β ≠ n) → d (typicalModule r β) = CGP.modifiedDim r β)
    (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (V : WeightModuleB r) (hV : hasDegree r g V) :
    (∑ U ∈ kirbySet r (s g), d U • ModifiedTrace.rightPartialTrace θ U
        ((β_ U V).inv ≫ (β_ V U).inv ≫ V ◁ θ.hom.app U)) = CGP.deltaPlus r • θ.inv.app V ∧
    (∑ U ∈ kirbySet r (s g), d U • ModifiedTrace.rightPartialTrace θ U
        ((β_ V U).hom ≫ (β_ U V).hom ≫ V ◁ θ.inv.app U)) = CGP.deltaMinus r • θ.hom.app V := by
  have hα : ∀ n : ℤ, s g ≠ n := ne_intCast_of_not_mem_range (by rwa [hs g])
  have hk : ∀ k : ℤ, ∀ n : ℤ, s g + k ≠ n := fun k n h =>
    hα (n - k) (by push_cast; linear_combination h)
  rw [← hs g] at hV
  constructor
  · rw [sum_kirbySet, ← sum_weightSet_smul_rightPartialTrace_inv θ hθ hα hV]
    exact Finset.sum_congr rfl fun k _ => by rw [hd _ (hk k)]
  · rw [sum_kirbySet, ← sum_weightSet_smul_rightPartialTrace_hom θ hθ hα hV]
    exact Finset.sum_congr rfl fun k _ => by rw [hd _ (hk k)]

/-- Two scalar multiples of the inverse of the twist of `V_γ` are equal only for equal
scalars. -/
theorem smul_inv_app_typicalModule_injective (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (γ : ℂ) {a b : ℂ}
    (h : a • θ.inv.app (typicalModule r γ) = b • θ.inv.app (typicalModule r γ)) : a = b := by
  rw [inv_app_typicalModule_eq_smul θ hθ, smul_smul, smul_smul] at h
  exact mul_right_cancel₀ (CGP.QPow.ne_zero r _) ((isSimple_typicalModule γ).1 h)

/-- Two scalar multiples of the twist of `V_γ` are equal only for equal scalars. -/
theorem smul_hom_app_typicalModule_injective (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (γ : ℂ) {a b : ℂ}
    (h : a • θ.hom.app (typicalModule r γ) = b • θ.hom.app (typicalModule r γ)) : a = b := by
  rw [hom_app_typicalModule_eq_smul θ hθ, smul_smul, smul_smul] at h
  exact mul_right_cancel₀ (CGP.QPow.ne_zero r _) ((isSimple_typicalModule γ).1 h)

end WeightModuleB

end UnrolledSl2

end QuantumGroup
