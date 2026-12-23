/-
When a deformed Drinfeld tensor product is non-congruent.
-/
import Canon.Lemmas.QuantumGroup.GTL.InversePoles
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Non-congruent tensor products

On a finite-dimensional module the three currents of a node have the same poles.  On `V ⊗_s W` the
first factor of the sum for `x^+_i(u)` gives the poles of `V`, moved by `s`, and the second factor
of that for `x^-_i(u)` those of `W`.  So a tensor product of non-congruent modules is non-congruent
exactly when, for each current of a node, `s` is no difference of poles of `W` and `V` up to an
integer.

## Main statements

* `QuantumGroup.GTL.xPoles_eq_xiPoles`
* `QuantumGroup.GTL.xiPoles_of_isDrinfeldTensor`
* `QuantumGroup.GTL.isNonCongruentModule_iff_of_isDrinfeldTensor`
-/

open Filter Finset LinearRecurrence Polynomial TensorProduct
open scoped ModuleCat Pointwise

namespace QuantumGroup.GTL

open Yangian

theorem eval_polesPoly_ne_zero {P : Finset ℂ} {K : ℕ} {u : ℂ} (hu : u ∉ P) :
    (polesPoly P K).eval u ≠ 0 := by
  simp only [polesPoly, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (sub_ne_zero.2 fun h => hu (h ▸ hp))

section Representation

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [Ring R] [Algebra ℂ R]
  [FiniteDimensional ℂ R] {ρ₁ ρ₂ : Yangian C ħ →ₐ[ℂ] R} {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}
  (hħ : ħ ≠ 0) (h₁ : IsPoleBound ρ₁ P K) (h₂ : IsPoleBound ρ₂ Q K)
  (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (hs : IsGenericShift P Q s)

/-- The poles of `x^+_i(u)` on the first factor, moved by `s`, are poles on the tensor product. -/
theorem add_mem_poles_tensorHom_true {i : I} {p : ℂ}
    (hp : p ∈ RationalSeries.poles (xSeq ρ₁ true i)) :
    p + s ∈ RationalSeries.poles (xSeq (tensorHom hħ h₁ h₂ hcomm hs) true i) := fun g hg => by
  have h := hp ((polesPoly (Q i) K * g).comp (X + Polynomial.C s)) <|
    isGeneratingPoly_iff.2 fun h => by
      have e := evalSeq_tensorHom_x_true hħ h₁ h₂ hcomm hs i
        (h.comp (X - Polynomial.C s) * (polesPoly (Q i) K * g))
      rw [← mul_assoc, isGeneratingPoly_iff.1 hg, sum_eq_zero fun q _ => sum_eq_zero fun l _ => by
        rw [show ∀ a b c d : ℂ[X], a * b * c * d = a * c * d * b by intros; ring, h₂ true i,
          mul_zero], add_zero] at e
      rw [e]
      simp [comp_assoc, mul_assoc]
  rw [eval_comp, eval_mul, eval_add, eval_X, eval_C, mul_eq_zero] at h
  exact h.resolve_left (eval_polesPoly_ne_zero (hs i i p ((h₁ true i).poles_subset hp)))

/-- The poles of `x^-_i(u)` on the second factor are poles on the tensor product. -/
theorem mem_poles_tensorHom_false {i : I} {p : ℂ}
    (hp : p ∈ RationalSeries.poles (xSeq ρ₂ false i)) :
    p ∈ RationalSeries.poles (xSeq (tensorHom hħ h₁ h₂ hcomm hs) false i) := fun g hg => by
  have h := hp ((polesPoly (P i) K).comp (X - Polynomial.C s) * g) <|
    isGeneratingPoly_iff.2 fun h => by
      have e := evalSeq_tensorHom_x_false hħ h₁ h₂ hcomm hs i
        (h * ((polesPoly (P i) K).comp (X - Polynomial.C s) * g))
      rw [← mul_assoc, isGeneratingPoly_iff.1 hg, sum_eq_zero fun q _ => sum_eq_zero fun l _ => by
        rw [mul_comp, mul_comp, comp_assoc]
        simp [mul_right_comm _ (polesPoly (P i) K), h₁ false i _], add_zero] at e
      rw [← mul_assoc, ← e]
  rw [eval_mul, eval_comp, eval_sub, eval_X, eval_C, mul_eq_zero] at h
  exact h.resolve_left (eval_polesPoly_ne_zero fun hq =>
    hs i i _ hq (by rw [sub_add_cancel]; exact (h₂ false i).poles_subset hp))

end Representation

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}

/-- **On a finite-dimensional module the three currents of a node have the same poles.** -/
theorem xPoles_eq_xiPoles (hħ : ħ ≠ 0) (V : Type v) [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] (σ : Bool)
    (i : I) : xPoles C ħ V σ i = xiPoles C ħ V i := by
  obtain ⟨P, K, hV, hP⟩ := exists_isPoleBound_xiPoles (C := C) (ħ := ħ) hħ V
  refine Set.Subset.antisymm ((RationalSeries.poles_const_smul hħ _).trans_subset
    ((hV σ i).poles_subset.trans (hP i))) ?_
  cases σ
  · rw [xPoles, xiPoles, RationalSeries.poles_const_smul hħ, RationalSeries.poles_const_smul hħ]
    let ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
    refine fun z hz g hg => hz g (isGeneratingPoly_iff (c := xiSeq ρ i) |>.2 fun f => ?_)
    rw [← evalSeq_commutator_left, isGeneratingPoly_iff (c := xSeq ρ false i) |>.1 hg,
      mul_zero, zero_mul, sub_zero]
  · exact xiPoles_subset_xPoles_true hħ i

variable {V W : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {s : ℂ} {U : ModuleCat.{v} (Yangian C ħ)} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}

omit [Fintype I] [FiniteDimensional ℂ V] in
theorem xiPoles_subset_poleSet (i : I) : xiPoles C ħ V i ⊆ poleSet C ħ V :=
  fun _ ha => Set.mem_iUnion.2 ⟨i, .inl (.inl ha)⟩

/-- The poles of `ξ_i(u)` on `V ⊗_s W` lie in those on `V`, moved by `s`, and those on `W`; if both
factors are nonzero, these are all poles. -/
theorem xiPoles_of_isDrinfeldTensor (hħ : ħ ≠ 0) (he : IsDrinfeldTensor C ħ s e) (i : I) :
    xiPoles C ħ U i ⊆ (· + s) '' xiPoles C ħ V i ∪ xiPoles C ħ W i ∧
      (Nontrivial V → Nontrivial W →
        (· + s) '' xiPoles C ħ V i ∪ xiPoles C ħ W i ⊆ xiPoles C ħ U i) := by
  obtain ⟨P, Q, K, hV, hW, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  have hs : IsGenericShift P Q s := fun i j p hp hq => Set.disjoint_left.1 he.disjoint_poleSet
    ⟨p, xiPoles_subset_poleSet i (hP i hp), rfl⟩ (xiPoles_subset_poleSet j (hQ j hq))
  refine ⟨(xiPoles_subset_of_isDrinfeldTensor hħ hV hW hs he i).trans ?_, fun _ _ => ?_⟩
  · rw [coe_union, coe_image]
    exact Set.union_subset_union (Set.image_mono (hP i)) (hQ i)
  have := Module.Finite.equiv e
  have hx : ∀ ε, xOp C ħ U ε i =
      fun r => (e.conjAlgEquiv ℂ).toLinearMap (xSeq (tensorAction hħ hV hW hs) ε i r) := fun ε =>
    funext fun r => LinearMap.ext fun u => by
      have := ((isDrinfeldTensor_iff hħ hV hW hs e).1 he).2 (x C ħ ε i r) (e.symm u)
      simpa [LinearEquiv.conjAlgEquiv_apply, xSeq, xOp] using this
  have hU : ∀ ε, xiPoles C ħ U i = RationalSeries.poles (xSeq (tensorAction hħ hV hW hs) ε i) :=
    fun ε => by
      rw [← xPoles_eq_xiPoles hħ U ε, xPoles, RationalSeries.poles_const_smul hħ, hx]
      exact poles_map (e.conjAlgEquiv ℂ).injective _
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [← xPoles_eq_xiPoles hħ V true, xPoles, RationalSeries.poles_const_smul hħ] at hp
    rw [hU true]
    refine add_mem_poles_tensorHom_true _ _ _ _ _ ?_
    exact (poles_map (L := (Module.End.rTensorAlgHom ℂ V W).toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun f =>
        (Module.FaithfullyFlat.zero_iff_rTensor_zero ℂ W f).2) _).symm ▸ hp
  · intro p hp
    rw [← xPoles_eq_xiPoles hħ W false, xPoles, RationalSeries.poles_const_smul hħ] at hp
    rw [hU false]
    refine mem_poles_tensorHom_false _ _ _ _ _ ?_
    exact (poles_map (L := (Module.End.lTensorAlgHom ℂ W V).toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun f =>
        (Module.FaithfullyFlat.zero_iff_lTensor_zero ℂ V f).2) _).symm ▸ hp

omit [Fintype I] [FiniteDimensional ℂ V] in
theorem nontrivial_of_mem_xiPoles {i : I} {a : ℂ} (ha : a ∈ xiPoles C ħ V i) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  simpa using ha 1 (isGeneratingPoly_iff.2 fun f => Subsingleton.elim _ _)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **When a tensor product of non-congruent modules is non-congruent**: for each current of a node,
`s` is no difference of a pole on `W` and one on `V` up to an integer. -/
theorem isNonCongruentModule_iff_of_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsNonCongruentModule C ħ V) (hW : IsNonCongruentModule C ħ W)
    (he : IsDrinfeldTensor C ħ s e) :
    IsNonCongruentModule C ħ U ↔
      ∀ σ i, s ∉ xPoles C ħ W σ i - xPoles C ħ V σ i + Set.range ((↑) : ℤ → ℂ) := by
  have := hV.1
  have := hW.1
  have hUf := Module.Finite.equiv e
  constructor
  · rintro h σ i ⟨_, ⟨b, hb, a, ha, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    simp only [xPoles_eq_xiPoles hħ] at ha hb
    have hsub := (xiPoles_of_isDrinfeldTensor hħ he i).2 (nontrivial_of_mem_xiPoles ha)
      (nontrivial_of_mem_xiPoles hb)
    rw [← xPoles_eq_xiPoles hħ U σ] at hsub
    have hn := h.2 σ i _ (hsub (.inl ⟨a, ha, rfl⟩)) b (hsub (.inr hb)) n (by ring)
    refine Set.disjoint_left.1 he.disjoint_poleSet ⟨a, xiPoles_subset_poleSet i ha, rfl⟩ ?_
    simpa [hn] using xiPoles_subset_poleSet i hb
  · refine fun h => ⟨hUf, fun σ i => ?_⟩
    rw [xPoles_eq_xiPoles hħ]
    refine isNonCongruent_mono (fun a ha b hb n hn => ?_) (xiPoles_of_isDrinfeldTensor hħ he i).1
    have h := h σ i
    have hV := hV.2 σ i
    have hW := hW.2 σ i
    simp only [xPoles_eq_xiPoles hħ] at h hV hW
    rcases ha with ⟨p, hp, rfl⟩ | ha <;> rcases hb with ⟨p', hp', rfl⟩ | hb
    · exact hV p hp p' hp' n (by linear_combination hn)
    · exact absurd ⟨_, ⟨b, hb, p, hp, rfl⟩, _, ⟨n, rfl⟩, by linear_combination -hn⟩ h
    · exact absurd ⟨_, ⟨a, ha, p', hp', rfl⟩, _, ⟨-n, rfl⟩, by
        push_cast
        linear_combination hn⟩ h
    · exact hW a ha b hb n hn

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The tensor product of two non-congruent modules exists and is non-congruent if `s` is no
difference of a pole of `W` and one of `V` up to an integer. -/
theorem exists_isNonCongruentModule_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsNonCongruentModule C ħ V) (hW : IsNonCongruentModule C ħ W)
    (hs : s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ)) :
    ∃ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C ħ s e ∧ IsNonCongruentModule C ħ U := by
  have := hV.1
  have := hW.1
  have hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hb
    exact hs ⟨_, ⟨_, hb, a, ha, rfl⟩, 0, ⟨0, Int.cast_zero⟩, by simp⟩
  obtain ⟨P, Q, K, hVb, hWb, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  obtain ⟨U, e, he⟩ := exists_isDrinfeldTensor hħ hVb hWb (fun i j p hp hq =>
    Set.disjoint_left.1 hd ⟨p, xiPoles_subset_poleSet i (hP i hp), rfl⟩
      (xiPoles_subset_poleSet j (hQ j hq))) hd
  refine ⟨U, e, he, (isNonCongruentModule_iff_of_isDrinfeldTensor hħ hV hW he).2 fun σ i h => hs ?_⟩
  simp only [xPoles_eq_xiPoles hħ] at h
  exact Set.add_subset_add_right
    (Set.sub_subset_sub (xiPoles_subset_poleSet i) (xiPoles_subset_poleSet i)) h

/-- Almost every `s` is no difference of poles up to an integer. -/
theorem eventually_notMem_poleSet_sub_add : ∀ᶠ s in codiscrete ℂ,
    s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ) := by
  filter_upwards [(eventually_all_finite ((finite_poleSet (C := C) (ħ := ħ) (V := W)).sub
    (finite_poleSet (C := C) (ħ := ħ) (V := V)))).2 fun d _ => eventually_forall_ne_intCast (-d)]
  rintro _ hs ⟨d, hd, _, ⟨n, rfl⟩, rfl⟩
  exact hs d hd n (by ring)

end QuantumGroup.GTL
