import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.Exactness
import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts

/-!
# Graded representations of one degree

A graded representation with bounded weights is the sum of its parts of one degree.  The highest
part of a representation of degree `w` has the weight `w`.

## Main results

* `MainEquivalence.exists_degreeParts`: the parts of one degree.
* `MainEquivalence.HighestPart.hasWeight_functor`: the weight of highest parts.
* `MainEquivalence.HighestPart.weightSpace_le_range_incl`: the weights at least the degree.
-/

universe u

open CategoryTheory HopfAlgebra FDComod SatakeTheory.MainEquivalence WithConv
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **The parts of one degree** of a graded representation with bounded weights. -/
theorem exists_degreeParts (V : (levelRepresentations ψ).FullSubcategory) :
    ∃ (S : Finset ℤ) (W : ℤ → (levelRepresentations ψ).FullSubcategory) (i : ∀ n, W n ⟶ V)
      (p : ∀ n, V ⟶ W n), (∀ n, HasWeight (degreeCocharacter k H) n (W n).obj) ∧
        ∑ n ∈ S, p n ≫ i n = 𝟙 V := by
  obtain ⟨S, W, i, p, hW, hi, hp⟩ := exists_weightParts (ζ := degreeCocharacter k H)
    (fun V n => mem_homSubmodule_of_forall_act_comm _ fun φ => by
      rw [act_comp_act, act_comp_act]
      exact congrArg (fun φ => act (ofConv φ) V) (convMul_degreeCocharacter (φ := φ) rfl).symm)
    V.obj
  have (n : ℤ) : IsSplitMono (i n) := ⟨⟨⟨p n, hi n⟩⟩⟩
  let P := levelRepresentations ψ
  refine ⟨S, fun n => ⟨W n, P.prop_of_mono (i n) V.property⟩, fun n => P.homMk (i n),
    fun n => P.homMk (p n), hW, P.ι.map_injective ?_⟩
  rw [P.ι.map_sum]
  exact hp

/-- In a representation of degree `w` the weights under `ψ` are those of the levels, up to `w`. -/
theorem act_levelCocharacter (hζ : ζ.comp j = ψ) {w : ℤ}
    {V : FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)} (hV : HasWeight (degreeCocharacter k H) w V)
    (n : ℤ) (x : V) :
    act (weightFunctional (levelCocharacter ψ) n) V x =
      act (weightFunctional ζ (n + w)) (corestrictObj (graphHom j 1).toCoalgHom V) x := by
  let q := graphHom j 1
  let φ := weightFunctional (levelCocharacter ψ) n
  let φ' := weightFunctional ζ (n + w) ∘ₗ q.toCoalgHom.toLinearMap
  have h₀ (x : V) : act (weightFunctional (degreeCocharacter k H) w) V x = x :=
    (act_weightFunctional_eq _ V (hV x) w).trans (if_pos rfl)
  have h₁ : φ ∘ₗ (ofDegree k H w).toLinearMap = φ' ∘ₗ (ofDegree k H w).toLinearMap := by
    refine LinearMap.ext fun a => ?_
    have h₂ : q (ofDegree k H w a) = j a := graphHom_one_ofDegree a
    change (levelCocharacter ψ (ofDegree k H w a)).coeff n =
      (ζ (q (ofDegree k H w a))).coeff (n + w)
    rw [levelCocharacter_ofDegree, h₂, ← hζ, AddMonoidAlgebra.coeff_mul_single_apply]
    simp
  have h := LinearMap.congr_fun (congrArg (fun φ => act (ofConv φ) V)
    (convMul_degreeCocharacter h₁)) x
  have h₃ := LinearMap.congr_fun (act_comp_act φ (weightFunctional (degreeCocharacter k H) w) V) x
  have h₄ := LinearMap.congr_fun (act_comp_act (weightFunctional (degreeCocharacter k H) w) φ' V) x
  have h₅ := h₃.trans (h.trans h₄.symm)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₀, h₀] at h₅
  exact h₅.trans (LinearMap.congr_fun
    (act_corestrictObj q.toCoalgHom (weightFunctional ζ (n + w)) V) x).symm

/-- The **highest part** of a representation of degree `w` has the weight `w`. -/
theorem HighestPart.hasWeight_functor (D : HighestPart ψ j) (hζ : ζ.comp j = ψ) {w : ℤ}
    {V : (levelRepresentations ψ).FullSubcategory}
    (hV : HasWeight (degreeCocharacter k H) w V.obj) : HasWeight ζ w (D.functor.obj V) := by
  intro v
  have h₃ : act (weightFunctional ζ w) (D.functor.obj V) v = v := D.injective V <| by
    refine (LinearMap.congr_fun (act_comm (weightFunctional ζ w) (D.incl.app V)) v).trans ?_
    have h := act_levelCocharacter hζ hV 0 (Hom.toLinearMap (D.incl.app V) v)
    rw [zero_add] at h
    exact h.symm.trans ((act_weightFunctional_eq _ V.obj ((D.range_eq V).le ⟨v, rfl⟩) 0).trans
      (if_pos rfl))
  exact h₃ ▸ act_weightFunctional_mem ζ (D.functor.obj V) w v

/-- The highest part of a representation of degree `b` has all vectors of weights at least `b`. -/
theorem HighestPart.weightSpace_le_range_incl (D : HighestPart ψ j) (hζ : ζ.comp j = ψ)
    {V : (levelRepresentations ψ).FullSubcategory} {b : ℤ}
    (hV : HasWeight (degreeCocharacter k H) b V.obj) {c : ℤ} (hc : b ≤ c) :
    weightSpace ζ (corestrictObj (graphHom j 1).toCoalgHom V.obj) c ≤
      LinearMap.range (Hom.toLinearMap (D.incl.app V)) := fun v hv => by
  have h := act_levelCocharacter hζ hV (c - b) v
  rw [sub_add_cancel, act_weightFunctional_eq ζ _ hv, if_pos rfl] at h
  have h' : v ∈ weightSpace (levelCocharacter ψ) V.obj (c - b) :=
    h ▸ act_weightFunctional_mem _ V.obj (c - b) v
  obtain rfl | hc := hc.eq_or_lt
  · rw [sub_self] at h'
    exact (D.range_eq V).ge h'
  · rw [V.property (c - b) (sub_pos.2 hc)] at h'
    exact (Submodule.mem_bot k).1 h' ▸ Submodule.zero_mem _

end MainEquivalence

end
