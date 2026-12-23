/-
A trace class that is not a scalar in the quantised character variety of SL₂.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.TwistSLTwo
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples

/-!
# The trace of a loop is not a scalar

The functionals that kill the moment ideal take at the trace of the loop `b i` on the pull-back of
the defining representation of `SL₂` the trace of any natural family: `2` for the identity and `0`
for the projection to degree `0`.

* `ShortProofs.CharacterVariety.Vacuum.trace_loop_sub_algebraMap_notMem`: the class of the trace
  is not a scalar.
-/

open CategoryTheory QuantumGroup ChainFactorization
open QuantumGroup.ReductiveDatum (sl2)
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.CharacterVariety.Vacuum

variable {s : ℂˣ} {g : ℕ}

local instance : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
  inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))

/-- The pull-back of the defining representation has nothing in degree `0`. -/
theorem proj_zero_pullFree_sl2Std (hq : sl2.IsFrobeniusOrder (s ^ 2)) :
    (pullFree hq (ClassicalRep.sl2Std ℂ)).obj.proj 0 = 0 := by
  refine (pullFree hq (ClassicalRep.sl2Std ℂ)).obj.linearMap_ext fun x v hv => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [LusztigRep.proj_of_mem _ hv]
    refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction (ClassicalRep.sl2Std ℂ).ρ
      (P := (⊥ : Submodule ℂ (ClassicalRep.sl2Std ℂ).V)) hv fun y hy w hw => ?_
    have hy0 : y = 0 := by
      rw [nsmul_eq_mul] at hy
      exact (mul_eq_zero.1 hy).resolve_left (Int.natCast_ne_zero.2
        (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)))
    subst hy0
    have h := ReductiveDatum.envelopingAlgebra.mem_weightSpace.1 hw (AddMonoidHom.id ℤ)
    rw [AddMonoidHom.id_apply, Int.cast_zero, zero_smul] at h
    let u : Fin 2 → ℂ := w
    have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
      funext j; fin_cases j <;> simp
    change ReductiveDatum.envelopingAlgebra.sl2StdRep ℂ _ u = 0 at h
    rw [hu] at h
    simp only [map_add, map_smul, ReductiveDatum.envelopingAlgebra.sl2StdRep_h_single_zero,
      ReductiveDatum.envelopingAlgebra.sl2StdRep_h_single_one] at h
    refine (Submodule.mem_bot ℂ).2 (show u = 0 from funext fun j => ?_)
    fin_cases j
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · rw [LusztigRep.proj_of_mem_of_ne _ hv hx, LinearMap.zero_apply]

/-- **The class of the trace of the loop `b i` is not a scalar.** -/
theorem trace_loop_sub_algebraMap_notMem (hq : sl2.IsFrobeniusOrder (s ^ 2)) (i : Fin g)
    (c : ℂ) :
    entriesOf (loopMatrix (LusztigRep.sl2RibbonDatum ℂ s) g (.b i)
        (pullFree hq (ClassicalRep.sl2Std ℂ))) (LinearMap.trace ℂ (ClassicalRep.sl2Std ℂ).V) -
      algebraMap ℂ (moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ s) g) c ∉
        momentIdeal (LusztigRep.sl2RibbonDatum ℂ s) g := by
  intro hmem
  have hs : IsOfFinOrder (s ^ 2) := orderOf_pos_iff.1 (lt_trans one_pos hq.one_lt)
  have hJ := momentIdeal_le_counitIdeal (isDoubleBraidingTwist_sl2 hs) hmem
  have key : ∀ z : (U : FreeLusztigRep sl2 ℂ (s ^ 2)) → Module.End ℂ U.obj.V,
      (∀ ⦃U U' : FreeLusztigRep sl2 ℂ (s ^ 2)⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) →
      z (trivialFree sl2 (s ^ 2)) = 1 →
      c = LinearMap.trace ℂ _ (z (pullFree hq (ClassicalRep.sl2Std ℂ))) := fun z hz hz₁ => by
    obtain ⟨χ, hχ, h1, hv⟩ := exists_functional_counitIdeal
      (D := LusztigRep.sl2RibbonDatum ℂ s) (fun _ : Fin g => z) (fun _ => hz) fun _ => hz₁
    have h := hχ _ hJ
    rw [map_sub, sub_eq_zero, hv, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul,
      mul_one] at h
    exact h.symm
  have h2 := key (fun U => 1) (fun _ _ f => rfl) rfl
  have h0 := key (fun U => U.obj.proj 0)
    (fun U U' f => U.obj.linearMap_ext fun x v hv => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      rcases eq_or_ne x 0 with rfl | hx
      · rw [U.obj.proj_of_mem hv, U'.obj.proj_of_mem (f.hom.2.2 0 v hv)]
      · rw [U.obj.proj_of_mem_of_ne hv hx, U'.obj.proj_of_mem_of_ne (f.hom.2.2 x v hv) hx,
          map_zero])
    (LinearMap.ext fun v => LusztigRep.proj_of_mem _
      ((singleDegree_self ℂ ℂ (0 : ℤ)).ge Submodule.mem_top))
  rw [LinearMap.trace_one] at h2
  rw [proj_zero_pullFree_sl2Std, map_zero] at h0
  rw [h0, show Module.finrank ℂ (pullFree hq (ClassicalRep.sl2Std ℂ)).obj.V = 2 from
    Module.finrank_fin_fun ℂ] at h2
  norm_num at h2

end ShortProofs.CharacterVariety.Vacuum

end
