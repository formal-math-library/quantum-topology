import Canon.Lemmas.MainEquivalence.Parabolic.UnipotentFunctions
import Canon.Lemmas.MainEquivalence.ParabolicComodules.OppositeFunctions
import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariants
import Canon.Lemmas.SatakeCategory.Semisimple

/-!
# Forms on irreducible representations that the opposite parabolic subgroup keeps

Let `P` be the attractor of a one-parameter group `l`, let `Q` be that of `-l`, and let `d` be a
function on a reductive group that cuts out the open cell.  Let `ξ` be a linear form on an
irreducible representation which `Q` multiplies by the character `d ^ n`.  Its matrix coefficients
are all the functions with this character.

## Main results

* `MainEquivalence.IsCellFunction.coeffMap_act_weightFunctional`: the coefficients at the vectors of
  the opposite weight are multiples of `d ^ n`.
* `MainEquivalence.IsCellFunction.mem_range_coeffMap`: all functions are coefficients.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open FDComod (act coeffMap weightFunctional weightSpace)
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)} {μ : X} {n : ℕ} {V : FDComod k H} {ξ : V →ₗ[k] k}

section Weights

variable (hμ : φ d = AddMonoidAlgebra.single μ 1)
include hμ

/-- The restriction to the torus of a function with a character. -/
theorem apply_of_mem_oppositeFunctions {f : H} (hf : f ∈ oppositeFunctions φ l d n) :
    φ f = Coalgebra.counit (R := k) f • AddMonoidAlgebra.single (n • μ) 1 := by
  have h := hf (q := Points.ofAlgHom k H (φ : H →ₐ[k] AddMonoidAlgebra k X))
    (pointHom_eq_zero_of_fixed fun _ => apply_eq_zero_of_mem_fixedIdeal φ l) 1
  rw [mul_one, pointHom_one] at h
  refine h.trans ?_
  change φ d ^ n * _ = _
  rw [hμ, AddMonoidAlgebra.single_pow, one_pow, mul_comm, Algebra.smul_def]

/-- A form whose coefficients have a character is zero on all other weights. -/
theorem apply_act_weightFunctional {v : V} (hξ : coeffMap V ξ v ∈ oppositeFunctions φ l d n) :
    ξ (act (weightFunctional φ (n • μ)) V v) = ξ v := by
  rw [FDComod.apply_act]
  change (φ (coeffMap V ξ v)).coeff (n • μ) = _
  rw [apply_of_mem_oppositeFunctions hμ hξ, FDComod.counit_coeffMap]
  simp

/-- The coefficients of a form that the opposite parabolic subgroup multiplies by a character, at
the vectors of the opposite weight. -/
theorem IsCellFunction.coeffMap_act_weightFunctional [IsDomain H] (hd : IsCellFunction φ l d g)
    (hξ : ∀ v, coeffMap V ξ v ∈ oppositeFunctions φ l d n) (v : V) :
    coeffMap V ξ (act (weightFunctional φ (n • μ)) V v) = ξ v • d ^ n := by
  rw [hd.eq_smul_pow (hξ _) fun t p => ?_, FDComod.counit_coeffMap,
    apply_act_weightFunctional hμ (hξ v)]
  have h : pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) d = t (.ofAdd μ) := by
    change AddMonoidAlgebra.lift k _ X t (φ d) = _
    rw [hμ, AddMonoidAlgebra.lift_single, one_smul]
  rw [FDComod.pointHom_mul_torusPoint V (FDComod.act_weightFunctional_mem φ V _ v), h, ← map_pow,
    ofAdd_nsmul]

end Weights

section Simple

variable [Simple V]

/-- The coefficient map of a form on an irreducible representation is zero or injective. -/
theorem injective_coeffMap {v : V} (hv : coeffMap V ξ v ≠ 0) :
    Function.Injective (coeffMap V ξ) := by
  refine LinearMap.ker_eq_bot.1 ((FDComod.eq_bot_or_eq_top_of_simple V _
    fun ψ v hv => ?_).resolve_right fun h => hv (LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) v))
  rw [LinearMap.mem_ker] at hv ⊢
  rw [FDComod.coeffMap_act, hv, map_zero]

/-- If one coefficient of a form on an irreducible representation has a character, all have. -/
theorem coeffMap_mem_oppositeFunctions {v : V} (hv : v ≠ 0)
    (h : coeffMap V ξ v ∈ oppositeFunctions φ l d n) (w : V) :
    coeffMap V ξ w ∈ oppositeFunctions φ l d n := by
  have hst (ψ : H →ₗ[k] k) (w : V) (hw : w ∈ (oppositeFunctions φ l d n).comap (coeffMap V ξ)) :
      act ψ V w ∈ (oppositeFunctions φ l d n).comap (coeffMap V ξ) := by
    rw [Submodule.mem_comap] at hw ⊢
    rw [FDComod.coeffMap_act]
    exact regAct_mem_oppositeFunctions hw ψ
  have h₁ := (FDComod.eq_bot_or_eq_top_of_simple V _ hst).resolve_left fun h₁ =>
    hv ((Submodule.mem_bot k).1 (h₁ ▸ h))
  exact Submodule.mem_comap.1 (h₁ ▸ Submodule.mem_top)

end Simple

section Reductive

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **All functions with a character are coefficients** of one form. -/
theorem IsCellFunction.mem_range_coeffMap (hH : IsReductive k H) (hd : IsCellFunction φ l d g)
    (hμ : φ d = AddMonoidAlgebra.single μ 1)
    (hξ : ∀ v, coeffMap V ξ v ∈ oppositeFunctions φ l d n)
    (hV : d ^ n ∈ LinearMap.range (coeffMap V ξ)) {f : H} (hf : f ∈ oppositeFunctions φ l d n) :
    f ∈ LinearMap.range (coeffMap V ξ) := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  let W : Submodule k H := FDComod.orbitSpan f ⊔ LinearMap.range (coeffMap V ξ)
  have hW (ψ : H →ₗ[k] k) (w : H) (hw : w ∈ W) : FDComod.regAct ψ w ∈ W := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (FDComod.regAct_mem_orbitSpan f ψ hx)
      (FDComod.regAct_mem_range_coeffMap V ξ ψ hy)
  have hWE : W ≤ oppositeFunctions φ l d n := by
    refine sup_le ?_ (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun v _ => hξ v))
    rintro _ ⟨ψ, rfl⟩
    exact regAct_mem_oppositeFunctions hf ψ
  let M := FDComod.regularSub W hW
  let ι : M →ₗ[k] H := FDComod.regularSubIncl W hW
  let U : Submodule k M := (LinearMap.range (coeffMap V ξ)).comap ι
  have hι (ψ : H →ₗ[k] k) (x : M) : ι (act ψ M x) = FDComod.regAct ψ (ι x) :=
    FDComod.regularSubIncl_act W hW ψ x
  have hU (ψ : H →ₗ[k] k) (x : M) (hx : x ∈ U) : act ψ M x ∈ U := by
    rw [Submodule.mem_comap, hι]
    exact FDComod.regAct_mem_range_coeffMap V ξ ψ hx
  obtain ⟨U', hUU', hU'⟩ := hH.isActSemisimple M U hU
  -- all values of the functions in the complement vanish
  have h₀ (x : M) (hx : x ∈ U') : Coalgebra.counit (R := k) (ι x) = 0 := by
    have h := hd.coeffMap_act_weightFunctional hμ (V := M) (ξ := Coalgebra.counit ∘ₗ ι)
      (fun y => hWE ((FDComod.coeffMap_counit_comp W hW y).symm ▸
        FDComod.regularSubIncl_mem W hW y)) x
    rw [FDComod.coeffMap_counit_comp] at h
    have h₁ := (Submodule.disjoint_def.1 hUU'.disjoint) (act (weightFunctional φ (n • μ)) M x)
      (Submodule.mem_comap.2 (h ▸ Submodule.smul_mem _ _ hV)) (hU' _ x hx)
    rw [h₁, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_right (pow_ne_zero n hd.ne_zero)
  have h₁ : U' = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    refine FDComod.regularSubIncl_injective W hW (((Module.forall_dual_apply_eq_zero_iff k _).1
      fun ψ => ?_).trans (map_zero _).symm)
    rw [← FDComod.counit_regAct, ← FDComod.regularSubIncl_act]
    exact h₀ _ (hU' ψ x hx)
  obtain ⟨x, hx⟩ := FDComod.exists_regularSubIncl_eq W hW
    (Submodule.mem_sup_left (FDComod.self_mem_orbitSpan f))
  have hxU : x ∈ U := (eq_top_of_isCompl_bot (h₁ ▸ hUU')) ▸ Submodule.mem_top
  exact hx ▸ hxU

end Reductive

end MainEquivalence
