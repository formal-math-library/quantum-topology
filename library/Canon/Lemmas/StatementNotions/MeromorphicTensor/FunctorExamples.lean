/-
The action of Gautam and Toledano Laredo on isomorphic modules.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.FurtherProofs.GautamToledanoLaredo.Functor
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftExamples

/-!
# The action of Gautam and Toledano Laredo on isomorphic modules

Isomorphic modules over the Yangian have isomorphic images, also when one of them is not given as an
object of the category of modules, and the constants `c_i^±` scale the operators `X^±_{i,k}`.

## Main results

* `StatementNotions.MeromorphicTensor.apply_symm_smul`: isomorphic modules have isomorphic images.
* `StatementNotions.MeromorphicTensor.const_smul_symm_x`: the dependence on the constants.
* `StatementNotions.MeromorphicTensor.exists_linearEquiv_eval`: the evaluation modules are in the
  domain of the functor.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open CategoryTheory QuantumGroup Yangian FurtherProofs.GautamToledanoLaredo
open scoped ModuleCat

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}

/-- A non-congruent module is isomorphic to an object of the category of modules. -/
theorem exists_linearEquiv_obj {V : Type} [AddCommGroup V] [mV : Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] (h : IsNonCongruentModule C ħ V) :
    ∃ M : ObjectProperty.FullSubcategory
      (fun V : ModuleCat.{0} (Yangian C ħ) => IsNonCongruentModule C ħ V),
      Nonempty (V ≃ₗ[Yangian C ħ] M.obj) := by
  obtain rfl : mV = Module.compHom V (algebraMap ℂ (Yangian C ħ)) :=
    Module.ext (funext₂ fun r v => (algebraMap_smul (Yangian C ħ) r v).symm)
  exact ⟨⟨.of _ V, h⟩, ⟨.refl _ _⟩⟩

/-- An isomorphism onto an object of the category of modules is linear. -/
theorem exists_linearEquiv {A W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
    [Module A W] [IsScalarTower ℂ A W] {M : ModuleCat.{0} A} (f : W ≃ₗ[A] M) :
    ∃ j : W ≃ₗ[ℂ] M, ∀ (a : A) w, j (a • w) = a • j w :=
  ⟨f.toAddEquiv.toLinearEquiv fun r w => by
    rw [← algebraMap_smul A r w]
    exact f.map_smul _ w, f.map_smul⟩

section

variable {V W W' : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [AddCommGroup W'] [Module ℂ W'] [Module (QuantumAffine C q) W'] {e : V ≃ₗ[ℂ] W}
  (he : IsGTLAction (q := q) C ħ c e)

include he

/-- An action may be moved along an isomorphism of modules over the quantum loop algebra. -/
theorem isGTLAction_trans (j : W ≃ₗ[ℂ] W')
    (hj : ∀ (a : QuantumAffine C q) w, j (a • w) = a • j w) :
    IsGTLAction (q := q) C ħ c (e.trans j) where
  irrational := he.irrational
  nonCongruent := he.nonCongruent
  q_eq := he.q_eq
  cHalf_smul w := by
    obtain ⟨w, rfl⟩ := j.surjective w
    rw [← hj, he.cHalf_smul]
  const := he.const
  apply_x s i k m v hv φ := by simpa [← hj] using he.apply_x s i k m v hv φ
  apply_phi i v φ := by simpa [← hj] using he.apply_phi i v φ
  algebraMap_smul a w := by
    obtain ⟨w, rfl⟩ := j.surjective w
    rw [← hj, he.algebraMap_smul, map_smul]

open GTL in
/-- If `V` is isomorphic to `M`, then the quantum loop algebra acts in the same way on the images of
`V` and `M`. -/
theorem apply_symm_smul [Fintype I] [IsScalarTower ℂ (QuantumAffine C q) W]
    {M : ModuleCat.{0} (Yangian C ħ)} {N : ModuleCat.{0} (QuantumAffine C q)} {g : M ≃ₗ[ℂ] N}
    (hM : IsGTLAction (q := q) C ħ c g) (f : V ≃ₗ[Yangian C ħ] M) (a : QuantumAffine C q) (v : V) :
    g (f (e.symm (a • e v))) = a • g (f v) := by
  have hħ0 := ne_zero_of_irrational he.irrational
  have := hM.nonCongruent.1
  have := he.nonCongruent.1
  have hS := isNonCongruent_xiPoles hħ0 hM.nonCongruent
  have hb := hasBoundIn_xiPoles (C := C) hħ0 M
  have hbV := hasBoundIn_of_injective hb (g := f.toLinearMap) f.injective
  obtain ⟨W', ⟨k⟩⟩ : ∃ W' : ModuleCat.{0} (QuantumAffine C q),
    Nonempty (W ≃ₗ[QuantumAffine C q] W') := ⟨.of _ W, ⟨.refl _ _⟩⟩
  obtain ⟨j, hj⟩ := exists_linearEquiv k
  have e₁ := eq_gtlHom hS hM.q_eq hM.irrational hM.const hbV W' (e.trans j)
    (isGTLAction_trans he j hj) a v
  have e₂ := eq_gtlHom hS hM.q_eq hM.irrational hM.const hb _ g hM a (f v)
  have e₃ := gtlHom_natural hS hM.q_eq hM.irrational hM.const hbV hb
    (g := f.toLinearMap.restrictScalars ℂ) (fun y v => f.map_smul y v) a v
  refine g.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, e₂]
  refine Eq.trans ?_ e₃
  rw [← e₁]
  simp [← hj]

/-- On the eigenvectors of `ξ_{i,0}` the operators `X^±_{i,k}` are proportional to `c_i^±`. -/
theorem const_smul_symm_x {e' : V ≃ₗ[ℂ] W'} {c' : Bool → I → ℂ}
    (he' : IsGTLAction (q := q) C ħ c' e') (s : Bool) (i : I) (k : ℤ) {m : ℂ} {v : V}
    (hv : xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v) :
    c' s i • e.symm (QuantumAffine.x C q (if s then 1 else -1) i k • e v) =
      c s i • e'.symm (QuantumAffine.x C q (if s then 1 else -1) i k • e' v) := by
  have := he.nonCongruent.1
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨ε, h₁, h₂⟩ := ((he.apply_x s i k m v hv φ).and (he'.apply_x s i k m v hv φ)).exists
  rw [φ.map_sub, φ.map_smul, φ.map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul]
  ring

end

open YangianEvalSlTwo

/-- The evaluation modules of the Yangian of `sl(2)` are isomorphic to objects of the domain of the
functor. -/
theorem exists_linearEquiv_eval {h : ℂ} (hh : h ≠ 0) (a : ℂ) :
    ∃ M : ObjectProperty.FullSubcategory (fun V : ModuleCat.{0} (Yangian CartanDatum.slTwo h) =>
        IsNonCongruentModule CartanDatum.slTwo h V),
      Nonempty (Eval h a ≃ₗ[Yangian CartanDatum.slTwo h] M.obj) := by
  refine exists_linearEquiv_obj ⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ)),
    fun s i x hx y hy n hn => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hp : xPoles CartanDatum.slTwo h (Eval h a) s 0 = {a} := by
    rw [xPoles, RationalSeries.poles_const_smul hh,
      show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
    cases s
    · exact RationalSeries.poles_pow_smul a (evalEnd_ne_zero 1 0 (by simp))
    · exact RationalSeries.poles_pow_smul a (evalEnd_ne_zero 0 1 (by simp))
  rw [hp, Set.mem_singleton_iff] at hx hy
  rw [hx, hy, sub_self] at hn
  exact_mod_cast hn.symm

end StatementNotions.MeromorphicTensor

end
