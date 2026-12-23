import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.KernelTransport
import Canon.Other.Proofs.QuantumGroup.Bar

/-!
# The symmetry `T_i` on the negative half

Bar composed with the exchange of `E j` and `F j` conjugates `T_i` to its inverse. So `T_i` carries
the copy of `x` in `U⁻` to that of `y` exactly when, in the reading of
`Canon.NegativeHalf.IsBraidImage`, `x` is the image of `y`.

## Main statements

* `Canon.QuantumGroup.bar_flipHom_braidEquiv`
* `Canon.NegativeHalf.braidEquiv_toQuantumGroup_eq_iff`
-/

noncomputable section

open Finsupp (single)

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

open NegativeHalf (qVar_pow_ne_one)

private lemma barQ_qFactorial_qi (i : I) (n : ℕ) :
    barQ (qFactorial (qVar ^ D.d i) n) = qFactorial (qVar ^ D.d i) n := by
  rw [show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl, map_qFactorial,
    ← qFactorial_inv (qVar ^ D.d i)]
  congr 1
  ext
  simp [← inv_pow]

/-- Bar composed with the exchange of the generators conjugates `T_i` to its inverse. -/
theorem bar_flipHom_braidEquiv (i : I) (x : QuantumGroup D.rootLattice qVar) :
    bar (flipHom D.rootLattice qVar (braidEquiv D qVar_pow_ne_one i x)) =
      (braidEquiv D qVar_pow_ne_one i).symm (bar (flipHom D.rootLattice qVar x)) := by
  have hE : ∀ l, mk D.rootLattice qVar (FreeAlgebra.ι _ (Sum.inl l)) = E l := fun _ => rfl
  have hF : ∀ l, mk D.rootLattice qVar (FreeAlgebra.ι _ (Sum.inr (Sum.inl l))) = F l := fun _ => rfl
  have hK : ∀ γ, mk D.rootLattice qVar (FreeAlgebra.ι _ (Sum.inr (Sum.inr γ))) = K γ := fun _ => rfl
  induction x using induction_generators with
  | algebraMap r => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]
  | E j =>
    rw [braidEquiv_E, flipHom_E, bar_F, braidEquiv_symm_apply, revMap_F, braidEquiv_F, braidE,
      braidF, RootDatum.braidLift, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    by_cases h : j = i
    · subst h
      simp [show D.rootLattice.root j = single j 1 from rfl, hE, hF, hK]
    · simp only [if_neg h, Sum.elim_inl, Sum.elim_inr]
      simp [hE, hF, bar_smul, barQ_qFactorial_qi, mul_assoc]
      exact Finset.sum_congr rfl fun s _ => by
        rw [mul_comm (qFactorial _ _), revMap_pow, revMap_pow]
        simp
  | F j =>
    rw [braidEquiv_F, flipHom_F, bar_E, braidEquiv_symm_apply, revMap_E, braidEquiv_E, braidE,
      braidF, RootDatum.braidLift, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    by_cases h : j = i
    · subst h
      simp [show D.rootLattice.root j = single j 1 from rfl, hE, hF, hK]
    · simp only [if_neg h, Sum.elim_inl, Sum.elim_inr]
      simp [hE, hF, bar_smul, barQ_qFactorial_qi, mul_assoc]
      exact Finset.sum_congr rfl fun s _ => by
        rw [mul_comm (qFactorial _ _), revMap_pow, revMap_pow]
        simp
  | K γ => simp [braidEquiv_symm_apply, braidEquiv_K]

/-- Bar commutes with the exchange of the generators. -/
lemma bar_flipHom (x : QuantumGroup D.rootLattice qVar) :
    bar (flipHom D.rootLattice qVar x) = flipHom D.rootLattice qVar (bar x) := by
  induction x using induction_generators with
  | algebraMap r => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]
  | E j => simp
  | F j => simp
  | K γ => simp

end QuantumGroup

namespace NegativeHalf

open QuantumGroup

/-- `barEmbedding` is bar, the map to `U⁻` and the exchange of `E` and `F`. -/
lemma barEmbedding_eq_flipHom (x : NegativeHalf D) :
    barEmbedding D x = flipHom D.rootLattice qVar (toQuantumGroup D.rootLattice (bar x)) :=
  AlgHom.congr_fun (φ₁ := lift (D := D) (A := QuantumGroup D.rootLattice qVar) QuantumGroup.E
    fun _ _ h => QuantumGroup.quantumSerre_E h)
    (φ₂ := (flipHom D.rootLattice qVar).comp (toQuantumGroup D.rootLattice))
    (algHom_ext fun i => by simp) (bar x)

/-- `T_i` carries the copy of `x` in `U⁻` to that of `y` exactly when it carries `y` to `x` in the
reading of `IsBraidImage`. -/
theorem braidEquiv_toQuantumGroup_eq_iff {i : I} {x y : NegativeHalf D} :
    braidEquiv D qVar_pow_ne_one i (toQuantumGroup D.rootLattice x) =
      toQuantumGroup D.rootLattice y ↔ IsBraidImage D i y x := by
  have hinj : Function.Injective fun z : QuantumGroup D.rootLattice qVar =>
      QuantumGroup.bar (flipHom D.rootLattice qVar z) :=
    fun a b h => by
      simpa [QuantumGroup.bar_flipHom, flipHom_flipHom] using
        congrArg (fun z => flipHom D.rootLattice qVar (QuantumGroup.bar z)) h
  rw [← hinj.eq_iff]
  simp only [bar_flipHom_braidEquiv]
  simp only [QuantumGroup.bar_flipHom, ← toQuantumGroup_bar, ← barEmbedding_eq_flipHom,
    IsBraidImage, AlgEquiv.symm_apply_eq]
  exact eq_comm

end NegativeHalf

end Canon
