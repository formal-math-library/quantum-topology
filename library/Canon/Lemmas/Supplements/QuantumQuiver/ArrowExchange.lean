/-
The exchange of an arrow between two lines with its reverse.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusChart
import Canon.Lemmas.FurtherNotions.QuiverFrobenius.Lines
import Canon.Lemmas.QuantumGroup.FrobeniusPullback
import Canon.Lemmas.QuantumGroup.FullForm.WeightSpace
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.ShortProofs.QuiverReductionTests.ArrowInversion

/-!
# The exchange of an arrow with its reverse

For an arrow `x` between two lines and its reverse `y` the exchange of `x` and `y` fixes the moment
map, which is a function of `x y`.  It inverts the weights, so that quantum Frobenius after it is
not equivariant.

* `Supplements.exists_arrow_exchange`: the exchange.
* `Supplements.apply_mem_weightSpace`: equivariant maps multiply weights.
* `Supplements.eq_zero_of_isFrobeniusEquivariant`: a value that an equivariant map does not have.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open ShortProofs.QuiverReductionTests FurtherNotions.QuantumQuiver

namespace Supplements

/-- The exchange of an arrow between two lines with its reverse fixes the moment map. -/
theorem exists_arrow_exchange :
    ∃ τ : ArrowRing →ₐ[ℂ] ArrowRing, Function.Injective τ ∧
      τ (arrowGen (.inr 0)) = arrowGen (.inl 0) ∧
        ∀ v : Fin 2, τ (arrowMomentMap v) = arrowMomentMap v := by
  let x := arrowGen (.inl 0)
  let y := arrowGen (.inr 0)
  have h0 : arrowMomentMap 0 = 1 + y * x := arrowMomentMap_zero
  obtain ⟨τ, hτ⟩ := exists_locusPoint (k := ℂ) (Q := oneArrow) (d := fun _ => 1)
    (fun a => Matrix.of fun _ _ => Sum.elim (fun _ => y) (fun _ => x) a) fun e => by
      refine IsUnit.of_mul_eq_one (arrowMomentMap 1) (Eq.trans ?_ arrowMomentMap_mul)
      rw [mul_comm, h0]
      exact congrArg (_ * ·) ((Matrix.det_fin_one _).trans (by simp [Matrix.mul_apply]))
  have hx : τ x = y := hτ (.inl 0) 0 0
  have hy : τ y = x := hτ (.inr 0) 0 0
  have hτ0 : τ (arrowMomentMap 0) = arrowMomentMap 0 := by
    rw [h0, map_add, map_one, map_mul, hx, hy, mul_comm]
  refine ⟨τ, Function.LeftInverse.injective (g := τ) fun z => ?_, hy, Fin.forall_fin_two.2
    ⟨hτ0, ?_⟩⟩
  · suffices h : τ.comp τ = AlgHom.id ℂ _ from DFunLike.congr_fun h z
    refine Localization.algHom_ext (A := MvPolynomial (oneArrow.Entry fun _ => 1) ℂ)
      (Submonoid.powers (locusDeterminant ℂ oneArrow fun _ => 1)) (MvPolynomial.algHom_ext ?_)
    rintro ⟨a | a, i, j⟩ <;> obtain rfl : a = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _ <;>
      obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _ <;>
      obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    · exact (congrArg τ hx).trans hy
    · exact (congrArg τ hy).trans hx
  · have e := congrArg τ arrowMomentMap_mul
    rw [map_mul, hτ0, map_one] at e
    linear_combination arrowMomentMap 1 * e - τ (arrowMomentMap 1) * arrowMomentMap_mul

/-- **A map that is equivariant through quantum Frobenius multiplies weights** by the order of
`q`. -/
theorem apply_mem_weightSpace {N : ℕ} {q : ℂˣ} {Z A : Type*} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup A] [Module ℂ A] {f : Z →ₗ[ℂ] A}
    {σ : (gl N).envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ Z}
    {τ : LusztigUq (gl N).latticeDatum q →ₐ[ℂ] Module.End ℂ A}
    (hFr : (gl N).IsLusztigFrobenius q ((gl N).lusztigFrobenius q)) (hodd : Odd (orderOf q))
    (hf : ∀ u z, τ u (f z) = f (σ ((gl N).lusztigFrobenius q u) z)) {y : Fin N → ℤ} {z : Z}
    (hz : z ∈ envelopingAlgebra.weightSpace (gl N) ℂ σ y) :
    f z ∈ LusztigUq.weightSpace (gl N) q τ (orderOf q • y) := by
  refine LusztigUq.mem_weightSpace.2 fun μ => ⟨?_, fun n => ?_⟩
  · rw [← LusztigUq.ofRestricted_K]
    refine (hf _ z).trans ((congrArg f (IsQuantumFrobenius.pullback_K_apply σ
      ((gl N).quantumFrobenius q) μ z)).trans ?_)
    rw [map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
      Units.val_one, one_smul]
  · rw [hf, hFr.binom_apply hodd σ hz, map_smul f, map_nsmul, nsmul_eq_mul]

/-- **An equivariant map does not exchange an arrow between two lines with its reverse**: no
non-zero multiple of the `ℓ`-th power of the arrow is the value of the reverse arrow. -/
theorem eq_zero_of_isFrobeniusEquivariant {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {Z A : Type*} [Ring Z] [Algebra ℂ Z] [Ring A] [Algebra ℂ A]
    {g : oneArrow.MatrixFamily (fun _ => 1) Z} {G : oneArrow.MatrixFamily (fun _ => 1) A}
    {σ : GlModuleAlgebra (Q := oneArrow) (fun _ => 1) Z} (hσ : IsNaturalAction g σ)
    {ρ : QuantumGlModuleAlgebra (Q := oneArrow) q (fun _ => 1) A} (hρ : IsStandardAction G ρ)
    {φ : Z →ₐ[ℂ] A} (h : IsFrobeniusEquivariant σ ρ φ) {c : ℂ}
    (hc : φ (g (.inr 0) (0 : Fin 1) (0 : Fin 1)) = c • G (.inl 0) (0 : Fin 1) (0 : Fin 1) ^ ℓ) :
    φ (g (.inr 0) (0 : Fin 1) (0 : Fin 1)) = 0 := by
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  have hFr := isLusztigFrobenius_of_isFrobeniusOrder (G := gl 1)
    ⟨hℓ1, hℓ, fun _ => Nat.coprime_one_right _⟩
  have hy : g (.inr 0) (0 : Fin 1) (0 : Fin 1) ∈ envelopingAlgebra.weightSpace (gl 1) ℂ
      (σ.atVertex (0 : Fin 2)).act (fun _ => -1) := envelopingAlgebra.mem_weightSpace.2 fun μ =>
    (hσ.act_h (0 : Fin 2) (.inr (0 : Fin 1)) (0 : Fin 1) (0 : Fin 1) μ).trans (by
      rw [vertexWeight_eq, vertexWeight_eq, ← map_sub]
      exact congrArg (fun y => ((μ y : ℤ) : ℂ) • _) (Lines.entryWeight_inr (0 : Fin 2)))
  have h₁ := apply_mem_weightSpace hFr hℓ (f := φ.toLinearMap) (h (0 : Fin 2)) hy
  have hx := Lines.entryWeight_inl (0 : Fin 2) ▸
    Weights.entry_mem_weightSpace hρ (0 : Fin 2) ⟨.inl (0 : Fin 1), (0 : Fin 1), (0 : Fin 1)⟩
  have hp : ∀ n : ℕ, G (.inl 0) (0 : Fin 1) (0 : Fin 1) ^ n ∈
      LusztigUq.weightSpace (gl 1) q (ρ.fullAtVertex (0 : Fin 2)).act (n • fun _ => 1) :=
    fun n => by
    induction n with
    | zero => simpa using LusztigUq.one_mem_weightSpace (ρ.fullAtVertex (0 : Fin 2))
    | succ n ih =>
      rw [pow_succ, succ_nsmul]
      refine LusztigUq.mul_mem_weightSpace ih ?_
      convert hx using 1
      simp
  have h₂ := Submodule.smul_mem _ c (hp (orderOf q))
  rw [← hc] at h₂
  refine Submodule.disjoint_def.1 ((LusztigUq.iSupIndep_weightSpace _).pairwiseDisjoint ?_) _ h₁ h₂
  intro e
  have := congrFun e 0
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  omega

end Supplements

end
