/-
A function whose value under the quantum Frobenius map dies on the closed torus vanishes at the
representations of finite order.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Criterion
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral
import Canon.Lemmas.StatementNotions.TwistedTrace.Boundary
import Canon.Lemmas.StatementNotions.TwistedTrace.BoundaryTrace
import Canon.Lemmas.StatementNotions.TwistedTrace.Casimir
import Canon.Lemmas.StatementNotions.TwistedTrace.CasimirValue
import Canon.Lemmas.StatementNotions.TwistedTrace.CommutingLoops
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreCasimir
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreExists
import Canon.Lemmas.StatementNotions.TwistedTrace.Functional
import Canon.Lemmas.StatementNotions.TwistedTrace.Nakayama
import Canon.Lemmas.StatementNotions.TwistedTrace.Symmetry
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusPoint
import Canon.Lemmas.StatementNotions.TwistedTrace.TraceNeZero

/-!
# Genus one: the kernel of the quantum Frobenius map of the closed torus

Let the value of a function `f` under the quantum Frobenius map of the torus with a boundary lie in
the ideal of the moment map.  Then `f` vanishes at every representation of the fundamental group
that sends one loop to a point of finite order, prime to that of `q`, of the torus of the group: the
value of `f` times the trace of a symmetry of the algebra of the other loop is zero, and this trace
does not vanish.

* `StatementNotions.TwistedTrace.eval_eq_zero`
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf
open AffineGroup StatementNotions.CommutingPairs QuantumGroup.ReductiveDatum.envelopingAlgebra
open ShortProofs.GoodLocus ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]

/-- A function whose value under the quantum Frobenius map of the torus with a boundary lies in the
ideal of the moment map **vanishes at the representations** that send one loop to a point of finite
order, prime to that of `q`, of the torus of the group. -/
theorem eval_eq_zero (hθ : IsDoubleBraidingTwist D)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
    (hFr : IsFrobeniusMap D 1 Fr) {f : FramedRing (ClassicalFunctions G) 1}
    (hf : Fr f ∈ momentIdeal D 1) {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ₀ : ∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
      φ₀ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v))
    (ρ : Representation (ClassicalFunctions G) 1) {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} {m : ℕ}
    (hm : 0 < m) (hmq : m.Coprime (orderOf q)) (hτ : τ ^ m = 1)
    (hρ : ρ.1 (.inl 0) = torusPoints φ₀ τ) :
    ρ.eval (RepRing.mk (ClassicalFunctions G) 1 f) = 0 := by
  let π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ :=
    ρ.eval.comp (RepRing.mk (ClassicalFunctions G) 1)
  have hπ0 : ∀ j ∈ relationIdeal (ClassicalFunctions G) 1, π j = 0 := fun j hj => by
    have h : RepRing.mk (ClassicalFunctions G) 1 j = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hj
    exact (congrArg ρ.eval h).trans (map_zero _)
  have hπ1 : π = framedLift ρ.1 := AlgHom.ext fun _ => rfl
  have hπ : Points.map π (universalPoint (ClassicalFunctions G) 1 (.inl 0)) = torusPoints φ₀ τ := by
    rw [hπ1, map_framedLift_universalPoint, hρ]
  obtain ⟨c, hcm, hc⟩ := exists_character hφ₀ hmq hτ hπ
  -- the character of the square of the antipode
  let γ : Multiplicative Λ →* ℂˣ :=
    { toFun := fun x => D.bicharacter x.toAdd G.twoRho
      map_one' := by simp [RibbonDatum.bicharacter]
      map_mul' := fun x y => by simp [RibbonDatum.bicharacter, zpow_add] }
  have hγ : ∀ x : Λ, γ (.ofAdd x) = D.bicharacter x G.twoRho := fun x => rfl
  have hγ' : ∀ x : Λ, γ (.ofAdd (orderOf q • x)) = 1 := fun x => hD x _
  obtain ⟨C, _, _, X, hX⟩ := exists_isFibre hD hFr π
  obtain ⟨l, hl0, hl, hl'⟩ := exists_isRightIntegralOn (G := G) (q := q)
  obtain ⟨t₀, ht0, ht₀⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  let t : SmallHopf G q := (l t₀)⁻¹ • t₀
  have hlt₀ : l t₀ ≠ 0 := hl.apply_isLeftIntegral_ne_zero hl0 ht₀ ht0
  have ht : Hopf.IsLeftIntegral ℂ t := fun x => by
    rw [mul_smul_comm, ht₀, smul_comm]
  have hlt : l t = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlt₀]
  have htne : t ≠ 0 := fun h => one_ne_zero (hlt.symm.trans (by rw [h, map_zero]))
  obtain ⟨n, hn⟩ := hX.exists_quotient
  obtain ⟨w, ω, hω1, hw, hω, hw0⟩ := hX.exists_functional hD hFr ht ((isUnimodular t).1 ht)
  have hK := hX.tmul_mul_eq_mul_tmul hD hl hl' hn
  have hwK := hX.rid_lTensor_eq hω1 hw hn l
  rw [hlt, one_smul] at hwK
  have : FiniteDimensional ℂ C := finite_of_casimir hK hwK
  have : Nontrivial C := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hw0 htne (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
  have hs := hc γ hγ'
  -- the symmetries of the fibre
  have h1 : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
      torusScale γ⁻¹ (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ) =
        (1 : Module.End ℂ (pullFree hq.1 F).obj.V ⊗[ℂ] ℂ) := fun F _ => by
    have h2 := (hc γ⁻¹ (fun x => by rw [MonoidHom.inv_apply, hγ', inv_one]) F).symm.trans
      (hc 1 (fun x => rfl) F)
    have h3 := congrArg (torusScale c⁻¹ (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ) * ·) h2
    have e1 : c⁻¹ * (c * γ⁻¹) = γ⁻¹ := inv_mul_cancel_left c γ⁻¹
    have e2 : c⁻¹ * (c * 1) = 1 := inv_mul_cancel_left c 1
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← torusScale_mul, e1, e2,
      torusScale_one, Algebra.TensorProduct.one_def] using h3
  obtain ⟨Θ, hΘ⟩ := hX.exists_torusHom (c := c * γ) fun F _ => hs F ▸ commute_loopPoint hπ0 F
  obtain ⟨ν, hν⟩ := hX.exists_torusHom (c := γ⁻¹) fun F _ => by
    rw [h1 F]
    exact Commute.one_left _
  have hνw : ∀ a b, w (a * b) = w (b * ν.toLinearMap a) :=
    hX.apply_mul_eq hD hw hω hγ fun V => by
      have e1 : γ⁻¹⁻¹ = γ := inv_inv γ
      exact (hν V).trans (by rw [e1])
  have hΘ' : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) (ν.comp Θ) (X V) =
      (torusScale c V ⊗ₜ[ℂ] 1) * X V * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1) := fun V => by
    have h2 : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) (ν.comp Θ) (X V) =
        Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) ν
          (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) Θ (X V)) :=
      AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp ν Θ) _
    rw [h2, hΘ, map_mul, map_mul, hν, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]
    simp only [AlgHom.id_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← torusScale_mul]
    have e1 : c * γ * γ⁻¹ = c := mul_inv_cancel_right c γ
    have e2 : γ⁻¹⁻¹ * (c * γ)⁻¹ = c⁻¹ := (mul_inv_rev (c * γ) γ⁻¹).symm.trans (congrArg _ e1)
    rw [mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← torusScale_mul, e1,
      e2, ← mul_assoc]
  have htr := apply_mul'_rTensor_eq_trace hK hwK hνw Θ.toLinearMap
  have htr0 := hX.trace_ne_zero hm hmq hcm hΘ'
  -- the criterion
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Module.Dual ℂ (Module.End ℂ P.obj.V), ∀ a, ξ (rep P a) = l a := by
    obtain ⟨r, hr⟩ := (rep P).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hP)
    exact ⟨l ∘ₗ r, fun a => congrArg l (LinearMap.congr_fun hr a)⟩
  obtain ⟨E, hE, hEm⟩ := hX.exists_linearMap_momentMatrix hθ hD hFr hs
  let _ : Module (FramedRing (ClassicalFunctions G) 1) ℂ :=
    Module.compHom ℂ (π : FramedRing (ClassicalFunctions G) 1 →+* ℂ)
  have hsm : ∀ (j : FramedRing (ClassicalFunctions G) 1) (z : ℂ), j • z = π j * z :=
    fun _ _ => rfl
  have key := smul_apply_eq_zero hFr (range_le_center hD hFr) hD hl hl' hξ (N := ℂ)
    (fun j hj z => by rw [hsm, hπ0 j hj, zero_mul]) (w ∘ₗ E).toAddMonoidHom
    (fun f a => by
      rw [hsm]
      change w (E (Fr f * a)) = π f * w (E a)
      rw [hE, map_smul, smul_eq_mul]) hf 1
  have hEξ : ∀ m : Module.End ℂ P.obj.V ⊗[ℂ] moduliAlgebra D 1,
      E (entriesOf m ξ) = entriesOf (E.lTensor _ m) ξ := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => rw [LinearMap.lTensor_tmul, entriesOf_tmul, entriesOf_tmul, map_smul]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hval : w (E (entriesOf (momentMatrix D 1 P) ξ)) =
      LinearMap.trace ℂ C (ν.comp Θ).toLinearMap := by
    rw [hEξ, hEm, hX.entriesOf_boundary_eq hξ hn hΘ, htr]
    rfl
  rw [hsm, mul_one] at key
  exact (mul_eq_zero.1 key).resolve_right (hval.trans_ne htr0)
end StatementNotions.TwistedTrace
