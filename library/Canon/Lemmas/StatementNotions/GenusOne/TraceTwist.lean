/-
The quantum traces of a loop of the torus under the two factors of the moment map.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ConvolutionTrace
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixDouble
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction
import Canon.Lemmas.StatementNotions.SmallHopf.ConjugateTrace
import Canon.Lemmas.StatementNotions.SmallHopf.DualTrace

/-!
# The quantum traces under the two factors of the moment map of the torus

Let the moment map of the torus, extended to the quantum group, be the convolution product of the
map `l` of the loop `b` and of a map `r`.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.map_antipode_quantumTrace`: on the quantum traces
  `r` is `l` after the antipode.
-/

open TensorProduct QuantumGroup ChainFactorization WithConv
open FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

namespace StatementNotions.GenusOne

open SmallHopf (quantumTrace)

section Hopf

variable {k E H B : Type*} [Field k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H] [Ring B]
  [Algebra k B]

/-- The right factor of a convolution product of algebra maps. -/
private theorem eq_of_toConv_eq_mul {l r m : H →ₐ[k] B}
    (h : toConv m.toLinearMap = toConv l.toLinearMap * toConv r.toLinearMap) (u : H) :
    r u = LinearMap.mul' k B (TensorProduct.map (l.toLinearMap ∘ₗ HopfAlgebra.antipode k)
      m.toLinearMap (Coalgebra.comul u)) := by
  have h1 : toConv (l.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv l.toLinearMap = 1 := by
    have h2 := LinearMap.algHom_comp_convMul_distrib l (toConv (HopfAlgebra.antipode k))
      (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at h2
    exact (WithConv.ofConv_injective h2.symm).trans
      (WithConv.ofConv_injective (LinearMap.ext fun u => l.commutes _))
  have h2 : toConv r.toLinearMap =
      toConv (l.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv m.toLinearMap := by
    rw [h, ← mul_assoc, h1, one_mul]
  exact congrArg (fun f => f.ofConv u) h2

/-- The counit on the second place. -/
private theorem map_counit_eq_one {L : E ⊗[k] H}
    (h : secondLeg E ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) L = 1) :
    secondLeg E (Bialgebra.counitAlgHom k H) L = 1 := by
  have h1 := congr(secondLeg E (Bialgebra.counitAlgHom k H) $h)
  rw [map_one] at h1
  refine Eq.trans ?_ h1
  refine Eq.trans ?_ (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp _ _) L)
  congr 2
  ext u
  simp

/-- The trace of `g X` commutes with `K` if `g⁻¹ ⊗ K` commutes with `X`. -/
private theorem commute_entriesOf {t : Module.Dual k E} (ht : ∀ x y, t (x * y) = t (y * x))
    {g g' : E} (hg : g * g' = 1) (hg' : g' * g = 1) {K : H} {X : E ⊗[k] H}
    (h : Commute (g' ⊗ₜ[k] K) X) : Commute K (entriesOf X (t ∘ₗ LinearMap.mulLeft k g)) := by
  have h1 (X : E ⊗[k] H) : entriesOf (g' ⊗ₜ K * X) (t ∘ₗ LinearMap.mulLeft k (g * g)) =
        K * entriesOf X (t ∘ₗ LinearMap.mulLeft k g) ∧
      entriesOf (X * g' ⊗ₜ K) (t ∘ₗ LinearMap.mulLeft k (g * g)) =
        entriesOf X (t ∘ₗ LinearMap.mulLeft k g) * K := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, add_mul, map_add, LinearMap.add_apply, hx, hy, and_self]
    | tmul x u =>
      have h2 : g * (g' * x) = x := by rw [← mul_assoc, hg, one_mul]
      have h3 : t (g * (g * (x * g'))) = t (g * x) := by
        rw [ht, mul_assoc, mul_assoc, hg', mul_one]
      simp [entriesOf_tmul, h2, h3]
  exact (h1 X).1.symm.trans ((congrArg (entriesOf · _) h.eq).trans (h1 X).2)

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {D : RibbonDatum G ℂ q}

/-- The torus element of the sum of the positive roots. -/
private theorem weightAction_twoRho (V : FreeLusztigRep G ℂ q) :
    weightAction D V.obj (Uq.latticeSpecialization.K ℂ _ q G.twoRho) =
      SmallHopf.rep V (SmallHopf.K G q G.twoRhoCoweight) := by
  rw [weightAction_K]
  refine V.obj.linearMap_ext fun y v hv => ?_
  rw [V.obj.scale_apply_of_mem _ hv, SmallHopf.rep_K_apply V _ hv,
    ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root, D.form_symm]
  rfl

variable [Fact (G.IsFrobeniusOrder q)]

/-- The quantum trace of the moment map of the torus without its first factor `b`. -/
private theorem entriesOf_inv_mul_momentMatrix
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (V : FreeLusztigRep G ℂ q) :
    entriesOf (loopMatrix D 1 (.bInv 0) V * momentMatrix D 1 V)
        (quantumTrace G.twoRhoCoweight V) =
      entriesOf (loopMatrix D 1 (.b 0) (dualObj V)) (quantumTrace G.twoRhoCoweight _) := by
  have hb : loopMatrix D 1 (.bInv 0) V * loopMatrix D 1 (.b 0) V = 1 :=
    loopMatrix_inv_mul_loopMatrix (.b 0) V
  rw [← SmallHopf.entriesOf_inv_quantumTrace hD (isLoopFamily_loopMatrix ⟨0, .inr rfl⟩) hb,
    ← SmallHopf.entriesOf_conj_quantumTrace hD SmallHopf.antipode_antipode 0 V, momentMatrix,
    List.ofFn_succ, List.ofFn_zero, List.prod_singleton, handleMatrix,
    (ShortProofs.CharacterVariety.Vacuum.commute_twist_loopMatrix (.b 0) V).eq]
  simp only [← mul_assoc, hb, one_mul]

/-- **The quantum traces under the two factors of the moment map of the torus**: if it is the
product of `l`, the map of the loop `b`, and `r`, then `r` is `l` after the antipode on the quantum
traces. -/
theorem HalfRMatrix.IsRMatrix.map_antipode_quantumTrace (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {B : Type*} [Ring B] [Algebra ℂ B]
    {π : moduliAlgebra D 1 →ₐ[ℂ] B} {l r m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B}
    (hl : ∀ V, secondLeg _ l (P.matrix V) = secondLeg _ π (loopMatrix D 1 (.b 0) V))
    (hm : ∀ V, secondLeg _ m (P.matrix V) = secondLeg _ π (momentMatrix D 1 V))
    (hlr : toConv m.toLinearMap = toConv l.toLinearMap * toConv r.toLinearMap)
    (V : FreeLusztigRep G ℂ q) :
    letI c := entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ c) = c ∧
      r (HopfAlgebra.antipode ℂ c) = l c := by
  let c (V : FreeLusztigRep G ℂ q) := entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)
  have key (V) : HopfAlgebra.antipode ℂ (c (dualObj V)) = c V ∧
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (c V)) = c V ∧
        r (c V) = l (c (dualObj V)) := by
    let K := Uq.latticeSpecialization.K ℂ G.weightDatum q G.twoRho
    let K' := Uq.latticeSpecialization.K ℂ G.weightDatum q (-G.twoRho)
    have hK : K * K' = 1 := by
      rw [Uq.latticeSpecialization.K_mul_K, add_neg_cancel, Uq.latticeSpecialization.K_zero]
    have hK' : K' * K = 1 := by
      rw [Uq.latticeSpecialization.K_mul_K, neg_add_cancel, Uq.latticeSpecialization.K_zero]
    let g := SmallHopf.rep V (SmallHopf.K G q (-G.twoRhoCoweight))
    let g' := SmallHopf.rep V (SmallHopf.K G q G.twoRhoCoweight)
    have hg' : g' * g = 1 := by rw [← map_mul, SmallHopf.K_mul_K_neg, map_one]
    have hg : g * g' = 1 := by
      have h := SmallHopf.K_mul_K_neg (G := G) (q := q) (-G.twoRhoCoweight)
      rw [neg_neg] at h
      rw [← map_mul, h, map_one]
    have hV := hR.isRMatrixOn V
    have hf : firstLeg (weightAction D V.obj) K = g' ⊗ₜ K ∧
        firstLegOp (weightAction D V.obj) K = g' ⊗ₜ K := by
      have h : Coalgebra.comul (R := ℂ) K = K ⊗ₜ K := by
        classical exact Uq.latticeSpecialization.comul_K _ _ _ _
      simp [firstLeg, firstLegOp, h, K, g', weightAction_twoRho]
    have hL : Commute (g' ⊗ₜ[ℂ] K) (P.lowerMatrix V) := by
      have h := hV.lower_mul K
      rw [hf.1, hf.2] at h
      exact h.symm
    have hL' : Commute (g' ⊗ₜ[ℂ] K) (P.upperMatrix V) := by
      have h := hV.upper_mul K
      rw [hf.1, hf.2] at h
      exact h.symm
    obtain ⟨Q, hQ, -, hS, hrQ⟩ := exists_entriesOf_eq (E := Module.End ℂ V.obj.V)
      (t := LinearMap.trace ℂ _) (LinearMap.trace_mul_comm ℂ) hg hg' hK hK' (antipode_antipode G)
      hV.comul_lower hV.comul_upper (map_counit_eq_one hV.counit_lower)
      (map_counit_eq_one hV.counit_upper) hL hL' (eq_of_toConv_eq_mul hlr)
    have hQ' : c (dualObj V) = entriesOf Q (quantumTrace G.twoRhoCoweight V) :=
      (SmallHopf.entriesOf_inv_quantumTrace hD (hP.isLoopFamily D) hQ).symm
    refine ⟨(congrArg _ hQ').trans hS, ?_, hrQ.trans ?_⟩
    · have h : Commute K (c V) := commute_entriesOf (LinearMap.trace_mul_comm ℂ) hg hg'
        (hL'.mul_right hL)
      rw [antipode_antipode]
      change K * c V * K' = c V
      rw [h.eq, mul_assoc, hK, mul_one]
    · have h1 : secondLeg _ l Q = secondLeg _ π (loopMatrix D 1 (.bInv 0) V) := by
        have h := congr(secondLeg _ l $hQ)
        have h2 := congr(secondLeg _ π $(loopMatrix_mul_loopMatrix_inv (D := D) (.b 0) V))
        rw [map_mul, map_one] at h h2
        exact left_inv_eq_right_inv h ((congrArg (· * _) (hl V)).trans h2)
      calc _ = entriesOf (secondLeg _ π (loopMatrix D 1 (.bInv 0) V * momentMatrix D 1 V))
            (quantumTrace G.twoRhoCoweight V) := by
            rw [map_mul (secondLeg _ π), ← h1, ← hm]
            rfl
        _ = l (c (dualObj V)) := by
            rw [entriesOf_map, entriesOf_inv_mul_momentMatrix hD, ← entriesOf_map, ← hl,
              entriesOf_map]
  have h1 (V) : HopfAlgebra.antipode ℂ (c V) = c (dualObj V) := by
    rw [← (key V).1, (key _).2.1]
  have h2 : c (dualObj (dualObj V)) = c V :=
    (bijective_antipode G (q := q)).1 ((key _).1.trans (h1 V).symm)
  refine ⟨(key V).2.1, ?_⟩
  change r (HopfAlgebra.antipode ℂ (c V)) = l (c V)
  rw [h1, (key _).2.2, h2]

end StatementNotions.GenusOne

end
