/-
The quantum traces of the R-matrix in the centre of the quantum group.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Action
import Canon.Lemmas.StatementNotions.GenusOne.ClassTraces
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction
import Canon.Lemmas.StatementNotions.SmallHopf.AntipodeSquare

/-!
# The Harish-Chandra centre of the quantum group

The quantum traces of `R₂₁ R`, with its first leg on an object of `Rep_q(G)`, are central elements
of the quantum group `U` at a root of unity.  They depend on the character of the object only, and
are the values of an algebra map on the invariant functions on the torus.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.entriesOf_trace_mem_center`: quantum traces over a Hopf
  algebra are central.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_centralTrace`: the algebra map from the
  invariant functions on the torus.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

section Generic

variable {k H B V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] {φ : H →ₐ[k] B} {ρ : H →ₐ[k] Module.End k V}

/-- The coadjoint action on the traces that an element implementing the square of the antipode
twists. -/
theorem trace_mul_conjMap {g : Module.End k V}
    (hg : ∀ h, ρ h * g = g * ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k h))) (h : H)
    (x : Module.End k V) :
    LinearMap.trace k V (g * conjMap ρ h x) = counit (R := k) h * LinearMap.trace k V (g * x) := by
  have h1 : ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).right i) * g *
      ρ (HopfAlgebra.antipode k ((ℛ k h).left i)) = counit (R := k) h • g := by
    simp only [hg, mul_assoc, ← map_mul, ← HopfAlgebra.antipode_mul_antidistrib]
    rw [← Finset.mul_sum, ← map_sum, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul, map_smul,
      HopfAlgebra.antipode_one, map_smul, map_one, mul_smul_comm, mul_one]
  rw [conjMap_apply ρ _ _ _ (ℛ k h).eq, Finset.mul_sum, map_sum, ← smul_eq_mul, ← map_smul,
    ← smul_mul_assoc, ← h1, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, LinearMap.trace_mul_comm]
  simp only [mul_assoc]

/-- **Quantum traces of matrices that commute with a Hopf algebra** commute with it. -/
theorem commute_entriesOf_trace {X : Module.End k V ⊗[k] B}
    (hX : ∀ h, Commute X (Algebra.TensorProduct.map ρ φ (comul h))) {g : Module.End k V}
    (hg : ∀ h, ρ h * g = g * ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k h))) (h : H) :
    Commute (φ h) (entriesOf X (LinearMap.trace k V ∘ₗ LinearMap.mulLeft k g)) := by
  refine (forall_innerAct_eq_iff φ).1 (fun h => ?_) h
  have hent (f : B →ₗ[k] B) (X : Module.End k V ⊗[k] B) (ξ : Module.Dual k (Module.End k V)) :
      entriesOf (f.lTensor _ X) ξ = f (entriesOf X ξ) := by
    induction X with
    | zero => simp
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
    | tmul e a => simp [entriesOf_tmul]
  rw [← hent, lTensor_innerAct φ ρ hX]
  refine (entriesOf_map_left _ _ _).trans ?_
  rw [← map_smul]
  exact congrArg (entriesOf X) (LinearMap.ext fun x => trace_mul_conjMap hg h x)

/-- **Quantum traces of the double R-matrix** are central. -/
theorem IsRMatrixOn.entriesOf_trace_mem_center {L L' : Module.End k V ⊗[k] H}
    (h : IsRMatrixOn ρ L L') {g : Module.End k V}
    (hg : ∀ h, ρ h * g = g * ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k h))) :
    entriesOf (L' * L) (LinearMap.trace k V ∘ₗ LinearMap.mulLeft k g) ∈
      Subalgebra.center k H := by
  refine Subalgebra.mem_center_iff.2 fun u =>
    commute_entriesOf_trace (φ := AlgHom.id k H) (fun u => ?_) hg u
  change Commute (L' * L) (firstLeg ρ u)
  rw [Commute, SemiconjBy, mul_assoc, h.lower_mul, ← mul_assoc, h.upper_mul, mul_assoc]

end Generic

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

variable (D) in
/-- The pivotal element in the quantum group. -/
theorem rep_K_twoRhoCoweight (V : FreeLusztigRep G ℂ q) :
    rep V (K G q (-G.twoRhoCoweight)) =
      weightAction D V.obj (Uq.latticeSpecialization.K ℂ _ q (-G.twoRho)) := by
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [weightAction_K, V.obj.scale_apply_of_mem _ hv]
  refine (V.obj.K_apply _ x v hv).trans ?_
  have h1 : -G.twoRho = Finsupp.linearCombination ℤ G.root
      (-Finsupp.equivFunOnFinite.symm G.cartan.twoRho) := by
    rw [map_neg, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i (n : ℤ) => n • G.root i) fun i => zero_smul _ _]
    rfl
  rw [h1, (bicharacter_linearCombination D _ _).2, map_neg]
  congr 3
  simp [Uq.rootSum, Finsupp.liftAddHom_apply, Finsupp.sum_fintype, ReductiveDatum.twoRhoCoweight]

namespace HalfRMatrix

variable [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}

/-- **The quantum traces of `R₂₁ R` are central.** -/
theorem entriesOf_quantumTrace_mem_center {V : FreeLusztigRep G ℂ q}
    (hR : IsRMatrixOn (weightAction D V.obj) (P.lowerMatrix V) (P.upperMatrix V)) :
    entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V) ∈ Subalgebra.center ℂ _ := by
  have hμ (i) : G.weightDatum.pairing i G.twoRho =
      G.weightDatum.pairing i (G.weightDatum.root i) := by
    change (G.cartan.d i : ℤ) * G.coroot i (∑ j, G.cartan.twoRho j • G.root j) =
      (G.cartan.d i : ℤ) * G.coroot i (G.root i)
    rw [G.coroot_sum_twoRho_smul_root, G.coroot_root, G.cartan.cartan_diag]
  rw [SmallHopf.quantumTrace, rep_K_twoRhoCoweight D]
  refine hR.entriesOf_trace_mem_center fun u => ?_
  rw [← map_mul, ← map_mul]
  refine congrArg _ ?_
  classical
  have h := Uq.latticeSpecialization.antipode_antipode (injective_rootSum_weightDatum G)
    G.isFiniteType (SmallHopf.isGoodValue (q := q)) hμ u
  rw [h, ← mul_assoc, ← mul_assoc, Uq.latticeSpecialization.K_mul_K, neg_add_cancel,
    Uq.latticeSpecialization.K_zero, one_mul]

variable [DecidableEq I]

/-- **The Harish-Chandra centre** of the quantum group. -/
theorem IsRMatrix.exists_centralTrace (hP : P.IsRMatrix)
    (hR : ∀ V, IsRMatrixOn (weightAction D V.obj) (P.lowerMatrix V) (P.upperMatrix V))
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    ∃ h : torusInvariants ℂ (Subgroup.closure (Set.range
        (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection)) →ₐ[ℂ]
        Uq.latticeSpecialization ℂ G.weightDatum q,
      (∀ f u, h f * u = u * h f) ∧
      ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
        entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V) := by
  obtain ⟨h, hh⟩ := exists_classTrace hD SmallHopf.antipode_antipode (hP.isLoopFamily D)
  refine ⟨h, fun f u => ?_, hh⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_repCharacter q (mem_torusInvariants_iff.1 f.2))
  have h1 : f = c.sum fun V a => a • ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ :=
    Subtype.ext (by rw [← hc]; simp [Finsupp.sum])
  refine (Subalgebra.mem_center_iff (R := ℂ).1 ?_ u).symm
  rw [h1, map_finsuppSum]
  refine sum_mem fun V _ => ?_
  simp only [map_smul, hh]
  exact Subalgebra.smul_mem _ (entriesOf_quantumTrace_mem_center (hR V)) _

end HalfRMatrix

end StatementNotions.GenusOne

end
