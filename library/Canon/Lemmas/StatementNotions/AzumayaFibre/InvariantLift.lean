/-
Invariants of the small quantum group near a good representation.
-/
import Canon.Lemmas.Checks.CharacterVariety.ClosedOrbits
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object
import Canon.Lemmas.StatementNotions.AzumayaFibre.Centre
import Canon.Lemmas.StatementNotions.AzumayaFibre.ClosedOrbit
import Canon.Lemmas.StatementNotions.AzumayaFibre.RootLattice
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.Lemmas.StatementNotions.QuantumReduction.Finite

/-!
# Lifting invariants of the small quantum group

An element of the moduli algebra that is invariant under the small quantum group lies in a
finite-dimensional representation of `G`, whose weights are in the root lattice.  The centre of `G`
acts trivially on it, so at a good representation `ρ` it is the value of an equivariant function on
the representations, and this function is an invariant of the quantum group modulo the moment ideal.

* `StatementNotions.AzumayaFibre.exists_invariant_sub_mem`.
-/

noncomputable section

open AffineGroup ChainFactorization ClassicalCharacterVariety Coalgebra QuantumGroup ReductiveDatum
open envelopingAlgebra TensorProduct
open FurtherTheory.CharacterVariety FurtherNotions.ModuliAlgebra
open ShortProofs.CharacterVariety ShortProofs.GoodLocus StatementNotions.QuantumReduction

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The action on a stable subspace. -/
private def subAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V) (P : Submodule ℂ V)
    (hP : ∀ a, ∀ w ∈ P, ρ a w ∈ P) : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ P where
  toFun a := (ρ a).restrict (hP a)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun v => Subtype.ext (by simp)

/-- A stable subspace of finite dimension of an object of `Rep(G)`. -/
private def subRep (V : ClassicalRep G ℂ) (P : Submodule ℂ V.V) [Module.Finite ℂ P]
    (hP : ∀ a, ∀ w ∈ P, V.ρ a w ∈ P) : ClassicalRep G ℂ where
  V := P
  ρ := subAction V.ρ P hP
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := by
    refine eq_top_iff.2 fun w _ => ?_
    have h : P ≤ (⨆ x, weightSpace G ℂ (subAction V.ρ P hP) x).map P.subtype :=
      (le_iSup_inf_weightSpace V.ρ V.iSup_weightSpace P fun μ => hP _).trans <|
        iSup_le fun x z hz => ⟨⟨z, hz.1⟩, Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun μ =>
          Subtype.ext (mem_weightSpace.1 hz.2 μ)), rfl⟩
    obtain ⟨z, hz, hzw⟩ := h w.2
    rwa [← Subtype.ext (a1 := z) (a2 := w) hzw]

/-- An invariant of the small quantum group lies in a finite-dimensional representation of `G` with
weights in the root lattice. -/
private theorem exists_rep (hGq : SatisfiesRootOfUnityAssumption G q) {a : moduliAlgebra D g}
    (ha : ∀ h : G.smallSubalgebra q, (moduliAlgebra.action D g).act h a = counit (R := ℂ) h • a) :
    ∃ (L : ClassicalRep G ℂ) (_ : Module.Finite ℂ L.V) (j : L.V →ₗ[ℂ] moduliAlgebra D g) (v : L.V),
      j v = a ∧
      (∀ h v, (moduliAlgebra.action D g).act h (j v) = j (L.ρ (G.quantumFrobenius q h) v)) ∧
      ∀ x : Λ, weightSpace G ℂ L.ρ x ≠ ⊥ → x ∈ Submodule.span ℤ (Set.range G.root) := by
  have hq := hGq.isFrobeniusOrder
  let W := moduliObject D g
  let E := frobeniusPushforwardRep hq W
  let a₀ : E.V := ⟨toRep D g a, fun h hh => (rho_toRep D g h a).trans <| (congrArg (toRep D g)
    ((ha ⟨h, hh⟩).trans (congrArg (· • a) (SmallHopf.counit_coe G q ⟨h, hh⟩).symm))).trans
      (map_smul _ _ _)⟩
  obtain ⟨P, haP, hfin, hP⟩ := E.locallyFinite a₀
  refine ⟨subRep E P hP, hfin, (toRep D g).symm.toLinearMap ∘ₗ W.obj.smallInvariants.subtype ∘ₗ
    P.subtype, ⟨a₀, haP⟩, (toRep D g).symm_apply_apply a, fun h v => ?_, fun x hx => ?_⟩
  · refine (toRep D g).injective ((rho_toRep D g h _).symm.trans ?_)
    refine Eq.trans ?_ ((toRep D g).apply_symm_apply _).symm
    refine (congrArg ((moduliRep D g).ρ h) ((toRep D g).apply_symm_apply _)).trans ?_
    exact (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).rho_apply_smallInvariants
      hq W.property h v.1
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
    have h1 : v.1 ∈ weightSpace G ℂ E.ρ x := mem_weightSpace.2 fun μ =>
      congrArg Subtype.val (mem_weightSpace.1 hv μ)
    have h2 : (toRep D g).symm v.1.1 ∈ weightSpan (moduliAlgebra.action D g) (orderOf q • x) :=
      LusztigRep.mem_weight_of_mem_weightSpace hq W.property h1
    refine mem_span_root_of_nsmul_mem hGq.isAllowedProduct (zero_lt_one.trans hq.one_lt).ne' ?_
    by_contra hx
    rw [← Finsupp.range_linearCombination] at hx
    rw [weightSpan, show weightVectors (moduliAlgebra.action D g) (orderOf q • x) = ∅ from
      Set.eq_empty_of_forall_notMem fun _ h => hx h.1, Submodule.span_empty,
      Submodule.mem_bot] at h2
    exact hv0 (Subtype.ext (Subtype.ext ((toRep D g).symm.injective (h2.trans (map_zero _).symm))))

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false in
/-- The value of a product with a function on the group at the image of the quantum Frobenius. -/
private theorem rid_evalAt_mul {A : Type*} [CommRing A] [Algebra ℂ A]
    (h : RestrictedUq G.latticeDatum ℂ q) (t : A ⊗[ℂ] ClassicalFunctions G)
    (x : ClassicalFunctions G) :
    TensorProduct.rid ℂ A ((evalAt G (G.quantumFrobenius q h)).lTensor A (t * (1 ⊗ₜ[ℂ] x))) =
      ∑ r ∈ (ℛ ℂ h).index, evalAt G (G.quantumFrobenius q ((ℛ ℂ h).left r)) x •
        TensorProduct.rid ℂ A
          ((evalAt G (G.quantumFrobenius q ((ℛ ℂ h).right r))).lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [add_mul, map_add, smul_add, Finset.sum_add_distrib, hs, ht]
  | tmul a y =>
    have h1 : evalAt G (G.quantumFrobenius q h) (x * y) =
        ∑ r ∈ (ℛ ℂ h).index, evalAt G (G.quantumFrobenius q ((ℛ ℂ h).left r)) x *
          evalAt G (G.quantumFrobenius q ((ℛ ℂ h).right r)) y := by
      refine (Hopf.DualSubalgebra.val_mul _ _ _).trans ?_
      rw [← CoalgHomClass.map_comp_comul_apply (G.quantumFrobenius q) h, ← (ℛ ℂ h).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm y, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, h1, Finset.sum_smul]
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_smul]

variable {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **At a good representation an invariant of the small quantum group has the value of an invariant
of the quantum group.** -/
theorem exists_invariant_sub_mem (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {ρ : Representation (ClassicalFunctions G) g} (hρ : ρ.IsGood) {a : moduliAlgebra D g}
    (ha : ∀ h : G.smallSubalgebra q,
      (moduliAlgebra.action D g).act h a = Coalgebra.counit (R := ℂ) h • a) :
    ∃ a', (∀ h, (moduliAlgebra.action D g).act h a' - Coalgebra.counit (R := ℂ) h • a' ∈
        momentIdeal D g) ∧
      a' - a ∈ Ideal.span (Fr '' {f | ρ.eval (RepRing.mk _ g f) = 0}) := by
  obtain ⟨L, _, j, v, rfl, hj, hL⟩ := exists_rep hGq ha
  let e := Module.finBasis ℂ L.V
  let m : Matrix _ _ (ClassicalFunctions G) := fun i k =>
    ClassicalFunctions.coeff L (e k) (e.coord i)
  have hmul (g h : Points ℂ (ClassicalFunctions G) ℂ) :
      m.map (g * h).hom = m.map g.hom * m.map h.hom := by
    ext i k
    rw [Matrix.map_apply, Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, comul_classicalCoeff, Matrix.mul_apply]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    rfl
  have hone : m.map (1 : Points ℂ (ClassicalFunctions G) ℂ).hom = 1 := by
    ext i k
    rw [Matrix.map_apply, Points.one_hom_apply]
    refine (?_ : e.coord i (L.ρ 1 (e k)) = _)
    rw [map_one, Module.End.one_apply]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hfix (h : Points ℂ (ClassicalFunctions G) ℂ)
      (hh : ρ.eval.comp (isAlgebraCoaction_repComodule.point h.hom) = ρ.eval) :
      (m.map h.hom).mulVec (e.repr v) = e.repr v := by
    rw [eval_comp_point] at hh
    have h1 : m.map h.hom = 1 := by
      ext i k
      rw [Matrix.map_apply,
        apply_coeff_of_mem_center (inv_mem_iff.1 ((hρ.2 _).1 (eval_injective hh))) L hL]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [h1, Matrix.one_mulVec]
  have := isDomain_classicalFunctions G
  have := finiteType_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) g) := finiteType_repRing
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  obtain ⟨F, hFv, hF⟩ := exists_equivariant isAlgebraCoaction_repComodule
    (Checks.ClosedOrbits.isClosedOrbit_eval hρ.1) hμ hmul hone hfix
  choose f hf using fun i => Ideal.Quotient.mk_surjective (I := relationIdeal _ g) (F i)
  have hf (i) : RepRing.mk _ g (f i) = F i := hf i
  refine ⟨∑ k, j (e k) * Fr (f k), fun h => ?_, ?_⟩
  · let y i := ∑ k, ∑ r ∈ (ℛ ℂ h).index,
      evalAt G (G.quantumFrobenius q ((ℛ ℂ h).left r)) (m i k) •
        (adjointFunction G q g (f k)).ofConv ((ℛ ℂ h).right r)
    have hy : (moduliAlgebra.action D g).act h (∑ k, j (e k) * Fr (f k)) =
        ∑ i, j (e i) * Fr (y i) := by
      have h1 (u) (k) : j (L.ρ u (e k)) = ∑ i, evalAt G u (m i k) • j (e i) := by
        conv_lhs => rw [← e.sum_repr (L.ρ u (e k)), map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      have h2 (a b : moduliAlgebra D g) : (moduliAlgebra.action D g).act h (a * b) =
          ∑ r ∈ (ℛ ℂ h).index, (moduliAlgebra.action D g).act ((ℛ ℂ h).left r) a *
            (moduliAlgebra.action D g).act ((ℛ ℂ h).right r) b := by
        rw [Bialgebra.ModuleAlgebra.act_mul, ← (ℛ ℂ h).eq]
        simp [TensorProduct.sum_tmul]
      simp only [y, map_sum, h2, hj, h1, act_map_eq hFr, map_smul, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
      exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm
    have hy' (i) : y i - counit (R := ℂ) h • f i ∈ relationIdeal (ClassicalFunctions G) g := by
      refine Ideal.Quotient.eq.1 ?_
      change RepRing.mk _ g _ = RepRing.mk _ g _
      simp only [y, map_sum, map_smul, mk_adjointFunction, hf]
      have h1 := congrArg (fun t => TensorProduct.rid ℂ _
        ((evalAt G (G.quantumFrobenius q h)).lTensor _ t)) (hF i)
      simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
      refine (Finset.sum_congr rfl fun k _ => (rid_evalAt_mul h _ (m i k)).symm).trans
        (h1.trans (congrArg (· • F i) ?_))
      exact CoalgHomClass.counit_comp_apply (G.quantumFrobenius q) h
    rw [hy, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_smul_comm, ← map_smul, ← mul_sub, ← map_sub]
    exact Ideal.mul_mem_left _ _ (hFr.map_relationIdeal_le_of_bicharacter hD (hy' i))
  · have h1 : ∑ k, j (e k) * Fr (f k) - j v =
        ∑ k, j (e k) * Fr (f k - algebraMap ℂ _ (e.repr v k)) := by
      conv_lhs => rw [← e.sum_repr v, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, mul_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
        mul_one, map_smul]
    rw [h1]
    refine sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
    rw [Set.mem_ofPred_eq, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, hf, hFv, sub_eq_zero]
    rfl

end StatementNotions.AzumayaFibre
