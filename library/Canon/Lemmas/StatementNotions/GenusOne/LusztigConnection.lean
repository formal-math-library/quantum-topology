/-
Elements of Lusztig's form that act as connections.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object
import Canon.Lemmas.ShortProofs.CharacterVariety.Equivariance
import Canon.Lemmas.StatementNotions.GenusOne.ConnectionElement
import Canon.Lemmas.StatementNotions.SmallHopf.PairRep

/-!
# Connections along the Chevalley generators

At a root of unity `q` of order `ℓ` the divided powers `E_i^(ℓ)` and `F_i^(ℓ)` move the functions of
the loop of the torus by the conjugation by the Chevalley generators, and they respect products with
these functions.

## Main results

* `StatementNotions.GenusOne.commute_pairRep_tensorRep`: invariant matrices commute with the action of
  the Hopf algebra.
* `StatementNotions.GenusOne.act_loopFunction`: the quantum group moves the functions of the loop
  through the quantum Frobenius.
* `StatementNotions.GenusOne.isConnectionElement_neg_E`, `isConnectionElement_neg_F`: the connections.
-/

noncomputable section

open Coalgebra HopfAlgebra QuantumGroup ChainFactorization ClassicalCharacterVariety ReductiveDatum
  WithConv ShortProofs.GoodLocus
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- Invariant matrices commute with the Hopf algebra. -/
theorem commute_pairRep_tensorRep {k H V A : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Ring A] [Algebra k A] {ρ : H →ₐ[k] Module.End k V}
    {act : Bialgebra.ModuleAlgebra k H A} {X : Module.End k V ⊗[k] A}
    (hX : IsInvariantMatrix ρ act X) (h : H) :
    Commute (SmallHopf.pairRep (AlgHom.id k (Module.End k V)) (Algebra.lmul k A) X)
      (Hopf.tensorRep ρ act.act h) := by
  let Φ := SmallHopf.pairRep (AlgHom.id k (Module.End k V)) (Algebra.lmul k A)
  let κ : H →ₐ[k] Module.End k (V ⊗[k] A) := Φ.comp (Algebra.TensorProduct.includeLeft.comp ρ)
  let ι : H →ₐ[k] Module.End k (V ⊗[k] A) :=
    (SmallHopf.pairRep (AlgHom.id k (Module.End k V)) (AlgHom.id k (Module.End k A))).comp
      (Algebra.TensorProduct.includeRight.comp act.act)
  have h1 (h : H) (t : Module.End k V ⊗[k] A) : ι h * Φ t = ∑ i ∈ (ℛ k h).index,
      Φ ((act.act ((ℛ k h).left i)).lTensor _ t) * ι ((ℛ k h).right i) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht, Finset.sum_add_distrib]
    | tmul e x =>
      refine TensorProduct.ext' fun v a => ?_
      have h3 : act.act h (x * a) = ∑ i ∈ (ℛ k h).index,
          act.act ((ℛ k h).left i) x * act.act ((ℛ k h).right i) a := by
        rw [act.act_mul, ← (ℛ k h).eq]
        simp [TensorProduct.sum_tmul]
      have h4 : (ι h * Φ (e ⊗ₜ x)) (v ⊗ₜ a) = e v ⊗ₜ act.act h (x * a) := rfl
      rw [h4, h3, TensorProduct.tmul_sum, LinearMap.sum_apply]
      rfl
  have h2 (h : H) (t : Module.End k V ⊗[k] A) : Φ ((conjMap ρ h).rTensor A t) =
      ∑ i ∈ (ℛ k h).index, κ (antipode k ((ℛ k h).left i)) * (Φ t * κ ((ℛ k h).right i)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht, Finset.sum_add_distrib]
    | tmul e x =>
      simp only [κ, AlgHom.comp_apply, ← map_mul, ← map_sum]
      simp [conjMap_apply ρ _ _ _ (ℛ k h).eq, TensorProduct.sum_tmul, mul_assoc]
  have h3 : toConv (LinearMap.mulRight k (Φ X) ∘ₗ ι.toLinearMap) =
      toConv (κ.toLinearMap ∘ₗ antipode k) * toConv (LinearMap.mulLeft k (Φ X) ∘ₗ κ.toLinearMap) *
        toConv ι.toLinearMap := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    rw [(ℛ k x).convMul_apply]
    refine (h1 x X).trans (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_)
    rw [hX, h2, (ℛ k _).convMul_apply]
    rfl
  have h4 (h : H) : Hopf.tensorRep ρ act.act h =
      ∑ i ∈ (ℛ k h).index, κ ((ℛ k h).left i) * ι ((ℛ k h).right i) := by
    change Module.endTensorEndAlgHom (Algebra.TensorProduct.map ρ act.act (comul h)) = _
    rw [← (ℛ k h).eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.ext' fun v a =>
      congrArg (ρ ((ℛ k h).left i) v ⊗ₜ ·) (one_mul _).symm
  have h5 := congrArg (fun f => (toConv κ.toLinearMap * f) h) h3
  simp only [← mul_assoc, Hopf.toConv_mul_comp_antipode, one_mul] at h5
  rw [(ℛ k h).convMul_apply, (ℛ k h).convMul_apply] at h5
  rw [commute_iff_eq, h4, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc]
  exact h5.symm

/-- The Hopf algebra acts on the products with elements of the algebra by the coproduct. -/
theorem tensorRep_lTensor_mul {k H V A ι : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Ring A] [Algebra k A] (ρ : H →ₐ[k] Module.End k V)
    (act : Bialgebra.ModuleAlgebra k H A) {h : H} {s : Finset ι} {x y : ι → H}
    (hh : comul h = ∑ i ∈ s, x i ⊗ₜ[k] y i) (c : A) (w : V ⊗[k] A) :
    Hopf.tensorRep ρ act.act h (((LinearMap.mul k A).flip c).lTensor V w) =
      ∑ i ∈ s, ((LinearMap.mul k A).flip (act.act (y i) c)).lTensor V
        (Hopf.tensorRep ρ act.act (x i) w) := by
  let m : (V ⊗[k] A) ⊗[k] A →ₗ[k] V ⊗[k] A :=
    (LinearMap.mul' k A).lTensor V ∘ₗ (TensorProduct.assoc k V A A).toLinearMap
  have hm (w : V ⊗[k] A) (c : A) : ((LinearMap.mul k A).flip c).lTensor V w = m (w ⊗ₜ c) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    | tmul v a => rfl
  have h1 : Hopf.IsRepHom (Hopf.tensorRep (Hopf.tensorRep ρ act.act) act.act)
      (Hopf.tensorRep ρ act.act) m :=
    ((Hopf.IsRepHom.id ρ).tensor fun a => TensorProduct.ext' fun b c => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mul'_apply, act.act_mul,
        Hopf.tensorRep_eq_sum, ← (ℛ k a).eq]
      simp [TensorProduct.sum_tmul]).comp (Hopf.isRepHom_assoc ρ act.act act.act)
  rw [hm, ← h1.apply, Hopf.tensorRep_eq_extTensorRep, hh]
  simp [hm]

/-- The coadjoint action through a map of Hopf algebras. -/
theorem conjMap_comp_bialgHom {k H H' V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring H']
    [HopfAlgebra k H'] [AddCommGroup V] [Module k V] (F : H →ₐc[k] H') (ρ : H' →ₐ[k] Module.End k V)
    (h : H) : conjMap (ρ.comp (F : H →ₐ[k] H')) h = conjMap ρ (F h) := by
  refine LinearMap.ext fun M => ?_
  rw [conjMap_apply _ _ _ _ (ℛ k h).eq, conjMap_apply ρ (ℛ k h).index (fun i => F ((ℛ k h).left i))
    (fun i => F ((ℛ k h).right i)) (by
      rw [← CoalgHomClass.map_comp_comul_apply F h, ← (ℛ k h).eq, map_sum]
      rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Hopf.bialgHom_antipode F]
  rfl

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}

/-- The functions of the loop are entries of matrices. -/
theorem map_entriesOf_pointMatrix (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) :
    Fr (entriesOf (pointMatrix V (universalPoint (ClassicalFunctions G) 1 (.inl 0)))
      (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v)) = loopFunction Fr (ClassicalFunctions.coeff V v φ) :=
  congrArg Fr ((entriesOf_map _ _ _).trans (congrArg _ (entriesOf_coeffMatrix_applyₗ V v φ)))

/-- The quantum group moves the functions of the loop through the quantum Frobenius. -/
theorem act_loopFunction (hFr : IsFrobeniusMap D 1 Fr) {a : RestrictedUq G.latticeDatum ℂ q}
    {T : ClassicalFunctions G →ₗ[ℂ] moduliAlgebra D 1}
    (h : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      Fr (entriesOf (pointMatrix V (universalPoint (ClassicalFunctions G) 1 (.inl 0)))
        ((φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) ∘ₗ conjMap V.ρ (G.quantumFrobenius q a))) =
        T (ClassicalFunctions.coeff V v φ)) (f : ClassicalFunctions G) :
    (moduliAlgebra.action D 1).act a (loopFunction Fr f) = T f := by
  obtain ⟨hq, -⟩ := id hFr
  suffices (moduliAlgebra.action D 1).act a ∘ₗ (loopFunction Fr).toLinearMap = T from
    LinearMap.congr_fun this f
  refine LinearMap.eqLocus_eq_top.1
    (ShortProofs.CharacterVariety.eq_top_of_coeff_mem fun V _ v φ => ?_)
  have hinv := IsFrobeniusMap.isInvariantMatrix_map_pointMatrix hq V hFr
    (Subgroup.subset_closure (Set.mem_range_self (.inl 0)))
  refine Eq.trans ?_ (h V v φ)
  rw [← conjMap_comp_bialgHom, ← entriesOf_map]
  refine (congrArg ((moduliAlgebra.action D 1).act a) ?_).trans (hinv.act_entriesOf_eq _ a)
  exact (map_entriesOf_pointMatrix V v φ).symm.trans (entriesOf_map Fr _ _).symm

/-- Evaluations at elements of the enveloping algebra multiply. -/
theorem convMul_evalAt (a b : G.envelopingAlgebra ℂ) (f : ClassicalFunctions G) :
    (toConv (evalAt G a) * toConv (evalAt G b)).ofConv f = evalAt G (a * b) f := by
  let O := Hopf.FDRep.coeffSubalgebra (isGroupRep G)
  have h (t : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G) :
      LinearMap.mul' ℂ ℂ (TensorProduct.map (evalAt G a) (evalAt G b) t) =
        Hopf.DualSubalgebra.tensor O t (a ⊗ₜ[ℂ] b) := by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact (LinearMap.congr_fun (LinearMap.map_zero (Hopf.DualSubalgebra.tensor O)) _).symm
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      exact (LinearMap.congr_fun (LinearMap.map_add (Hopf.DualSubalgebra.tensor O) x y) _).symm
    | tmul x y => rfl
  rw [LinearMap.convMul_apply]
  exact (h _).trans (Hopf.DualSubalgebra.tensor_comul
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f a b)

/-- The conjugation field of an element of the Lie algebra on the entries of a representation. -/
theorem conjugationField_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) (y : G.lieAlgebra ℂ) :
    (lieVector y).conjugationField (ClassicalFunctions.coeff V v φ) =
      ClassicalFunctions.coeff V v (φ ∘ₗ V.ρ (envelopingAlgebra.ι G ℂ y)) -
        ClassicalFunctions.coeff V (V.ρ (envelopingAlgebra.ι G ℂ y) v) φ := by
  refine functional_injective G (LinearMap.ext fun b => ?_)
  have h := PointDerivation.apply_conjugationField (evalAt G b) (lieVector y)
    (ClassicalFunctions.coeff V v φ)
  rw [ofConv_sub, LinearMap.sub_apply] at h
  refine h.trans ((congrArg₂ (· - ·) (convMul_evalAt _ b _) (convMul_evalAt b _ _)).trans ?_)
  rw [map_sub, LinearMap.sub_apply]
  refine congrArg₂ (· - ·) ?_ ?_
  · change φ (V.ρ (envelopingAlgebra.ι G ℂ y * b) v) = φ (V.ρ (envelopingAlgebra.ι G ℂ y) (V.ρ b v))
    rw [map_mul]
    rfl
  · change φ (V.ρ (b * envelopingAlgebra.ι G ℂ y) v) = φ (V.ρ b (V.ρ (envelopingAlgebra.ι G ℂ y) v))
    rw [map_mul]
    rfl

/-- Elements with a constant image under the quantum Frobenius act by constants on the functions of
the loop. -/
theorem act_loopFunction_of_eq_smul (hFr : IsFrobeniusMap D 1 Fr)
    {a : RestrictedUq G.latticeDatum ℂ q} {c : ℂ} (h : G.quantumFrobenius q a = c • 1)
    (f : ClassicalFunctions G) :
    (moduliAlgebra.action D 1).act a (loopFunction Fr f) = c • loopFunction Fr f :=
  act_loopFunction hFr (T := c • (loopFunction Fr).toLinearMap) (fun V _ v φ => by
    rw [h, map_smul, conjMap_one, LinearMap.comp_smul, map_smul, map_smul]
    exact congrArg (c • ·) (map_entriesOf_pointMatrix V v φ)) f

/-- Elements over the Lie algebra act on the functions of the loop by the conjugation. -/
theorem act_loopFunction_of_eq_ι (hFr : IsFrobeniusMap D 1 Fr)
    {a : RestrictedUq G.latticeDatum ℂ q} {y : G.lieAlgebra ℂ}
    (h : G.quantumFrobenius q a = envelopingAlgebra.ι G ℂ y) (f : ClassicalFunctions G) :
    (moduliAlgebra.action D 1).act a (loopFunction Fr f) =
      -loopFunction Fr ((lieVector y).conjugationField f) :=
  act_loopFunction hFr (T := -(loopFunction Fr).toLinearMap ∘ₗ
    ((lieVector y).conjugationField : ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G))
    (fun V _ v φ => by
    have h1 : (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) ∘ₗ conjMap V.ρ (envelopingAlgebra.ι G ℂ y) =
        φ ∘ₗ LinearMap.applyₗ (R := ℂ) (V.ρ (envelopingAlgebra.ι G ℂ y) v) -
          (φ ∘ₗ V.ρ (envelopingAlgebra.ι G ℂ y)) ∘ₗ LinearMap.applyₗ (R := ℂ) v := by
      refine LinearMap.ext fun M => ?_
      have h2 : antipode ℂ (envelopingAlgebra.ι G ℂ y) = -envelopingAlgebra.ι G ℂ y :=
        UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι ℂ _ y
      simp [conjMap, conjPair, envelopingAlgebra.comul_ι, h2, neg_add_eq_sub]
    rw [h, h1, map_sub, map_sub, map_entriesOf_pointMatrix, map_entriesOf_pointMatrix, ← map_sub,
      ← neg_sub, map_neg, ← conjugationField_coeff]
    rfl) f

/-- An element with one primitive summand in its coproduct is a connection. -/
theorem isConnectionElement_neg (hFr : IsFrobeniusMap D 1 Fr) {a : RestrictedUq G.latticeDatum ℂ q}
    {e : G.lieAlgebra ℂ} {l : ℕ} (hl : l ≠ 0) {x y : ℕ → RestrictedUq G.latticeDatum ℂ q}
    (ha : comul a = ∑ s ∈ Finset.range (l + 1), x s ⊗ₜ[ℂ] y s) (hx : x l = a)
    (hx0 : ∀ V, tensorAction D V (x 0) = 1) (hy : G.quantumFrobenius q (y l) = 1)
    (hy0 : G.quantumFrobenius q (y 0) = envelopingAlgebra.ι G ℂ e)
    (h : ∀ s, s ≠ 0 → s < l → G.quantumFrobenius q (y s) = 0) :
    IsConnectionElement Fr (-a) (lieVector e) := fun V f w => by
  have h1 : tensorAction D V a (tensorMulRight V (loopFunction Fr f) w) =
      ∑ s ∈ Finset.range (l + 1), tensorMulRight V
        ((moduliAlgebra.action D 1).act (y s) (loopFunction Fr f)) (tensorAction D V (x s) w) :=
    tensorRep_lTensor_mul V.obj.ρ (moduliAlgebra.action D 1) ha _ w
  rw [Finset.sum_eq_add l 0 hl, act_loopFunction_of_eq_smul hFr (c := 1) (by rw [hy, one_smul]),
    one_smul, hx, hx0, act_loopFunction_of_eq_ι hFr hy0] at h1
  · rw [map_neg, LinearMap.neg_apply, h1, LinearMap.neg_apply, map_neg, map_neg,
      LinearMap.neg_apply, Module.End.one_apply]
    abel
  · intro s hs hne
    rw [act_loopFunction_of_eq_smul hFr (c := 0)
      (by rw [h s hne.2 (by have := Finset.mem_range.1 hs; omega), zero_smul]), zero_smul, map_zero,
      LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self l)) h
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos l)) h

/-- The group-like elements act with the period `orderOf q`. -/
theorem tensorAction_K_pow (V : FreeLusztigRep G ℂ q) (μ : Λ →+ ℤ) :
    tensorAction D V (RestrictedUq.K G.latticeDatum ℂ q μ ^ orderOf q) = 1 := by
  set g := RestrictedUq.K G.latticeDatum ℂ q μ ^ orderOf q
  have hg : IsGroupLikeElem ℂ g := (RestrictedUq.isGroupLikeElem_K G.latticeDatum ℂ q μ).pow
  have hV (V : FreeLusztigRep G ℂ q) : V.obj.ρ g = 1 := by
    refine LinearMap.eqLocus_eq_top.1 (eq_top_iff.2 (V.obj.iSup_weight ▸ iSup_le fun x v hv => ?_))
    refine (V.obj.K_pow_apply μ _ hv).trans ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one]
    simp
  let φ : moduliAlgebra D 1 →ₐ[ℂ] moduliAlgebra D 1 :=
    AlgHom.ofLinearMap ((moduliAlgebra.action D 1).act g)
      (by rw [(moduliAlgebra.action D 1).act_one, hg.counit_eq_one, one_smul])
      fun a b => by rw [(moduliAlgebra.action D 1).act_mul, hg.comul_eq_tmul_self]; simp
  have hA : (moduliAlgebra.action D 1).act g = 1 := by
    have h1 : AlgHom.equalizer φ (AlgHom.id ℂ _) = ⊤ :=
      FurtherNotions.ModuliAlgebra.eq_top_of_entriesOf_mem fun l V ξ => by
        refine (act_entriesOf_loopMatrix l V ξ g).trans (congrArg _ (LinearMap.ext fun M => ?_))
        have h2 : V.obj.ρ (antipode ℂ g) = 1 := by
          simpa [hV] using congrArg V.obj.ρ hg.antipode_mul_cancel
        rw [coadjointAction_apply, conjMap_apply V.obj.ρ {()} (fun _ => g) (fun _ => g)
          (by simp [hg.comul_eq_tmul_self]), Finset.sum_singleton, h2, hV, one_mul, mul_one]
    exact LinearMap.ext fun a => (h1 ▸ Algebra.mem_top : a ∈ AlgHom.equalizer φ (AlgHom.id ℂ _))
  rw [Hopf.tensorRep_of_isGroupLikeElem _ _ hg, hV, hA]
  exact TensorProduct.map_one

/-- **Divided powers of the order of `q`** are connections along the Chevalley generators. -/
theorem isConnectionElement_neg_E (hFr : IsFrobeniusMap D 1 Fr) (i : I) :
    IsConnectionElement Fr (-RestrictedUq.E G.latticeDatum ℂ q i (orderOf q))
      (lieVector (lieAlgebra.e G ℂ i)) := by
  obtain ⟨hq, -⟩ := id hFr
  have h0 : orderOf q ≠ 0 := (zero_lt_one.trans hq.1).ne'
  have hF := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  have hK (μ : Λ →+ ℤ) (n : ℕ) :
      G.quantumFrobenius q (RestrictedUq.K G.latticeDatum ℂ q μ ^ n) = 1 := by
    rw [map_pow, map_K_eq_one, one_pow]
  refine isConnectionElement_neg hFr h0 ((RestrictedUq.comul_E G.latticeDatum ℂ q i _).trans
    (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)) ?_ (fun V => ?_) ?_ ?_
    fun s hs hl => ?_
  · simp
  · simp [RestrictedUq.E_zero]
  · simp [hK, RestrictedUq.E_zero]
  · simp [hF.map_E, Nat.div_self (Nat.pos_of_ne_zero h0)]
  · rw [map_mul, hF.map_E_of_not_dvd i, mul_zero]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- The same for the other Chevalley generators. -/
theorem isConnectionElement_neg_F (hFr : IsFrobeniusMap D 1 Fr) (i : I) :
    IsConnectionElement Fr (-RestrictedUq.F G.latticeDatum ℂ q i (orderOf q))
      (lieVector (lieAlgebra.f G ℂ i)) := by
  obtain ⟨hq, -⟩ := id hFr
  have h0 : orderOf q ≠ 0 := (zero_lt_one.trans hq.1).ne'
  have hF := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  refine isConnectionElement_neg hFr h0 ((RestrictedUq.comul_F G.latticeDatum ℂ q i _).trans
    (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)) ?_ (fun V => ?_) ?_ ?_
    fun s hs hl => ?_
  · simp
  · simp [RestrictedUq.F_zero, tensorAction_K_pow]
  · simp [RestrictedUq.F_zero]
  · simp [hF.map_F, Nat.div_self (Nat.pos_of_ne_zero h0)]
  · exact hF.map_F_of_not_dvd i (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

end StatementNotions.GenusOne
