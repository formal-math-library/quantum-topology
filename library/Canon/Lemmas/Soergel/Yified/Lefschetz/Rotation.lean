import Canon.Lemmas.Soergel.Yified.Conjugation
import Canon.Lemmas.Soergel.Yified.TautologicalBox
import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassEquiv
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness

/-!
# The Lefschetz property and the exchange of the two parts of a word

The second tautological operator of a tensor product of twisted actions is that of a class datum
on the `n + n` slots of `boxtimes M N`, linked by the permutation that alternates between the two
blocks. The exchange of the factors exchanges the slots, and two class data give the same operator
on homology, so the trace isomorphism carries the Lefschetz property of `w₁ w₂` to `w₂ w₁`.

## Main results

* `Soergel.TwistedAction.exists_trace_classHomotopy`.
* `Soergel.isLefschetz_rouquierAction_rotate`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Datum

variable {k : Type} [CommRing k] {κ κ' ι : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ'] {σ : Equiv.Perm κ} {lab : κ → ι} {G : ι → κ → k} {A : κ → κ → k}

/-- A class datum read through a bijection of the strands. -/
theorem IsClassDatum.comp_equiv (h : IsClassDatum σ lab G A) (e : κ' ≃ κ) :
    IsClassDatum ((e.trans σ).trans e.symm) (lab ∘ e) (fun c => G c ∘ e)
      fun a b => A (e a) (e b) := fun j => funext fun s => by
  have hs : ∀ a : κ, (Pi.single a 1 : κ → k) (e s) = (Pi.single (e.symm a) 1 : κ' → k) s :=
    fun a => by
    rcases eq_or_ne (e s) a with rfl | hne
    · simp
    · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne fun h' => hne (by simp [h'])]
  change _ = G (lab (e j)) (e s)
  rw [← h (e j)]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, stepForm, Pi.sub_apply, hs,
    Equiv.symm_apply_apply, Equiv.trans_apply]
  rw [← Equiv.sum_comp e]
  simp

end Datum

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

/-- The matrix on the slots of a matrix on the strands: the pull back of the matrix along the
first slot of a strand, with an entry one from the slot `i` to the slot `σ i`. -/
abbrev slotMatrix (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin n → k) (p q : Fin n ⊕ Fin n) : k :=
  Sum.elim (fun i => Sum.elim (A i) (fun m => A i (σ.symm m) + if σ i = m then 1 else 0) q)
    (fun m => Sum.elim (A (σ.symm m)) (A (σ.symm m) ∘ σ.symm) q) p

/-- A sum over the slots, paired along `σ`. -/
theorem sum_slot {R : Type*} [AddCommMonoid R] (σ : Equiv.Perm (Fin n))
    (f : Fin n ⊕ Fin n → R) : ∑ q, f q = ∑ i, (f (Sum.inl i) + f (Sum.inr (σ i))) := by
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp σ fun q => f (Sum.inr q), Finset.sum_add_distrib]

theorem quadraticPart_slotMatrix {R : Type*} [Ring R] [Algebra k R] (ξ : Fin n ⊕ Fin n → R)
    (A : Fin n → Fin n → k) :
    quadraticPart ξ (slotMatrix σ A) = ∑ i, ξ (Sum.inl i) * ξ (Sum.inr (σ i)) +
      quadraticPart (fun i => ξ (Sum.inl i) + ξ (Sum.inr (σ i))) A := by
  simp [quadraticPart, sum_slot σ, add_mul, mul_add, add_smul, ite_smul, smul_add,
    Finset.sum_add_distrib]
  abel

/-- A class datum of `τ * σ` gives one of the permutation of the slots. -/
theorem isClassDatum_slot {lab : Fin n → ι} {G : ι → Fin n → k} {A : Fin n → Fin n → k}
    (h : IsClassDatum (τ * σ) lab G A) :
    IsClassDatum (boxPerm σ τ) (Sum.elim lab (lab ∘ σ.symm)) (fun c => Sum.elim (G c) 0)
      (slotMatrix σ A) := by
  have hP : ∀ i : Fin n, Sum.elim (Pi.single i 1) (0 : Fin n → k) = Pi.single (Sum.inl i) 1 :=
    fun i => funext fun s => by rcases s with s | s <;> simp [Pi.single_apply]
  have key : ∀ i : Fin n, Pi.single (Sum.inl i) 1 + Pi.single (Sum.inl (τ (σ i))) 1 +
      ∑ a, (A a i - A i a) • (stepForm (k := k) (boxPerm σ τ) (Sum.inl a) +
        stepForm (boxPerm σ τ) (Sum.inr (σ a))) = Sum.elim (G (lab i)) 0 := fun i => by
    rw [← h i, ← hP, ← hP]
    funext s
    rcases s with s | s <;> simp [stepForm, Pi.single_apply, boxPerm]
  intro j
  rcases j with i | m
  · refine Eq.trans ?_ (key i)
    rw [sum_slot σ]
    simp [sub_smul, add_smul, ite_smul, smul_sub, Finset.sum_add_distrib, stepForm,
      boxPerm]
    abel
  · obtain ⟨i, rfl⟩ := σ.surjective m
    refine Eq.trans ?_ ((key i).trans (by simp))
    rw [sum_slot σ]
    simp [sub_smul, add_smul, ite_smul, smul_sub, Finset.sum_add_distrib, stepForm,
      boxPerm]
    abel

/-- The labels of the cycles of `τ * σ` separate the cycles of the slots. -/
theorem slotLabel_eq_iff {lab : Fin n → ι} (hlab : ∀ i j, lab i = lab j ↔ (τ * σ).SameCycle i j)
    (p q : Fin n ⊕ Fin n) :
    Sum.elim lab (lab ∘ σ.symm) p = Sum.elim lab (lab ∘ σ.symm) q ↔
      (boxPerm σ τ).SameCycle p q := by
  set L := Sum.elim lab (lab ∘ σ.symm)
  constructor
  · have hl : ∀ i j, (τ * σ).SameCycle i j →
        (boxPerm σ τ).SameCycle (Sum.inl i) (Sum.inl j) := fun i j h => by
      obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction m with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr ih)
    have hb : ∀ s, (boxPerm σ τ).SameCycle
        (Sum.inl (Sum.elim id σ.symm s)) s := fun s => by
      rcases s with i | m
      · exact Equiv.Perm.SameCycle.refl _ _
      · have h := Equiv.Perm.sameCycle_apply_right.mpr
          (Equiv.Perm.SameCycle.refl (boxPerm σ τ) (Sum.inl (σ.symm m)))
        simpa [boxPerm] using h
    intro h
    refine (hb p).symm.trans ((hl _ _ ((hlab _ _).mp ?_)).trans (hb q))
    rcases p with i | i <;> rcases q with j | j <;> exact h
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih, pow_succ', Equiv.Perm.mul_apply]
      rcases (boxPerm σ τ ^ m) p with i | i
      · simp [L, boxPerm]
      · have h := (hlab (σ.symm i) ((τ * σ) (σ.symm i))).mpr
          (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
        simpa [L, boxPerm] using h

variable (T : TwistedAction M σ) (T' : TwistedAction N τ)

/-- The higher homotopies of the two factors. -/
abbrev boxU : Module.End k ((boxtimes M N).HochschildTotal Finset.univ) :=
  (boxtimes M N).hochschildEnd Finset.univ
    (boxOp ⟨T.u 2, T.u_mem_biCentralizer 2⟩ 1 + boxOp 1 ⟨T'.u 2, T'.u_mem_biCentralizer 2⟩)

theorem boxD_eq_extensionDifferential (lab : Fin n → ι) :
    T.boxD T' lab = extensionDifferential (Sum.elim lab (lab ∘ σ.symm))
      ((boxtimes M N).hochschildDifferential Finset.univ) (boxSlotXi T T') := by
  simp only [boxD, extensionDifferential]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp σ fun q =>
    coeffMulX _ (Sum.elim lab (lab ∘ σ.symm) (Sum.inr q)) *
      scalarEnd ι (boxSlotXi T T' (Sum.inr q)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply, ← mul_add,
    ← map_add (scalarEnd ι)]
  exact congrArg (fun f => _ * scalarEnd ι f) (map_add ((boxtimes M N).hochschildEnd Finset.univ)
    (boxSlotOp T T' (Sum.inl i)) (boxSlotOp T T' (Sum.inr (σ i))))

/-- On Hochschild cohomology the operator of a datum is that of its datum on the slots. -/
theorem lTensor_comp_slotClass [Fintype ι] (hM : M.RightFree) (G : ι → Fin n → k)
    (A : Fin n → Fin n → k) :
    LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).toLinearMap ∘ₗ
        classOperator (boxX M N) (boxSlotXi T T') (boxU T T') (fun c => Sum.elim (G c) 0)
          (slotMatrix σ A) =
      (T.tensor T').labelledClass G A ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).toLinearMap := by
  set e := boxHochschildEquiv N hM
  set φ := e.conjAlgEquiv k
  have hφ : ∀ {a b}, e.toLinearMap ∘ₗ a = b ∘ₗ e.toLinearMap → φ a = b := fun {a b} h =>
    LinearMap.ext fun w => by
      have := LinearMap.congr_fun h (e.symm w)
      simpa [φ] using this
  have hφ' : ∀ {a b}, φ a = b → e.toLinearMap ∘ₗ a = b ∘ₗ e.toLinearMap := fun {a b} h => by
    subst h
    exact LinearMap.ext fun v => by simp [φ]
  have hx : ∀ i, φ (boxX M N (Sum.inl i)) = hochschildX (M.tensor N) Finset.univ i := fun i =>
    hφ (boxHochschildEquiv_hochschildEnd hM _ ⟨_, xl_mem_biCentralizer (M.tensor N) i⟩ fun v => by
      refine LinearMap.congr_fun (f := (M.tensor N).xl i ∘ₗ boxQuot M N)
        (g := boxQuot M N ∘ₗ (boxtimes M N).xl (Fin.castAdd n i))
        (TensorProduct.ext' fun m m' => ?_) v
      rw [boxtimes_xl_castAdd]
      rfl)
  have hξ : ∀ i, φ (boxSlotXi T T' (Sum.inl i) + boxSlotXi T T' (Sum.inr (σ i))) =
      (T.tensor T').hochschildXi Finset.univ i := fun i => by
    rw [boxSlotXi, boxSlotXi, ← map_add ((boxtimes M N).hochschildEnd Finset.univ)]
    exact hφ (boxHochschildEquiv_hochschildEnd hM (T.boxXi T' i)
      ⟨(T.tensor T').ξ i, (T.tensor T').xi_mem_biCentralizer i⟩ (T.mkQ_boxXi T' i))
  have hu : φ ((boxtimes M N).hochschildEnd Finset.univ (boxHigher T T' 2)) =
      (T.tensor T').hochschildU Finset.univ 2 :=
    hφ (boxHochschildEquiv_hochschildEnd hM (boxHigher T T' 2)
      ⟨(T.tensor T').u 2, (T.tensor T').u_mem_biCentralizer 2⟩ fun v => T.mkQ_boxHigher T' 2 v)
  refine lTensor_comp_classOperator (fun c => hφ' ?_) (hφ' ?_)
  · simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul,
      hx]
  · rw [← hu, ← funext hξ]
    simp only [quadraticPart, ← map_mul, ← map_smul, ← map_sum, ← map_add]
    refine congrArg φ ?_
    unfold boxHigher
    simp only [hThree_two, one_mul, map_add, map_sum, map_mul, map_smul, add_assoc]
    exact congrArg (_ + ·) (congrArg (_ + ·) (quadraticPart_slotMatrix _ A))

end TwistedAction

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) (T' : TwistedAction N τ)

/-- The trace isomorphism intertwines the operators of any two class data up to homotopy. -/
theorem exists_trace_classHomotopy [Fintype ι] (hM : M.RightFree) (hN : N.RightFree)
    {lab : Fin n → ι} (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ (τ * σ).SameCycle i j) {G G' : ι → Fin n → k}
    {A A' : Fin n → Fin n → k} (h : IsClassDatum (τ * σ) lab G A)
    (h' : IsClassDatum (σ * τ) (lab ∘ σ.symm) G' A') :
    ∃ K : MvPolynomial ι k ⊗[k] (M.tensor N).HochschildTotal Finset.univ →ₗ[k]
        MvPolynomial ι k ⊗[k] (N.tensor M).HochschildTotal Finset.univ,
      (T'.tensor T).labelledClass G' A' ∘ₗ
          LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) -
        LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) ∘ₗ
          (T.tensor T').labelledClass G A =
        (T'.tensor T).labelledD (lab ∘ σ.symm) ∘ₗ K + K ∘ₗ (T.tensor T').labelledD lab := by
  have hinv : ∀ i, lab ((τ * σ) i) = lab i := fun i =>
    ((hlab i _).mpr (Equiv.Perm.sameCycle_apply_right.mpr (.refl _ _))).symm
  have h₂ := (isClassDatum_slot h').comp_equiv (Equiv.sumComm (Fin n) (Fin n))
  rw [show ((Equiv.sumComm (Fin n) (Fin n)).trans (boxPerm τ σ)).trans
        (Equiv.sumComm (Fin n) (Fin n)).symm = boxPerm σ τ from
      Equiv.ext fun q => by cases q <;> rfl,
    show Sum.elim (lab ∘ σ.symm) ((lab ∘ σ.symm) ∘ τ.symm) ∘ Equiv.sumComm (Fin n) (Fin n) =
        Sum.elim lab (lab ∘ σ.symm) from funext fun q => by
      rcases q with i | i
      · simpa using (hinv (σ.symm (τ.symm i))).symm
      · rfl] at h₂
  obtain ⟨H, hH⟩ := exists_classOperator_homotopy (x := boxX M N) (ξ := boxSlotXi T T')
    (d := (boxtimes M N).hochschildDifferential Finset.univ)
    (fun c => let ⟨i, hi⟩ := hsur c; ⟨Sum.inl i, hi⟩) (slotLabel_eq_iff hlab)
    (boxSlotXi_anticomm T T')
    (hochschildDifferential_boxSlotXi T T') (boxU T T') h₂ (isClassDatum_slot h)
  rw [← boxD_eq_extensionDifferential] at hH
  have hD : ∀ {P Q : BimoduleComplex k n} {π ρ : Equiv.Perm (Fin n)} (S : TwistedAction P π)
      (S' : TwistedAction Q ρ) (hP : P.RightFree) (l : Fin n → ι),
      LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv Q hP).toLinearMap ∘ₗ S.boxD S' l =
        (S.tensor S').labelledD l ∘ₗ
          LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv Q hP).toLinearMap :=
    fun {P Q} {π ρ} S S' hP l => lTensor_extensionDifferential _ l
      (boxHochschildEquiv_hochschildEnd hP
        ⟨(boxtimes P Q).d, d_mem_biCentralizer (boxtimes P Q)⟩
        ⟨(P.tensor Q).d, d_mem_biCentralizer (P.tensor Q)⟩ fun _ => rfl)
      fun i => boxHochschildEquiv_hochschildEnd hP (S.boxXi S' i)
        ⟨(S.tensor S').ξ i, (S.tensor S').xi_mem_biCentralizer i⟩ (S.mkQ_boxXi S' i)
  have hswapξ : ∀ p, swapHochschild M N ∘ₗ boxSlotXi T T' p =
      boxSlotXi T' T p.swap ∘ₗ swapHochschild M N := fun p =>
    swapHochschild_hochschildEnd M N fun v => by
      rcases p with i | i
      · exact (LinearMap.congr_fun (signedSwap_comp_map_left M N (T.hasBidegree_ξ i)) v).symm
      · exact (LinearMap.congr_fun (signedSwap_comp_map_right M N (T'.hasBidegree_ξ i)) v).symm
  have hswapU : swapHochschild M N ∘ₗ boxU T T' = boxU T' T ∘ₗ swapHochschild M N := by
    have hid : ∀ P : BimoduleComplex k n, P.HasBidegree (1 : P.biCentralizer).1 0 0 :=
      fun P a b m hm => by simpa using hm
    refine swapHochschild_hochschildEnd M N fun v => ?_
    have h₁ := LinearMap.congr_fun (signedSwap_comp_map_even M N (T.hasBidegree_u 2) (hid N)
      (by decide) Even.zero) v
    have h₂ := LinearMap.congr_fun (signedSwap_comp_map_even M N (hid M) (T'.hasBidegree_u 2)
      Even.zero (by decide)) v
    exact ((add_comm _ _).trans (congrArg₂ (· + ·) h₁ h₂).symm).trans
      (map_add (swapCarrier M N) _ _).symm
  have hS : LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) ∘ₗ
      classOperator (boxX M N) (boxSlotXi T T') (boxU T T')
        (fun c => Sum.elim (G' c) 0 ∘ Equiv.sumComm (Fin n) (Fin n))
        (fun a b => slotMatrix τ A' (a.swap) (b.swap)) =
      classOperator (boxX N M) (boxSlotXi T' T) (boxU T' T) (fun c => Sum.elim (G' c) 0)
        (slotMatrix τ A') ∘ₗ LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) := by
    refine lTensor_comp_classOperator (fun c => ?_) ?_
    · refine LinearMap.ext fun v => ?_
      simp only [Fintype.linearCombination_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        map_sum, LinearMap.smul_apply, map_smul]
      exact Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun p =>
        congrArg (_ • ·) (LinearMap.congr_fun (swapHochschild_comp_boxX p) v)
    · refine LinearMap.ext fun v => ?_
      simp only [quadraticPart, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
        map_add, map_sum, LinearMap.smul_apply, map_smul]
      have hu := LinearMap.congr_fun hswapU v
      simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hu
      exact congrArg₂ (· + ·) hu (Fintype.sum_equiv
        (Equiv.sumComm _ _) _ _ fun a => Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun b =>
          congrArg (_ • ·) (LinearMap.congr_fun (comp_mul_eq (hswapξ a) (hswapξ b)) v))
  rw [show LinearMap.lTensor (MvPolynomial ι k) (traceMap hM hN) =
      LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv M hN).toLinearMap ∘ₗ
        LinearMap.lTensor (MvPolynomial ι k) (swapHochschild M N) ∘ₗ
          LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).symm.toLinearMap by
    simp only [traceMap, LinearMap.lTensor_comp]]
  refine exists_conjugate_homotopy (Z := 0) (Z' := 0) (fun w => ?_) (fun w => ?_) ?_ ?_ hS
    hH (T.boxD_comp_lTensor_swapHochschild T' lab hinv) (hD T T' hM lab)
    (hD T' T hN (lab ∘ σ.symm))
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp
  · rw [mul_zero, zero_mul, add_zero, add_zero]
    exact lTensor_comp_slotClass T T' hM G A
  · rw [mul_zero, zero_mul, add_zero, add_zero]
    exact lTensor_comp_slotClass T' T hN G' A'

/-- The exchange of the factors preserves the Lefschetz property. -/
theorem isLefschetz_tensor_comm (hM : M.RightFree) (hN : N.RightFree)
    (hΔ : ∀ i, Nonempty (T'.Translation i)) (h : (T.tensor T').IsLefschetz) :
    (T'.tensor T).IsLefschetz := by
  intro ι _ lab' hsur hlab G' A' h'
  obtain ⟨lab, rfl⟩ : ∃ lab, lab' = lab ∘ σ.symm :=
    ⟨lab' ∘ σ, funext fun i => by simp⟩
  have hlab' : ∀ i j, lab i = lab j ↔ (τ * σ).SameCycle i j := fun i j => by
    have := hlab (σ i) (σ j)
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at this
    rw [this, show σ * τ = σ * (τ * σ) * σ⁻¹ by group, Equiv.Perm.sameCycle_conj]
    simp
  have hsur' : Function.Surjective lab := hsur.of_comp
  obtain ⟨A, hA, -, -, -⟩ := exists_isClassDatum (k := k) hlab' (Function.surjInv hsur')
    (Function.surjInv_eq hsur')
  obtain ⟨e, hp, ⟨he, heq⟩, -, -⟩ := exists_tensorCommEquiv T T' hM hN hΔ lab fun i =>
    ((hlab' i _).mpr (Equiv.Perm.sameCycle_apply_right.mpr (.refl _ _))).symm
  obtain ⟨K, hK⟩ := exists_trace_classHomotopy T T' hM hN hsur' hlab' hA h'
  refine IsLefschetz.congr e ?_ hp (h ι lab hsur' hlab' _ A hA)
  rw [heq]
  exact (OperatorHomology.map_comp_act_of_homotopy _ he
    ((T.tensor T').commute_labelledD_labelledClass hA)
    ((T'.tensor T).commute_labelledD_labelledClass h') K K hK).symm

end TwistedAction

open TwistedAction BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A model of a word has the Lefschetz property exactly when the word has it. -/
theorem isLefschetz_rouquierAction_iff (w : List (Fin (n - 1) × Bool)) {M : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    (h : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ = σ)
    (hMb : IsHomBounded M) (hM : HtpyEquiv (rouquierEH k n w) M) :
    (rouquierAction k n w).IsLefschetz ↔ T.IsLefschetz := by
  subst h
  classical
  constructor <;> intro h ι _ lab hsur hlab G A hd
  · obtain ⟨e, hp, he⟩ := (rouquierAction k n w).exists_classEquiv_of_htpyEquiv T lab
      (isHomBounded_rouquierEH w) hMb (htpyEquiv_rouquierBraid_mk k n w)
      ((htpyEquiv_rouquierBraid_mk k n w).trans hM)
    exact IsLefschetz.congr e (he G A hd) hp (h ι lab hsur hlab G A hd)
  · obtain ⟨e, hp, he⟩ := T.exists_classEquiv_of_htpyEquiv (rouquierAction k n w) lab
      hMb (isHomBounded_rouquierEH w) ((htpyEquiv_rouquierBraid_mk k n w).trans hM)
      (htpyEquiv_rouquierBraid_mk k n w)
    exact IsLefschetz.congr e (he G A hd) hp (h ι lab hsur hlab G A hd)

/-- Moving the first letter of a word to the end preserves the Lefschetz property. -/
theorem isLefschetz_rouquierAction_rotate {k : Type} [Field k] [CharZero k] (a : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (h : (rouquierAction k n (a :: w)).IsLefschetz) :
    (rouquierAction k n (w ++ [a])).IsLefschetz := by
  obtain ⟨M, T, hMf, hMb, hM, -⟩ := exists_translation (k := k) [a]
  obtain ⟨N, T', hNf, hNb, hN, hΔ⟩ := exists_translation (k := k) w
  refine (isLefschetz_rouquierAction_iff (w ++ [a]) (T'.tensor T) ?_ (hNb.tensor hMb)
    ((htpyEquiv_rouquierEH_append w [a]).trans (hN.tensor hM))).mpr
      (T.isLefschetz_tensor_comm T' hMf hNf hΔ
        ((isLefschetz_rouquierAction_iff ([a] ++ w) (T.tensor T') ?_ (hMb.tensor hNb)
          ((htpyEquiv_rouquierEH_append [a] w).trans (hM.tensor hN))).mp h)) <;>
  simp only [← Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_append]

end Soergel
