/-
The R-matrix exchanges the two tensor products.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldAssoc
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrixSwap
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorStructure

/-!
# The R-matrix and the exchanged tensor product

At a shift where the R-matrix moves past the currents of both slots it carries the tensor product
with shift `s` to the tensor product of the exchanged pair with shift `-s`, shifted by `s`.

## Main results

* `StatementNotions.MeromorphicTensor.mul_xSeq_tensorHom`
* `StatementNotions.MeromorphicTensor.mul_xiSeq_tensorHom`
* `StatementNotions.MeromorphicTensor.eventually_comm_rMatrixOp_isDrinfeldTensor`
-/

noncomputable section

open Filter Topology Finset Polynomial

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u

section Sequences

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {P : Finset ℂ} {K : ℕ}

/-- The parts of a shifted sequence are those of the sequence. -/
theorem part_shiftedSeq (hc : IsAdapted c P K) (s p : ℂ) (l : ℕ) :
    part (GTL.shiftedSeq c s) (P.image (· + s)) K (p + s) l = part c P K p l := by
  rw [part, evalSeq_shiftedSeq, part]
  refine hc.evalSeq_congr fun r hr n hn => ?_
  rw [← taylor_apply, taylor_taylor, taylor_interp hr hn,
    taylor_interp (P := P.image (· + s)) (mem_image_of_mem (· + s) hr) hn]
  simp

/-- Sequences with the same poles and parts related by a linear map are related by it. -/
theorem apply_eq_of_part {N : Type*} [AddCommGroup N] [Module ℂ N] {d : ℕ → M}
    (hc : IsAdapted c P K) (hd : IsAdapted d P K) (L L' : M →ₗ[ℂ] N)
    (h : ∀ p ∈ P, ∀ l < K, L (part c P K p l) = L' (part d P K p l)) (r : ℕ) :
    L (c r) = L' (d r) := by
  rw [← evalSeq_X_pow c r, ← evalSeq_X_pow d r, hc.evalSeq_eq_sum, hd.evalSeq_eq_sum]
  simp only [map_sum, map_smul]
  exact sum_congr rfl fun p hp => sum_congr rfl fun l hl => by rw [h p hp l (mem_range.1 hl)]

end Sequences

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [FiniteDimensional ℂ R] {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- The jets of a translate of `ξ_i(u)` of the other slot commute with the currents of a slot. -/
theorem commute_jet_xiPair (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b ε : Bool) (i : I)
    {p a : ℂ} (hp : p + a ∉ P (!b) i) (n l : ℕ) :
    Commute ((jet (fun z => π.xiPair P K (!b) i (z + a)) p n : π.cartan) : R)
      (xPart (π.rep b) (P b) K ε i p l) := by
  have hξ : ∀ᶠ z in 𝓝 p, Commute ((π.xiPair P K (!b) i (z + a) : π.cartan) : R)
      (xPart (π.rep b) (P b) K ε i p l) :=
    Eventually.of_forall fun z => RepPair.commute_incl_xPart b ε i p l _
  exact commute_jet (ι := π.cartan.val) (((π.isRegular_xiPair (h (!b)) i).analytic _ hp).comp_of_eq
    (f := fun z => z + a) (by fun_prop) rfl) hξ n

omit [FiniteDimensional ℂ R] in
/-- The multiplier of a slot at the translated variable. -/
theorem slotMult_slotDir (b ε : Bool) (i : I) (z : ℂ) :
    π.slotMult P K b ε i (slotDir b * z + s) =
      if b = ε then π.xiPair P K (!b) i (z + slotDir b * s)
      else Ring.inverse (π.xiPair P K (!b) i (z + slotDir b * s)) := by
  rw [RepPair.slotMult, mul_add, ← mul_assoc, slotDir_mul_self, one_mul]

variable {J : π.cartan}

/-- **Where the multiplier is `ξ_i`, the current moves to the current dressed by it.** -/
theorem mul_xPart_of_moves (h : ∀ b, IsPoleBound (π.rep b) (P b) K) {b : Bool} {i : I}
    {p : ℂ} (hp : p + slotDir b * s ∉ P (!b) i)
    (hJ : Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K b i p n) K p J
      fun z => π.slotMult P K b b i (slotDir b * z + s)) (l : ℕ) :
    (J : R) * xPart (π.rep b) (P b) K b i p l =
      (∑ n ∈ range K, ((jet (fun z => π.xiPair P K (!b) i (z + slotDir b * s)) p n : π.cartan) : R) *
        xPart (π.rep b) (P b) K b i p (n + l)) * J := by
  have hJ' := hJ.congr (G := fun z => π.xiPair P K (!b) i (z + slotDir b * s))
    (.of_eq (funext fun z => (slotMult_slotDir b b i z).trans (if_pos rfl))) l
  refine (Eq.trans hJ' ?_)
  rw [sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, ← mul_assoc, add_comm l n]
  exact congrArg (· * (J : R)) (commute_jet_xiPair h b b i hp n (n + l)).eq.symm

/-- **Where the multiplier is its inverse, the dressed current moves to the current.** -/
theorem mul_dressedPart_of_moves (h : ∀ b, IsPoleBound (π.rep b) (P b) K) {b : Bool}
    {i : I} {p : ℂ} (hp : p + slotDir b * s ∉ P (!b) i)
    (hu : IsUnit (π.xiPair P K (!b) i (p + slotDir b * s)))
    (hJ : Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K (!b) i p n) K p J
      fun z => π.slotMult P K b (!b) i (slotDir b * z + s)) (l : ℕ) :
    (J : R) * ∑ n ∈ range K,
        ((jet (fun z => π.xiPair P K (!b) i (z + slotDir b * s)) p n : π.cartan) : R) *
          xPart (π.rep b) (P b) K (!b) i p (n + l) =
      xPart (π.rep b) (P b) K (!b) i p l * J := by
  have hvan : ∀ m, K ≤ m → xPart (π.rep b) (P b) K (!b) i p (m + l) = 0 := fun m hm =>
    part_eq_zero fun _ => hm.trans le_self_add
  set H : ℂ → π.cartan := fun z => π.xiPair P K (!b) i (z + slotDir b * s)
  have hH : AnalyticAt ℂ H p := ((π.isRegular_xiPair (h (!b)) i).analytic _ hp).comp_of_eq
    (f := fun z => z + slotDir b * s) (by fun_prop) rfl
  obtain ⟨w, hw⟩ := hu
  have hG : AnalyticAt ℂ (fun z => Ring.inverse (H z)) p :=
    (analyticAt_inverse (𝕜 := ℂ) w).comp_of_eq hH hw.symm
  have hev : ∀ᶠ z in 𝓝 p, IsUnit (H z) :=
    hH.continuousAt.eventually (Units.isOpen.mem_nhds (show IsUnit (H p) from ⟨w, hw⟩))
  have hJ' : Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K (!b) i p (n + l)) K p J
      fun z => Ring.inverse (H z) := fun m => by
    refine (hJ.congr (G := fun z => Ring.inverse (H z)) (.of_eq (funext fun z =>
      (slotMult_slotDir b (!b) i z).trans (if_neg (by simp)))) (m + l)).trans ?_
    exact sum_congr rfl fun n _ => by rw [add_right_comm]
  have hc : ∀ n m, Commute ((jet (fun z => Ring.inverse (H z)) p n : π.cartan) : R)
      (xPart (π.rep b) (P b) K (!b) i p (m + l)) := fun n m =>
    commute_jet (ι := π.cartan.val) hG (hev.mono fun z hz => by
      obtain ⟨v, hv⟩ := hz
      rw [← hv, Ring.inverse_unit]
      have : Commute ((Units.map π.cartan.val.toMonoidHom v : Rˣ) : R)
          (xPart (π.rep b) (P b) K (!b) i p (m + l)) := by
        have h0 : Commute ((H z : π.cartan) : R) (xPart (π.rep b) (P b) K (!b) i p (m + l)) :=
          RepPair.commute_incl_xPart b (!b) i p (m + l) _
        simpa [hv] using h0
      simpa using this.units_inv_left) n
  refine (hJ'.mul_sum_jet hvan hH hG hc).trans (congrArg (· * (J : R)) ?_)
  simp only [jet_congr (show (fun z => H z * Ring.inverse (H z)) =ᶠ[𝓝 p] fun _ => 1 from
    hev.mono fun z hz => Ring.mul_inverse_cancel _ hz)]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [part_eq_zero (c := xSeq (π.rep b) (!b) i) (P := P b i) (K := 0) (p := p) (l := l)
      fun _ => l.zero_le, xPart]
  rw [sum_eq_single_of_mem 0 (mem_range.2 hK) fun n _ hn => by simp [jet_const, hn]]
  simp

variable (hħ : ħ ≠ 0) (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
  (hs : IsGenericShift (P true) (P false) s) (hs' : IsGenericShift (P false) (P true) (-s))
  (hJ : ∀ b ε i, ∀ p ∈ P b i,
    Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε i p n) K p J
      fun z => π.slotMult P K b ε i (slotDir b * z + s))
  (hu : ∀ b i, ∀ p ∈ P b i, IsUnit (π.xiPair P K (!b) i (p + slotDir b * s)))

include hħ h hs hs' hJ hu

/-- **The R-matrix carries the currents of the tensor product to those of the exchanged one.** -/
theorem mul_xSeq_tensorHom (ε : Bool) (i : I) (r : ℕ) :
    (J : R) * xSeq (tensorHom hħ (h true) (h false) π.commute hs) ε i r =
      shiftedSeq
        (xSeq (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs') ε i) s r * J := by
  set U : Finset ℂ := (P true i).image (· + s) ∪ P false i
  set U' : Finset ℂ := (P false i).image (· + -s) ∪ P true i
  have hU : U'.image (· + s) = U := by
    simp only [U, U', image_union, image_image, Function.comp_def, neg_add_cancel_right,
      image_id']
    exact union_comm _ _
  have hA := isPoleBound_tensorHom hħ (h true) (h false) π.commute hs ε i
  have hB := isPoleBound_tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs' ε i
  have hB' : IsAdapted (shiftedSeq
      (xSeq (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs') ε i) s) U K := by
    have := IsAdapted.shiftedSeq (P := U') hB s
    rwa [hU] at this
  refine apply_eq_of_part (P := U) hA hB' (LinearMap.mulLeft ℂ (J : R))
    (LinearMap.mulRight ℂ (J : R)) (fun u hu' l hl => ?_) r
  have hmove : ∀ w ∈ U', w + s = u → part (shiftedSeq
      (xSeq (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs') ε i) s) U K u l =
      xPart (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs')
        (fun j => (P false j).image (· + -s) ∪ P true j) K ε i w l := by
    rintro w hw rfl
    rw [← hU]
    exact part_shiftedSeq (P := U') hB s w l
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  change (J : R) * xPart (tensorHom hħ (h true) (h false) π.commute hs)
    (fun j => (P true j).image (· + s) ∪ P false j) K ε i u l = _
  have hσ : ∀ b, IsPoleBound (π.swap.rep b) ((fun b => P (!b)) b) K := fun b => h (!b)
  rcases mem_union.1 hu' with hu₁ | hu₁
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hu₁
    rw [hmove p (mem_union_right _ hp) rfl]
    have hn : p + slotDir true * s ∉ P (!true) i := by simpa [slotDir] using hs i i p hp
    have hξ : ∀ n, (jet (π.xiPair P K false i) (p + s) n : π.cartan) =
        jet (fun z => π.xiPair P K (!true) i (z + slotDir true * s)) p n := fun n => by
      simp only [slotDir, if_true, one_mul, Bool.not_true]
      exact (jet_comp_add_const ((π.isRegular_xiPair (h false) i).analytic _ (hs i i p hp)) n).symm
    cases ε
    · have e₁ := π.xPart_tensorHom_false_left hħ h hs hp hl
      have e₂ := π.swap.xPart_tensorHom_false_right (P := fun b => P (!b)) hħ hσ hs' hp hl
      rw [e₁, show xPart (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs')
        (fun j => (P false j).image (· + -s) ∪ P true j) K false i p l =
          xPart (π.rep true) (P true) K false i p l from e₂]
      simp only [hξ]
      exact mul_dressedPart_of_moves h hn (hu true i p hp) (hJ true false i p hp) l
    · have e₁ := π.xPart_tensorHom_true_left hħ h hs hp hl
      have e₂ := π.swap.xPart_tensorHom_true_right (P := fun b => P (!b)) hħ hσ hs' hp hl
      rw [e₁, mul_xPart_of_moves h hn (hJ true true i p hp) l]
      refine congrArg (· * (J : R)) (Eq.trans ?_ e₂.symm)
      refine sum_congr rfl fun n _ => congrArg (· * _) ?_
      rw [← hξ, ← π.xiJet_right h hs hp,
        ← π.swap.xiJet_left (P := fun b => P (!b)) hσ hs' hp, sub_neg_eq_add]
      rfl
  · rw [hmove (u + -s) (mem_union_left _ (mem_image_of_mem (· + -s) hu₁)) (by ring)]
    have hn : u + slotDir false * s ∉ P (!false) i := fun hq => by
      simp only [slotDir, Bool.false_eq_true, if_false, Bool.not_false] at hq
      exact hs i i _ hq (by simpa using hu₁)
    cases ε
    · have e₁ := π.xPart_tensorHom_false_right hħ h hs hu₁ hl
      have e₂ := π.swap.xPart_tensorHom_false_left (P := fun b => P (!b)) hħ hσ hs' hu₁ hl
      rw [e₁, mul_xPart_of_moves h hn (hJ false false i u hu₁) l]
      refine congrArg (· * (J : R)) (Eq.trans ?_ e₂.symm)
      refine sum_congr rfl fun n _ => congrArg (· * _) ?_
      have hj : (jet (fun z => π.xiPair P K (!false) i (z + slotDir false * s)) u n : π.cartan) =
          jet (fun z => π.xiPair P K true i (z - s)) u n := by
        simp [slotDir, sub_eq_add_neg]
      rw [hj, ← π.xiJet_left h hs hu₁,
        ← π.swap.xiJet_right (P := fun b => P (!b)) hσ hs' hu₁, sub_eq_add_neg]
      rfl
    · have e₁ := π.xPart_tensorHom_true_right hħ h hs hu₁ hl
      have e₂ := π.swap.xPart_tensorHom_true_left (P := fun b => P (!b)) hħ hσ hs' hu₁ hl
      rw [e₁, show xPart (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs')
        (fun j => (P false j).image (· + -s) ∪ P true j) K true i (u + -s) l =
          xPart (π.rep false) (P false) K true i u l from e₂]
      have := mul_dressedPart_of_moves h hn (hu false i u hu₁) (hJ false true i u hu₁) l
      simpa [slotDir, sub_eq_add_neg] using this

omit hJ hu in
/-- **The Cartan currents of the two tensor products agree.** -/
theorem mul_xiSeq_tensorHom (i : I) (r : ℕ) :
    (J : R) * xiSeq (tensorHom hħ (h true) (h false) π.commute hs) i r =
      shiftedSeq
        (xiSeq (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs') i) s r * J := by
  have hcomm : ∀ a b, Commute (shiftedSeq (xiSeq (π.rep false) i) (-s) a)
      (xiSeq (π.rep true) i b) := fun a b =>
    (isCommutingData_shiftedSeq (fun y z => (π.commute z y).symm) (-s)).xi_xi i i a b
  have hd : Disjoint ((P false i).image (· + -s)) (P true i) := hs'.disjoint i i
  have key : shiftedSeq (xiSeq (tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs') i) s =
      xiSeq (tensorHom hħ (h true) (h false) π.commute hs) i := by
    rw [tensorHom_xi, tensorHom_xi, shiftedSeq_tensorXi
      (((h false).xiSeq_adapted i).shiftedSeq (-s)) ((h true).xiSeq_adapted i) hd hcomm,
      shiftedSeq_shiftedSeq, neg_add_cancel, shiftedSeq_zero, tensorXi_comm]
    exact fun a b => ((isCommutingData_shiftedSeq π.commute s).xi_xi i i b a).symm
  rw [key]
  exact π.cartan_commute J
    ⟨_, π.cartan_tensorHom_le hħ h hs (Algebra.subset_adjoin ⟨(i, r), rfl⟩)⟩

end StatementNotions.MeromorphicTensor

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian
open scoped Matrix.Norms.Operator TensorProduct ModuleCat

universe v

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ}
  {V W : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **The flip composed with the R-matrix is a map `V ⊗_s W → (W ⊗_{-s} V)(s)`**, the last module
being the pullback by the shift by `s`. -/
theorem eventually_comm_rMatrixOp_isDrinfeldTensor (hħ : ħ ≠ 0) (hc : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, ∀ (U U' : Type v) [AddCommGroup U] [Module ℂ U]
      [Module (Yangian C ħ) U] [IsScalarTower ℂ (Yangian C ħ) U] [AddCommGroup U'] [Module ℂ U']
      [Module (Yangian C ħ) U'] [IsScalarTower ℂ (Yangian C ħ) U']
      (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'),
      IsDrinfeldTensor C ħ s e → IsDrinfeldTensor C ħ (-s) e' →
      ∀ (i : I) (r : ℕ) (t : V ⊗[ℂ] W),
        e' (TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s (e.symm (xi C ħ i r • e t)))) =
            shiftedOp (xiOp C ħ U' i) s r
              (e' (TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s t))) ∧
          ∀ ε, e' (TensorProduct.comm ℂ V W
              (rMatrixOp C ħ V W l c σ s (e.symm (x C ħ ε i r • e t)))) =
            shiftedOp (xOp C ħ U' ε i) s r
              (e' (TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s t))) := by
  obtain ⟨PV, KV, hbV, -⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _)
  obtain ⟨PW, KW, hbW, -⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _)
  set K := max KV KW
  have hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) PV K := fun b i =>
    (hbV b i).mono subset_rfl (le_max_left _ _)
  have hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) PW K := fun b i =>
    (hbW b i).mono subset_rfl (le_max_right _ _)
  let P : Bool → I → Finset ℂ := fun b => if b then PV else PW
  set π := RepPair.ofModules C ħ V W
  have h : ∀ b, IsPoleBound (π.rep b) (P b) K :=
    isPoleBound_ofModules (P := P) hV hW
  have hlħ : (l * ħ : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hc.1.ne') hħ
  filter_upwards [RepPair.eventually_moves h hc hlħ hω, eventually_isGenericShift PV PW,
    tendsto_neg_codiscrete.eventually (eventually_isGenericShift PW PV),
    RepPair.eventually_isSlotShift h] with s hmv hs hs' hslot
  intro U U' _ _ _ _ _ _ _ _ e e' he he' i r t
  have hu : ∀ b i, ∀ p ∈ P b i, IsUnit (π.xiPair P K (!b) i (p + slotDir b * s)) :=
    fun b i p hp => by simpa using (hslot b i p hp 0).2
  have hJ : ∀ b ε i, ∀ p ∈ P b i, Moves π.cartan.val
      (fun n => xPart (π.rep b) (P b) K ε i p n) K p (π.rMatrix l c σ s)
      fun z => π.slotMult P K b ε i (slotDir b * z + s) := fun b ε i p hp => (hmv b ε i p hp).1
  set φ := (((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).trans (tensorMatrix V W)).toAlgHom
  have hleft : φ.comp (leftAction C ħ W V) = π.rep false := AlgHom.ext fun y => by
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun v w => ?_)
    simp [φ, π, RepPair.ofModules, leftAction, TensorProduct.liftAux_tmul]
  have hright : φ.comp (rightAction C ħ W V) = π.rep true := AlgHom.ext fun y => by
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun v w => ?_)
    simp [φ, π, RepPair.ofModules, rightAction, TensorProduct.liftAux_tmul]
  set Δ := tensorHom hħ (h true) (h false) π.commute hs
  set Δ' := tensorHom hħ (h false) (h true) (fun y z => (π.commute z y).symm) hs'
  have hΔ : (tensorMatrix V W).toAlgHom.comp (tensorAction hħ hV hW hs) = Δ :=
    tensorHom_natural hħ (isPoleBound_leftAction hV) (isPoleBound_rightAction hW)
      commute_leftAction_rightAction hs (tensorMatrix V W).toAlgHom
  have hΔ' : φ.comp (tensorAction hħ hW hV hs') = Δ' :=
    (tensorHom_natural hħ (isPoleBound_leftAction hW) (isPoleBound_rightAction hV)
      commute_leftAction_rightAction hs' φ).trans
        (tensorHom_congr hħ hleft hright _ _ _ hs' (h false) (h true) (fun y z => (π.commute z y).symm) hs')
  have key : ∀ (y : Yangian C ħ) (d : ℕ → Yangian C ħ),
      (π.rMatrix l c σ s : Matrix _ _ ℂ) * Δ y =
        shiftedSeq (fun n => Δ' (d n)) s r * (π.rMatrix l c σ s : Matrix _ _ ℂ) →
      e' (TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s (e.symm (y • e t)))) =
        shiftedOp (fun n => (Algebra.lsmul ℂ ℂ U' (d n) : Module.End ℂ U')) s r
          (e' (TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s t))) := by
    intro y d hyd
    rw [((isDrinfeldTensor_iff hħ hV hW hs e).1 he).2 y t, e.symm_apply_apply]
    set L : Module.End ℂ (W ⊗[ℂ] V) →ₐ[ℂ] Module.End ℂ U' := (e'.conjAlgEquiv ℂ).toAlgHom
    have hd : ∀ n, (Algebra.lsmul ℂ ℂ U' (d n) : Module.End ℂ U') =
        L (tensorAction hħ hW hV hs' (d n)) := fun n => LinearMap.ext fun u => by
      simpa [L, LinearEquiv.conjAlgEquiv_apply] using
        ((isDrinfeldTensor_iff hħ hW hV hs' e').1 he').2 (d n) (e'.symm u)
    rw [shiftedOp_eq, funext hd, ← map_shiftedSeq L]
    simp only [L, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    congr 1
    rw [← hΔ] at hyd
    simp only [← DFunLike.congr_fun hΔ', AlgHom.comp_apply] at hyd
    rw [← map_shiftedSeq φ] at hyd
    have := congrArg (fun M => (tensorMatrix V W).symm M t) hyd
    simp [map_mul, φ, rMatrixOp, LinearEquiv.conjAlgEquiv_apply] at this ⊢
    rw [this]
    simp [π]
  exact ⟨key _ (fun n => xi C ħ i n) (mul_xiSeq_tensorHom (π := π) hħ h hs hs' i r),
    fun ε => key _ (fun n => x C ħ ε i n) (mul_xSeq_tensorHom (π := π) hħ h hs hs' hJ hu ε i r)⟩

end StatementNotions.MeromorphicTensor
