import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Canon.Lemmas.SharedLemmas.Switch.Woronowicz.Generation
import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-!
# The Haar state of a compact matrix quantum group

Van Daele's proof that a compact quantum group has a Haar state, for compact matrix quantum groups.
On a corepresentation matrix the convolution of states is the product of matrices, and invertibility
of the transposed matrix takes the place of the cancellation property.
-/

noncomputable section

open CStarAlgebra CStarMinTensor CompactMatrixQuantumGroup Filter Matrix Topology
open scoped ComplexOrder

universe u

namespace SharedLemmas.Woronowicz

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h φ ψ χ : StrongDual ℂ A}

variable (Δ) in
/-- The convolution `(φ ⊗ ψ) Δ` of two functionals. -/
def conv (φ ψ : StrongDual ℂ A) : StrongDual ℂ A :=
  (prodState φ ψ).comp ⟨Δ.toAlgHom.toLinearMap, map_continuous Δ⟩

/-- The convolution of two states is a state. -/
theorem isState_conv (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) :
    IsState (conv Δ φ ψ).toLinearMap :=
  (isState_prodState hφ hψ).comp _ (fun a => NonUnitalStarAlgHom.norm_apply_le Δ a) (map_one Δ)

/-- On a corepresentation matrix convolution is the product of matrices. -/
theorem conv_apply {ι : Type*} [Fintype ι] {v : Matrix ι ι A}
    (hv : ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) (hφ : IsState φ.toLinearMap) (i j : ι) :
    conv Δ φ ψ (v i j) = ∑ k, φ (v i k) * ψ (v k j) := by
  change prodState φ ψ (Δ (v i j)) = _
  simp only [hv, map_sum, prodState_tmul hφ]

variable {n : ℕ} {u : Matrix (Fin n) (Fin n) A} (hu : IsCompactMatrixQuantumGroup Δ u)
include hu

/-- Continuous linear maps that agree on the entries of the corepresentation matrices are equal. -/
theorem clm_ext_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : A →L[ℂ] E}
    (h : ∀ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
      (∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) → IsUnit vᵀ → ∀ i j, S (v i j) = T (v i j)) :
    S = T :=
  ContinuousLinearMap.ext fun x => hu.dense_adjoin.induction (P := fun x => S x = T x)
    (fun _ => mem_of_mem_adjoin (M := LinearMap.eqLocus S.toLinearMap T.toLinearMap) hu.comul_apply
      hu.isUnit hu.isUnit_transpose fun m v hv _ hv' _ => h m v hv hv')
    (isClosed_eq S.continuous T.continuous) x

/-- Convolution of states is associative. -/
theorem conv_assoc (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) :
    conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ) :=
  clm_ext_entries hu fun m v hv _ i j => by
    simp only [conv_apply hv, hφ, hψ, isState_conv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Every state `φ` is absorbed by some state, on both sides: by a limit of means of its powers. -/
theorem exists_conv_eq (hφ : IsState φ.toLinearMap) :
    ∃ h : StrongDual ℂ A, IsState h.toLinearMap ∧ conv Δ φ h = h ∧ conv Δ h φ = h := by
  have hst (k) : IsState ((conv Δ φ)^[k] φ).toLinearMap := by
    induction k with
    | zero => exact hφ
    | succ k ih => rw [Function.iterate_succ_apply']; exact isState_conv hφ ih
  have hcomm (k) : conv Δ ((conv Δ φ)^[k] φ) φ = (conv Δ φ)^[k + 1] φ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', conv_assoc hu hφ (hst k), ih]
      exact (Function.iterate_succ_apply' ..).symm
  set avg : ℕ → WeakDual ℂ A := fun n => StrongDual.toWeakDual
    (((Finset.range (n + 1)).card : ℂ)⁻¹ • ∑ k ∈ Finset.range (n + 1), (conv Δ φ)^[k] φ)
  obtain ⟨h, hh, hlim⟩ := isCompact_states.ultrafilter_le_nhds ((hyperfilter ℕ).map avg)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n =>
      IsState.average Finset.nonempty_range_add_one fun k _ => hst k)))
  have key (a b : A) (hab : ∀ k, ((conv Δ φ)^[k] φ) b = ((conv Δ φ)^[k + 1] φ) a) : h b = h a := by
    have hbdd : Bornology.IsBounded (Set.range fun k => ((conv Δ φ)^[k] φ) a) :=
      isBounded_iff_forall_norm_le.2 ⟨‖a‖, Set.forall_mem_range.2 fun k => (hst k).norm_apply_le a⟩
    have h0 : Tendsto (fun n => avg n b - avg n a) atTop (𝓝 0) := by
      refine ((tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℂ (f := conv Δ φ) (g := (· a))
        hbdd).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [avg, StrongDual.toWeakDual_apply, _root_.smul_apply, FunLike.coe_sum,
        Finset.sum_apply, birkhoffAverage, birkhoffSum, Finset.card_range, hab, Function.comp_apply]
      rfl
    have hcont : Continuous fun h : WeakDual ℂ A => h b - h a :=
      (WeakDual.eval_continuous b).sub (WeakDual.eval_continuous a)
    exact sub_eq_zero.1 (tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
      (h0.mono_left Nat.hyperfilter_le_atTop))
  exact ⟨WeakDual.toStrongDual h, hh, ContinuousLinearMap.ext fun a => key a _ fun k =>
    by rw [Function.iterate_succ_apply']; rfl, ContinuousLinearMap.ext fun a =>
      (prodState_eq_comp_rightSlice hh hφ _).trans (key a _ fun k => by
        rw [← hcomm]; exact (prodState_eq_comp_rightSlice (hst k) hφ _).symm)⟩

/-- A state that absorbs a mean of states on both sides absorbs each of them on the right. -/
theorem conv_eq_of_average {ι : Type*} {s : Finset ι} {ψ : ι → StrongDual ℂ A}
    (hψ : ∀ i ∈ s, IsState (ψ i).toLinearMap) (hh : IsState h.toLinearMap)
    (hl : conv Δ ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) h = h)
    (hr : conv Δ h ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) = h) {i : ι} (hi : i ∈ s) :
    conv Δ h (ψ i) = h := by
  set ω := (s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i
  have hω : IsState ω.toLinearMap := IsState.average ⟨i, hi⟩ hψ
  refine clm_ext_entries hu fun m v hv hv' j k => ?_
  -- the slices of `Δ b` for `b = h(v) v`
  set b : Matrix (Fin m) (Fin m) A := of fun j k => ∑ l, h (v j l) • v l k
  have hb {φ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap) (k) :
      leftSlice φ (Δ (b j k)) = ∑ l, conv Δ h φ (v j l) • v l k := by
    simp only [b, of_apply, map_sum, map_smul, hv, leftSlice_tmul hφ, conv_apply hv hh,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hzero (k) : prodState ω h
      (star (Δ (b j k) - tmul 1 (b j k)) * (Δ (b j k) - tmul 1 (b j k))) = 0 := by
    have hfix : leftSlice ω (Δ (b j k)) = b j k := (hb hω k).trans (by rw [hr]; rfl)
    have hfix' : leftSlice ω (Δ (star (b j k))) = star (b j k) := by
      rw [StarHomClass.map_star Δ, leftSlice_star hω, hfix]
    have hinv (y : A) : h (leftSlice ω (Δ y)) = h y := DFunLike.congr_fun hl y
    simp only [star_sub, star_tmul, star_one, sub_mul, mul_sub, map_sub, prodState_apply,
      leftSlice_mul_inr hω, leftSlice_inr_mul hω, tmul_mul_tmul, one_mul, leftSlice_tmul hω,
      hω.map_one, one_smul, ← StarHomClass.map_star Δ, ← map_mul, hinv, hfix, hfix', sub_self]
  have hx (x k) : h (x * ∑ l, conv Δ h (ψ i) (v j l) • v l k) = h (x * b j k) := by
    have h0 : prodState (ψ i) h
        (star (Δ (b j k) - tmul 1 (b j k)) * (Δ (b j k) - tmul 1 (b j k))) = 0 := by
      have h1 := hzero k
      rw [prodState_eq_comp_rightSlice hω hh] at h1
      simp only [ω, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (by simp [Finset.card_ne_zero_of_mem hi])
      rw [prodState_eq_comp_rightSlice (hψ i hi) hh]
      refine (Finset.sum_eq_zero_iff_of_nonneg fun j hj => ?_).1 h2 i hi
      rw [← prodState_eq_comp_rightSlice (hψ j hj) hh]
      exact (isState_prodState (hψ j hj) hh).nonneg _
    have := (isState_prodState (hψ i hi) hh).mul_eq_zero h0 (tmul 1 x)
    rwa [mul_sub, map_sub, sub_eq_zero, tmul_mul_tmul, one_mul, prodState_apply, prodState_apply,
      leftSlice_inr_mul (hψ i hi), leftSlice_tmul (hψ i hi), (hψ i hi).map_one, one_smul,
      hb (hψ i hi)] at this
  obtain ⟨w, hw⟩ := hv'.exists_left_inv
  have h1 := congrArg h (sum_mul_sum_smul hw (fun l => conv Δ h (ψ i) (v j l)) k)
  have h2 := congrArg h (sum_mul_sum_smul hw (fun l => h (v j l)) k)
  simp only [map_sum, transpose_apply, hx, map_smul, hh.map_one] at h1 h2
  simpa using h1.symm.trans h2

/-- Some state absorbs every state on the right. -/
theorem exists_forall_conv_eq : ∃ h : StrongDual ℂ A, IsState h.toLinearMap ∧
    ∀ ψ : StrongDual ℂ A, IsState ψ.toLinearMap → conv Δ h ψ = h := by
  classical
  have := hu.nontrivial
  obtain ⟨φ, hφ, -⟩ := exists_state_apply_star_mul_self (1 : A)
  let F (ψ : {ψ : StrongDual ℂ A // IsState ψ.toLinearMap}) : Set (WeakDual ℂ A) :=
    {h | ∀ a, h (rightSlice ψ.1 (Δ a)) = h a}
  have hF (ψ) : IsClosed (F ψ) := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun a =>
      isClosed_eq (WeakDual.eval_continuous _) (WeakDual.eval_continuous _)
  obtain ⟨h, hh, hmem⟩ := isCompact_states.inter_iInter_nonempty F hF fun s => by
    obtain ⟨h, hh, hl, hr⟩ := exists_conv_eq hu (IsState.average
      (Finset.insert_nonempty ⟨φ, hφ⟩ s) (ψ := Subtype.val) fun ψ _ => ψ.2)
    refine ⟨StrongDual.toWeakDual h, hh, Set.mem_iInter₂.2 fun ψ hψ a => ?_⟩
    exact (prodState_eq_comp_rightSlice hh ψ.2 _).symm.trans (DFunLike.congr_fun
      (conv_eq_of_average hu (fun ψ _ => ψ.2) hh hl hr (Finset.mem_insert_of_mem hψ)) a)
  exact ⟨WeakDual.toStrongDual h, hh, fun ψ hψ => ContinuousLinearMap.ext fun a =>
    (prodState_eq_comp_rightSlice hh hψ _).trans (Set.mem_iInter.1 hmem ⟨ψ, hψ⟩ a)⟩

/-- A compact matrix quantum group has a Haar state. The opposite one has the transposed matrix. -/
theorem exists_isHaarState : ∃ h : StrongDual ℂ A, IsHaarState Δ h.toLinearMap := by
  obtain ⟨h, hh, hr⟩ := exists_forall_conv_eq hu
  have hrange := (Equiv.prodComm (Fin n) (Fin n)).surjective.range_comp fun p => u p.1 p.2
  obtain ⟨k, hk, hl⟩ := exists_forall_conv_eq (Δ := (swap A A).comp Δ) (u := uᵀ)
    ⟨hu.pos, hu.nontrivial, hrange ▸ hu.dense_adjoin, fun i j => by
      simp [hu.comul_apply, swap_tmul], hu.isUnit_transpose, hu.isUnit⟩
  replace hl (ψ : StrongDual ℂ A) (hψ : IsState ψ.toLinearMap) : conv Δ ψ k = k :=
    ContinuousLinearMap.ext fun a =>
      (prodState_eq_comp_rightSlice hψ hk _).trans (DFunLike.congr_fun (hl ψ hψ) a)
  obtain rfl : h = k := (hr k hk).symm.trans (hl h hh)
  have hscalar (a b : A) (hb : ∀ ψ : StrongDual ℂ A, IsState ψ.toLinearMap → ψ b = h a) :
      b = h a • 1 := sub_eq_zero.1 (eq_zero_of_forall_state fun ψ hψ => by
    rw [map_sub, map_smul, hψ.map_one, smul_eq_mul, mul_one, hb ψ hψ, sub_self])
  exact ⟨h, hh, rightSlice h, leftSlice h, rightSlice_tmul hh, leftSlice_tmul hh, fun a =>
    ⟨hscalar a _ fun ψ hψ => (prodState_eq_comp_rightSlice hψ hh _).symm.trans
      (DFunLike.congr_fun (hl ψ hψ) a), hscalar a _ fun ψ hψ => DFunLike.congr_fun (hr ψ hψ) a⟩⟩

omit hu in
/-- The Haar state is unique. -/
theorem eq_of_isHaarState {h k : StrongDual ℂ A} (hh : IsHaarState Δ h.toLinearMap)
    (hk : IsHaarState Δ k.toLinearMap) : h = k := by
  obtain ⟨hh, L, _, hL, _, hLΔ⟩ := hh
  obtain ⟨hk, _, R, _, hR, hRΔ⟩ := hk
  have hLR : h.comp R = k.comp L := clm_ext fun a b => by simpa [hL, hR] using mul_comm _ _
  ext a
  simpa [(hLΔ a).1, (hRΔ a).2, hh.map_one, hk.map_one] using (DFunLike.congr_fun hLR (Δ a)).symm

end SharedLemmas.Woronowicz
