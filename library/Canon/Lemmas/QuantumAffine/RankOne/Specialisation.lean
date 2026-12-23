import Canon.Lemmas.QuantumAffine.RankOne.FlagCharacter
import Canon.Lemmas.QuantumAffine.RankOne.SubsetAlgebra
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Specialisation of the rank-one lattice

When `O` is a principal ideal domain and the points are distinct, the lattice `subsetAlgebra c` is
free of rank `2 ^ n`, and after base change along a point `O → k` the multiplications by its
elements are triangular, with the values at the subsets on the diagonal. So the special fibre of a
rank-one module has, as joint generalised eigenvalues of the Cartan part, the specialised values at
the `2 ^ n` subsets, with these multiplicities.
-/

open TensorProduct Module

namespace QuantumAffine.RankOne

variable {ι O : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [IsDomain O]
  [IsPrincipalIdealRing O] {c : ι → Oˣ}

omit [DecidableEq ι] [IsDomain O] in
/-- The lattice is a finite module. -/
theorem subsetAlgebra_finite : Module.Finite O (subsetAlgebra c) :=
  Module.Finite.iff_fg.2 (IsNoetherian.noetherian (Subalgebra.toSubmodule (subsetAlgebra c)))

omit [DecidableEq ι] in
/-- The lattice is a free module. -/
theorem subsetAlgebra_free : Module.Free O (subsetAlgebra c) :=
  have := subsetAlgebra_finite (c := c)
  Module.free_of_finite_type_torsion_free'

/-- For distinct points the lattice has rank `2 ^ n`. -/
theorem finrank_subsetAlgebra (hc : Function.Injective fun j => (c j : O)) :
    finrank O (subsetAlgebra c) = 2 ^ Fintype.card ι := by
  have := subsetAlgebra_finite (c := c)
  have := subsetAlgebra_free (c := c)
  refine le_antisymm ?_ ?_
  · calc finrank O (subsetAlgebra c)
        = finrank O (Subalgebra.toSubmodule (subsetAlgebra c)) := rfl
      _ ≤ finrank O (Finset ι → O) := Submodule.finrank_le _
      _ = 2 ^ Fintype.card ι := by rw [finrank_pi, Fintype.card_finset]
  -- nonzero multiples of all indicators lie in the lattice
  let w : Finset ι → O := fun S => ∏ r ∈ Sᶜ, (Lagrange.nodal S fun j => (c j : O)).eval (c r : O)
  have hw : ∀ S, w S ≠ 0 := fun S => Finset.prod_ne_zero_iff.2 fun r hr => by
    rw [Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (hc.ne fun h => Finset.mem_compl.1 hr (h ▸ hj))
  have hmem : ∀ S, (fun S' => if S' = S then w S else 0) ∈ subsetAlgebra c := fun S => by
    have heq : (fun S' => if S' = S then w S else 0) = layer S.card * ∏ r ∈ Sᶜ,
        ∑ i ∈ Finset.range (Fintype.card ι + 1), (c r : O) ^ i • nodalCoeff c i := by
      funext S'
      have hev : ∀ r, (∑ i ∈ Finset.range (Fintype.card ι + 1),
          (c r : O) ^ i • nodalCoeff c i) S' =
            (Lagrange.nodal S' fun j => (c j : O)).eval (c r : O) := fun r => by
        rw [Polynomial.eval_eq_sum_range' (n := Fintype.card ι + 1)]
        · simp [Finset.sum_apply, nodalCoeff, mul_comm]
        · rw [Lagrange.natDegree_nodal]; exact Nat.lt_succ_of_le (Finset.card_le_univ _)
      rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_congr rfl fun r _ => hev r]
      by_cases h : S' = S
      · subst h; simp [layer, w]
      rw [if_neg h, layer]
      split_ifs with hcard
      · rw [one_mul]
        obtain ⟨r, hr, hrS⟩ : ∃ r ∈ S', r ∉ S := by
          by_contra hsub
          push Not at hsub
          exact h (Finset.eq_of_subset_of_card_le hsub hcard.ge)
        exact (Finset.prod_eq_zero (Finset.mem_compl.2 hrS)
          (Lagrange.eval_nodal_at_node (v := fun j => (c j : O)) hr)).symm
      · rw [zero_mul]
    rw [heq]
    exact mul_mem (layer_mem c _) (prod_mem fun r _ => sum_mem fun i _ =>
      Subalgebra.smul_mem _ (nodalCoeff_mem c i) _)
  let L : (Finset ι → O) →ₗ[O] subsetAlgebra c :=
    ∑ S, (LinearMap.proj S : (Finset ι → O) →ₗ[O] O).smulRight (⟨_, hmem S⟩ : subsetAlgebra c)
  have hL : Function.Injective L := by
    intro g g' h
    funext S
    have hS : ∀ g : Finset ι → O, (L g : Finset ι → O) S = g S * w S := fun g => by
      simp [L, Finset.sum_apply]
    have := congrArg (fun v : subsetAlgebra c => (v : Finset ι → O) S) h
    rw [hS, hS] at this
    exact mul_right_cancel₀ (hw S) this
  calc 2 ^ Fintype.card ι = finrank O (Finset ι → O) := by rw [finrank_pi, Fintype.card_finset]
    _ ≤ finrank O (subsetAlgebra c) := LinearMap.finrank_le_finrank_of_injective hL

variable (k : Type*) [Field k] [Algebra O k]

/-- The image in the special fibre of the elements of the lattice vanishing at the first `i`
subsets. -/
noncomputable def fibreFlag (c : ι → Oˣ) (e : Fin (2 ^ Fintype.card ι) ≃ Finset ι) (i : ℕ) :
    Submodule k (k ⊗[O] subsetAlgebra c) :=
  Submodule.span k ((fun g => (1 : k) ⊗ₜ[O] g) ''
    {g : subsetAlgebra c | ∀ l : Fin (2 ^ Fintype.card ι), (l : ℕ) < i →
      (g : Finset ι → O) (e l) = 0})

/-- **Multiplicities in the special fibre.** -/
theorem finrank_iInf_maxGenEigenspace_fibre [IsAlgClosed k]
    (hc : Function.Injective fun j => (c j : O)) {α : Type*} [DecidableEq (α → k)]
    (g : α → subsetAlgebra c) (γ : α → k) :
    finrank k (⨅ a, Module.End.maxGenEigenspace ((LinearMap.mulLeft O (g a)).baseChange k) (γ a) :
        Submodule k (k ⊗[O] subsetAlgebra c)) =
      (Finset.univ.filter fun S : Finset ι =>
        (fun a => algebraMap O k ((g a : Finset ι → O) S)) = γ).card := by
  have := subsetAlgebra_finite (c := c)
  have := subsetAlgebra_free (c := c)
  set N := 2 ^ Fintype.card ι with hN
  let e : Fin N ≃ Finset ι := (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset])).symm
  let χ : ℕ → α → k := fun l a =>
    if h : l < N then algebraMap O k ((g a : Finset ι → O) (e ⟨l, h⟩)) else 0
  have hdim : finrank k (k ⊗[O] subsetAlgebra c) = N := by
    rw [Module.finrank_baseChange, finrank_subsetAlgebra hc]
  have hW : fibreFlag k c e 0 = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul a v =>
      rw [show a ⊗ₜ[O] v = a • ((1 : k) ⊗ₜ[O] v) by simp [TensorProduct.smul_tmul']]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, by simp, rfl⟩)
  have hbot : fibreFlag k c e N = ⊥ := by
    rw [fibreFlag, Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    have : v = 0 := Subtype.ext <| funext fun S => by
      simpa using hv (e.symm S) (e.symm S).isLt
    simp [this]
  have hanti : ∀ i < N, fibreFlag k c e (i + 1) ≤ fibreFlag k c e i := fun i _ =>
    Submodule.span_mono (Set.image_mono fun v hv l hl => hv l (Nat.lt_succ_of_lt hl))
  have hstep : ∀ i < N,
      finrank k (fibreFlag k c e i) ≤ finrank k (fibreFlag k c e (i + 1)) + 1 := by
    intro i hi
    let M : Submodule O (subsetAlgebra c) :=
      { carrier := {v | ∀ l : Fin N, (l : ℕ) < i → (v : Finset ι → O) (e l) = 0}
        add_mem' := fun hv hv' l hl => by simp [hv l hl, hv' l hl]
        zero_mem' := fun l _ => rfl
        smul_mem' := fun a v hv l hl => by simp [hv l hl] }
    let ev : subsetAlgebra c →ₗ[O] O := (evalAt c (e ⟨i, hi⟩)).toLinearMap
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (M.map ev)).principal
    obtain ⟨v, hv, hva⟩ := Submodule.mem_map.1 (ha.symm ▸ Submodule.mem_span_singleton_self a :
      a ∈ M.map ev)
    have hle : fibreFlag k c e i ≤ fibreFlag k c e (i + 1) ⊔ k ∙ ((1 : k) ⊗ₜ[O] v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
        (ha ▸ Submodule.mem_map_of_mem (f := ev) (show x ∈ M from hx))
      refine Submodule.mem_sup.2 ⟨(1 : k) ⊗ₜ[O] (x - b • v), Submodule.subset_span ⟨_, ?_, rfl⟩,
        algebraMap O k b • ((1 : k) ⊗ₜ[O] v), Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _), ?_⟩
      · intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
        · simp [hx l hl, hv l hl]
        · obtain rfl : l = ⟨i, hi⟩ := Fin.ext hl
          have : (x : Finset ι → O) (e ⟨i, hi⟩) = b * (v : Finset ι → O) (e ⟨i, hi⟩) := by
            rw [← smul_eq_mul, show (v : Finset ι → O) (e ⟨i, hi⟩) = a from hva]
            exact hb.symm
          simp [this]
      · rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, algebraMap_smul, sub_add_cancel]
    refine (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
    exact Nat.add_le_add_left ((finrank_span_le_card ({_} : Set _)).trans (by simp)) _
  have hchar : ∀ i < N, ∀ a, ∀ x ∈ fibreFlag k c e i,
      (LinearMap.mulLeft O (g a)).baseChange k x - χ i a • x ∈ fibreFlag k c e (i + 1) := by
    intro i hi a x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      refine Submodule.subset_span ⟨g a * v - (g a : Finset ι → O) (e ⟨i, hi⟩) • v, ?_, ?_⟩
      · intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
        · simp [hv l hl]
        · obtain rfl : l = ⟨i, hi⟩ := Fin.ext hl
          simp
      · simp only [χ, dif_pos hi]
        rw [LinearMap.baseChange_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
          algebraMap_smul, LinearMap.mulLeft_apply]
    | zero => simp
    | add y z _ _ hy hz => simpa [smul_add, add_sub_add_comm] using Submodule.add_mem _ hy hz
    | smul r y _ hy => simpa [smul_sub, smul_comm r] using Submodule.smul_mem _ r hy
  have hcomm : ∀ a b, Commute ((LinearMap.mulLeft O (g a)).baseChange k)
      ((LinearMap.mulLeft O (g b)).baseChange k) := fun a b => by
    refine Commute.map ?_ (Module.End.baseChangeHom O k (subsetAlgebra c))
    exact LinearMap.ext fun v => by simp [Module.End.mul_apply, mul_left_comm]
  rw [finrank_iInf_maxGenEigenspace_of_flag hcomm hW hbot hanti hstep hdim hchar γ]
  refine Finset.card_bij (fun l hl => e ⟨l, Finset.mem_range.1 (Finset.mem_filter.1 hl).1⟩)
    (fun l hl => ?_) (fun l hl l' hl' h => by simpa using h) fun S hS => ?_
  · obtain ⟨hl₁, hl₂⟩ := Finset.mem_filter.1 hl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine Eq.trans ?_ hl₂
    funext a
    simp [χ, Finset.mem_range.1 hl₁]
  · refine ⟨(e.symm S : ℕ), Finset.mem_filter.2 ⟨Finset.mem_range.2 (e.symm S).isLt, ?_⟩,
      by simp⟩
    rw [← (Finset.mem_filter.1 hS).2]
    funext a
    simp [χ, (e.symm S).isLt]

end QuantumAffine.RankOne
