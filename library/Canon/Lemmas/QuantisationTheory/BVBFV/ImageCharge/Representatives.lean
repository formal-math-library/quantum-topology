/-
Representatives of residual fields that are constant along a collar.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.LocalCohomology.CollarNormalForm

/-!
# Representatives constant along a collar

Let `r` be a retraction of a neighbourhood of the boundary onto the boundary, that of a collar.
The classes relative to a union of boundary components have representatives, linear in the class,
which vanish near these components and near the others are pulled back by `r` from their boundary
values.

## Main results

* `QuantisationTheory.BVBFV.exists_collarRepresentatives`: the representatives.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {r : P.M → P.M} {U : Set P.M}

/-- A retraction of a neighbourhood of the boundary onto the boundary is idempotent at the points
mapped into the boundary. -/
theorem pullback_pullback_retraction {q : ℕ}
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x)
    (hrb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x))
    (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) (hU : IsOpen U) {x : P.M} (hx : x ∈ U)
    (hrx : r x ∈ U) (α : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r
        (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r α) x =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r α x := by
  have hd : ∀ y ∈ U, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y :=
    fun y hy => (hr y hy).mdifferentiableAt (by simp)
  have heq : r ∘ r =ᶠ[𝓝 x] r :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => hfix _ (hrb y hy)
  rw [← pullback_comp_apply (hd _ hrx) (hd _ hx) α]
  ext v
  rw [pullback_apply, pullback_apply, heq.mfderiv_eq]
  exact congrArg (fun y : P.M =>
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from α y) fun i =>
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r x (v i)) heq.self_of_nhds

/-- A closed relative form is cohomologous to one which vanishes near its part of the boundary
and is constant along the collar near the other part. -/
theorem exists_cohomologous_collar (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x)
    (hrb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x))
    (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) {s : Set P.N} (hs : IsClopen s)
    (p : ℕ) (θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p))
    (hθ : ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ.1.1 y = 0) :
    ∃ θ' : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      θ.1.1 - θ'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p ∧
        (∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ'.1.1 y = 0) ∧
        ∀ z ∈ P.incl '' sᶜ, ∀ᶠ y in 𝓝 z,
          θ'.1.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r θ'.1.1 y := by
  obtain ⟨hA, hB, hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 s hs
  have hBb : P.incl '' sᶜ ⊆ (𝓡∂ (n + 1)).boundary P.M := hb ▸ subset_union_right
  have hBo := eventually_mem_of_boundary_eq_union hA hd.symm (hb.trans (union_comm _ _))
  obtain ⟨OA, OB, hOA, hOB, hAO, hBO, hdO⟩ := normal_separation hA hB hd
  have hfix' : ∀ y ∈ P.incl '' sᶜ, r y = y := fun y hy => hfix y (hBb hy)
  have hBU : P.incl '' sᶜ ⊆ U ∩ OB := fun y hy => ⟨hbU y (hBb hy), hBO hy⟩
  have hθs : IsSmoothForm (𝓡∂ (n + 1)) θ.1.1 :=
    ((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).1 θ.1.2
      |> fun h => isSmoothForm_of_forall_contDiffWithinAt fun x => (h x trivial).1)
  have hθd : Manifold.extDeriv (𝓡∂ (n + 1)) θ.1.1 = 0 := LinearMap.mem_ker.1 θ.2
  have hclosed : ∀ x ∈ U ∩ OB, Manifold.extDeriv (𝓡∂ (n + 1)) θ.1.1 x =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (Manifold.extDeriv (𝓡∂ (n + 1)) θ.1.1) x :=
    fun x _ => by rw [hθd, pullback_zero]
  -- near the other part the collar retraction may be applied twice
  have hrU : ∀ V : Set P.M, IsOpen V → P.incl '' sᶜ ⊆ V → ∀ z ∈ P.incl '' sᶜ,
      ∀ᶠ y in 𝓝 z, y ∈ U ∧ y ∈ V ∧ r y ∈ U ∧ r y ∈ V := fun V hV hBV z hz => by
    have hc := (hr z (hbU z (hBb hz))).continuousAt
    filter_upwards [hU.mem_nhds (hbU z (hBb hz)), hV.mem_nhds (hBV hz),
      hc.preimage_mem_nhds ((hfix' z hz).symm ▸ hU.mem_nhds (hbU z (hBb hz))),
      hc.preimage_mem_nhds ((hfix' z hz).symm ▸ hV.mem_nhds (hBV hz))] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  cases p with
  | zero =>
    refine ⟨θ, by rw [sub_self]; exact Submodule.zero_mem _, hθ, fun z hz => ?_⟩
    obtain ⟨V, hV, hBV, -, heq⟩ := eventually_eq_pullback_of_zero hB hBb hBo (hU.inter hOB)
      hBU (fun x hx => hr x hx.1) hfix' hθs hclosed
    exact eventually_of_mem (hV.mem_nhds (hBV hz)) heq
  | succ q =>
    obtain ⟨ν, hνs, -, hν0, V, hV, hBV, -, heq⟩ :=
      exists_extDeriv_add_eventuallyEq_pullback hB hBb hBo (hU.inter hOB) hBU
        (fun x hx => hr x hx.1) hfix' hθs hclosed
    have hνA : ∀ y ∈ OA, ν y = 0 := fun y hy =>
      hν0 y fun h => disjoint_left.1 hdO hy h.2
    have hdνA : ∀ y ∈ OA, Manifold.extDeriv (𝓡∂ (n + 1)) ν y = 0 := fun y hy => by
      rw [extDeriv_congr_of_eqOn hOA (η' := (0 : ℝ) • ν)
        (fun w hw => (hνA w hw).trans (zero_smul ℝ (ν w)).symm) hy, Manifold.extDeriv_smul]
      exact zero_smul ℝ _
    have hrel : ∀ {k : ℕ} {α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ},
        IsSmoothForm (𝓡∂ (n + 1)) α → (∀ y ∈ OA, α y = 0) →
          α ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s k := fun hα h0 =>
      ⟨hα, fun y hy => pullback_eq_zero_apply (h0 _ (hAO (mem_image_of_mem _ hy)))⟩
    refine ⟨θ - ⟨⟨_, hrel hνs.extDeriv hdνA⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hνs)⟩,
      ⟨⟨ν, hrel hνs hνA⟩, (sub_sub_cancel θ.1.1 (Manifold.extDeriv (𝓡∂ (n + 1)) ν)).symm⟩,
      fun z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [hθ z hz, hOA.mem_nhds (hAO hz)] with y h1 h2
      show θ.1.1 y - Manifold.extDeriv (𝓡∂ (n + 1)) ν y = 0
      rw [h1, hdνA y h2, sub_zero]
    · filter_upwards [hrU V hV hBV z hz] with y ⟨hyU, hyV, hryU, hryV⟩
      ext v
      show θ.1.1 y v - Manifold.extDeriv (𝓡∂ (n + 1)) ν y v =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r
          (θ.1.1 - Manifold.extDeriv (𝓡∂ (n + 1)) ν) y v
      have h1 := DFunLike.congr_fun (heq y hyV) v
      have h2 := DFunLike.congr_fun
        (pullback_pullback_retraction hr hrb hfix hU hyU hryU θ.1.1) v
      have h3 := DFunLike.congr_fun (heq (r y) hryV)
        fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y (v i)
      simp only [ContinuousAlternatingMap.add_apply, pullback_apply] at h1 h2 h3 ⊢
      simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
      linarith

set_option maxHeartbeats 400000 in
/-- **Representatives constant along a collar.** -/
theorem exists_collarRepresentatives (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x)
    (hrb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x))
    (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) {s : Set P.N} (hs : IsClopen s)
    (p : ℕ) :
    ∃ rep : P.dirichletCohomology ⟨s, hs.isOpen⟩ p →ₗ[ℝ]
        LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      (∀ x, P.dirichletClass ⟨s, hs.isOpen⟩ p (rep x) = x) ∧
        (∀ x, ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, (rep x).1.1 y = 0) ∧
        ∀ x, ∀ z ∈ P.incl '' sᶜ, ∀ᶠ y in 𝓝 z,
          (rep x).1.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (rep x).1.1 y := by
  let Z : Submodule ℝ (LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p)) :=
    { carrier := {θ | (∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ.1.1 y = 0) ∧
        ∀ z ∈ P.incl '' sᶜ, ∀ᶠ y in 𝓝 z,
          θ.1.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r θ.1.1 y}
      add_mem' := fun {a b} ha hb => ⟨fun z hz => by
        filter_upwards [ha.1 z hz, hb.1 z hz] with y h h'
        show a.1.1 y + b.1.1 y = 0
        rw [h, h', add_zero], fun z hz => by
        filter_upwards [ha.2 z hz, hb.2 z hz] with y h h'
        show a.1.1 y + b.1.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (a.1.1 + b.1.1) y
        rw [pullback_add, Pi.add_apply, ← h, ← h']⟩
      zero_mem' := ⟨fun z _ => Eventually.of_forall fun y => rfl,
        fun z _ => Eventually.of_forall fun y => by
          show (0 : TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin p]→L[ℝ] ℝ) = pullback _ _ r 0 y
          rw [pullback_zero]
          rfl⟩
      smul_mem' := fun c a ha => ⟨fun z hz => by
        filter_upwards [ha.1 z hz] with y h
        show c • a.1.1 y = 0
        rw [h, smul_zero], fun z hz => by
        filter_upwards [ha.2 z hz] with y h
        show c • a.1.1 y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (c • a.1.1) y
        rw [Manifold.pullback_smul, Pi.smul_apply, ← h]⟩ }
  obtain ⟨g, hg, hgZ⟩ := PolarisedManifold.exists_section_mem
    (P.dirichletClass ⟨s, hs.isOpen⟩ p) Z fun x => by
      obtain ⟨θ, hθ, hθ0⟩ := PolarisedManifold.exists_vanishing_representative P hs p x
      obtain ⟨θ', he, h0, hc⟩ := exists_cohomologous_collar hU hbU hr hrb hfix hs p θ hθ0
      exact ⟨θ', ⟨h0, hc⟩, Eq.trans ((Submodule.Quotient.eq _ (x := θ) (y := θ')).2 he).symm hθ⟩
  exact ⟨g, hg, fun x => (hgZ x).1, fun x => (hgZ x).2⟩

end QuantisationTheory.BVBFV
