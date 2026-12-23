/-
Near the diagonal a closed form of the first point may be replaced by one of the second point.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.LocalCohomology.DiagonalNeighbourhood
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Substitution near the diagonal

Let `M` be compact oriented with boundary and let `β`, `α` be closed forms whose supports meet
only in interior points.  A closed form on `M × M` supported near enough to the diagonal has the
same integral against `π₁*β ∧ π₂*α` as against `π₂*β ∧ π₂*α`: near the diagonal the two differ by
the differential of a form which vanishes over the boundary.

## Main results

* `Manifold.BoundaryKernel.integral_extDeriv_eq_zero_of_boundary`: Stokes on `M × M` for forms
  which vanish where one of the points is on the boundary.
* `Manifold.BoundaryKernel.exists_primitive_of_substitution`: the primitive.
* `Manifold.BoundaryKernel.exists_open_pairing_substitution`: the equality of the integrals.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology WedgeAlgebra

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Stokes' theorem on `M × M` for a form which vanishes where one of the points is on the
boundary. -/
theorem integral_extDeriv_eq_zero_of_boundary {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [CompactSpace N] {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N}
    (hb : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {m : ℕ}
    (hm : m + 1 = n + 1 + (n + 1)) {Θ : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        z [⋀^Fin m]→L[ℝ] ℝ}
    (hΘ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Θ)
    (h0 : ∀ z : M × M, (z.1 ∈ (𝓡∂ (n + 1)).boundary M ∨ z.2 ∈ (𝓡∂ (n + 1)).boundary M) →
      Θ z = 0) :
    integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (oM.prod oM)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Θ) = 0 := by
  have hjb : ∀ y, j y ∈ (𝓡∂ (n + 1)).boundary M := fun y => hb.2.2.1.le (mem_range_self y)
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hn' : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  have hst : ∀ η : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) η → integral (𝓡∂ (n + 1)) oM (extDeriv (𝓡∂ (n + 1)) η) =
        integral (𝓡 n) oN (pullback (𝓡 n) (𝓡∂ (n + 1)) j η) := fun η hη =>
    hb.integral_extDeriv_eq hj hη
  have hm' : m + 1 = finrank ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin]; exact hm
  have e₁ : integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM)
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j id) Θ) = 0 :=
    integral_eq_zero _ fun z => pullback_eq_zero_apply (h0 _ (Or.inl (hjb z.1)))
  have e₂ : integral ((𝓡∂ (n + 1)).prod (𝓡 n)) (oM.prod oN)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) Θ) = 0 :=
    integral_eq_zero _ fun z => pullback_eq_zero_apply (h0 _ (Or.inr (hjb z.2)))
  refine (integral_extDeriv_prod_eq (oP := oN) (oQ := oN) hj hj hst hst hn' hn' hn hn hm'
    hΘ).trans ?_
  rw [e₁, e₂, smul_zero, add_zero]

open Classical in
/-- A closed form of the first point minus the same of the second is, near a compact piece `L` of
the diagonal, the differential of a form which vanishes near the part `L'` off the support. -/
theorem exists_primitive_near_diagonal {m : ℕ}
    {β : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (n + 1)) β) (hβd : extDeriv (𝓡∂ (n + 1)) β = 0)
    {L L' : Set M} (hL : IsCompact L) (hL' : IsCompact L') (hL'L : L' ⊆ L)
    (hL'β : ∀ x ∈ L', ∀ᶠ y in 𝓝 x, β y = 0) :
    ∃ ν : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin m]→L[ℝ] ℝ,
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν ∧
      (∀ x ∈ L, ∀ᶠ z in 𝓝 (x, x), extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν z =
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst β z - pullback
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd β z) ∧
      ∀ x ∈ L', ∀ᶠ z in 𝓝 (x, x), ν z = 0 := by
  set γ := pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : M × M → M) β -
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) β
  have h₁ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : M × M → M) β) :=
    hβ.pullback contMDiff_fst
  have h₂ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) β) :=
    hβ.pullback contMDiff_snd
  have hγs : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ :=
      (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) (m + 1)).sub_mem h₁ h₂
  have hγd : ∀ z : M × M, extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ z = 0 := fun z => by
    rw [extDeriv_sub_apply (P := unrestricted) (IsSmoothForm.mem_smoothFormsOn_unrestricted h₁ univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted h₂ univ) (mem_univ z),
      extDeriv_pullback hβ contMDiff_fst, extDeriv_pullback hβ contMDiff_snd, hβd, pullback_zero,
      pullback_zero, Pi.zero_apply, sub_zero]
  have hγ : γ ∈ cocyclesOn (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (diagonalZero (𝓡∂ (n + 1)) M)
      univ (m + 1) := by
    refine ⟨fun z _ => ⟨hγs.contDiffWithinAt z, ?_⟩, fun z _ => hγd z⟩
    rintro hz v hv
    refine sub_eq_zero.2 (Eq.trans ?_
        (pullback_apply (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (I' := 𝓡∂ (n + 1))
      (Prod.snd : M × M → M) β z v).symm)
    refine (pullback_apply (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (I' := 𝓡∂ (n + 1))
        (Prod.fst : M × M → M) β z v).trans ?_
    rw [mfderiv_fst, mfderiv_snd]
    exact congr (congrArg (fun y : M =>
        ⇑(show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ from β y)) hz)
      (funext fun i => hv i)
  obtain ⟨V, hV, hLV, -, hle⟩ :=
    isAcyclicNear_diagonalZero (I := 𝓡∂ (n + 1)) hL (m + 1) univ isOpen_univ (subset_univ _)
  obtain ⟨ν₀, hν₀, hν₀d⟩ := hle hγ
  have hδ : Continuous fun x : M => (x, x) := continuous_id.prodMk continuous_id
  obtain ⟨ν, hν, W, hW, hLW, hWV, heq⟩ := exists_global_eqOn hV (hL.image hδ) hLV hν₀
  have hνd : ∀ z ∈ W, extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν z = γ z := fun z hz =>
    (extDeriv_congr_of_eqOn hW heq hz).trans (hν₀d z (hWV hz))
  set U := W ∩ interior {z : M × M | γ z = 0}
  have hU : IsOpen U := hW.inter isOpen_interior
  have hL'U : (fun x : M => (x, x)) '' L' ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hLW (mem_image_of_mem _ (hL'L hx)), mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [prod_mem_nhds (hL'β x hx) (hL'β x hx)] with z hz
    show pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : M × M → M) β z -
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) β z = 0
    rw [pullback_eq_zero_apply hz.1, pullback_eq_zero_apply hz.2, sub_zero]
  have hνU : ν ∈ cocyclesOn (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (diagonalZero (𝓡∂ (n + 1)) M) U
      m :=
    ⟨fun z _ => hν z (mem_univ z), fun z hz =>
      (hνd z hz.1).trans (interior_subset (s := {w : M × M | γ w = 0}) hz.2)⟩
  have hνs : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν :=
    isSmoothForm_of_forall_contDiffWithinAt fun z => (hν z (mem_univ z)).1
  obtain ⟨V', hV', hL'V', hV'U, hle'⟩ :=
    isAcyclicNear_diagonalZero (I := 𝓡∂ (n + 1)) hL' m U hU hL'U
  cases m with
  | zero =>
    refine ⟨ν, hνs, fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [hW.mem_nhds (hLW (mem_image_of_mem _ hx))] with z hz
      exact hνd z hz
    · filter_upwards [hV'.mem_nhds (hL'V' (mem_image_of_mem _ hx))] with z hz
      exact hle' hνU z hz
  | succ l =>
    obtain ⟨μ₀, hμ₀, hμ₀d⟩ := hle' hνU
    obtain ⟨μ, hμ, W', hW', hL'W', hW'V, heq'⟩ :=
      exists_global_eqOn hV' (hL'.image hδ) hL'V' hμ₀
    have hμs : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ :=
      isSmoothForm_of_forall_contDiffWithinAt fun z => (hμ z (mem_univ z)).1
    refine ⟨ν - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ,
        (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) (l + 1)).sub_mem hνs hμs.extDeriv,
      fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [hW.mem_nhds (hLW (mem_image_of_mem _ hx))] with z hz
      rw [extDeriv_sub_apply (P := unrestricted)
        (IsSmoothForm.mem_smoothFormsOn_unrestricted hνs univ)
        (IsSmoothForm.mem_smoothFormsOn_unrestricted hμs.extDeriv univ) (mem_univ z),
        extDeriv_extDeriv hμs, Pi.zero_apply, sub_zero]
      exact hνd z hz
    · filter_upwards [hW'.mem_nhds (hL'W' (mem_image_of_mem _ hx))] with z hz
      show ν z - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ z = 0
      rw [extDeriv_congr_of_eqOn hW' heq' hz, hμ₀d z (hW'V hz), sub_self]

/-- **The primitive.**  Near the diagonal `(π₁*β - π₂*β) ∧ π₂*α` is the differential of a form
which vanishes where one of the points is on the boundary. -/
theorem exists_primitive_of_substitution {m p : ℕ}
    {β : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (n + 1)) β) (hβd : extDeriv (𝓡∂ (n + 1)) β = 0)
    {α : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ (n + 1)) α) (hαd : extDeriv (𝓡∂ (n + 1)) α = 0)
    (hsupp : ∀ x ∈ (𝓡∂ (n + 1)).boundary M,
      (∀ᶠ y in 𝓝 x, β y = 0) ∨ ∀ᶠ y in 𝓝 x, α y = 0) :
    ∃ ξ : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (m + p)]→L[ℝ] ℝ,
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ ∧
      (∀ z : M × M, (z.1 ∈ (𝓡∂ (n + 1)).boundary M ∨ z.2 ∈ (𝓡∂ (n + 1)).boundary M) →
        ξ z = 0) ∧
      ∀ x : M, ∀ᶠ z in 𝓝 (x, x),
        wedgeForms (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst β - pullback
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd β)
            (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α) z =
          castForm (Nat.add_right_comm m p 1) (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ) z := by
  set Sβ := (interior {x : M | β x = 0})ᶜ
  set Sα := (interior {x : M | α x = 0})ᶜ
  have hSβ : IsClosed Sβ := isOpen_interior.isClosed_compl
  have hSα : IsClosed Sα := isOpen_interior.isClosed_compl
  have hK : Disjoint (Sβ ∩ Sα) ((𝓡∂ (n + 1)).boundary M) :=
    disjoint_left.2 fun x hx hxb => (hsupp x hxb).elim
      (fun h => hx.1 (mem_interior_iff_mem_nhds.2 h))
      fun h => hx.2 (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨φ, hφb, hφK, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡∂ (n + 1)) (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) (hSβ.inter hSα) hK.symm
  set L := (interior {x : M | φ x = 0})ᶜ
  have hL : IsCompact L := isOpen_interior.isClosed_compl.isCompact
  set L' := (Sα ∩ L) \ interior {x : M | φ x = 1}
  have hL' : IsCompact L' :=
    ((hSα.inter isOpen_interior.isClosed_compl).sdiff isOpen_interior).isCompact
  have hL'β : ∀ x ∈ L', ∀ᶠ y in 𝓝 x, β y = 0 := fun x hx => by
    by_contra h
    have hxβ : x ∈ Sβ := fun h' => h (mem_interior_iff_mem_nhds.1 h')
    exact hx.2 (subset_interior_iff_mem_nhdsSet.2 hφK ⟨hxβ, hx.1.1⟩)
  obtain ⟨ν, hν, hνL, hν0⟩ :=
    exists_primitive_near_diagonal hβ hβd hL hL' (fun x hx => hx.1.2) hL'β
  set c : M × M → ℝ := fun z => φ z.1 * φ z.2
  have hc : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ℝ) ∞ c :=
    (φ.contMDiff.comp contMDiff_fst).mul (φ.contMDiff.comp contMDiff_snd)
  set ν' : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin m]→L[ℝ] ℝ := fun z
      => c z • ν z
  have hν' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν' :=
      isSmoothForm_of_forall_contDiffWithinAt fun z =>
    (fun_smul_mem_smoothFormsOn hc
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hν univ) z (mem_univ z)).1
  have hπα : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) α) :=
    hα.pullback contMDiff_snd
  refine ⟨wedgeForms ν' (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α),
      isSmoothForm_wedgeForms hν' hπα,
    fun z hz => wedgeForms_eq_zero_left ?_, fun x => ?_⟩
  · have hzero : ∀ w ∈ (𝓡∂ (n + 1)).boundary M, φ w = 0 := fun w hw =>
      ((eventually_nhdsSet_iff_forall.1 hφb) w hw).self_of_nhds
    show c z • ν z = 0
    rcases hz with h | h <;> simp [c, hzero _ h]
  have hd : ∀ z, castForm (Nat.add_right_comm m p 1)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (wedgeForms ν' (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α))) z =
        wedgeForms (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν')
            (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α) z := fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [castForm_apply, extDeriv_wedgeForms_apply hν' hπα,
      extDeriv_pullback hα contMDiff_snd, hαd, pullback_zero,
      wedgeForms_eq_zero_right (β := (0 : (z : M × M) → TangentSpace
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (p + 1)]→L[ℝ] ℝ))
        rfl]
    simp [Function.comp_def]
  simp only [hd]
  by_cases hxα : x ∈ Sα
  swap
  · have h0 : ∀ᶠ y in 𝓝 x, α y = 0 := mem_interior_iff_mem_nhds.1 (not_not.1 hxα)
    filter_upwards [continuousAt_snd.eventually h0] with z hz
    rw [wedgeForms_eq_zero_right (pullback_eq_zero_apply hz),
      wedgeForms_eq_zero_right (pullback_eq_zero_apply hz)]
  -- the differential of the cut off form
  have hzero : ∀ y, (∀ᶠ z in 𝓝 (y, y), ν' z = 0) → (∀ᶠ w in 𝓝 y, β w = 0) →
      ∀ᶠ z in 𝓝 (y, y), wedgeForms
        (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst β - pullback
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd β)
          (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α) z =
        wedgeForms (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν')
            (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α) z := by
    intro y hy hy'
    filter_upwards [eventually_eventually_nhds.2 hy, prod_mem_nhds hy' hy'] with z hz hz'
    have e1 : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν' z = 0 := by
      rw [extDeriv_congr_of_eventuallyEq
        (η' := (0 : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin m]→L[ℝ] ℝ))
            hz, extDeriv_zero_apply]
    set γ := pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : M × M → M) β -
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) β with hγ
    have e2 : γ z = 0 := by
      rw [hγ, Pi.sub_apply, pullback_eq_zero_apply hz'.1, pullback_eq_zero_apply hz'.2, sub_zero]
    rw [wedgeForms_eq_zero_left e1, wedgeForms_eq_zero_left e2]
  by_cases hx1 : x ∈ interior {x : M | φ x = 1}
  · have hxL : x ∈ L := fun h => by
      have e0 : φ x = 0 := interior_subset (s := {x : M | φ x = 0}) h
      have e1 : φ x = 1 := interior_subset (s := {x : M | φ x = 1}) hx1
      exact zero_ne_one (e0.symm.trans e1)
    filter_upwards [hνL x hxL, eventually_eventually_nhds.2
      (prod_mem_nhds (isOpen_interior.mem_nhds hx1) (isOpen_interior.mem_nhds hx1))] with z hz hz'
    refine wedgeForms_apply_congr ?_ rfl
    refine ((extDeriv_congr_of_eventuallyEq ?_).trans hz).symm
    filter_upwards [hz'] with w hw
    have e1 : φ w.1 = 1 := interior_subset (s := {x : M | φ x = 1}) hw.1
    have e2 : φ w.2 = 1 := interior_subset (s := {x : M | φ x = 1}) hw.2
    show c w • ν w = ν w
    simp [c, e1, e2]
  by_cases hxL : x ∈ L
  · refine hzero x ?_ (hL'β x ⟨⟨hxα, hxL⟩, hx1⟩)
    filter_upwards [hν0 x ⟨⟨hxα, hxL⟩, hx1⟩] with z hz
    show c z • ν z = 0
    rw [hz, smul_zero]
  · refine hzero x ?_ ?_
    · filter_upwards [continuousAt_fst.eventually
        (mem_interior_iff_mem_nhds.1 (not_not.1 hxL) : ∀ᶠ w in 𝓝 (x, x).1, φ w = 0)] with z hz
      show c z • ν z = 0
      simp [c, hz]
    · by_contra h
      have hxβ : x ∈ Sβ := fun h' => h (mem_interior_iff_mem_nhds.1 h')
      exact hx1 (subset_interior_iff_mem_nhdsSet.2 hφK ⟨hxβ, hxα⟩)

/-- **Substitution.**  There is a neighbourhood of the diagonal such that closed forms supported
in it pair equally with `π₁*β ∧ π₂*α` and `π₂*β ∧ π₂*α`. -/
theorem exists_open_pairing_substitution {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [CompactSpace N] {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N}
    (hb : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {q p : ℕ}
    {β : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (n + 1)) β) (hβd : extDeriv (𝓡∂ (n + 1)) β = 0)
    {α : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ (n + 1)) α) (hαd : extDeriv (𝓡∂ (n + 1)) α = 0)
    (hsupp : ∀ x ∈ (𝓡∂ (n + 1)).boundary M,
      (∀ᶠ y in 𝓝 x, β y = 0) ∨ ∀ᶠ y in 𝓝 x, α y = 0) :
    ∃ O : Set (M × M), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧
      ∀ {r : ℕ}, r + (q + p) = n + 1 + (n + 1) →
        ∀ Z : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin r]→L[ℝ] ℝ,
          IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Z → extDeriv
              ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Z = 0 → (∀ z ∉ O, Z z = 0) →
          pairing (oM.prod oM) Z (externalWedge β α) =
            pairing (oM.prod oM) Z (wedgeForms
                (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd β)
              (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd α)) := by
  set β₁ := pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : M × M → M) β
  set β₂ := pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) β
  set α₂ := pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : M × M → M) α
  have hβ₁ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β₁ := hβ.pullback contMDiff_fst
  have hβ₂ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β₂ := hβ.pullback contMDiff_snd
  have hα₂ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) α₂ := hα.pullback contMDiff_snd
  have hdiff : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (β₁ - β₂) :=
      (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) q).sub_mem hβ₁ hβ₂
  have hcpt : ∀ {k : ℕ} {A : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z
      [⋀^Fin k]→L[ℝ] ℝ},
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) A → A ∈ compactFormsIn
          (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) unrestricted univ k := fun hA =>
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hA univ, univ, isCompact_univ, subset_rfl,
      fun z hz => absurd (mem_univ z) hz⟩
  have hsplit : externalWedge β α = wedgeForms β₂ α₂ + wedgeForms (β₁ - β₂) α₂ := funext fun z => by
    show wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (β₁ z)
      (α₂ z) = wedgeAt (β₂ z) (α₂ z) + wedgeAt ((β₁ - β₂) z) (α₂ z)
    refine Eq.trans ?_ (WedgeAlgebra.wedgeAt_add_left _ _ _)
    congr 1
    exact (add_sub_cancel (β₂ z) (β₁ z)).symm
  have hkey : ∀ O : Set (M × M), ∀ {r : ℕ}, r + (q + p) = n + 1 + (n + 1) →
      ∀ Z : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin r]→L[ℝ] ℝ,
          IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Z →
      pairing (oM.prod oM) Z (wedgeForms (β₁ - β₂) α₂) = 0 →
        pairing (oM.prod oM) Z (externalWedge β α) =
          pairing (oM.prod oM) Z (wedgeForms β₂ α₂) := fun O r hr Z hZ h => by
    rw [hsplit, pairing_add_right _
      (hr.trans (by rw [finrank_prod, finrank_euclideanSpace_fin])) isOpen_univ
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hZ univ)
      (hcpt (isSmoothForm_wedgeForms hβ₂ hα₂)) (hcpt (isSmoothForm_wedgeForms hdiff hα₂)),
      h, add_zero]
  cases q with
  | zero =>
    set γ := β₁ - β₂
    have hγd : ∀ z : M × M, extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ z = 0 := fun z => by
      rw [extDeriv_sub_apply (P := unrestricted)
        (IsSmoothForm.mem_smoothFormsOn_unrestricted hβ₁ univ)
        (IsSmoothForm.mem_smoothFormsOn_unrestricted hβ₂ univ) (mem_univ z),
        extDeriv_pullback hβ contMDiff_fst, extDeriv_pullback hβ contMDiff_snd, hβd,
        pullback_zero, pullback_zero, Pi.zero_apply, sub_zero]
    obtain ⟨V, hV, hΔV, -, hle⟩ := isAcyclicNear_diagonalZero (I := 𝓡∂ (n + 1))
      (isCompact_univ (X := M)) 0 univ isOpen_univ (subset_univ _)
    have hγ0 : ∀ z ∈ V, γ z = 0 := fun z hz => by
      refine hle ⟨fun w _ => ⟨hdiff.contDiffWithinAt w, ?_⟩, fun w _ => hγd w⟩ z hz
      rintro hw v -
      refine sub_eq_zero.2 (Eq.trans ?_
          (pullback_apply (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (I' := 𝓡∂ (n + 1))
        (Prod.snd : M × M → M) β w v).symm)
      refine (pullback_apply (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (I' := 𝓡∂ (n + 1))
          (Prod.fst : M × M → M) β w v).trans ?_
      exact congr (congrArg (fun y : M =>
          ⇑(show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 0]→L[ℝ] ℝ from β y)) hw)
        (Subsingleton.elim _ _)
    refine ⟨V, hV, fun x => hΔV ⟨x, mem_univ x, rfl⟩, fun {r} hr Z hZ _ hZV => ?_⟩
    refine hkey V hr Z hZ (integral_eq_zero _ fun z => ?_)
    by_cases hz : z ∈ V
    · exact wedgeForms_eq_zero_right (wedgeForms_eq_zero_left (hγ0 z hz))
    · exact wedgeForms_eq_zero_left (hZV z hz)
  | succ m =>
    obtain ⟨ξ, hξ, hξb, hξd⟩ := exists_primitive_of_substitution hβ hβd hα hαd hsupp
    obtain ⟨O, hOdef⟩ : ∃ O, O = interior {z : M × M | wedgeForms (β₁ - β₂) α₂ z =
        castForm (Nat.add_right_comm m p 1) (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ) z} :=
            ⟨_, rfl⟩
    refine ⟨O, hOdef ▸ isOpen_interior,
      fun x => hOdef ▸ mem_interior_iff_mem_nhds.2 (hξd x), fun {r} hr Z hZ hZd hZO => ?_⟩
    refine hkey O hr Z hZ ?_
    have heq : wedgeForms Z (wedgeForms (β₁ - β₂) α₂) =
        wedgeForms Z (castForm (Nat.add_right_comm m p 1)
            (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ)) := funext fun z => by
      by_cases hz : z ∈ O
      · refine wedgeForms_apply_congr rfl ?_
        rw [hOdef] at hz
        exact interior_subset (s := {z : M × M | wedgeForms (β₁ - β₂) α₂ z =
          castForm (Nat.add_right_comm m p 1) (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ) z}) hz
      · rw [wedgeForms_eq_zero_left (hZO z hz), wedgeForms_eq_zero_left (hZO z hz)]
    have hst : integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (oM.prod oM)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (wedgeForms Z ξ)) = 0 :=
      integral_extDeriv_eq_zero_of_boundary hb hj (show r + (m + p) + 1 = _ by omega)
        (isSmoothForm_wedgeForms hZ hξ) fun z hz => wedgeForms_eq_zero_right (hξb z hz)
    have hd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (wedgeForms Z ξ) = (-1 : ℝ) ^ r • wedgeForms
        Z (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ξ) := by
      funext z
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [extDeriv_wedgeForms_apply hZ hξ, wedgeForms_eq_zero_left (congrFun hZd z)]
      exact zero_add _
    rw [hd, integral_smul_top _ (by rw [finrank_prod, finrank_euclideanSpace_fin]; omega)] at hst
    rw [pairing, heq, wedgeForms_castForm_right, integral_castForm]
    exact (smul_eq_zero.1 hst).resolve_left (pow_ne_zero _ (by norm_num))

end Manifold.BoundaryKernel
