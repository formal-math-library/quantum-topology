/-
Closed forms near the graph of the inclusion of the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Basic
import Canon.Lemmas.Manifold.CloseMaps
import Canon.Lemmas.Manifold.LocalCohomology.CollarNormalForm
import Canon.Lemmas.Manifold.SubmanifoldRetraction
import Canon.Manifold.OrientedBoundary

/-!
# Closed forms near the graph of the inclusion of the boundary

`Manifold.BoundaryKernel.exists_exact_eq_sub_near_graph`: for a closed form `Φ` on a compact
manifold `M` with boundary `j : N → M`, near the graph of `j` in `N × M` the pull-back of `Φ` by
the second projection differs by an exact form from that of `j^*Φ` by the first.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N} {q : ℕ}
  {Φ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}

/-- The pull-back of an exact form along a smooth map is exact. -/
theorem pullback_mem_exactForms {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold I' ∞ Y] {f : X → Y} (hf : ContMDiff I I' ∞ f)
    {D : (y : Y) → TangentSpace I' y [⋀^Fin q]→L[ℝ] ℝ} (hD : D ∈ exactForms I' Y q) :
    pullback I I' f D ∈ exactForms I X q := by
  cases q with
  | zero =>
    rw [show D = 0 from hD, pullback_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨⟨ν, hν⟩, rfl⟩ := hD
    exact ⟨⟨_, hν.pullback hf⟩, extDeriv_pullback hν hf⟩

omit [T2Space N] in
/-- A closed form near the boundary is, up to an exact form, pulled back from the boundary by a
retraction. -/
theorem exists_eq_exact_add_pullback_retraction (hb : oN.IsBoundary j oM)
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0) {U : Set M} {p : M → N}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hU : IsOpen U) (hjU : range j ⊆ U)
    (hp : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p U) (hpj : ∀ y, p (j y) = y) :
    ∃ (V : Set M) (D : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      IsOpen V ∧ range j ⊆ V ∧ V ⊆ U ∧ D ∈ exactForms (𝓡∂ (n + 1)) M q ∧
      ∀ x ∈ V, Φ x = D x + pullback (𝓡∂ (n + 1)) (𝓡 n) p
        (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ) x := by
  have hRc : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  have hRb : range j ⊆ (𝓡∂ (n + 1)).boundary M := hb.2.2.1.le
  have hRo : ∀ x ∈ range j, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (n + 1)).boundary M → y ∈ range j := fun x _ =>
    Eventually.of_forall fun y hy => hb.2.2.1.symm ▸ hy
  have hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (j ∘ p) x := fun x hx =>
    (hj (p x)).comp x (hp.contMDiffAt (hU.mem_nhds hx))
  have hid : ∀ y ∈ range j, (j ∘ p) y = y := by
    rintro _ ⟨y, rfl⟩
    exact congrArg j (hpj y)
  have hd : ∀ x ∈ U, extDeriv (𝓡∂ (n + 1)) Φ x =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (j ∘ p) (extDeriv (𝓡∂ (n + 1)) Φ) x := fun x _ => by
    rw [hΦd, pullback_zero]
  have hcomp : ∀ x ∈ U, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (j ∘ p) Φ x =
      pullback (𝓡∂ (n + 1)) (𝓡 n) p (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ) x := fun x hx =>
    pullback_comp_apply ((hj (p x)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Φ
  cases q with
  | zero =>
    obtain ⟨V, hV, hjV, hVU, h⟩ := eventually_eq_pullback_of_zero hRc hRb hRo hU hjU hr hid hΦ hd
    exact ⟨V, 0, hV, hjV, hVU, Submodule.zero_mem _, fun x hx => by
      rw [Pi.zero_apply, zero_add, ← hcomp x (hVU hx)]; exact h x hx⟩
  | succ q =>
    obtain ⟨ν, hν, -, -, V, hV, hjV, hVU, h⟩ :=
      exists_extDeriv_add_eventuallyEq_pullback hRc hRb hRo hU hjU hr hid hΦ hd
    exact ⟨V, extDeriv (𝓡∂ (n + 1)) ν, hV, hjV, hVU, ⟨⟨ν, hν⟩, rfl⟩, fun x hx => by
      rw [← hcomp x (hVU hx)]; exact h x hx⟩

/-- Near the graph of the inclusion of the boundary the pull-back of a closed form by the second
projection differs by an exact form from that of its restriction by the first. -/
theorem exists_exact_eq_sub_near_graph (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ)
    (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0) :
    ∃ (W : Set (N × M))
      (D : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin q]→L[ℝ] ℝ),
      IsOpen W ∧ (∀ y, (y, j y) ∈ W) ∧ D ∈ exactForms ((𝓡 n).prod (𝓡∂ (n + 1))) (N × M) q ∧
      ∀ z ∈ W, pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ z =
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst
          (pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ) z + D z := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨∅, 0, isOpen_empty, fun y => isEmptyElim y, Submodule.zero_mem _, fun z hz => hz.elim⟩
  obtain ⟨U, p, hU, hjU, hp, hpj⟩ :=
    exists_retraction_of_injective_immersion hj hb.2.1.injective hb.2.2.2.1
  obtain ⟨V, D₁, hV, hjV, hVU, hD₁, hΦ₁⟩ :=
    exists_eq_exact_add_pullback_retraction hb hΦ hΦd hj hU hjU hp hpj
  set β := pullback (𝓡 n) (𝓡∂ (n + 1)) j Φ
  have hβ : IsSmoothForm (𝓡 n) β := hΦ.pullback hj
  have hβd : extDeriv (𝓡 n) β = 0 := by rw [extDeriv_pullback hΦ hj, hΦd, pullback_zero]
  obtain ⟨V₀, D₀, hV₀, hΔ, hD₀, h₀⟩ := exists_pullback_sub_mem_exactForms_near
    (I := (𝓡 n).prod (𝓡 n)) (f₀ := Prod.fst) (f₁ := Prod.snd) contMDiff_fst isOpen_univ
    contMDiff_snd.contMDiffOn (isCompact_range (f := fun y : N => (y, y)) (by fun_prop))
    (subset_univ _) (by rintro _ ⟨y, rfl⟩; rfl) hβ hβd
  set F : N × M → N × N := fun z => (z.1, p z.2)
  set U₂ : Set (N × M) := Prod.snd ⁻¹' U
  have hF : ContMDiffOn ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) ∞ F U₂ :=
    contMDiff_fst.contMDiffOn.prodMk (hp.comp contMDiff_snd.contMDiffOn fun z hz => hz)
  have hU₂ : IsOpen U₂ := hU.preimage continuous_snd
  set U₃ : Set (N × M) := U₂ ∩ F ⁻¹' V₀
  have hU₃ : IsOpen U₃ := hF.continuousOn.isOpen_inter_preimage hU₂ hV₀
  have hG : IsClosed (range fun y : N => (y, j y)) :=
    (isCompact_range (continuous_id.prodMk hj.continuous)).isClosed
  have hGU : (range fun y : N => (y, j y)) ⊆ U₃ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨hjU (mem_range_self y), hΔ ⟨y, by simp [F, hpj]⟩⟩
  obtain ⟨V₂, D₂, hV₂, hGV₂, hD₂, h₂⟩ : ∃ (V₂ : Set (N × M))
      (D₂ : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin q]→L[ℝ] ℝ),
      IsOpen V₂ ∧ (range fun y : N => (y, j y)) ⊆ V₂ ∧
        D₂ ∈ exactForms ((𝓡 n).prod (𝓡∂ (n + 1))) (N × M) q ∧
        ∀ z ∈ V₂, z ∈ U₃ →
          pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F D₀ z = D₂ z := by
    cases q with
    | zero =>
      exact ⟨univ, 0, isOpen_univ, subset_univ _, Submodule.zero_mem _, fun z _ _ => by
        rw [show D₀ = 0 from hD₀, pullback_zero]⟩
    | succ q =>
      obtain ⟨⟨ξ, hξ⟩, rfl⟩ := hD₀
      have hev : ∀ z ∈ U₃, ∀ᶠ z' in 𝓝 z,
          ContMDiffAt ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) ∞ F z' := fun z hz =>
        eventually_of_mem (hU₂.mem_nhds hz.1) fun z' hz' => hF.contMDiffAt (hU₂.mem_nhds hz')
      obtain ⟨V₂, D₂, hV₂, hGV₂, hD₂, h₂⟩ := exists_exact_eq_near hU₃ hG hGU fun z hz =>
        contDiffWithinAt_formInChart_pullback (hev z hz) (hξ.contDiffWithinAt (F z))
      exact ⟨V₂, D₂, hV₂, hGV₂, hD₂, fun z hz hz₃ => (extDeriv_pullback_apply (hev z hz₃)
        (hξ.differentiableWithinAt (F z))).symm.trans (h₂ z hz)⟩
  refine ⟨U₃ ∩ V₂ ∩ Prod.snd ⁻¹' V,
    D₂ + pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd D₁,
    (hU₃.inter hV₂).inter (hV.preimage continuous_snd),
    fun y => ⟨⟨hGU ⟨y, rfl⟩, hGV₂ ⟨y, rfl⟩⟩, hjV (mem_range_self y)⟩,
    Submodule.add_mem _ hD₂ (pullback_mem_exactForms contMDiff_snd hD₁), fun z hz => ?_⟩
  have hFz : MDifferentiableAt ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F z :=
    (hF.contMDiffAt (hU₂.mem_nhds hz.1.1.1)).mdifferentiableAt (by simp)
  have hpz : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 n) p z.2 :=
    (hp.contMDiffAt (hU.mem_nhds hz.1.1.1)).mdifferentiableAt (by simp)
  have e₁ : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ z =
      pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd D₁ z +
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd
          (pullback (𝓡∂ (n + 1)) (𝓡 n) p β) z := by
    ext u
    exact congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ => T fun i =>
      (show EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd z (u i))) (hΦ₁ z.2 hz.2)
  have e₂ : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd
      (pullback (𝓡∂ (n + 1)) (𝓡 n) p β) z =
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd β) z :=
    (pullback_comp_apply hpz mdifferentiableAt_snd β).symm.trans
      (pullback_comp_apply (g := Prod.snd) mdifferentiableAt_snd hFz β)
  have e₃ : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst β z =
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β) z :=
    pullback_comp_apply (g := Prod.fst) mdifferentiableAt_fst hFz β
  have e₄ : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd β) z =
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β) z +
        pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F D₀ z := by
    ext u
    exact congrArg (fun T : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      [⋀^Fin q]→L[ℝ] ℝ => T fun i => (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) from
        mfderiv ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡 n).prod (𝓡 n)) F z (u i))) (h₀ (F z) hz.1.1.2)
  rw [e₁, e₂, e₄, ← e₃, h₂ z hz.1.2 hz.1.1, Pi.add_apply]
  abel

end Manifold.BoundaryKernel
