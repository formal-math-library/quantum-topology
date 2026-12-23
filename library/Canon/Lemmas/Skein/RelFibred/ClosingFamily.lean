/-
Closing the strands of a family of relative band germs: the closed family.
-/
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.RelFibred.ClosingGlue

/-!
# The closed family of a family of relative band germs with closing data

Let a family of relative band germs `(B u, A u)` move only over the unit disc of the base chart
`e` of a fibre chart `ψ`, and let closing data be given (`Skein.RelFibred.IsClosing`): a wall
circle outside the disc of radius `ρ > 1`, the strands into which the wall cuts the curves of
the time `0`, and bands of space outside the wall which close the strands up.  The closed curves
of the family inside the wall and the closed strands form a system of closed germs
(`Skein.RelFibred.closedGerm`), and this file proves that it does what the closing is for
(`Skein.RelFibred.IsClosing.exists_closed_family`):

* it is a smooth family of band germs (`Skein.RelFibred.IsClosing.isGermFamily_closedGerm`);
* it moves only over the unit disc (`Skein.RelFibred.IsClosing.isLocalFamily_closedGerm`);
* over the disc of radius `ρ` it has, at every time of `[0, 1]`, the germs of the family
  (`Skein.RelFibred.IsClosing.sameGermsOver_closedGerm`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W}
  {F : Type*} [TopologicalSpace F] {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → W} {A : ℝ → Fin m → ℝ × ℝ → W}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → W} {ρ ρ₁ : ℝ} {K : ℕ} {x : Fin K → Fin (n + m)}
  {α β : Fin K → ℝ} {C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {μ T : ℝ → ℝ} {η d : ℝ}

namespace IsClosing

/-! ### The centre lines of the closed strands -/

/-- The centre lines of the closed strands miss the closed curves which lie inside the wall at
the time `0`. -/
theorem closedStrand_ne (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hψ : IsFibreChart o p e ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (κ : Fin K) (σ : ℝ)
    {i : Fin n} (hi : ∀ σ, p (B 0 i (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁) (σ' : ℝ) :
    closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, σ, 0) ≠ B u i (σ', 0) := by
  intro heq
  have hwi : σ' ∈ window (relPer n m) (Fin.castAdd m i) := by
    rw [window_eq_univ (relPer_castAdd i)]
    exact mem_univ _
  rcases h.closedStrand_apply_zero hloc κ σ hu with ⟨hf, e1⟩ | ⟨hf, e1⟩
  · rw [e1, ← relGerm_castAdd (B u) (A u) i] at heq
    have hσ := h.mem_Icc κ ⟨Int.fract_nonneg σ, hf⟩
    have hsp := (hG.2.2 u hu).sameParam (h.mem_window κ hσ) hwi heq
    have hn := h.notMem_ball κ
    rw [hsp.1, relGerm_castAdd] at hn
    exact hn (hi (β κ))
  · rw [e1] at heq
    have hc : 2 * Int.fract σ - 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [Int.fract_lt_one σ]⟩
    have h0 : p (relGerm (B 0) (A 0) (Fin.castAdd m i) (σ', 0)) ∈
        e.symm '' Metric.closedBall 0 ρ₁ := by
      rw [relGerm_castAdd]
      exact image_mono Metric.ball_subset_closedBall (hi σ')
    have hm := hloc.mem_closedBall_of_mem (h.one_lt.le.trans h.lt.le) hwi h0 hu
    simp only [relGerm_castAdd] at hm
    exact h.notMem_closedBall_closing hψ κ hc (heq ▸ hm)

/-- The centre lines of the closed strands lie in the interior of the manifold. -/
theorem isInteriorPoint_closedStrand (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hψ : IsFibreChart o p e ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (κ : Fin K) (σ : ℝ) :
    I.IsInteriorPoint (closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, σ, 0)) := by
  rcases h.closedStrand_apply_zero hloc κ σ hu with ⟨hf, e1⟩ | ⟨-, e1⟩
  · rw [e1]
    exact (hG.2.2 u hu).isInteriorPoint_relGerm
      (h.window_mem_nhds κ (h.mem_Icc κ ⟨Int.fract_nonneg σ, hf⟩))
  · rw [e1]
    exact hψ.isInteriorPoint _

/-- The closed strands are immersed along their centre lines, at the times of `[0, 1]`. -/
theorem injective_mfderiv_closedStrand [T2Space F]
    (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hpc : Continuous p) (hψ : IsFibreChart o p e ψ) (κ : Fin K) (s₀ : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun r : ℝ × ℝ => closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, r.1, r.2))
      (s₀, 0)) := by
  rcases lt_or_ge (Int.fract s₀) (1 / 2) with hlt | hge
  · have hev := h.eventually_closedStrand_eq_strandMap (ψ := ψ) κ u 0 hlt
    rw [Filter.EventuallyEq.mfderiv_eq hev]
    have hs₁ : s₀ - ⌊s₀⌋ ∈ Ico (0 : ℝ) (1 / 2) := ⟨Int.fract_nonneg s₀, hlt⟩
    have hA : HasFDerivAt (fun r : ℝ × ℝ => (r.1 - (⌊s₀⌋ : ℝ), r.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s₀, 0) :=
      (hasFDerivAt_fst.sub_const _).prodMk hasFDerivAt_snd
    have hcl : IsClosed (e.symm '' Metric.closedBall 0 1) :=
      (hψ.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
    refine Bridge.injective_mfderiv_comp_of_hasFDerivAt
      (f := fun r : ℝ × ℝ => strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, r.1, r.2))
      (G := fun r : ℝ × ℝ => (r.1 - (⌊s₀⌋ : ℝ), r.2))
      (h.mdifferentiableAt_strandMap hG κ hs₁ u) hA
      (h.injective_mfderiv_strandMap hG hloc hpc hcl κ hs₁ hu) ?_
    intro v w hvw
    simpa [Prod.ext_iff] using hvw
  · have hev := h.eventually_closedStrand_eq_closing (ψ := ψ) κ u hge
    rw [Filter.EventuallyEq.mfderiv_eq hev]
    have hc : 2 * (s₀ - ⌊s₀⌋) - 1 ∈ Icc (0 : ℝ) 1 := by
      have h1 : Int.fract s₀ = s₀ - ⌊s₀⌋ := rfl
      have h2 := Int.fract_lt_one s₀
      constructor <;> linarith
    have hA : HasFDerivAt (fun r : ℝ × ℝ => (2 * (r.1 - (⌊s₀⌋ : ℝ)) - 1, r.2))
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s₀, 0) :=
      (((hasFDerivAt_fst.sub_const _).const_mul 2).sub_const 1).prodMk hasFDerivAt_snd
    have hC : HasFDerivAt (C κ) (fderiv ℝ (C κ) (2 * (s₀ - ⌊s₀⌋) - 1, 0))
        (2 * (s₀ - ⌊s₀⌋) - 1, 0) :=
      ((h.contDiff κ).differentiable (by simp) _).hasFDerivAt
    have hCA : HasFDerivAt (fun r : ℝ × ℝ => C κ (2 * (r.1 - (⌊s₀⌋ : ℝ)) - 1, r.2))
        ((fderiv ℝ (C κ) (2 * (s₀ - ⌊s₀⌋) - 1, 0)).comp
          (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (s₀, 0) := hC.comp (s₀, 0) hA
    refine Bridge.injective_mfderiv_comp_of_hasFDerivAt (f := ψ)
      (G := fun r : ℝ × ℝ => C κ (2 * (r.1 - (⌊s₀⌋ : ℝ)) - 1, r.2))
      (hψ.contMDiff.mdifferentiableAt (by simp)) hCA
      (injective_mfderiv_of_preservesAt (hψ.preserves _)) ?_
    have hL : Function.Injective
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      intro v w hvw
      have h1 := congrArg Prod.fst hvw
      have h2 := congrArg Prod.snd hvw
      simp only [ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
      exact Prod.ext (mul_left_cancel₀ two_ne_zero h1) h2
    rw [ContinuousLinearMap.coe_comp]
    exact (h.injective_fderiv κ _ hc).comp hL

omit [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace W] in
/-- **The closed strands move only over the unit disc.** -/
theorem isLocal_closedStrand (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m)) (κ : Fin K)
    (σ : ℝ) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ),
        closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, σ, t) =
          closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (0, σ, t)) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, p (closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, σ, 0)) ∈
        e.symm '' Metric.closedBall 0 1 := by
  rcases lt_or_ge (Int.fract σ) (1 / 2) with hlt | hge
  · have hs : Int.fract σ ∈ Icc (0 : ℝ) (1 / 2) := ⟨Int.fract_nonneg σ, hlt.le⟩
    have hw := h.mem_window κ (h.mem_Icc κ hs)
    have hμ : ∀ u ∈ Icc (0 : ℝ) 1, u * μ (Int.fract σ) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨mul_nonneg hu.1 (h.cutoff_mem _).1,
        mul_le_one₀ hu.2 (h.cutoff_mem _).1 (h.cutoff_mem _).2⟩
    rcases hloc (x κ) _ hw with h1 | h2
    · left
      intro u hu
      have hT : Filter.Tendsto T (𝓝 0) (𝓝 0) := by
        have := h.contDiff_trunc.continuous.tendsto 0
        rwa [h.trunc_zero] at this
      filter_upwards [hT.eventually (h1 _ (hμ u hu))] with t ht
      rw [closedStrand_of_lt _ _ _ _ _ _ _ _ _ _ _ hlt,
        closedStrand_of_lt _ _ _ _ _ _ _ _ _ _ _ hlt]
      simp only [strandMap, zero_mul]
      exact ht
    · right
      intro u hu
      rw [closedStrand_of_lt _ _ _ _ _ _ _ _ _ _ _ hlt]
      simp only [strandMap, h.trunc_zero]
      exact h2 _ (hμ u hu)
  · left
    intro u _
    refine Filter.Eventually.of_forall fun t => ?_
    rw [closedStrand_of_le _ _ _ _ _ _ _ _ _ _ _ hge,
      closedStrand_of_le _ _ _ _ _ _ _ _ _ _ _ hge]
    rfl

omit [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace W] in
/-- The middle of the half period, where the cut-off is `1`, does not reach the junctions. -/
theorem lt_of_mem_Ioo (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) {σ : ℝ}
    (hσ : σ ∈ Ioo d (1 / 2 - d)) : η < d := by
  by_contra hle
  have h1 := h.cutoff_eq_one (1 / 2 - d) ⟨by linarith [hσ.1, hσ.2], le_rfl⟩
  have h2 := h.cutoff_eq_zero (1 / 2 - d) (Or.inr (by linarith [not_lt.1 hle]))
  rw [h1] at h2
  exact one_ne_zero h2

end IsClosing

/-! ### The closed system -/

/-- The **closed system** of a family of relative band germs with closing data: the closed
germs `B u (ι i)` of the family, followed by the closed strands. -/
def closedGerm (ψ : EuclideanSpace ℝ (Fin 3) → W) (B : ℝ → Fin n → ℝ × ℝ → W)
    (A : ℝ → Fin m → ℝ × ℝ → W) {K : ℕ} (x : Fin K → Fin (n + m)) (α β : Fin K → ℝ)
    (C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ) {n₀ : ℕ} (ι : Fin n₀ → Fin n)
    (u : ℝ) : Fin (n₀ + K) → ℝ × ℝ → W :=
  Fin.addCases (fun i => B u (ι i))
    fun κ r => closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, r.1, r.2)

variable {n₀ : ℕ} {ι : Fin n₀ → Fin n}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The first maps of the closed system are closed germs of the family. -/
@[simp]
theorem closedGerm_castAdd (u : ℝ) (i : Fin n₀) :
    closedGerm ψ B A x α β C μ T ι u (Fin.castAdd K i) = B u (ι i) :=
  Fin.addCases_left i

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The last maps of the closed system are the closed strands. -/
@[simp]
theorem closedGerm_natAdd (u : ℝ) (κ : Fin K) :
    closedGerm ψ B A x α β C μ T ι u (Fin.natAdd n₀ κ) =
      fun r => closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, r.1, r.2) :=
  Fin.addCases_right κ

namespace IsClosing

/-- **The closed system is a smooth family of band germs**, if its closed germs are pairwise
different closed germs of the family which lie inside the wall at the time `0`. -/
theorem isGermFamily_closedGerm [T2Space F] (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hpc : Continuous p) (hψ : IsFibreChart o p e ψ) (hι : Function.Injective ι)
    (hin : ∀ i σ, p (B 0 (ι i) (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁) :
    IsGermFamily I (closedGerm ψ B A x α β C μ T ι) := by
  refine ⟨fun i => ?_, fun u hu => ⟨fun i => ?_, fun i σ t => ?_, fun i σ => ?_,
    fun i j σ σ' heq => ?_, fun i σ => ?_⟩⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [closedGerm_castAdd]
      exact hG.1 (ι i)
    | right κ =>
      simp only [closedGerm_natAdd]
      exact h.contMDiff_closedStrand hG hψ.contMDiff κ
  · induction i using Fin.addCases with
    | left i =>
      rw [closedGerm_castAdd]
      exact (hG.2.2 u hu).isBandGerm.1 (ι i)
    | right κ =>
      rw [closedGerm_natAdd]
      have hinc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun r : ℝ × ℝ => (u, r.1, r.2) := by
        rw [contMDiff_iff_contDiff]
        fun_prop
      exact (h.contMDiff_closedStrand hG hψ.contMDiff κ).comp hinc
  · induction i using Fin.addCases with
    | left i =>
      simp only [closedGerm_castAdd]
      exact (hG.2.2 u hu).isBandGerm.2.1 (ι i) σ t
    | right κ =>
      simp only [closedGerm_natAdd]
      exact periodicGlue_add_one _ _ u σ t
  · induction i using Fin.addCases with
    | left i =>
      rw [closedGerm_castAdd]
      exact (hG.2.2 u hu).isBandGerm.2.2.1 (ι i) σ
    | right κ =>
      rw [closedGerm_natAdd]
      exact h.injective_mfderiv_closedStrand hG hloc hpc hψ κ σ hu
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [closedGerm_castAdd] at heq
        obtain ⟨hij, hk⟩ := (hG.2.2 u hu).isBandGerm.2.2.2.1 (ι i) (ι j) σ σ' heq
        exact ⟨by rw [hι hij], hk⟩
      | right κ =>
        simp only [closedGerm_castAdd, closedGerm_natAdd] at heq
        exact absurd heq.symm (h.closedStrand_ne hG hloc hψ hu κ σ' (hin i) σ)
    | right κ =>
      induction j using Fin.addCases with
      | left j =>
        simp only [closedGerm_castAdd, closedGerm_natAdd] at heq
        exact absurd heq (h.closedStrand_ne hG hloc hψ hu κ σ (hin j) σ')
      | right κ' =>
        simp only [closedGerm_natAdd] at heq
        obtain ⟨hκ, hz⟩ := h.closedStrand_injective hG hloc hψ hu heq
        exact ⟨by rw [hκ], hz⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [closedGerm_castAdd]
      exact (hG.2.2 u hu).isBandGerm.2.2.2.2 (ι i) σ
    | right κ =>
      simp only [closedGerm_natAdd]
      exact h.isInteriorPoint_closedStrand hG hloc hψ hu κ σ

omit [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace W] in
/-- **The closed system moves only over the unit disc.** -/
theorem isLocalFamily_closedGerm (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (ι : Fin n₀ → Fin n) : IsLocalFamily p e 1 (closedGerm ψ B A x α β C μ T ι) := by
  intro i σ
  induction i using Fin.addCases with
  | left i =>
    have hw : σ ∈ window (relPer n m) (Fin.castAdd m (ι i)) := by
      rw [window_eq_univ (relPer_castAdd _)]
      exact mem_univ _
    simpa only [closedGerm_castAdd, relGerm_castAdd] using hloc (Fin.castAdd m (ι i)) σ hw
  | right κ =>
    simpa only [closedGerm_natAdd] using h.isLocal_closedStrand hloc κ σ

/-- **Over the disc of radius `ρ` the closed system has the germs of the family**, at the times
of `[0, 1]`, if its closed germs are all the closed germs of the family which lie inside the
wall at the time `0`. -/
theorem sameGermsOver_closedGerm (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hψ : IsFibreChart o p e ψ)
    (hcov : ∀ i, (∀ σ, p (B 0 i (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁) → i ∈ range ι) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    SameGermsOver p (e.symm '' Metric.ball 0 ρ) (relGerm (B u) (A u)) (relPer n m)
      (closedGerm ψ B A x α β C μ T ι u) (fun _ => true) := by
  constructor
  · intro y σ hσ hmem
    have h0 : p (relGerm (B 0) (A 0) y (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ :=
      hloc.mem_ball_zero_of_mem h.one_lt hσ hu hmem
    rcases h.cover y σ hσ (image_mono (Metric.ball_subset_ball h.lt.le) h0) with
      ⟨hper, hall⟩ | ⟨κ, rfl, z, hz⟩
    · -- a closed curve inside the wall
      induction y using Fin.addCases with
      | right j => simp at hper
      | left i =>
        simp only [relGerm_castAdd] at hall
        obtain ⟨i', rfl⟩ := hcov i hall
        refine ⟨Fin.castAdd K i', σ, by simp [window], id, id, contDiffAt_id, by simp, rfl,
          contDiffAt_id, by simp, rfl, ?_⟩
        exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by simp
    · -- a parameter of a strand
      have hl := (h.lt_lt κ).1
      have hl' : 2 * (β κ - α κ) ≠ 0 := by linarith
      have hsp : SameParam (relPer n m) (x κ) (x κ) σ (σ + z) := by
        refine ⟨rfl, ?_⟩
        cases hper : relPer n m (x κ)
        · left
          rw [window_eq_Icc hper] at hσ
          have hm := h.mem_Ioo κ hper
          have hz1 : |(z : ℝ)| < 1 := by
            rw [abs_lt]
            constructor <;> linarith [hσ.1, hσ.2, hz.1, hz.2, hm.1, hm.2]
          have hz0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz1)
          rw [hz0, Int.cast_zero, add_zero]
        · exact Or.inr ⟨rfl, z, rfl⟩
      set s₀ : ℝ := (σ + z - α κ) / (2 * (β κ - α κ)) with hs₀def
      have hs₀σ : α κ + 2 * (β κ - α κ) * s₀ = σ + z := by
        rw [hs₀def, mul_div_cancel₀ _ hl']
        ring
      have hs₀ : s₀ ∈ Ioo (0 : ℝ) (1 / 2) := by
        constructor
        · exact div_pos (by linarith [hz.1]) (by linarith)
        · rw [hs₀def, div_lt_iff₀ (by linarith)]
          linarith [hz.2]
      have hm0 : p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s₀, 0)) ∈
          e.symm '' Metric.closedBall 0 ρ := by
        have e1 := (hG.2.2 0 ⟨le_rfl, zero_le_one⟩).relGerm_add_of_sameParam hsp 0 0
        rw [add_zero, add_zero] at e1
        rw [hs₀σ, e1]
        exact image_mono Metric.ball_subset_closedBall h0
      have hs₀d := h.mem_Ioo_of_mem κ s₀ ⟨hs₀.1.le, hs₀.2.le⟩ hm0
      have hfl : ⌊s₀⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hs₀.1.le, by linarith [hs₀.2]⟩
      have hfr : Int.fract s₀ < 1 / 2 := by
        rw [Int.fract, hfl, Int.cast_zero, sub_zero]
        exact hs₀.2
      set θ : ℝ → ℝ := fun r => (r + z - α κ) / (2 * (β κ - α κ)) with hθdef
      have hθc : Continuous fun q : ℝ × ℝ => (θ q.1, q.2) :=
        (((continuous_fst.add continuous_const).sub continuous_const).div_const _).prodMk
          continuous_snd
      have e1 := (hθc.tendsto (σ, 0)).eventually
        (h.eventually_closedStrand_eq_strandMap (ψ := ψ) κ u 0 hfr)
      have e2 := (hθc.tendsto (σ, 0)).eventually (h.eventually_strandMap_eq_relGerm κ hs₀d u)
      refine ⟨Fin.natAdd n₀ κ, s₀, by simp [window], ?_⟩
      have hd : HasDerivAt θ (1 / (2 * (β κ - α κ))) σ :=
        (((hasDerivAt_id' σ).add_const (z : ℝ)).sub_const (α κ)).div_const (2 * (β κ - α κ))
      refine IsGermOf.of_eventually (θ := θ) (φ := id) ?_ ?_ rfl contDiffAt_id (by simp) rfl ?_
      · exact ((contDiffAt_id.add contDiffAt_const).sub contDiffAt_const).div_const _
      · rw [hd.deriv]
        exact one_div_ne_zero hl'
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [e1, e2] with q hq1 hq2
        rw [closedGerm_natAdd]
        simp only [id]
        rw [hq1, hfl, Int.cast_zero, sub_zero, hq2]
        have e3 := (hG.2.2 u hu).relGerm_add_of_sameParam hsp (q.1 - σ) q.2
        have e4 : α κ + 2 * (β κ - α κ) * θ q.1 = σ + z + (q.1 - σ) := by
          rw [hθdef]
          simp only
          rw [mul_div_cancel₀ _ hl']
          ring
        have e5 : ((σ + (q.1 - σ), q.2) : ℝ × ℝ) = q := Prod.ext (add_sub_cancel _ _) rfl
        rw [e4, e3, e5]
  · intro x' σ _ hmem
    induction x' using Fin.addCases with
    | left i =>
      refine ⟨Fin.castAdd m (ι i), σ, by simp [window], id, id, contDiffAt_id, by simp, rfl,
        contDiffAt_id, by simp, rfl, ?_⟩
      exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by simp
    | right κ =>
      simp only [closedGerm_natAdd] at hmem
      rcases h.closedStrand_apply_zero hloc κ σ hu with ⟨hf, e1⟩ | ⟨hf, e1⟩
      · rw [e1] at hmem
        have hs : Int.fract σ ∈ Icc (0 : ℝ) (1 / 2) := ⟨Int.fract_nonneg σ, hf⟩
        have hσ₁ := h.mem_Icc κ hs
        have h0 := hloc.mem_ball_zero_of_mem h.one_lt (h.mem_window κ hσ₁) hu hmem
        have hd := h.mem_Ioo_of_mem κ _ hs (image_mono Metric.ball_subset_closedBall h0)
        have hηd := h.lt_of_mem_Ioo hd
        have hlt : Int.fract σ < 1 / 2 := by linarith [hd.2, h.pos]
        have hl' : 2 * (β κ - α κ) ≠ 0 := by linarith [(h.lt_lt κ).1]
        set θ : ℝ → ℝ := fun r => α κ + 2 * (β κ - α κ) * (r - ⌊σ⌋) with hθdef
        have hc : Continuous fun q : ℝ × ℝ => (q.1 - (⌊σ⌋ : ℝ), q.2) := by fun_prop
        have e2 := h.eventually_closedStrand_eq_strandMap (ψ := ψ) κ u 0 hlt
        have e3 := (hc.tendsto (σ, 0)).eventually
          (h.eventually_strandMap_eq_relGerm κ (s₀ := σ - ⌊σ⌋) hd u)
        refine ⟨x κ, α κ + 2 * (β κ - α κ) * Int.fract σ, h.mem_window κ hσ₁, ?_⟩
        have hdθ : HasDerivAt θ (2 * (β κ - α κ)) σ := by
          have h1 : HasDerivAt (fun r : ℝ => α κ + 2 * (β κ - α κ) * (r - ⌊σ⌋))
              (2 * (β κ - α κ) * 1) σ :=
            (((hasDerivAt_id' σ).sub_const (⌊σ⌋ : ℝ)).const_mul (2 * (β κ - α κ))).const_add
              (α κ)
          rwa [mul_one] at h1
        refine IsGermOf.of_eventually (θ := θ) (φ := id) ?_ ?_ rfl contDiffAt_id (by simp) rfl ?_
        · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
        · rw [hdθ.deriv]
          exact hl'
        · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
          filter_upwards [e2, e3] with q hq2 hq3
          rw [closedGerm_natAdd]
          simp only [id]
          rw [hq2, hq3]
      · exfalso
        rw [e1] at hmem
        have hc : 2 * Int.fract σ - 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [Int.fract_lt_one σ]⟩
        exact h.notMem_closedBall_closing hψ κ hc (image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall h.lt.le)) hmem)

/-- **Closing data give a closed family.**  A family of relative band germs which moves only
over the unit disc of the base chart of a fibre chart, with closing data, has over the disc of
radius `ρ` the germs of a smooth family of closed band germs which moves only over the unit
disc. -/
theorem exists_closed_family [T2Space F] (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hpc : Continuous p) (hψ : IsFibreChart o p e ψ) :
    ∃ (n' : ℕ) (G : ℝ → Fin n' → ℝ × ℝ → W), IsGermFamily I G ∧ IsLocalFamily p e 1 G ∧
      ∀ u ∈ Icc (0 : ℝ) 1, SameGermsOver p (e.symm '' Metric.ball 0 ρ)
        (relGerm (B u) (A u)) (relPer n m) (G u) (fun _ => true) := by
  classical
  set S : Finset (Fin n) :=
    Finset.univ.filter fun i => ∀ σ, p (B 0 i (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁ with hS
  have hin : ∀ i σ, p (B 0 (S.orderEmbOfFin rfl i) (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁ :=
    fun i => (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl i)).2
  have hcov : ∀ i, (∀ σ, p (B 0 i (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁) →
      i ∈ range (S.orderEmbOfFin rfl) := fun i hi => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  exact ⟨S.card + K, closedGerm ψ B A x α β C μ T (S.orderEmbOfFin rfl),
    h.isGermFamily_closedGerm hG hloc hpc hψ (S.orderEmbOfFin rfl).injective hin,
    h.isLocalFamily_closedGerm hloc _, fun u hu => h.sameGermsOver_closedGerm hG hloc hψ hcov hu⟩

end IsClosing

end Skein.RelFibred
