/-
Parallel forms over a square of parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Parameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Reduction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Parallel forms over a square

Over a product of intervals let the relations be stable for a connection `A` in the second
parameter and `B` in the first.  A family of forms killing the relations which is parallel for `A`
is parallel for `B` as soon as it is so at one time, when it kills the curvature of the two.

## Main results

* `FarTopology.ConformalBlocks.IsReduction.hasDerivAt_fst_of_parallel`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace FarTopology.ConformalBlocks

/-- The derivative along the first coordinate. -/
theorem hasLineDerivAt_fst_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {f' : F} {p : ℝ × ℝ} :
    HasLineDerivAt ℝ f f' p (1, 0) ↔ HasDerivAt (fun σ => f (σ, p.2)) f' p.1 := by
  rw [← hasLineDerivAt_one_iff (f := fun σ => f (σ, p.2))]
  simp [HasLineDerivAt, Prod.smul_def, Prod.add_def]

/-- The derivative along the second coordinate. -/
theorem hasLineDerivAt_snd_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {f' : F} {p : ℝ × ℝ} :
    HasLineDerivAt ℝ f f' p (0, 1) ↔ HasDerivAt (fun τ => f (p.1, τ)) f' p.2 := by
  rw [← hasLineDerivAt_one_iff (f := fun τ => f (p.1, τ))]
  simp [HasLineDerivAt, Prod.smul_def, Prod.add_def]

/-- The partial derivative in the first coordinate of a function of class `C^n`. -/
theorem exists_continuousOn_deriv_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {G : ℝ × ℝ → F} {S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hn : n + 1 ≤ n) (hG : ContDiffOn ℝ n G (S ×ˢ T)) :
    ∃ G' : ℝ → ℝ → F, ContinuousOn (uncurry G') (S ×ˢ T) ∧
      ∀ s ∈ S, ∀ τ ∈ T, HasDerivAt (fun σ => G (σ, τ)) (G' s τ) s := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨fun s τ => fderiv ℝ G (s, τ) (1, 0), ((hG.fderiv_of_isOpen (hS.prod hT) hn).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn, fun s hs τ hτ => ?_⟩
  have hmem : (s, τ) ∈ S ×ˢ T := ⟨hs, hτ⟩
  exact hasLineDerivAt_fst_iff.1 (((hG.differentiableOn hn0).differentiableAt
    ((hS.prod hT).mem_nhds hmem)).hasFDerivAt.hasLineDerivAt ((1 : ℝ), (0 : ℝ)))

variable {ι : Type*} [Fintype ι]

/-- The continuous linear map `x ↦ (∑ k, a i k * x k)ᵢ`. -/
def reducedMap (a : ι → ι → ℂ) : (ι → ℂ) →L[ℝ] ι → ℂ :=
  ((LinearMap.pi fun i => ∑ k, a i k • LinearMap.proj k : (ι → ℂ) →ₗ[ℂ] ι → ℂ).restrictScalars
    ℝ).toContinuousLinearMap

/-- The value of `reducedMap`. -/
theorem reducedMap_apply (a : ι → ι → ℂ) (x : ι → ℂ) (i : ι) :
    reducedMap a x i = ∑ k, a i k * x k := by
  simp [reducedMap]

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {n : WithTop ℕ∞} {S T : Set ℝ} {J : Set (ℝ × ℝ)}
  {R : ℝ × ℝ → Submodule ℂ H} {𝒲 : Submodule ℂ (ℝ × ℝ → H)} {U : ι → H}
  {π : ℝ × ℝ → H →ₗ[ℂ] ι → ℂ} {A B : ℝ × ℝ → Module.End ℂ H} {Φ : ℝ × ℝ → Module.Dual ℂ H}

namespace IsReduction

/-- A form killing the relations, in coordinates. -/
theorem apply_eq_sum (h : IsReduction n J 𝒲 U π)
    (hR : IsRelationFamilies n J R 𝒲) {p : ℝ × ℝ} (hp : p ∈ J) {φ : Module.Dual ℂ H}
    (hφ : φ ∈ (R p).dualAnnihilator) (u : H) : φ u = ∑ k, π p u k * φ (U k) := by
  rw [h.apply_eq hR hp hφ, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The coefficients of a connection in coordinates are of class `C^n`. -/
theorem contDiffOn_reducedMap {d : ℝ × ℝ} (h : IsReduction n J 𝒲 U π)
    (hA : IsStableAlong n J d A 𝒲) :
    ContDiffOn ℝ n (fun q => reducedMap fun i k => π q (A q (U i)) k) J :=
  contDiffOn_clm_apply.2 fun x => contDiffOn_pi.2 fun i => by
    simp only [reducedMap_apply]
    exact ContDiffOn.sum fun k _ => (contDiffOn_pi.1
      (contDiffOn_apply_family h.contDiffOn (hA.operator (U i))) k).mul contDiffOn_const

/-- The derivative in the first parameter, from those of the values on the vectors `U`. -/
theorem hasDerivAt_fst_of_vectors (h : IsReduction n J 𝒲 U π)
    (hR : IsRelationFamilies n J R 𝒲) (hB : IsStableAlong n J (1, 0) B 𝒲)
    (hS : IsOpen S) (hJ : IsOpen J) (hsub : S ×ˢ T ⊆ J) (hn : n + 1 ≤ n)
    (hΦ : ∀ p ∈ S ×ˢ T, Φ p ∈ (R p).dualAnnihilator) {s₀ τ : ℝ} (hp : (s₀, τ) ∈ S ×ˢ T)
    {g : ι → ℂ} (hg : ∀ k, HasDerivAt (fun σ => Φ (σ, τ) (U k)) (g k) s₀) (v : H) :
    HasDerivAt (fun σ => Φ (σ, τ) v)
      ((∑ k, π (s₀, τ) v k * (g k - Φ (s₀, τ) (B (s₀, τ) (U k)))) +
        Φ (s₀, τ) (B (s₀, τ) v)) s₀ := by
  obtain ⟨v', -, hv'⟩ := exists_hasWeakLineDerivAt hJ hn ((1 : ℝ), (0 : ℝ))
    (pi_mem_finiteFamilies (h.contDiffOn v))
  have hπ : ∀ k, HasDerivAt (fun σ => π (σ, τ) v k) (v' (s₀, τ) k) s₀ := fun k =>
    hasLineDerivAt_fst_iff.1 (hv' (s₀, τ) (hsub hp) (LinearMap.proj k) :)
  have h1 : HasDerivAt (fun σ => Φ (σ, τ) v)
      (∑ k, (v' (s₀, τ) k * Φ (s₀, τ) (U k) + π (s₀, τ) v k * g k)) s₀ := by
    refine (HasDerivAt.fun_sum fun k _ => (hπ k).mul (hg k)).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds (show s₀ ∈ S from hp.1)] with σ hσ
    exact h.apply_eq_sum hR (p := (σ, τ)) (hsub ⟨hσ, hp.2⟩) (hΦ (σ, τ) ⟨hσ, hp.2⟩) v
  refine h1.congr_deriv ?_
  obtain ⟨w', -, hd, hw⟩ := hB.stable _ (h.residual v)
  have hw'e : w' (s₀, τ) = -Fintype.linearCombination ℂ U (v' (s₀, τ)) :=
    (hd _ (hsub hp)).unique fun φ => by
      have h2 : HasDerivAt
          (fun r : ℝ => φ (Fintype.linearCombination ℂ U (π ((s₀, τ) + r • (1, 0)) v)))
          (φ (Fintype.linearCombination ℂ U (v' (s₀, τ)))) 0 :=
        (hv' _ (hsub hp) (φ.comp (Fintype.linearCombination ℂ U)) :)
      simpa only [HasLineDerivAt, map_sub, map_neg] using! h2.const_sub (φ v)
  have hz : Φ (s₀, τ) (w' (s₀, τ) + B (s₀, τ)
      (v - Fintype.linearCombination ℂ U (π (s₀, τ) v))) = 0 :=
    (Submodule.mem_dualAnnihilator _).1 (hΦ _ hp) _ (hR.mem _ hw _ (hsub hp))
  simp only [hw'e, Fintype.linearCombination_apply, map_add, map_sub, map_neg, map_sum, map_smul,
    smul_eq_mul] at hz
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hz ⊢
  linear_combination (-1 : ℂ) * hz

/-- **Parallel in one direction, and in the other at one time, is parallel in both.** -/
theorem hasDerivAt_fst_of_parallel (h : IsReduction n J 𝒲 U π)
    (hR : IsRelationFamilies n J R 𝒲) (hA : IsStableAlong n J (0, 1) A 𝒲)
    (hB : IsStableAlong n J (1, 0) B 𝒲) (hJ : IsOpen J) (hsub : S ×ˢ T ⊆ J) (hS : IsOpen S)
    (hT : IsOpen T) (hTc : T.OrdConnected) (hn : n + 1 ≤ n)
    (hΦ : ∀ p ∈ S ×ˢ T, Φ p ∈ (R p).dualAnnihilator)
    (hΦA : ∀ p ∈ S ×ˢ T, ∀ u, HasDerivAt (fun τ => Φ (p.1, τ) u) (Φ p (A p u)) p.2)
    (hcurv : ∀ p ∈ S ×ˢ T, ∀ u a b, HasWeakLineDerivAt (fun q => A q u) a p (1, 0) →
      HasWeakLineDerivAt (fun q => B q u) b p (0, 1) →
        Φ p (B p (A p u) - A p (B p u) + a - b) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h₀ : ∀ s ∈ S, ∀ u, HasDerivAt (fun σ => Φ (σ, t₀) u) (Φ (s, t₀) (B (s, t₀) u)) s)
    {p : ℝ × ℝ} (hp : p ∈ S ×ˢ T) (u : H) :
    HasDerivAt (fun σ => Φ (σ, p.2) u) (Φ p (B p u)) p.1 := by
  classical
  obtain ⟨s₀, t⟩ := p
  obtain ⟨hs₀, ht⟩ : s₀ ∈ S ∧ t ∈ T := hp
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let Mop : ℝ × ℝ → (ι → ℂ) →L[ℝ] ι → ℂ := fun q => reducedMap fun i k => π q (A q (U i)) k
  have hMop : ContDiffOn ℝ n Mop (S ×ˢ T) := (h.contDiffOn_reducedMap hA).mono hsub
  obtain ⟨M', hM'c, hMd⟩ := exists_continuousOn_deriv_fst hS hT hn hMop
  let f : ℝ → ℝ → ι → ℂ := fun s τ i => Φ (s, τ) (U i)
  have hMf : ∀ q ∈ S ×ˢ T, ∀ i, Mop q (f q.1 q.2) i = Φ q (A q (U i)) := fun q hq i => by
    rw [reducedMap_apply, h.apply_eq_sum hR (hsub hq) (hΦ q hq) (A q (U i))]
  have hf : ∀ s ∈ S, ∀ τ ∈ T, HasDerivAt (f s) (Mop (s, τ) (f s τ)) τ := fun s hs τ hτ =>
    hasDerivAt_pi.2 fun i => (hΦA (s, τ) ⟨hs, hτ⟩ (U i)).congr_deriv (hMf (s, τ) ⟨hs, hτ⟩ i).symm
  have hline : ∀ {F : ℝ × ℝ → (ι → ℂ) →L[ℝ] ι → ℂ}, ContinuousOn F (S ×ˢ T) →
      ContinuousOn (fun τ => F (s₀, τ)) T := fun hF =>
    hF.comp (f := fun τ => (s₀, τ)) (by fun_prop) fun τ hτ => ⟨hs₀, hτ⟩
  have hforce : ContinuousOn (fun τ => M' s₀ τ (f s₀ τ)) T :=
    (hline (F := uncurry M') hM'c).clm_apply fun τ hτ =>
      (hf s₀ hs₀ τ hτ).continuousAt.continuousWithinAt
  obtain ⟨g, hg0, hg⟩ := exists_linearODE hT hTc (hline hMop.continuousOn) hforce ht₀
    (fun i => Φ (s₀, t₀) (B (s₀, t₀) (U i)))
  have hgd : ∀ τ ∈ T, HasDerivAt (fun σ => f σ τ) (g τ) s₀ := fun τ hτ =>
    hasDerivAt_linearODE_parameter (M := fun s τ => Mop (s, τ)) (M' := M') hS hT hTc
      hMop.continuousOn hM'c hMd hf hs₀ ht₀
      (by rw [hg0]; exact hasDerivAt_pi.2 fun i => h₀ s₀ hs₀ (U i)) hg hτ
  let e : ℝ → ι → ℂ := fun τ k => g τ k - Φ (s₀, τ) (B (s₀, τ) (U k))
  have hD : ∀ τ ∈ T, ∀ v, HasDerivAt (fun σ => Φ (σ, τ) v)
      ((∑ k, π (s₀, τ) v k * e τ k) + Φ (s₀, τ) (B (s₀, τ) v)) s₀ := fun τ hτ v =>
    h.hasDerivAt_fst_of_vectors hR hB hS hJ hsub hn hΦ ⟨hs₀, hτ⟩
      (fun k => hasDerivAt_pi.1 (hgd τ hτ) k) v
  have he : ∀ τ ∈ T, HasDerivAt e (Mop (s₀, τ) (e τ) + 0) τ := fun τ hτ =>
    hasDerivAt_pi.2 fun i => by
      have hqJ : (s₀, τ) ∈ S ×ˢ T := ⟨hs₀, hτ⟩
      obtain ⟨a, -, ha⟩ :=
        exists_hasWeakLineDerivAt hJ hn ((1 : ℝ), (0 : ℝ)) (hA.operator (U i))
      obtain ⟨b, -, hb⟩ :=
        exists_hasWeakLineDerivAt hJ hn ((0 : ℝ), (1 : ℝ)) (hB.operator (U i))
      have hAU := hasLineDerivAt_fst_iff.1 (hasLineDerivAt_apply_family (φ := Φ) hJ hn0 (hsub hqJ)
        (fun v => hasLineDerivAt_fst_iff.2 (hD τ hτ v)) (hA.operator (U i)) (ha _ (hsub hqJ)))
      have hMd' := hasDerivAt_pi.1 ((hMd s₀ hs₀ τ hτ).clm_apply (hgd τ hτ)) i
      have hval := hMd'.unique (hAU.congr_of_eventuallyEq (by
        filter_upwards [hS.mem_nhds hs₀] with σ hσ using hMf (σ, τ) ⟨hσ, hτ⟩ i))
      have hBU := hasLineDerivAt_snd_iff.1 (hasLineDerivAt_apply_family (φ := Φ)
        (φ' := fun v => Φ (s₀, τ) (A (s₀, τ) v)) hJ hn0 (hsub hqJ)
        (fun v => hasLineDerivAt_snd_iff.2 (hΦA _ hqJ v)) (hB.operator (U i)) (hb _ (hsub hqJ)))
      have hsum := hcurv _ hqJ (U i) _ _ (ha _ (hsub hqJ)) (hb _ (hsub hqJ))
      refine ((hasDerivAt_pi.1 (hg τ hτ) i).sub hBU).congr_deriv ?_
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Mop, reducedMap_apply, map_add,
        map_sub] at hval hsum ⊢
      linear_combination hval + hsum
  have hzero : EqOn e 0 T := eqOn_linearODE hT hTc (hline hMop.continuousOn) he
    (fun τ _ => by simp) ht₀ (funext fun k => by simp [e, hg0])
  refine (hD t ht u).congr_deriv ?_
  simp [hzero ht]

end IsReduction

end FarTopology.ConformalBlocks

end
