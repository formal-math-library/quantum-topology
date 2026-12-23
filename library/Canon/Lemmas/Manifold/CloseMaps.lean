/-
Maps into a closed manifold that agree on a compact set are homotopic near it.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Manifold.DeRham
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Close maps into a closed manifold

* `Manifold.exists_homotopy_near`: a globally smooth map and a map smooth near a compact set `K`
  on which they agree are joined, near `K`, by a smooth homotopy, through a retraction of the
  straight segments in a Euclidean space.
* `Manifold.exists_pullback_sub_mem_exactForms_near`: their pull-backs of a closed form differ
  near `K` by an exact form.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]
  {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
  {f₀ f₁ : X → N} {W K : Set X}

/-- A smooth map and a map smooth on a neighbourhood of a compact set on which they agree are
homotopic near it. -/
theorem exists_homotopy_near [Nonempty N] (h₀ : ContMDiff I (𝓡 n) ∞ f₀) (hW : IsOpen W)
    (h₁ : ContMDiffOn I (𝓡 n) ∞ f₁ W) (hK : IsCompact K) (hKW : K ⊆ W)
    (heq : ∀ x ∈ K, f₁ x = f₀ x) :
    ∃ (H' : X × ℝ → N) (V : Set X), ContMDiff (I.prod 𝓘(ℝ)) (𝓡 n) ∞ H' ∧ IsOpen V ∧ K ⊆ V ∧
      V ⊆ W ∧ (∀ x, H' (x, 0) = f₀ x) ∧ ∀ x ∈ V, H' (x, 1) = f₁ x := by
  classical
  obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hinv⟩ := exists_smooth_retraction (n := n) (M := N)
  set D : X → EuclideanSpace ℝ (Fin m) := fun x => ι (f₁ x) - ι (f₀ x)
  set s : X × ℝ → EuclideanSpace ℝ (Fin m) := fun p => ι (f₀ p.1) + p.2 • D p.1
  have hDs : ContMDiffOn I (𝓡 m) ∞ D W :=
    (hι.comp_contMDiffOn h₁).sub (hι.comp h₀).contMDiffOn
  have hsc : ContinuousOn s (W ×ˢ univ) :=
    ((hι.comp h₀).continuous.comp continuous_fst).continuousOn.add
      (continuousOn_snd.smul (hDs.continuousOn.comp continuousOn_fst fun p hp => hp.1))
  obtain ⟨u, v, hu, -, hKu, hv, huv⟩ := generalized_tube_lemma hK (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (hsc.isOpen_inter_preimage (hW.prod isOpen_univ) hU) fun p hp =>
      ⟨⟨hKW hp.1, mem_univ _⟩, by
        show s p ∈ U
        simp only [s, D, heq _ hp.1, sub_self, smul_zero, add_zero]
        exact hmem _⟩
  set W₁ := u ∩ W
  have hW₁ : IsOpen W₁ := hu.inter hW
  have hKW₁ : K ⊆ W₁ := subset_inter hKu hKW
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hW₁.isClosed_compl hK.isClosed (disjoint_left.2 fun x hx hx' => hx (hKW₁ hx'))
  set b : ℝ → ℝ := Real.smoothTransition
  set S : X × ℝ → EuclideanSpace ℝ (Fin m) := fun p =>
    ι (f₀ p.1) + b p.2 • (if p.1 ∈ W₁ then χ p.1 • D p.1 else 0)
  have hSU : ∀ p, S p ∈ U := by
    intro p
    by_cases hp : p.1 ∈ W₁
    · have hI : b p.2 * χ p.1 ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχI p.1).1,
          mul_le_one₀ (Real.smoothTransition.le_one _) (hχI p.1).1 (hχI p.1).2⟩
      have h : (p.1, b p.2 * χ p.1) ∈ u ×ˢ v := ⟨hp.1, hv hI⟩
      simp only [S, if_pos hp, smul_smul]
      exact (huv h).2
    · simp only [S, if_neg hp, smul_zero, add_zero]
      exact hmem _
  have hG : ContMDiff I (𝓡 m) ∞ fun x => if x ∈ W₁ then χ x • D x else 0 := by
    intro x
    by_cases hx : x ∈ W₁
    · refine (χ.contMDiff.contMDiffAt.smul (hDs.contMDiffAt (hW.mem_nhds hx.2))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hW₁.mem_nhds hx] with y hy
      exact if_pos hy
    · refine (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) x hx] with y hy
      by_cases hy' : y ∈ W₁
      · rw [if_pos hy', hy, zero_smul]
      · exact if_neg hy'
  have hS : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 m) ∞ S :=
    ((hι.comp h₀).comp contMDiff_fst).add
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).smul (hG.comp contMDiff_fst))
  refine ⟨r ∘ S, interior {x | χ x = 1} ∩ W₁, hr.comp_contMDiff hS hSU,
    isOpen_interior.inter hW₁, subset_inter (fun x hx => ?_) hKW₁,
    inter_subset_right.trans inter_subset_right, fun x => ?_, fun x hx => ?_⟩
  · exact mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hχ1) x hx)
  · simp [S, b, Real.smoothTransition.zero, hinv]
  · have h1 : χ x = 1 := interior_subset (s := {y | χ y = 1}) hx.1
    simp [S, b, D, Real.smoothTransition.one, if_pos hx.2, h1, hinv]

/-- Near a compact set on which two maps into a closed manifold agree, their pull-backs of a
closed form differ by an exact form. -/
theorem exists_pullback_sub_mem_exactForms_near [I.Boundaryless] [Nonempty N]
    (h₀ : ContMDiff I (𝓡 n) ∞ f₀) (hW : IsOpen W) (h₁ : ContMDiffOn I (𝓡 n) ∞ f₁ W)
    (hK : IsCompact K) (hKW : K ⊆ W) (heq : ∀ x ∈ K, f₁ x = f₀ x) {q : ℕ}
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    (hd : extDeriv (𝓡 n) β = 0) :
    ∃ (V : Set X) (D : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ), IsOpen V ∧ K ⊆ V ∧
      D ∈ exactForms I X q ∧
      ∀ x ∈ V, pullback I (𝓡 n) f₁ β x = pullback I (𝓡 n) f₀ β x + D x := by
  obtain ⟨H', V, hH, hV, hKV, -, hH0, hH1⟩ := exists_homotopy_near h₀ hW h₁ hK hKW heq
  set σ := pullback (I.prod 𝓘(ℝ)) (𝓡 n) H' β
  have hdσ : extDeriv (I.prod 𝓘(ℝ)) σ = 0 := by rw [extDeriv_pullback hβ hH, hd, pullback_zero]
  have hslice : ∀ t : ℝ, pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, t)) σ =
      pullback I (𝓡 n) (H' ∘ fun y : X => (y, t)) β := fun t =>
    (pullback_comp (hH.mdifferentiable (by simp))
      ((contMDiff_slice t).mdifferentiable (by simp)) β).symm
  have h0 : H' ∘ (fun y : X => (y, (0 : ℝ))) = f₀ := funext hH0
  refine ⟨V, _, hV, hKV, pullback_slice_sub_mem_exactForms (hβ.pullback hH) hdσ 0 1,
    fun x hx => ?_⟩
  rw [Pi.sub_apply, hslice, hslice, h0, add_sub_cancel]
  have he : H' ∘ (fun y : X => (y, (1 : ℝ))) =ᶠ[𝓝 x] f₁ :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => hH1 y hy
  ext w
  rw [pullback_apply, pullback_apply, he.mfderiv_eq]
  exact congrArg (fun y : N => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from β y) fun i =>
    (show EuclideanSpace ℝ (Fin n) from mfderiv I (𝓡 n) f₁ x (w i))) he.eq_of_nhds.symm

end Manifold
