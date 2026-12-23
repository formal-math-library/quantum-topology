/-
Forms on compact manifolds as pull-backs of one form on a normed space.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Every form is pulled back from a vector space

On the space of pairs of an alternating `k`-map `a` on `E` and a vector, taken once for each index,
there is a form whose value at `(a, u)` on `k` pairs is the sum of the values of the maps `a` on the
vectors.  A smooth form on a compact manifold modelled on `E` is its pull-back by a smooth map: the
maps `a` are the coefficients of the form in finitely many charts, weighted by a partition of
unity, and the vectors are the coordinates, cut off.

## Main definitions

* `Manifold.valueForm`

## Main results

* `Manifold.IsSmoothForm.exists_eq_pullback_valueForm`
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The form on families of pairs of an alternating map and a vector whose value is the sum of the
values of the maps on the vectors. -/
def valueForm {ι : Type*} [Fintype ι] :
    (ι → (E [⋀^Fin k]→L[ℝ] ℝ) × E) → (ι → (E [⋀^Fin k]→L[ℝ] ℝ) × E) [⋀^Fin k]→L[ℝ] ℝ := fun p =>
  ∑ i, (p i).1.compContinuousLinearMap
    ((ContinuousLinearMap.snd ℝ _ E).comp (ContinuousLinearMap.proj i))

/-- The value form is smooth. -/
theorem contDiff_valueForm {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (valueForm : (ι → (E [⋀^Fin k]→L[ℝ] ℝ) × E) → _) :=
  ContDiff.sum fun i _ => contDiff_alternating_compContinuousLinearMap.comp
    ((contDiff_fst.comp (contDiff_apply ℝ _ i)).prodMk contDiff_const)

/-- The values of the value form. -/
theorem valueForm_apply {ι : Type*} [Fintype ι] (p : ι → (E [⋀^Fin k]→L[ℝ] ℝ) × E)
    (u : Fin k → ι → (E [⋀^Fin k]→L[ℝ] ℝ) × E) :
    valueForm p u = ∑ i, (p i).1 fun j => (u j i).2 := by
  simp [valueForm, Function.comp_def]

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **A smooth form on a compact manifold is the pull-back of a value form.** -/
theorem IsSmoothForm.exists_eq_pullback_valueForm
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η) :
    ∃ (s : Finset M) (G : M → ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E),
      ContMDiff I 𝓘(ℝ, ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) ∞ G ∧
        η = Manifold.pullback I 𝓘(ℝ, ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) G valueForm := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hψ : ∀ c : M, ∃ ψ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, tsupport ψ ⊆ (chartAt H c).source ∧
      ∀ x ∈ tsupport (ρ c), ∀ᶠ y in 𝓝 x, ψ y = 1 := by
    intro c
    obtain ⟨W, hW, hρW, hWc⟩ := normal_exists_closure_subset (isClosed_tsupport (ρ c))
      (chartAt H c).open_source (hρ c)
    obtain ⟨ψ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
      hW.isClosed_compl (isClosed_tsupport (ρ c)) (disjoint_left.2 fun x hx hx' => hx (hρW hx'))
    refine ⟨ψ, (closure_mono fun x hx => ?_).trans hWc, fun x hx =>
      eventually_nhdsSet_iff_forall.1 h1 x hx⟩
    by_contra hxW
    exact hx ((eventually_nhdsSet_iff_forall.1 h0 x hxW).self_of_nhds)
  choose ψ hψs hψ1 using hψ
  set s := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset with hs
  set G : M → ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E := fun x c =>
    (ρ c x • formInChartB I (c : M) η (extChartAt I (c : M) x),
      ψ c x • extChartAt I (c : M) x) with hG
  have hGs : ContMDiff I 𝓘(ℝ, ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) ∞ G := by
    refine contMDiff_pi_space.2 fun c => ContMDiff.prodMk_space (ρ.contMDiff_smul fun x hx => ?_)
      (contMDiff_of_tsupport fun x hx => ?_)
    · exact ((hη c).contMDiffOn.comp contMDiffOn_extChartAt fun y hy =>
        (extChartAt I (c : M)).map_source (extChartAt_source I (c : M) ▸ hy)).contMDiffAt
          ((chartAt H (c : M)).open_source.mem_nhds (hρ _ hx))
    · exact ((ψ c).contMDiff.contMDiffAt).smul
        (contMDiffAt_extChartAt' (hψs _ (tsupport_smul_subset_left _ _ hx)))
  refine ⟨s, G, hGs, funext fun x => ?_⟩
  ext v
  refine Eq.trans ?_ (valueForm_apply (G x) _).symm
  have hterm : ∀ c : ↥s, (G x c).1
      (fun j => ((mfderiv I 𝓘(ℝ, ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) G x (v j) :
        ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) c).2) = ρ c x * η x v := by
    intro c
    by_cases hc : ρ c x = 0
    · simp [hG, hc]
    have hxt : x ∈ tsupport (ρ c) := subset_tsupport _ hc
    have hxs : x ∈ (chartAt H (c : M)).source := hρ _ hxt
    set L := (ContinuousLinearMap.snd ℝ (E [⋀^Fin k]→L[ℝ] ℝ) E).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥s => (E [⋀^Fin k]→L[ℝ] ℝ) × E) c)
    have he : (L ∘ G) =ᶠ[𝓝 x] extChartAt I (c : M) := by
      filter_upwards [hψ1 c x hxt] with y hy
      show ψ c y • extChartAt I (c : M) y = extChartAt I (c : M) y
      rw [hy, one_smul]
    have hd : L.comp (mfderiv I 𝓘(ℝ, ↥s → (E [⋀^Fin k]→L[ℝ] ℝ) × E) G x) =
        tangentCoordChange I x (c : M) x := by
      rw [← mfderiv_extChartAt_eq_tangentCoordChange hxs, ← he.mfderiv_eq,
        mfderiv_comp x L.differentiableAt.mdifferentiableAt
          ((hGs x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
      rfl
    simp only [hG, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hx' : (extChartAt I (c : M)).symm (extChartAt I (c : M) x) = x :=
      (extChartAt I (c : M)).left_inv (extChartAt_source I (c : M) ▸ hxs)
    refine congrArg (ρ c x * ·) ?_
    rw [formInChart_apply, hx']
    refine congrArg (η x) (funext fun j => ?_)
    show tangentCoordChange I (c : M) x x (L (mfderiv I _ G x (v j))) = v j
    refine (congrArg (tangentCoordChange I (c : M) x x)
      (congrArg (fun T : E →L[ℝ] E => T (v j)) hd)).trans ?_
    have hs₁ : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hs₂ : x ∈ (extChartAt I (c : M)).source := extChartAt_source I (c : M) ▸ hxs
    exact (tangentCoordChange_comp ⟨⟨hs₁, hs₂⟩, hs₁⟩).trans (tangentCoordChange_self hs₁)
  refine ((Finset.sum_congr rfl fun c _ => hterm c).trans ?_).symm
  rw [← Finset.sum_mul, Finset.sum_coe_sort s (ρ · x),
    ← finsum_eq_sum_of_support_subset _ (fun c hc => ?_), ρ.sum_eq_one (mem_univ x), one_mul]
  exact hs ▸ (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩

end Manifold
