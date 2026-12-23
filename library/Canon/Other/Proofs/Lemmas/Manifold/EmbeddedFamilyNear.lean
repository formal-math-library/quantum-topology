import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Families of maps embedded near a compact set

Injectivity of the differential is an open condition, and a family of maps which, over a compact
set of parameters, is injective with injective differentials on a compact set is so on a
neighbourhood of it, the same for all parameters. Boundaries and corners are allowed.

## Main results

* `Canon.eventually_injective_mfderiv`;
* `Canon.exists_isOpen_injOn_injective_mfderiv`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point at which a continuously differentiable map has injective differential, it has
injective differential. -/
theorem eventually_injective_mfderiv {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f x)
    (hx : Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∀ᶠ y in 𝓝 x, Injective (mfderiv I 𝓘(ℝ, F) f y) := by
  have hc := (hf.mfderiv_const (m := 0) le_rfl).continuousAt
  have h0 : Injective (inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x x) := by
    intro v w h
    rw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F)) id f (fun y ↦ mfderiv I 𝓘(ℝ, F) f y)
      (x₀ := x) (x := x) (mem_chart_source H x) (mem_chart_source F (f x))] at h
    refine hx ?_
    have hI := (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x)
    have hF := (tangentBundleCore 𝓘(ℝ, F) F).coordChange_self (achart F (f x)) (f x)
      (mem_chart_source F (f x))
    exact ((hF _).symm.trans ((congrArg _ (congrArg _ (hI v).symm)).trans h)).trans
      ((congrArg _ (congrArg _ (hI w))).trans (hF _))
  filter_upwards [hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h0),
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hys v w h
  rw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F)) id f (fun z ↦ mfderiv I 𝓘(ℝ, F) f z)
    (x₀ := x) (x := y) hys (by rw [chartAt_self_eq]; exact mem_univ _)] at hy
  set B := (tangentBundleCore I M).coordChange (achart H (id x)) (achart H (id y)) (id y)
  set C := (tangentBundleCore I M).coordChange (achart H y) (achart H x) y
  have hBC : ∀ u, B (C u) = u := fun u ↦
    ((tangentBundleCore I M).coordChange_comp (achart H y) (achart H x) (achart H y) y
      ⟨⟨mem_chart_source H y, hys⟩, mem_chart_source H y⟩ u).trans
      ((tangentBundleCore I M).coordChange_self (achart H y) y (mem_chart_source H y) u)
  have hvw : C v = C w := by
    refine hy ?_
    simp only [ContinuousLinearMap.comp_apply]
    exact congrArg _ ((congrArg _ (hBC v)).trans (h.trans (congrArg _ (hBC w).symm)))
  exact (hBC v).symm.trans ((congrArg B hvw).trans (hBC w))

/-- A family injective with injective differentials on a compact set, for a compact set of
parameters, is so on one neighbourhood of it for all these parameters. -/
theorem exists_isOpen_injOn_injective_mfderiv [T2Space M] {f : ℝ × M → F}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ f) {K : Set ℝ} (hK : IsCompact K) {C : Set M}
    (hC : IsCompact C) (hinj : ∀ t ∈ K, InjOn (fun x ↦ f (t, x)) C)
    (hd : ∀ t ∈ K, ∀ x ∈ C, Injective (mfderiv I 𝓘(ℝ, F) (fun x ↦ f (t, x)) x)) :
    ∃ U, IsOpen U ∧ C ⊆ U ∧ ∀ t ∈ K, InjOn (fun x ↦ f (t, x)) U ∧
      ∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, F) (fun x ↦ f (t, x)) x) := by
  set g : ℝ × M → ℝ × F := fun q ↦ (q.1, f q)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × F) ∞ g := contMDiff_fst.prodMk_space hf
  have hm : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) f q :=
    hf.mdifferentiable (by simp)
  have hsl : ∀ q : ℝ × M, ∀ v : E,
      mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) f q ((0 : ℝ), v) =
        mfderiv I 𝓘(ℝ, F) (fun x ↦ f (q.1, x)) q.2 v := fun q v ↦ by
    rw [show (fun x ↦ f (q.1, x)) = f ∘ fun x ↦ (q.1, x) from rfl,
      mfderiv_comp q.2 (hm (q.1, q.2))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id), mfderiv_prod_right]
    rfl
  have hgd : ∀ q, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × F) g q =
      (ContinuousLinearMap.fst ℝ ℝ E).prod (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) f q) := fun q ↦ by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) q).prodMk (hm q).hasMFDerivAt).mfderiv
  have hgi : ∀ t ∈ K, ∀ x ∈ C, Injective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × F) g (t, x)) := by
    intro t ht x hx
    rw [hgd]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨a, v⟩ := v
    obtain rfl : a = 0 := congrArg Prod.fst hv
    refine Prod.ext rfl ((injective_iff_map_eq_zero _).1 (hd t ht x hx) v ?_)
    rw [← hsl (t, x)]
    exact congrArg Prod.snd hv
  obtain ⟨V, hV, hCV, hVi⟩ := Set.InjOn.exists_isOpen_superset (f := g) (s := K ×ˢ C)
    (fun a ha b hb h ↦ by
      obtain ⟨t, x⟩ := a
      obtain ⟨t', y⟩ := b
      obtain ⟨rfl, h2⟩ : t = t' ∧ f (t, x) = f (t', y) := Prod.mk.injEq _ _ _ _ ▸ h
      exact Prod.ext rfl (hinj t ha.1 ha.2 hb.2 h2))
    (hK.prod hC) (fun q _ ↦ hg.continuous.continuousAt)
    (fun q hq ↦ exists_injOn_nhds_of_injective_mfderiv ((hg q).of_le (by simp))
      (hgi q.1 hq.1 q.2 hq.2))
  obtain ⟨V', hV', hCV', hVd⟩ : ∃ V', IsOpen V' ∧ K ×ˢ C ⊆ V' ∧
      ∀ q ∈ V', Injective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × F) g q) :=
    ⟨interior {q | Injective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × F) g q)}, isOpen_interior,
      fun q hq ↦ mem_interior_iff_mem_nhds.2 (eventually_injective_mfderiv
        ((hg q).of_le (by simp)) (hgi q.1 hq.1 q.2 hq.2)), fun q hq ↦ interior_subset hq⟩
  obtain ⟨A, U, -, hU, hKA, hCU, hAU⟩ := generalized_tube_lemma hK hC (hV.inter hV')
    (subset_inter hCV hCV')
  refine ⟨U, hU, hCU, fun t ht ↦ ⟨fun x hx y hy h ↦ ?_, fun x hx ↦ ?_⟩⟩
  · exact congrArg Prod.snd (hVi (x₁ := (t, x)) (hAU ⟨hKA ht, hx⟩).1 (x₂ := (t, y))
      (hAU ⟨hKA ht, hy⟩).1 (Prod.ext rfl h))
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    refine congrArg Prod.snd ((injective_iff_map_eq_zero _).1
      (hVd (t, x) (hAU ⟨hKA ht, hx⟩).2) ((0 : ℝ), v) ?_)
    rw [hgd]
    exact Prod.ext rfl ((hsl (t, x) v).trans hv)

end Canon
