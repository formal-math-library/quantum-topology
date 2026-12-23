/-
The core of a tube and its framing in a chart of the level.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores
import Canon.Lemmas.Links5.Proofs.Cerf.LevelCoord

/-!
# Framed cores in a chart

Where the core of a tube in a level runs in a chart of the level, the coordinates of the core and of
the direction into which the tube pushes it off are smooth.

## Main results

* `Links5.Cerf.exists_core_coordinates`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The framed core of a tube has smooth coordinates in a chart of the level.** -/
theorem exists_core_coordinates (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    {β : E → M} {O : Set E} (hO : IsOpen O) (hβ : ContMDiffOn 𝓘(ℝ, E) (𝓡 4) ∞ β O)
    (hβi : InjOn β O) (hβd : ∀ q ∈ O, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q))
    (hβl : ∀ q ∈ O, h (β q) = 0) {T : ℝ × ℂ → M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) (hTl : ∀ p, h (T p) = 0) {J : Set ℝ}
    (hm : ∀ t ∈ J, T (t, 0) ∈ β '' O) :
    ∃ c f : ℝ → E, ∀ t ∈ J, ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ f t ∧ c t ∈ O ∧
      T (t, 0) = β (c t) ∧ coreVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β (c t) (deriv (F := E) c t) ∧
      frameVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β (c t) (f t) := by
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := contMDiff_prod_iff.1 hT
  set C : ℝ × ℂ → E := fun p => invFunOn β O (T p)
  -- the tube stays in the chart near its core
  have hC : ∀ t ∈ J, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), C p ∈ O ∧ β (C p) = T p := fun t ht => by
    obtain ⟨q, hq, e⟩ := hm t ht
    obtain ⟨c, hc, hc0, hev⟩ := exists_level_coord hh hreg hE
      (by filter_upwards [hO.mem_nhds hq] with p hp using
        ⟨hβ.contMDiffAt (hO.mem_nhds hp), hβl p hp⟩) (hβd q hq)
      (Eventually.of_forall fun p => ⟨hT' p, hTl p⟩) e.symm
    filter_upwards [hev, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rwa [hc0]))]
      with p hp hp'
    exact ⟨invFunOn_mem ⟨_, hp', hp⟩, invFunOn_eq ⟨_, hp', hp⟩⟩
  have hCs : ∀ t ∈ J, ContDiffAt ℝ ∞ C (t, 0) := fun t ht =>
    contDiffAt_of_level_chart hh hreg hE hO hβ hβi hβd hβl (Eventually.of_forall hT') (hC t ht)
  have hl : ContDiff ℝ ∞ fun t : ℝ => ((t, 0) : ℝ × ℂ) := contDiff_id.prodMk contDiff_const
  refine ⟨fun t => C (t, 0), fun t => fderiv ℝ C (t, 0) (0, 1), fun t ht =>
    ⟨ContDiffAt.comp (g := C) t (hCs t ht) hl.contDiffAt,
      (ContDiffAt.comp (g := fderiv ℝ C) t ((hCs t ht).fderiv_right (m := ∞) le_rfl)
        hl.contDiffAt).clm_apply contDiffAt_const, ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hC t ht).self_of_nhds
  have hd : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) =
      (mfderiv 𝓘(ℝ, E) (𝓡 4) β (C (t, 0))).comp (fderiv ℝ C (t, 0)) := by
    rw [mfderiv_prod_eq, (show T =ᶠ[𝓝 (t, 0)] β ∘ C from
      (hC t ht).mono fun p hp => hp.2.symm).mfderiv_eq, mfderiv_comp (t, 0)
      ((hβ.contMDiffAt (hO.mem_nhds h1)).mdifferentiableAt (by simp))
      ((hCs t ht).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hder : HasDerivAt (fun t : ℝ => C (t, 0)) (fderiv ℝ C (t, 0) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := C) t ((hCs t ht).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  exact ⟨h1, h2.symm, (DFunLike.congr_fun hd ((1 : ℝ), (0 : ℂ))).trans
    (congrArg (mfderiv 𝓘(ℝ, E) (𝓡 4) β (C (t, 0))) hder.deriv.symm),
    DFunLike.congr_fun hd ((0 : ℝ), (1 : ℂ))⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The framed directions in a chart. -/
theorem isFramed_chart_iff {β : E → M} {q d f v : E} {T : ℝ × ℂ → M} {t : ℝ}
    (hd : Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q))
    (h1 : coreVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β q d)
    (h2 : frameVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β q f) :
    IsFramed T t (mfderiv 𝓘(ℝ, E) (𝓡 4) β q v) ↔ ∃ a b : ℝ, 0 < a ∧ v = a • f + b • d := by
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, E) (𝓡 4) β q
  have key : ∀ a b : ℝ, a • frameVec T t + b • coreVec T t = D (a • f + b • d) := fun a b => by
    rw [map_add, map_smul, map_smul, h1, h2]
    rfl
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_
  rw [key]
  exact hd.eq_iff

omit [IsManifold (𝓡 4) ∞ M] in
/-- The velocity and the framing are independent in a chart. -/
theorem eq_zero_of_chart {β : E → M} {q d f : E} {T : ℝ × ℂ → M} {t : ℝ}
    (hT : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0)))
    (h1 : coreVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β q d)
    (h2 : frameVec T t = mfderiv 𝓘(ℝ, E) (𝓡 4) β q f) {a b : ℝ} (h : a • d + b • f = 0) :
    a = 0 ∧ b = 0 := by
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, E) (𝓡 4) β q
  let D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0)
  have e : D' (a, (b : ℂ)) = 0 := by
    have e' : ((a, (b : ℂ)) : ℝ × ℂ) = a • ((1 : ℝ), (0 : ℂ)) + b • ((0 : ℝ), (1 : ℂ)) := by simp
    rw [e', map_add, map_smul, map_smul,
      show D' ((1 : ℝ), (0 : ℂ)) = D d from h1, show D' ((0 : ℝ), (1 : ℂ)) = D f from h2,
      ← map_smul, ← map_smul, ← map_add, h, map_zero]
  have := hT (e.trans (map_zero D').symm)
  exact ⟨congrArg Prod.fst this, by simpa using congrArg Prod.snd this⟩

end Links5.Cerf
