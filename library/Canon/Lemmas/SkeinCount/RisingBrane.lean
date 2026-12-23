/-
A flat brane all of whose data move.
-/
import Canon.Lemmas.Manifold.ScaledMetric
import Canon.Lemmas.SkeinCount.TiltedBrane

/-!
# A rising brane

The real spaces `{y₁ = y₂ = 0, y₃ = s}` in `ℂ³` move along the half-spaces of the flat brane, so
each of their chains holds all of them.  The metrics and the fields grow with the time.

## Main definition

* `SkeinsOnBranes.Flat.rising`: the branes.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

open Bundle in
/-- A smooth multiple of a smooth map to a vector bundle is smooth. -/
theorem contMDiff_smul_totalSpace {E H N F B HB EB : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {b : N → B} {v : ∀ x, V (b x)} {c : N → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c)
    (hv : ContMDiff I (IB.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F (b x) (v x)) :
    ContMDiff I (IB.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F (b x) (c x • v x) := by
  intro x
  have h := contMDiffAt_totalSpace.1 (hv x)
  refine contMDiffAt_totalSpace.2 ⟨h.1, ((hc x).smul h.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [h.1.continuousAt ((trivializationAt F V (b x)).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V (b x)))] with y hy
  exact ((trivializationAt F V (b x)).linear ℝ hy).2 (c y) (v y)

/-- The translation by `s i ∂/∂x₃`. -/
def rise (s : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  z + s • mulI (real field)

theorem rise_injective (s : ℝ) : Function.Injective (rise s) :=
  add_left_injective _

theorem mfderiv_rise {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → Fin 3 → ℂ} {x : N}
    (hf : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℂ) f x) (s : ℝ) :
    mfderiv I 𝓘(ℝ, Fin 3 → ℂ) (fun x => rise s (f x)) x = mfderiv I 𝓘(ℝ, Fin 3 → ℂ) f x :=
  (mfderiv_add hf mdifferentiableAt_const).trans (by rw [mfderiv_const]; exact add_zero _)

theorem contMDiff_rise {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → Fin 3 → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, Fin 3 → ℂ) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun p : ℝ × N => rise p.1 (f p.2) :=
  contMDiff_moving (g := fun q => rise q.1 q.2)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const)) hf

/-- The translations that grow with the time. -/
def riseHomeomorph : ℝ × (Fin 3 → ℂ) ≃ₜ ℝ × (Fin 3 → ℂ) where
  toFun q := (q.1, rise q.1 q.2)
  invFun q := (q.1, rise (-q.1) q.2)
  left_inv q := by simp [rise]
  right_inv q := by simp [rise]
  continuous_toFun := by unfold rise; fun_prop
  continuous_invFun := by unfold rise; fun_prop

/-- **Rising branes**: at the time `s` the flat brane is moved by `s i ∂/∂x₃`, and the metric and
the field have the factor `1 + s²`. -/
def rising : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  have hc (s : ℝ) : 1 ≤ 1 + s ^ 2 := le_add_of_nonneg_right (sq_nonneg s)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) => 1 + p.1 ^ 2 :=
    (contDiff_const.add (contDiff_id.pow 2)).contMDiff.comp contMDiff_fst
  { brane with
    map := fun s x => rise s (real x)
    contMDiff_map := contMDiff_rise real.contMDiff
    isClosedEmbedding_map := riseHomeomorph.isClosedEmbedding.comp isClosedEmbedding_track
    isLagrangian := fun s => ⟨⟨(Homeomorph.addRight _).isEmbedding.comp isLagrangian.1.isEmbedding,
      (contMDiff_rise real.contMDiff).comp (contMDiff_const.prodMk contMDiff_id), fun x => by
        rw [mfderiv_rise real.differentiableAt.mdifferentiableAt]
        exact isLagrangian.1.injective_mfderiv x⟩, isLagrangian.2.1, fun x v w => by
        rw [mfderiv_rise real.differentiableAt.mdifferentiableAt]
        exact isLagrangian.2.2 x v w⟩
    metric := fun s => Manifold.scaledMetric metric (1 + s ^ 2) (hc s)
    contMDiff_metric := contMDiff_smul_totalSpace hs (metric.contMDiff.comp contMDiff_snd)
    vectorField := fun s _ => (1 + s ^ 2) • field
    contMDiff_vectorField := contMDiff_smul_totalSpace hs contMDiff_field
    transverse_vectorField := fun s _ h => absurd h
      (smul_ne_zero (zero_lt_one.trans_le (hc s)).ne' field_ne_zero)
    chainMap := fun s w => rise s (chainMap w)
    contMDiff_chainMap := contMDiff_rise contMDiff_chainMap
    isProperMap_chainMap :=
      riseHomeomorph.isProperMap.comp (isProperMap_id.prodMap isProperMap_chainMap)
    chainMap_boundaryParam := fun s m => congrArg (rise s) (chainMap_boundaryParam m)
    startsAlongCovectors := fun s m ν hν => by
      obtain ⟨r, hr, h⟩ := brane.startsAlongCovectors 0 m ν hν
      refine ⟨r / (1 + s ^ 2) ^ 2, div_pos hr (pow_pos (zero_lt_one.trans_le (hc s)) 2),
        fun w : EuclideanSpace ℝ (Fin 3) => ?_⟩
      refine (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, -b])
        (DFunLike.congr_fun (mfderiv_rise real.differentiableAt.mdifferentiableAt s) w)
        (DFunLike.congr_fun (mfderiv_rise (contMDiff_chainMap.mdifferentiable (by simp)
          (boundaryParam m)) s) ν)).trans ((h w).trans ?_)
      have h0 := (zero_lt_one.trans_le (hc s)).ne'
      change sheetSign m * r * inner ℝ field w = sheetSign m * (r / (1 + s ^ 2) ^ 2) *
        ((1 + s ^ 2) * inner ℝ ((1 + s ^ 2) • field) w)
      rw [real_inner_smul_left]
      field_simp
    isTransverse := fun s w hw m h =>
      absurd ⟨m, rise_injective s h.symm⟩ (chainMap_notMem w hw)
    eventually_vectorField_eq_zero := fun s _ => .of_forall fun w hw m h =>
      absurd ⟨m, rise_injective s h.symm⟩ (chainMap_notMem w hw)
    chainMap_notMem := fun s w hw ⟨x, hx⟩ => chainMap_notMem w hw ⟨x, rise_injective s hx⟩ }

theorem range_rising (s : ℝ) :
    range (rising.map s) = {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ (z 2).im = s} := by
  refine subset_antisymm ?_ fun z hz => ⟨WithLp.toLp 2 fun k => (z k).re, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change (rise s (real x) 0).im = 0 ∧ (rise s (real x) 1).im = 0 ∧ (rise s (real x) 2).im = s
    simp [rise, mulI_apply, real_apply, field]
  · change rise s (real _) = z
    obtain ⟨h0, h1, h2⟩ := hz
    funext k
    fin_cases k <;> simp_all [rise, mulI_apply, real_apply, field, Complex.ext_iff]

/-- The chain at each time holds the Lagrangians of all times. -/
theorem range_map_rising_subset (s t : ℝ) :
    range (rising.map t) ⊆ range (rising.chainMap s) := by
  rintro _ ⟨x, rfl⟩
  have key (e : ℝ) (he : e * e = 1) (h : 0 ≤ e * (t - s)) : ∃ v : EuclideanHalfSpace 4,
      rise s (halfLinear e v.val) = rise t (real x) :=
    ⟨⟨WithLp.toLp 2 ![e * (t - s), x 0, x 1, x 2], h⟩, by
      rw [rise, rise, halfLinear_apply]
      funext k
      fin_cases k <;> simp [mulI_apply, real_apply, field, Complex.ext_iff]
      linear_combination (t - s) * he⟩
  rcases le_total s t with h | h
  · obtain ⟨v, hv⟩ := key 1 (one_mul 1) (by linarith)
    exact ⟨.inl v, hv⟩
  · obtain ⟨v, hv⟩ := key (-1) (by norm_num) (by linarith)
    exact ⟨.inr v, hv⟩

end SkeinsOnBranes.Flat
