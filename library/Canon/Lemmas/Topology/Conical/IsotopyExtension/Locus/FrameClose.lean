/-
Small displacements in blocks, seen at the scale of a point.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Patches

/-!
# Small displacements in blocks, seen at the scale of a point

Small blocks and their images under an isotopy which fixes the cone-locus are uniformly near
their centres.  Displacements which are small in the coordinates of a block do not change limits
read at the scale of a point of the block.

## Main results

* `Topology.LocusFrame.eventually_map_near`: images of small blocks are near their centres.
* `Topology.Conical.eventually_centre_mem`: sizes and centres of blocks around a point.
* `Topology.Conical.tendsto_affineInv_of_close`: small displacements in blocks keep limits.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

namespace Conical

variable {d : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- A scale and translation of the model of a block depends continuously on everything. -/
theorem continuous_affine₃ : Continuous
    fun z : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × OpenCone X) =>
      affine z.1.1 z.1.2 z.2 :=
  (continuous_fst.snd.add ((NNReal.continuous_coe.comp continuous_fst.fst).smul
    continuous_snd.fst)).prodMk
    (continuous_scale₂.comp (continuous_fst.fst.prodMk continuous_snd.snd))

/-- At small scales sizes and centres of the blocks around a point are near the point. -/
theorem eventually_centre_mem {N : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d)} (hN : N ∈ 𝓝 ((0 : ℝ≥0), q₀)) (c : ℝ≥0) :
    ∀ᶠ z : ℝ≥0 × EuclideanSpace ℝ (Fin d) in 𝓝 ((0 : ℝ≥0), q₀), ∀ (s : ℝ≥0) q,
      s ≤ c * z.1 → ‖q - z.2‖ ≤ s * width d → (s, q) ∈ N := by
  let f : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) →
      ℝ≥0 × EuclideanSpace ℝ (Fin d) := fun y =>
    (y.2.1 * y.1.1, y.1.2 + ((y.2.1 * y.1.1 : ℝ≥0) : ℝ) • y.2.2)
  have hev : ∀ᶠ z in 𝓝 ((0 : ℝ≥0), q₀),
      ∀ u ∈ Icc (0 : ℝ≥0) c ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (width d),
        f (z, u) ∈ N := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      fun u _ => ?_
    exact ((show Continuous f by fun_prop).tendsto' _ _ (by simp [f])).eventually hN
  refine hev.mono fun z hz s q hs hq => ?_
  rcases eq_or_ne s 0 with rfl | hs0
  · have hq' : q = z.2 := by simpa [sub_eq_zero] using hq
    simpa [f, hq'] using hz (0, 0) ⟨⟨le_rfl, zero_le⟩,
      Metric.mem_closedBall_self (by positivity)⟩
  have hz0 : z.1 ≠ 0 := fun h => hs0 (by simpa [h] using hs)
  have h := hz (s / z.1, ((s : ℝ))⁻¹ • (q - z.2)) ⟨⟨zero_le,
    (div_le_iff₀ (pos_iff_ne_zero.2 hz0)).2 hs⟩, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (NNReal.coe_nonneg _),
        inv_mul_le_iff₀ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0))]
      exact hq⟩
  simp only [f, div_mul_cancel₀ _ hz0, smul_inv_smul₀ (NNReal.coe_ne_zero.2 hs0),
    add_sub_cancel] at h
  exact h

/-- Displacements which are small in the coordinates of blocks keep limits read at the scale of
points in them. -/
theorem tendsto_affineInv_of_close {ι : Type*} {l : Filter ι} {t s : ι → ℝ≥0}
    {q c : ι → EuclideanSpace ℝ (Fin d)} {x x' : ι → EuclideanSpace ℝ (Fin d) × OpenCone X}
    {v₀ : EuclideanSpace ℝ (Fin d) × OpenCone X}
    (hlim : Tendsto (fun i => affineInv (t i) (q i) (affine (s i) (c i) (x i))) l (𝓝 v₀))
    (hx : ∀ᶠ i in l, x i ∈ closedBand d (1 / 8))
    (hclose : ∀ W ∈ 𝓝ˢ (diagonal (EuclideanSpace ℝ (Fin d) × OpenCone X)),
      ∀ᶠ i in l, (x i, x' i) ∈ W) [T2Space X] :
    Tendsto (fun i => affineInv (t i) (q i) (affine (s i) (c i) (x' i))) l (𝓝 v₀) := by
  intro O hO
  obtain ⟨C, hC, hCO, hCc⟩ := local_compact_nhds hO
  -- scales and translations which occur
  set R : ℝ≥0 := 4 * (OpenCone.radius v₀.2 + 1)
  set T : ℝ := ‖v₀.1‖ + 1 + R * (width d + 1)
  -- close to the limit is enough
  obtain ⟨Vd, hVd, hVdO⟩ : ∃ Vd ∈ 𝓝ˢ (diagonal (EuclideanSpace ℝ (Fin d) × OpenCone X)),
      ∀ᶠ v in 𝓝 v₀, ∀ w, (v, w) ∈ Vd → w ∈ O := by
    obtain ⟨C', hC', hC'O, hC'c⟩ := local_compact_nhds (interior_mem_nhds.2 hC)
    obtain ⟨Vd, hVd, hVd'⟩ := exists_nhdsSet_diagonal_mem hC'c.isClosed isOpen_interior hC'O
    exact ⟨Vd, hVd, eventually_of_mem hC' fun v hv w hw => hCO (interior_subset (hVd' v hv w hw))⟩
  obtain ⟨W₁, hW₁, hW₁'⟩ := exists_nhdsSet_diagonal_forall
    (f := fun z : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × OpenCone X) =>
      affine z.1.1 z.1.2 z.2)
    (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) T))
    (isClosed_closedBand (1 / 8)) (fun p _ y _ => continuous_affine₃.continuousAt) hVd
  have hr : ∀ᶠ v in 𝓝 v₀, OpenCone.radius (v : EuclideanSpace ℝ (Fin d) × OpenCone X).2 <
      OpenCone.radius v₀.2 + 1 ∧ ‖v.1‖ < ‖v₀.1‖ + 1 :=
    (((OpenCone.continuous_radius.comp continuous_snd).tendsto v₀).eventually
      (eventually_lt_nhds (lt_add_one (OpenCone.radius v₀.2)))).and
      ((continuous_fst.norm.tendsto v₀).eventually (eventually_lt_nhds (lt_add_one ‖v₀.1‖)))
  show ∀ᶠ i in l, affineInv (t i) (q i) (affine (s i) (c i) (x' i)) ∈ O
  filter_upwards [hlim.eventually (hVdO.and hr), hx, hclose W₁ hW₁]
    with i ⟨hnear, hrad, hnorm⟩ hxi hwi
  set p : ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    ((t i)⁻¹ * s i, -((t i : ℝ)⁻¹ • q i) + (((t i)⁻¹ : ℝ≥0) : ℝ) • c i) with hp
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin d) × OpenCone X,
      affineInv (t i) (q i) (affine (s i) (c i) y) = affine p.1 p.2 y := fun y => by
    rw [affineInv_eq, affine_affine]
  rw [hcomp] at hnear hrad hnorm
  have h1 : p.1 ≤ R := by
    have h2 : ((p.1 : ℝ)) * OpenCone.radius (x i).2 < OpenCone.radius v₀.2 + 1 := by
      have : (OpenCone.radius (affine p.1 p.2 (x i)).2 : ℝ) < OpenCone.radius v₀.2 + 1 := by
        exact_mod_cast hrad
      simpa [affine, OpenCone.radius_scale] using this
    have h3 : (3 : ℝ) / 8 ≤ OpenCone.radius (x i).2 := by linarith [hxi.2.1]
    have h4 := mul_le_mul_of_nonneg_left h3 p.1.coe_nonneg
    have : (p.1 : ℝ) ≤ R := by
      simp only [R, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
      linarith [(OpenCone.radius v₀.2).coe_nonneg]
    exact_mod_cast this
  have h2 : ‖p.2‖ ≤ T := by
    have h5 : p.2 = (affine p.1 p.2 (x i)).1 - (p.1 : ℝ) • (x i).1 := by simp [affine]
    rw [h5]
    refine (norm_sub_le _ _).trans (add_le_add hnorm.le ?_)
    rw [norm_smul, Real.norm_of_nonneg p.1.coe_nonneg]
    exact mul_le_mul (by exact_mod_cast h1) (hxi.1.trans (by linarith)) (norm_nonneg _)
      R.coe_nonneg
  rw [hcomp]
  exact hnear _ (hW₁' p ⟨⟨zero_le, h1⟩, mem_closedBall_zero_iff.2 h2⟩ _ _ hxi hwi)

end Conical

open Conical

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : LocusFrame φ E)

/-- Images of small blocks are near their centres. -/
theorem LocusFrame.eventually_map_near {KE : Set E} (hKE : IsCompact KE) (hKE' : KE ⊆ F.params)
    {KB : Set (EuclideanSpace ℝ (Fin φ.dim))} (hKB : IsCompact KB) (hKB' : KB ⊆ F.base)
    {X : Set φ.Basic} (hX : IsCompact X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ≥0 in 𝓝 0, ∀ e ∈ KE, ∀ q ∈ KB, ∀ x ∈ X, ∀ τ ∈ Icc (-3 : ℝ) 3,
      ((τ, e), φ.map (affine s q x)) ∈ F.family.source ∧ ∃ w,
        F.family.fn ((τ, e), φ.map (affine s q x)) = φ.map w ∧ ‖w.1 - q‖ < η ∧
          (OpenCone.radius w.2 : ℝ) < η := by
  have := Y.str.compactSpace_link F.mem_charts
  let Q : ℝ≥0 → (E × EuclideanSpace ℝ (Fin φ.dim)) × (φ.Basic × ℝ) → Prop := fun s p =>
    ((p.2.2, p.1.1), φ.map (affine s p.1.2 p.2.1)) ∈ F.family.source ∧ ∃ w,
      F.family.fn ((p.2.2, p.1.1), φ.map (affine s p.1.2 p.2.1)) = φ.map w ∧
        ‖w.1 - p.1.2‖ < η ∧ (OpenCone.radius w.2 : ℝ) < η
  have hQ : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ∀ p ∈ (KE ×ˢ KB) ×ˢ (X ×ˢ Icc (-3 : ℝ) 3), Q s p := by
    refine ((hKE.prod hKB).prod (hX.prod isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨⟨e, q⟩, x, τ⟩ ⟨⟨he, hq⟩, -, hτ⟩
    have hτ' : τ ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨ht, hm⟩ := F.eventually_affine_mem_dom hτ' (hKE' he) (hKB' hq) x
    have hu : Tendsto (fun y : ℝ≥0 × ((E × EuclideanSpace ℝ (Fin φ.dim)) × (φ.Basic × ℝ)) =>
        (((y.2.2.2, y.2.1.1), (affine y.1 y.2.1.2 y.2.2.1).1), (affine y.1 y.2.1.2 y.2.2.1).2))
        (𝓝 ((0 : ℝ≥0), ((e, q), (x, τ)))) (𝓝 (((τ, e), q), OpenCone.apex)) :=
      ht.comp ((by fun_prop : Continuous
        fun y : ℝ≥0 × ((E × EuclideanSpace ℝ (Fin φ.dim)) × (φ.Basic × ℝ)) =>
          ((y.1, (y.2.2.2, y.2.1.1)), (y.2.1.2, y.2.2.1))).tendsto' _ _ rfl)
    have hg : Tendsto (φ.read F.family.fn) (𝓝 (((τ, e), q), OpenCone.apex))
        (𝓝 (q, OpenCone.apex)) := by
      have h1 := F.smoothOn_read.continuousOn.continuousAt (F.isOpen_dom.mem_nhds hm)
      rwa [ContinuousAt, BasicChart.read_eq F.mem_charts (x := (((τ, e), q), OpenCone.apex))
        (y := (q, OpenCone.apex)) (F.fix_locus τ hτ' e (hKE' he) q (hKB' hq))] at h1
    have hq' : Tendsto (fun y : ℝ≥0 × ((E × EuclideanSpace ℝ (Fin φ.dim)) × (φ.Basic × ℝ)) =>
        y.2.1.2) (𝓝 ((0 : ℝ≥0), ((e, q), (x, τ)))) (𝓝 q) :=
      continuous_snd.fst.snd.tendsto' _ _ rfl
    have hd := (((continuous_fst.tendsto _).comp (hg.comp hu)).sub hq').norm
    have hr := (NNReal.continuous_coe.tendsto _).comp
      ((OpenCone.continuous_radius.tendsto _).comp ((continuous_snd.tendsto _).comp (hg.comp hu)))
    rw [sub_self, norm_zero] at hd
    rw [OpenCone.radius_apex, NNReal.coe_zero] at hr
    filter_upwards [hu.eventually (F.isOpen_dom.mem_nhds hm), hd.eventually (eventually_lt_nhds hη),
      hr.eventually (eventually_lt_nhds hη)] with y hy h1 h2
    refine ⟨(F.mapsTo_range _ hy.1 _ hy.2.1 _ hy.2.2.1 hy.2.2.2).1, _, ?_, h1, h2⟩
    exact (F.map_read (x := (((y.2.2.2, y.2.1.1), (affine y.1 y.2.1.2 y.2.2.1).1),
      (affine y.1 y.2.1.2 y.2.2.1).2)) hy).symm
  exact hQ.mono fun s hs e he q hq x hx τ hτ => hs ((e, q), (x, τ)) ⟨⟨he, hq⟩, hx, hτ⟩

end Topology
