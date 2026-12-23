import Canon.Other.Proofs.Lemmas.Topology.FiniteClusterLimit
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Manifold.Surface.IdealArc

/-!
# Ideal polygons on a marked surface

A polygon on a surface is the image of a closed disc that is embedded in its open part, which
contains no marked point. An arc in the open polygon has a continuous lift to the closed disc, and
two arcs whose lifts have the same two ends are carried onto each other by an isotopy of the
surface that is supported in the open polygon.
-/

noncomputable section

open scoped Topology unitInterval
open Set Filter Metric Function

namespace Canon

/-- A polygon on a marked surface: a continuous map of the closed disc that is injective on the
open disc, sends the circle off the image of the open disc, and meets the marked points only on
the circle, and there only finitely often. -/
structure PolygonChart (S : MarkedSurface) where
  /-- The map; only its values on the closed disc matter. -/
  toFun : ℂ → S.carrier
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  injOn : InjOn toFun (ball 0 1)
  isOpen_image : IsOpen (toFun '' ball 0 1)
  sphere_notMem : ∀ z ∈ sphere (0 : ℂ) 1, toFun z ∉ toFun '' ball 0 1
  marked_notMem : ∀ p ∈ S.marked, p ∉ toFun '' ball 0 1
  finite_corners : {z ∈ sphere (0 : ℂ) 1 | toFun z ∈ S.marked}.Finite

namespace PolygonChart

variable {S : MarkedSurface} (χ : PolygonChart S)

/-- The open polygon. -/
def region : Set S.carrier := χ.toFun '' ball 0 1

/-- A point of the closed disc over the open polygon lies in the open disc and is unique. -/
lemma eq_of_apply_eq {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (h : χ.toFun z = χ.toFun w) : z = w := by
  rw [← ball_union_sphere] at hz
  rcases hz with hz | hz
  · exact χ.injOn hz hw h
  · exact absurd ⟨w, hw, h.symm⟩ (χ.sphere_notMem z hz)

/-- An open piece of the open disc has open image. -/
lemma isOpen_image_of_subset_ball {W : Set ℂ} (hW : IsOpen W) (hWb : W ⊆ ball 0 1) :
    IsOpen (χ.toFun '' W) := by
  have h : χ.toFun '' W = χ.region \ χ.toFun '' (closedBall 0 1 \ W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (hWb hx), fun ⟨w, hw, e⟩ =>
        hw.2 (χ.eq_of_apply_eq hw.1 (hWb hx) e ▸ hx)⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, by_contra fun hn => h ⟨x, ⟨ball_subset_closedBall hx, hn⟩, rfl⟩, rfl⟩
  rw [h]
  exact χ.isOpen_image.sdiff (((isCompact_closedBall _ _).diff hW).image_of_continuousOn
    (χ.continuousOn.mono sdiff_subset)).isClosed

/-- A path from a marked point to a marked point through the open polygon lifts to the closed
disc, its two ends going to corners. -/
theorem exists_lift {a : ℝ → S.carrier} (ha : ContinuousOn a (Icc 0 1)) (h0 : a 0 ∈ S.marked)
    (h1 : a 1 ∈ S.marked) (hinj : InjOn a (Ioo 0 1)) (hmaps : MapsTo a (Ioo 0 1) χ.region) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ InjOn u (Ioo 0 1) ∧
      MapsTo u (Ioo 0 1) (ball 0 1) ∧ ‖u 0‖ = 1 ∧ ‖u 1‖ = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, χ.toFun (u s) = a s := by
  let v : ℝ → ℂ := fun s => invFunOn χ.toFun (ball 0 1) (a s)
  have hv : ∀ s ∈ Ioo (0 : ℝ) 1, v s ∈ ball (0 : ℂ) 1 ∧ χ.toFun (v s) = a s := fun s hs =>
    ⟨invFunOn_mem (hmaps hs), invFunOn_eq (hmaps hs)⟩
  have hvK : MapsTo v (Ioo 0 1) (closedBall 0 1) := fun s hs =>
    ball_subset_closedBall (hv s hs).1
  -- a limit of the lift lies over the limit of the path
  have hlim : ∀ (l : Filter ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝[Ioo 0 1] t →
      ∀ z, MapClusterPt z l v → z ∈ closedBall (0 : ℂ) 1 ∧ χ.toFun z = a t := by
    intro l t ht hl z hz
    have hev : ∀ᶠ s in l, s ∈ Ioo (0 : ℝ) 1 := hl self_mem_nhdsWithin
    have hzK : z ∈ closedBall (0 : ℂ) 1 :=
      isClosed_closedBall.mem_of_mapClusterPt hz (hev.mono fun s hs => hvK hs)
    refine ⟨hzK, ?_⟩
    have hat : Tendsto a l (𝓝 (a t)) :=
      ((ha t ht).mono Ioo_subset_Icc_self).mono_left hl
    have hz' : ClusterPt z (map v l ⊓ 𝓟 (closedBall 0 1)) := by
      rwa [inf_eq_left.2 (le_principal_iff.2 (mem_map.2 (hev.mono fun s hs => hvK hs)))]
    have : (𝓝 z ⊓ (map v l ⊓ 𝓟 (closedBall (0 : ℂ) 1))).NeBot := hz'
    have h₁ : Tendsto χ.toFun (𝓝 z ⊓ (map v l ⊓ 𝓟 (closedBall (0 : ℂ) 1)))
        (𝓝 (χ.toFun z)) :=
      (χ.continuousOn z hzK).mono_left (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    have h₂ : Tendsto χ.toFun (𝓝 z ⊓ (map v l ⊓ 𝓟 (closedBall (0 : ℂ) 1))) (𝓝 (a t)) := by
      refine Tendsto.mono_left ?_ (inf_le_right.trans inf_le_left)
      rw [tendsto_map'_iff]
      exact hat.congr' (hev.mono fun s hs => (hv s hs).2.symm)
    exact tendsto_nhds_unique h₁ h₂
  have hvc : ContinuousOn v (Ioo 0 1) := fun t ht => by
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall hvK) fun z _ hz => ?_
    obtain ⟨hzK, e⟩ := hlim _ t (Ioo_subset_Icc_self ht) le_rfl z hz
    exact χ.eq_of_apply_eq hzK (hv t ht).1 (e.trans (hv t ht).2.symm)
  have hcorner : ∀ z ∈ closedBall (0 : ℂ) 1, χ.toFun z ∈ S.marked →
      z ∈ {z ∈ sphere (0 : ℂ) 1 | χ.toFun z ∈ S.marked} := by
    intro z hz hm
    rw [← ball_union_sphere] at hz
    exact hz.elim (fun h => absurd ⟨z, h, rfl⟩ (χ.marked_notMem _ hm)) fun h => ⟨h, hm⟩
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo 0 1] 0 := le_of_eq (nhdsWithin_Ioo_eq_nhdsGT one_pos).symm
  obtain ⟨c₀, hc₀, ht₀⟩ := exists_tendsto_of_finite_clusterPt (isCompact_closedBall _ _)
    χ.finite_corners hvc hvK fun z hz =>
      have h := hlim _ 0 (left_mem_Icc.2 zero_le_one) hright z hz
      hcorner z h.1 (h.2 ▸ h0)
  have hflip : MapsTo (fun s : ℝ => 1 - s) (Ioo 0 1) (Ioo 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htend : Tendsto (fun s : ℝ => 1 - s) (𝓝[Ioo 0 1] 0) (𝓝[Ioo 0 1] 1) := by
    refine ContinuousWithinAt.tendsto_nhdsWithin (x := (0 : ℝ)) (by fun_prop) hflip |>.trans ?_
    simp
  obtain ⟨c₁, hc₁, ht₁⟩ := exists_tendsto_of_finite_clusterPt (isCompact_closedBall _ _)
    χ.finite_corners (f := v ∘ fun s => 1 - s) (hvc.comp (by fun_prop) hflip) (hvK.comp hflip)
    fun z hz =>
      have h := hlim _ 1 (right_mem_Icc.2 zero_le_one) ((map_mono hright).trans htend) z
        (by rwa [mapClusterPt_comp] at hz)
      hcorner z h.1 (h.2 ▸ h1)
  let u : ℝ → ℂ := fun s => if s ≤ 0 then c₀ else if 1 ≤ s then c₁ else v s
  have hu : EqOn u v (Ioo 0 1) := fun s hs => by simp [u, hs.1.not_ge, hs.2.not_ge]
  have hu0 : u 0 = c₀ := by simp [u]
  have hu1 : u 1 = c₁ := by simp [u]
  refine ⟨u, ?_, fun s hs t ht e => ?_, fun s hs => hu hs ▸ (hv s hs).1, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, hu0]
      refine ht₀.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using (hu hs).symm
    · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, hu1]
      have h : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
        refine (ContinuousWithinAt.tendsto_nhdsWithin (x := (1 : ℝ)) (by fun_prop)
          (s := Iio 1) (t := Ioi 0) fun s (hs : s < 1) => show (0 : ℝ) < 1 - s by linarith).trans ?_
        simp
      refine (ht₁.comp h).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      simp only [comp_apply, sub_sub_cancel]
      exact (hu hs).symm
    · exact ((hvc t ht').continuousAt (isOpen_Ioo.mem_nhds ht')).congr
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht') fun s hs => (hu hs).symm) |>.continuousWithinAt
  · rw [hu hs, hu ht] at e
    exact hinj hs ht (by rw [← (hv s hs).2, ← (hv t ht).2, e])
  · rw [hu0]; exact mem_sphere_zero_iff_norm.1 hc₀.1
  · rw [hu1]; exact mem_sphere_zero_iff_norm.1 hc₁.1
  · intro s hs
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · have hmc : MapClusterPt c₀ (𝓝[>] (0 : ℝ)) v := ht₀.mapClusterPt
      rw [hu0, (hlim _ 0 hs hright c₀ hmc).2]
    · have hmc : MapClusterPt c₁ (map (fun s : ℝ => 1 - s) (𝓝[>] 0)) v := by
        rw [← mapClusterPt_comp]; exact ht₁.mapClusterPt
      rw [hu1, (hlim _ 1 hs ((map_mono hright).trans htend) c₁ hmc).2]
    · rw [hu hs', (hv s hs').2]

/-- Two arcs across the disc with the same ends give an isotopy of the surface, supported in the
open polygon, that carries the image of the first to the image of the second. -/
theorem exists_isotopy {u v : ℝ → ℂ} (hu : IsDiscArc u) (hv : IsDiscArc v) (h0 : u 0 = v 0)
    (h1 : u 1 = v 1) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ χ.region, φ x = x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, φ (χ.toFun (u s)) = χ.toFun (v s) := by
  obtain ⟨h, hout, harc⟩ := exists_homeomorph_discArc hu hv h0 h1
  obtain ⟨H, hHc, hHb, hH0, hH1, hHout⟩ := exists_alexander h hout
  obtain ⟨φ, hφ, hfix, hmove⟩ := exists_isIsotopicToId_of_supported (isCompact_closedBall 0 1)
    ball_subset_closedBall χ.continuousOn χ.injOn χ.isOpen_image
    (fun z hz hn => χ.sphere_notMem z ((ball_union_sphere (x := (0 : ℂ)) ▸ hz).resolve_left hn))
    hHc hHb hH0 (fun t x hx => hHout t x (not_lt.1 (mt mem_ball_zero_iff.2 hx)))
    fun t z hz hp => absurd (mem_image_of_mem χ.toFun hz) (χ.marked_notMem _ hp)
  refine ⟨φ, hφ, hfix, fun s hs => ?_⟩
  have huD : u s ∈ closedBall (0 : ℂ) 1 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · simp [hu.norm_zero]
    · simp [hu.norm_one]
    · exact ball_subset_closedBall (hu.mapsTo hs')
  rw [hmove _ huD, hH1, harc s hs]

end PolygonChart

end Canon

end
