/-
The glued maps of the blocks near the cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.PatchStep
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.PatchUnion

/-!
# The glued maps of the blocks near the cone-locus

Near a point of the cone-locus the union of the maps of the blocks differs from the isotopy at the
time `lam * σ` of the point by a small displacement in blocks, and so does its inverse.  Where
the isotopy is still they are equal.

## Main results

* `Topology.LocusFrame.IsUnion.eventually_fwd`, `Topology.LocusFrame.IsUnion.eventually_bwd`.
* `Topology.LocusFrame.IsUnion.eventually_eq_of_stillOn`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical PartialFamily

namespace Conical

variable {d : ℕ}

/-- The blocks around points of small radius near `q₀` are small and have centres near `q₀`. -/
theorem eventually_block_small {X : Type} [TopologicalSpace X] (q₀ : EuclideanSpace ℝ (Fin d))
    (k₁ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 ((q₀, OpenCone.apex) : EuclideanSpace ℝ (Fin d) × OpenCone X),
      ∀ b : ℕ × (Fin d → ℤ), dyadic b.1 ≤ 2 * OpenCone.radius u.2 →
        ‖centre b - u.1‖ ≤ dyadic b.1 * width d →
          k₁ ≤ b.1 ∧ ‖centre b - q₀‖ < η ∧ ‖u.1 - q₀‖ < η := by
  have h1 := eventually_centre_mem (q₀ := q₀)
    (N := Iio (dyadic k₁) ×ˢ Metric.ball q₀ η)
    (prod_mem_nhds (Iio_mem_nhds (dyadic_pos k₁)) (Metric.ball_mem_nhds q₀ hη)) 2
  have h2 : Tendsto (fun u : EuclideanSpace ℝ (Fin d) × OpenCone X => (OpenCone.radius u.2, u.1))
      (𝓝 (q₀, OpenCone.apex)) (𝓝 ((0 : ℝ≥0), q₀)) :=
    ((OpenCone.continuous_radius.comp continuous_snd).prodMk continuous_fst).tendsto' _ _ (by simp)
  filter_upwards [h2.eventually h1, (continuous_fst.tendsto' ((q₀, OpenCone.apex) :
    EuclideanSpace ℝ (Fin d) × OpenCone X) q₀ rfl).eventually (Metric.ball_mem_nhds q₀ hη)]
    with u hu hu' b hb hb'
  obtain ⟨hs, hc⟩ := hu (dyadic b.1) (centre b) hb hb'
  refine ⟨?_, by simpa [dist_eq_norm] using hc, by simpa [dist_eq_norm] using hu'⟩
  by_contra hlt
  exact absurd (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le (by norm_num) (not_le.1 hlt).le :
    dyadic k₁ ≤ dyadic b.1) hs) (lt_irrefl _)

theorem radius_pos_of_ne_apex {X : Type} {c : OpenCone X} (h : c ≠ OpenCone.apex) :
    0 < OpenCone.radius c :=
  pos_iff_ne_zero.2 fun h0 => h (OpenCone.radius_eq_zero_iff.1 h0)

end Conical

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A move which fixes everything outside a part of a chart keeps the chart, also backwards. -/
theorem PartialFamily.IsMove.exists_symm_fn_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : PartialFamily P Y} (hΦ : Φ.IsMove) {S : Set φ.Basic}
    (hS : ∀ z, z.2 ∉ φ.map '' S → Φ.fn z = z.2) (p : P) (x : φ.Basic) :
    ∃ y : φ.Basic, Φ.symm.fn (p, φ.map x) = φ.map y ∧ Φ.fn (p, φ.map y) = φ.map x := by
  have hW : ∀ z : P × Y.carrier, z ∉ (univ : Set P) ×ˢ range φ.map → Φ.fn z = z.2 :=
    fun z hz => hS z fun ⟨w, _, hw⟩ => hz ⟨trivial, w, hw⟩
  have h2 : (p, Φ.fn (p, Φ.symm.fn (p, φ.map x))) ∈ (univ : Set P) ×ˢ range φ.map := by
    rw [hΦ.fn_symm_fn (p, φ.map x)]
    exact ⟨trivial, x, rfl⟩
  obtain ⟨y, hy⟩ := ((hΦ.mk_fn_mem_iff hW (p, Φ.symm.fn (p, φ.map x))).1 h2).2
  exact ⟨y, hy.symm, hy ▸ hΦ.fn_symm_fn (p, φ.map x)⟩

namespace LocusFrame

variable (F : LocusFrame φ E)

/-- A union of the maps of the small blocks of a system of patches. -/
structure IsUnion (σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin φ.dim)))
    (C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))) (μ a : ℝ) (K : Set E)
    (k₀ : ℕ) (Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y) (ν : ℝ) (k₁ : ℕ)
    (G : PartialFamily (ℝ × E) Y) : Prop where
  /-- The system. -/
  system : F.IsPatchSystem σ B C μ a K k₀ Ψ
  /-- All colours are treated. -/
  full : ∀ c, c ∈ C
  /-- The blocks used are patched. -/
  le_level : k₀ ≤ k₁
  /-- The parameters are compact. -/
  isCompact_params : IsCompact K
  /-- They are parameters of the isotopy. -/
  params_subset : K ⊆ F.params
  /-- The centres form a compact set. -/
  isCompact_centres : IsCompact B
  /-- They are in the box. -/
  centres_subset : B ⊆ F.base
  /-- The multiples are small. -/
  bound_le : a ≤ 3
  /-- The times are bounded by one. -/
  abs_le_one : ∀ z, |σ z| ≤ 1
  /-- The times are continuous. -/
  continuous_time : Continuous σ
  /-- The margin is positive. -/
  margin_pos : 0 < ν
  /-- The margin is small. -/
  margin_lt : ν < 1 / 8
  /-- The domain. -/
  source_eq : G.source = ⋃ b ∈ {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B},
    (Ioo (-a) a ×ˢ interior K) ×ˢ (φ.map '' (toBlock b '' band φ.dim ν))
  /-- The maps on the blocks. -/
  fn_eq : ∀ b : ℕ × (Fin φ.dim → ℤ), k₁ ≤ b.1 → centre b ∈ B → ∀ lam ∈ Ioo (-a) a,
    ∀ e ∈ interior K, ∀ x ∈ band φ.dim ν,
      G.fn ((lam, e), φ.map (toBlock b x)) = F.blockValue σ Ψ b (lam, e) x ∧
      ((lam * σ (e, centre b), e),
        φ.map (toBlock b (φ.read (Ψ b).fn (((lam, e), x.1), x.2)))) ∈ F.family.source
  /-- The values are off the cone-locus of the chart. -/
  target_subset : ∀ z ∈ G.target, ∃ w : φ.Basic, z.2 = φ.map w ∧ w.2 ≠ OpenCone.apex ∧
    z.1.1 ∈ Ioo (-a) a ∧ z.1.2 ∈ interior K

variable {F}

namespace IsUnion

variable {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y} {ν : ℝ} {k₁ : ℕ}
  {G : PartialFamily (ℝ × E) Y}

theorem mem_source (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G) {b : ℕ × (Fin φ.dim → ℤ)}
    (hb : k₁ ≤ b.1) (hbB : centre b ∈ B) {lam : ℝ} (hlam : lam ∈ Ioo (-a) a) {e : E}
    (he : e ∈ interior K) {x : φ.Basic} (hx : x ∈ band φ.dim ν) :
    ((lam, e), φ.map (toBlock b x)) ∈ G.source := by
  rw [h.source_eq]
  exact mem_biUnion (show b ∈ {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B} from ⟨hb, hbB⟩)
    ⟨⟨hlam, he⟩, _, ⟨x, hx, rfl⟩, rfl⟩

theorem exists_of_mem_source (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G)
    {z : (ℝ × E) × Y.carrier} (hz : z ∈ G.source) :
    z.1.1 ∈ Ioo (-a) a ∧ z.1.2 ∈ interior K ∧ ∃ (b : ℕ × (Fin φ.dim → ℤ)) (x : φ.Basic),
      k₁ ≤ b.1 ∧ centre b ∈ B ∧ x ∈ band φ.dim ν ∧ z.2 = φ.map (toBlock b x) := by
  rw [h.source_eq] at hz
  obtain ⟨b, ⟨hb, hbB⟩, ⟨h1, h2⟩, _, ⟨x, hx, rfl⟩, hz⟩ := mem_iUnion₂.1 hz
  exact ⟨h1, h2, b, x, hb, hbB, hx, hz.symm⟩

theorem time_mem (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G) {lam : ℝ} (hlam : lam ∈ Ioo (-a) a)
    (z : E × EuclideanSpace ℝ (Fin φ.dim)) : lam * σ z ∈ Icc (-3 : ℝ) 3 := by
  have h3 : |lam * σ z| ≤ 3 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hlam.1, h.bound_le], by linarith [hlam.2, h.bound_le]⟩)
      (h.abs_le_one z) (abs_nonneg _) (by norm_num)
  rw [mul_one, abs_le] at h3
  exact h3

/-- Near a point of the cone-locus the union is the isotopy at the time of the point after a
small displacement. -/
theorem eventually_fwd (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Ioo (-a) a) {e₀ : E} (he₀ : e₀ ∈ interior K)
    {q₀ : EuclideanSpace ℝ (Fin φ.dim)} (hq₀ : q₀ ∈ interior B) {W : Set (φ.Basic × φ.Basic)}
    (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∀ᶠ z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier in
        𝓝 (((lam₀, e₀), q₀), OpenCone.apex),
      ∀ (b : ℕ × (Fin φ.dim → ℤ)) (x : φ.Basic), x ∈ closedBand φ.dim 0 →
        toBlock b x = (z.1.2, z.2) → dyadic b.1 ≤ 2 * OpenCone.radius z.2 →
        ‖centre b - z.1.2‖ ≤ dyadic b.1 * width φ.dim →
        φ.prodMap (ℝ × E) z ∈ G.source ∧ ∃ x', (x, x') ∈ W ∧
          ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map (toBlock b x')) ∈ F.family.source ∧
          G.fn (φ.prodMap (ℝ × E) z) =
            F.family.fn ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map (toBlock b x')) := by
  have := Y.str.compactSpace_link F.mem_charts
  obtain ⟨W₁, hW₁, hW₁W⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) 0) hW
  obtain ⟨V, hV, hVband⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) 0) (isOpen_band (1 / 8))
    (closedBand_subset_band (by norm_num))
  obtain ⟨δ, hδ, hclose⟩ := F.exists_eventually_close h.isCompact_params h.params_subset
    h.isCompact_centres h.centres_subset
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hW₁
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ((h.system.small _ (inter_mem hV hW₁)).and
    (tendsto_dyadic.eventually hclose))
  have hσ : ∀ᶠ y : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × EuclideanSpace ℝ (Fin φ.dim) in
      𝓝 (((lam₀, e₀), q₀), q₀),
        |y.1.1.1 * σ (y.1.1.2, y.2) - y.1.1.1 * σ (y.1.1.2, y.1.2)| < δ := by
    have hc := h.continuous_time
    refine (Continuous.tendsto' (f := fun y : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
      EuclideanSpace ℝ (Fin φ.dim) =>
        |y.1.1.1 * σ (y.1.1.2, y.2) - y.1.1.1 * σ (y.1.1.2, y.1.2)|) (by fun_prop) _ 0
          (by simp)).eventually (eventually_lt_nhds hδ)
  obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1 hσ
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN' (mem_interior_iff_mem_nhds.1 hq₀))
  have hu : Tendsto (fun z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier =>
      (z.1.2, z.2)) (𝓝 (((lam₀, e₀), q₀), OpenCone.apex)) (𝓝 (q₀, OpenCone.apex)) :=
    (continuous_fst.snd.prodMk continuous_snd).tendsto' _ _ rfl
  filter_upwards [hu.eventually (eventually_block_small q₀ (max k₁ k₂) hη),
    (continuous_fst.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      ((lam₀, e₀), q₀) rfl).eventually hN,
    (continuous_fst.fst.fst.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      lam₀ rfl).eventually (isOpen_Ioo.mem_nhds hlam₀),
    (continuous_fst.fst.snd.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      e₀ rfl).eventually (isOpen_interior.mem_nhds he₀)] with z hz hzN hlam he b x hx hxz hs hc
  obtain ⟨⟨⟨lam, e⟩, q'⟩, c⟩ := z
  obtain ⟨hk, hcen, -⟩ := hz b hs hc
  obtain ⟨hsmall, hclose⟩ := hk₂ b.1 (le_of_max_le_right hk)
  have hcB : centre b ∈ B ∧ centre b ∈ N' := by
    have := hηN (mem_ball_iff_norm.2 hcen)
    exact ⟨this.2, this.1⟩
  have hxν : x ∈ band φ.dim ν := closedBand_subset_band h.margin_pos hx
  obtain ⟨hfn, -⟩ := h.fn_eq b (le_of_max_le_left hk) hcB.1 lam hlam e he x hxν
  set x₁ := φ.read (Ψ b).fn (((lam, e), x.1), x.2)
  obtain ⟨hxV, hxW₁⟩ := hsmall b.2 (lam, e) x
  obtain ⟨-, w, x', hw, hwt, hx', hxW⟩ := hclose (dyadic_pos _) e (interior_subset he) _ hcB.1 x₁
    (band_subset_closedBand _ (hVband x hx x₁ hxV)) _ (h.time_mem hlam (e, q')) _
    (h.time_mem hlam (e, centre b))
    (hNN (show (((lam, e), q'), centre b) ∈ N ×ˢ N' from ⟨hzN, hcB.2⟩)).le
  have hsrc := h.mem_source (le_of_max_le_left hk) hcB.1 hlam he hxν
  rw [hxz] at hsrc hfn
  refine ⟨hsrc, x', hW₁W x hx x₁ x' hxW₁ hxW, ?_, ?_⟩
  · have h1 := F.family.mk_symm_fn_mem_source hwt
    rwa [hx'] at h1
  · have h1 := F.family.fn_symm_fn hwt
    rw [hx'] at h1
    exact (hfn.trans hw).trans h1.symm

/-- Near a point of the cone-locus every point is a value of the union, at a small displacement
from the value of the inverse isotopy at the time of the point. -/
theorem eventually_bwd (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Ioo (-a) a) {e₀ : E} (he₀ : e₀ ∈ interior K)
    {q₀ : EuclideanSpace ℝ (Fin φ.dim)} (hq₀ : q₀ ∈ interior B) {W : Set (φ.Basic × φ.Basic)}
    (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∀ᶠ z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier in
        𝓝 (((lam₀, e₀), q₀), OpenCone.apex),
      ∀ (b : ℕ × (Fin φ.dim → ℤ)) (x : φ.Basic) (u : φ.Basic), x ∈ closedBand φ.dim 0 →
        ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map u) ∈ F.family.source →
        F.family.fn ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map u) = φ.map (z.1.2, z.2) →
        toBlock b x = u → dyadic b.1 ≤ 2 * OpenCone.radius u.2 →
        ‖centre b - u.1‖ ≤ dyadic b.1 * width φ.dim →
        φ.prodMap (ℝ × E) z ∈ G.target ∧ ∃ x₁, (x, x₁) ∈ W ∧
          G.symm.fn (φ.prodMap (ℝ × E) z) = φ.map (toBlock b x₁) := by
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  obtain ⟨V, hV, hVband⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) 0) (isOpen_band ν)
    (closedBand_subset_band h.margin_pos)
  obtain ⟨W₁, hW₁, hW₁W⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) 0) (inter_mem hW hV)
  obtain ⟨δ, hδ, hclose⟩ := F.exists_eventually_close h.isCompact_params h.params_subset
    h.isCompact_centres h.centres_subset
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hW₁
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ((h.system.small _ (swap_mem_nhdsSet_diagonal hW₁)).and
    (tendsto_dyadic.eventually hclose))
  have hσ : ∀ᶠ y : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × EuclideanSpace ℝ (Fin φ.dim) in
      𝓝 (((lam₀, e₀), q₀), q₀),
        |y.1.1.1 * σ (y.1.1.2, y.1.2) - y.1.1.1 * σ (y.1.1.2, y.2)| < δ := by
    have hc := h.continuous_time
    refine (Continuous.tendsto' (f := fun y : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) ×
      EuclideanSpace ℝ (Fin φ.dim) =>
        |y.1.1.1 * σ (y.1.1.2, y.1.2) - y.1.1.1 * σ (y.1.1.2, y.2)|) (by fun_prop) _ 0
          (by simp)).eventually (eventually_lt_nhds hδ)
  obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1 hσ
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN' (mem_interior_iff_mem_nhds.1 hq₀))
  -- the inverse images are near the point
  have hu : ∀ᶠ z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier in
      𝓝 (((lam₀, e₀), q₀), OpenCone.apex), ∀ u : φ.Basic,
        ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map u) ∈ F.family.source →
        F.family.fn ((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), φ.map u) = φ.map (z.1.2, z.2) →
        ∀ b : ℕ × (Fin φ.dim → ℤ), dyadic b.1 ≤ 2 * OpenCone.radius u.2 →
          ‖centre b - u.1‖ ≤ dyadic b.1 * width φ.dim →
            max k₁ k₂ ≤ b.1 ∧ ‖centre b - q₀‖ < η := by
    have hτ := h.time_mem hlam₀ (e₀, q₀)
    have hτ' : lam₀ * σ (e₀, q₀) ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hm := F.mem_dom_apex hτ' (h.params_subset (interior_subset he₀))
      (h.centres_subset (interior_subset hq₀))
    have hc := h.continuous_time
    have hp : Tendsto (fun z : ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier =>
        (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2))
        (𝓝 (((lam₀, e₀), q₀), OpenCone.apex))
        (𝓝 (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.apex)) :=
      (by fun_prop : Continuous _).tendsto' _ _ rfl
    have hg : Tendsto (φ.read F.family.symm.fn)
        (𝓝 (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.apex)) (𝓝 (q₀, OpenCone.apex)) := by
      have h1 := F.symm.smoothOn_read.continuousOn.continuousAt (F.symm.isOpen_dom.mem_nhds hm)
      rwa [ContinuousAt, BasicChart.read_eq F.mem_charts (f := F.symm.family.fn)
        (x := (((lam₀ * σ (e₀, q₀), e₀), q₀), OpenCone.apex))
        (y := (q₀, OpenCone.apex)) (F.symm.fix_locus _ hτ' e₀
          (h.params_subset (interior_subset he₀)) q₀
          (h.centres_subset (interior_subset hq₀)))] at h1
    filter_upwards [(hg.comp hp).eventually (eventually_block_small q₀ (max k₁ k₂) hη),
      hp.eventually (F.isOpen_dom.mem_nhds hm)] with z hz hzd u hus huz b hb hb'
    have hread : φ.read F.family.symm.fn
        (((z.1.1.1 * σ (z.1.1.2, z.1.2), z.1.1.2), z.1.2), z.2) = u := by
      refine BasicChart.read_eq F.mem_charts ?_
      show F.family.symm.fn ((_, _), φ.map (z.1.2, z.2)) = _
      rw [← huz]
      exact F.family.symm_fn_fn hus
    rw [← hread] at hb hb'
    exact ⟨(hz b hb hb').1, (hz b hb hb').2.1⟩
  filter_upwards [hu,
    (continuous_fst.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      ((lam₀, e₀), q₀) rfl).eventually hN,
    (continuous_fst.fst.fst.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      lam₀ rfl).eventually (isOpen_Ioo.mem_nhds hlam₀),
    (continuous_fst.fst.snd.tendsto' (((lam₀, e₀), q₀), (OpenCone.apex : OpenCone φ.link.carrier))
      e₀ rfl).eventually (isOpen_interior.mem_nhds he₀)]
    with z hz hzN hlam he b x u hx hus huz hxu hs hc
  obtain ⟨⟨⟨lam, e⟩, q'⟩, c⟩ := z
  obtain ⟨hk, hcen⟩ := hz u hus huz b hs hc
  obtain ⟨hsmall, hclose⟩ := hk₂ b.1 (le_of_max_le_right hk)
  have hcB : centre b ∈ B ∧ centre b ∈ N' := by
    have := hηN (mem_ball_iff_norm.2 hcen)
    exact ⟨this.2, this.1⟩
  obtain ⟨-, w, x'', hw, hwt, hx'', hxW⟩ := hclose (dyadic_pos _) e (interior_subset he) _ hcB.1 x
    (band_subset_closedBand _ (closedBand_subset_band (by norm_num) hx)) _
    (h.time_mem hlam (e, centre b)) _ (h.time_mem hlam (e, q'))
    (hNN (show (((lam, e), q'), centre b) ∈ N ×ˢ N' from ⟨hzN, hcB.2⟩)).le
  rw [← hxu] at huz
  have hwz : φ.map w = φ.map (q', c) := hw.symm.trans huz
  obtain ⟨x₁, -, hx₁⟩ := (h.system.isMove b).exists_symm_fn_eq (h.system.support b) (lam, e) x''
  have hread : φ.read (Ψ b).fn (((lam, e), x₁.1), x₁.2) = x'' :=
    hinjφ ((h.system.map_read_eq b (lam, e) x₁).trans hx₁)
  have hx₁W : (x'', x₁) ∈ W₁ := hread ▸ hsmall b.2 (lam, e) x₁
  obtain ⟨hxx₁W, hxx₁V⟩ := hW₁W x hx x'' x₁ hxW hx₁W
  have hx₁ν : x₁ ∈ band φ.dim ν := hVband x hx x₁ hxx₁V
  obtain ⟨hfn, -⟩ := h.fn_eq b (le_of_max_le_left hk) hcB.1 lam hlam e he x₁ hx₁ν
  have hsrc := h.mem_source (le_of_max_le_left hk) hcB.1 hlam he hx₁ν
  rw [blockValue, hread] at hfn
  have h1 := F.family.fn_symm_fn hwt
  rw [hx''] at h1
  have hval : G.fn ((lam, e), φ.map (toBlock b x₁)) = φ.map (q', c) := (hfn.trans h1).trans hwz
  refine ⟨?_, x₁, hxx₁W, ?_⟩
  · show ((lam, e), φ.map (q', c)) ∈ G.target
    rw [← hval]
    exact G.mk_fn_mem_target hsrc
  · show G.symm.fn ((lam, e), φ.map (q', c)) = _
    rw [← hval]
    exact G.symm_fn_fn hsrc

/-- Near a point of the cone-locus the union is, over the parameters at which the isotopy is
still, the isotopy at the time of the point. -/
theorem eventually_eq_of_stillOn (h : F.IsUnion σ B C μ a K k₀ Ψ ν k₁ G) {e₀ : E}
    (he₀ : e₀ ∈ interior K) {q₀ : EuclideanSpace ℝ (Fin φ.dim)} (hq₀ : q₀ ∈ interior B) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ z : E × φ.Basic in 𝓝 (e₀, (q₀, OpenCone.apex)), z.2.2 ≠ OpenCone.apex →
      F.StillOn σ z.1 q₀ ρ → ∀ lam ∈ Ioo (-a) a, ((lam, z.1), φ.map z.2) ∈ G.source ∧
        G.fn ((lam, z.1), φ.map z.2) =
          F.family.fn ((lam * σ (z.1, z.2.1), z.1), φ.map z.2) := by
  have := Y.str.compactSpace_link F.mem_charts
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Metric.closedBall_mem_nhds q₀ (half_pos hρ)) (mem_interior_iff_mem_nhds.1 hq₀))
  have hρN : 0 < stillRadius φ.dim C.card :=
    lt_of_lt_of_le (by positivity) (le_stillRadius φ.dim C.card)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (((NNReal.continuous_coe.tendsto 0).comp
    tendsto_dyadic).eventually (eventually_lt_nhds (show ((0 : ℝ≥0) : ℝ) <
      ρ / (2 * stillRadius φ.dim C.card) by rw [NNReal.coe_zero]; positivity)))
  have hr : Tendsto (fun z : E × φ.Basic => (OpenCone.radius z.2.2 : ℝ))
      (𝓝 (e₀, (q₀, OpenCone.apex))) (𝓝 0) :=
    (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd.snd)).tendsto'
      _ _ (by simp)
  filter_upwards [(continuous_snd.tendsto' (e₀, ((q₀, OpenCone.apex) : φ.Basic))
      (q₀, OpenCone.apex) rfl).eventually (eventually_block_small q₀ (max k₁ k₂) hη),
    (continuous_fst.tendsto' (e₀, ((q₀, OpenCone.apex) : φ.Basic)) e₀ rfl).eventually
      (isOpen_interior.mem_nhds he₀),
    hr.eventually (eventually_lt_nhds (lt_min hρ one_pos))] with z hz he hzr hz0 he₁ lam hlam
  obtain ⟨e, u⟩ := z
  obtain ⟨b, x, hx, hxu, hs, hc⟩ := exists_toBlock_eq u hz0
    (by exact_mod_cast (hzr.trans_le (min_le_right _ _)).le)
  obtain ⟨hk, hcen, hu⟩ := hz b hs hc
  have hcB := hηN (mem_ball_iff_norm.2 hcen)
  have huball := hηN (mem_ball_iff_norm.2 hu)
  have hxν : x ∈ band φ.dim ν := closedBand_subset_band h.margin_pos hx
  obtain ⟨hfn, -⟩ := h.fn_eq b (le_of_max_le_left hk) hcB.2 lam hlam e he x hxν
  have hst : F.StillOn σ e (centre b) (dyadic b.1 * stillRadius φ.dim C.card) := by
    refine he₁.mono ?_
    have h1 := hk₂ b.1 (le_of_max_le_right hk)
    simp only [Function.comp_apply] at h1
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 := mem_closedBall_iff_norm.1 hcB.1
    linarith
  have hid := h.system.still b (h.full _) (h.le_level.trans (le_of_max_le_left hk)) hcB.2 e
    (interior_subset he) hst lam (Ioo_subset_Icc_self hlam)
  have hsrc := h.mem_source (le_of_max_le_left hk) hcB.2 hlam he hxν
  rw [hxu] at hsrc hfn
  refine ⟨hsrc, hfn.trans ?_⟩
  rw [blockValue, h.system.read_eq_self (hid _), hxu]
  refine he₁ _ (Metric.closedBall_subset_closedBall (by linarith) hcB.1) _
    (Metric.closedBall_subset_closedBall (by linarith) huball.1) u ?_ ?_ lam
    ⟨by linarith [hlam.1, h.bound_le], by linarith [hlam.2, h.bound_le]⟩
  · exact (mem_closedBall_iff_norm.1 huball.1).trans (by linarith)
  · exact (hzr.trans_le (min_le_left _ _)).le

end IsUnion

end LocusFrame

end Topology
