/-
The maps of all blocks, glued.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.FrameClose
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.PatchGlue

/-!
# The maps of all blocks, glued

The maps of the small blocks of a system of patches for all colours agree on overlaps and do not
bring different points together: equal values force the blocks to meet.  So they glue to an
isotopy off the cone-locus.

## Main results

* `Topology.LocusFrame.IsPatchSystem.exists_union`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical PartialFamily

namespace LocusFrame

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : LocusFrame φ E}
  {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y}

namespace IsPatchSystem

/-- **The maps of all small blocks glue** to an isotopy off the cone-locus. -/
theorem exists_union (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) (hC : ∀ c, c ∈ C) (ha : a ≤ 3)
    (hK : IsCompact K) (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1)
    (hμ : μ < 1 / 8) {ν : ℝ} (hν : ν < μ) :
    ∃ k₁, k₀ ≤ k₁ ∧ ∃ G : PartialFamily (ℝ × E) Y,
      (G.source = ⋃ b ∈ {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B},
        (Ioo (-a) a ×ˢ interior K) ×ˢ (φ.map '' (toBlock b '' band φ.dim ν))) ∧
      (∀ b : ℕ × (Fin φ.dim → ℤ), k₁ ≤ b.1 → centre b ∈ B → ∀ lam ∈ Ioo (-a) a,
        ∀ e ∈ interior K, ∀ x ∈ band φ.dim ν,
          G.fn ((lam, e), φ.map (toBlock b x)) = F.blockValue σ Ψ b (lam, e) x ∧
          ((lam * σ (e, centre b), e),
            φ.map (toBlock b (φ.read (Ψ b).fn (((lam, e), x.1), x.2)))) ∈ F.family.source) ∧
      ∀ z ∈ G.target, ∃ w : φ.Basic, z.2 = φ.map w ∧ w.2 ≠ OpenCone.apex ∧
        z.1.1 ∈ Ioo (-a) a ∧ z.1.2 ∈ interior K := by
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  have hband8 : ∀ {x : φ.Basic}, x ∈ band φ.dim (1 / 8) → x ∈ closedBand φ.dim (1 / 8) :=
    fun hx => band_subset_closedBand _ hx
  have hν8 : ν < 1 / 8 := hν.trans hμ
  -- closeness which keeps the margins
  obtain ⟨V₀, hV₀, hV₀μ⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) ν) (isOpen_band μ)
    (closedBand_subset_band hν)
  obtain ⟨V₁, hV₁, hV₁₀⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) ν) hV₀
  obtain ⟨V₂, hV₂, hV₂₁⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) ν) hV₁
  have hnm : {w : φ.Basic × φ.Basic | ∀ t ∈ neighbours φ.dim,
      (neighbourMap t w.2, neighbourMap t w.1) ∈ V₁} ∈ 𝓝ˢ (diagonal φ.Basic) :=
    (Finset.eventually_all _).2 fun t _ =>
      ((((continuous_affine _ _).comp continuous_snd).prodMk
        ((continuous_affine _ _).comp continuous_fst) : Continuous fun w : φ.Basic × φ.Basic =>
          (neighbourMap t w.2, neighbourMap t w.1))).tendsto_nhdsSet
        (fun w hw => congrArg (neighbourMap t) (hw : w.1 = w.2).symm) hV₁
  obtain ⟨V₄, hV₄, hV₄band⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) μ) (isOpen_band (1 / 8))
    (closedBand_subset_band hμ)
  obtain ⟨δ, hδ, hclose⟩ := F.exists_eventually_close hK hKU hB hBF
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hV₂
  obtain ⟨ε, hε, huc⟩ := Metric.uniformContinuous_iff.1
    (hσs.uniformContinuous_of_continuous hσ.continuous) (δ / 4) (by positivity)
  obtain ⟨γ, hγ, hγB⟩ := hB.exists_thickening_subset_open F.isOpen_base hBF
  have hηpos : 0 < min (min (ε / 2) γ) (F.height : ℝ) :=
    lt_min (lt_min (half_pos hε) hγ) (NNReal.coe_pos.2 F.height_pos)
  obtain ⟨V₅, hV₅, hV₅band⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) ν) (isOpen_band (1 / 8))
    (closedBand_subset_band hν8)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    ((h.small _ (inter_mem (inter_mem (inter_mem hV₂ hnm) hV₄) hV₅)).and
      ((tendsto_dyadic.eventually hclose).and
        ((tendsto_dyadic.eventually (F.eventually_map_near hK hKU hB hBF
          (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hηpos)).and
        (eventually_ge_atTop k₀))))
  have hk₀ : k₀ ≤ k₁ := (hk₁ k₁ le_rfl).2.2.2
  have hI : ∀ lam ∈ Ioo (-a) a, ∀ z, lam * σ z ∈ Icc (-3 : ℝ) 3 := fun lam hlam z => by
    have h3 : |lam * σ z| ≤ 3 * 1 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩) (hσ1 z)
        (abs_nonneg _) (by norm_num)
    rw [mul_one, abs_le] at h3
    exact h3
  -- what is known about one block
  have hsrc : ∀ b : ℕ × (Fin φ.dim → ℤ), k₁ ≤ b.1 → centre b ∈ B → ∀ lam ∈ Ioo (-a) a,
      ∀ e ∈ interior K, ∀ x ∈ closedBand φ.dim μ,
        ((lam * σ (e, centre b), e),
          φ.map (toBlock b (φ.read (Ψ b).fn (((lam, e), x.1), x.2)))) ∈ F.family.source ∧
        ∃ w, F.blockValue σ Ψ b (lam, e) x = φ.map w ∧
          ‖w.1 - centre b‖ < min (min (ε / 2) γ) (F.height : ℝ) ∧
          (OpenCone.radius w.2 : ℝ) < F.height ∧ w.2 ≠ OpenCone.apex := by
    intro b hb hbB lam hlam e he x hx
    obtain ⟨hsm, -, hnear, -⟩ := hk₁ b.1 hb
    have hx' : φ.read (Ψ b).fn (((lam, e), x.1), x.2) ∈ band φ.dim (1 / 8) :=
      hV₄band x hx _ (hsm b.2 (lam, e) x).1.2
    obtain ⟨hs, w, hw, hw1, hw2⟩ := hnear e (interior_subset he) _ hbB _ (hband8 hx') _
      (hI lam hlam (e, centre b))
    refine ⟨hs, w, hw, hw1, hw2.trans_le (min_le_right _ _), fun h0 => ?_⟩
    have hwbase : w.1 ∈ F.base := hγB (Metric.mem_thickening_iff.2 ⟨centre b, hbB, by
      rw [dist_eq_norm]
      exact hw1.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
    have hτ := hI lam hlam (e, centre b)
    have hτ' : lam * σ (e, centre b) ∈ Ioo (-4 : ℝ) 4 :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hfix := F.fix_locus _ hτ' e (hKU (interior_subset he)) w.1 hwbase
    rw [show φ.map w = φ.map (w.1, OpenCone.apex) from congrArg φ.map (Prod.ext rfl h0)] at hw
    have h1 := F.family.eq_of_fn_eq hs
      (F.mapsTo_range _ hτ' e (hKU (interior_subset he)) (w.1, OpenCone.apex) hwbase
        (by rw [OpenCone.radius_apex]; exact F.height_pos)).1 (hw.trans hfix.symm)
    have h2 := congrArg Prod.snd (hinjφ h1)
    simp only [affine] at h2
    refine snd_ne_apex_of_mem_closedBand (show (1 / 8 : ℝ) < 1 / 2 by norm_num) (hband8 hx') ?_
    rw [← OpenCone.radius_eq_zero_iff] at h2 ⊢
    rw [OpenCone.radius_scale] at h2
    exact (mul_eq_zero.1 h2).resolve_left (dyadic_ne_zero _)
  -- the pieces
  choose S hS hS' hSfn hSsymm using fun b : {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B} =>
    exists_affineFamily (ℝ × E) F.mem_charts (dyadic_ne_zero b.1.1) (centre b.1)
  let P : {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B} → PartialFamily (ℝ × E) Y := fun b =>
    (((S b).symm.trans (Ψ b)).trans (S b)).trans
      (F.family.pullback _ (contDiff_centreTime hσ (centre b.1)))
  let O : {b : ℕ × (Fin φ.dim → ℤ) | k₁ ≤ b.1 ∧ centre b ∈ B} → Set ((ℝ × E) × Y.carrier) :=
    fun b => (Ioo (-a) a ×ˢ interior K) ×ˢ (φ.map '' (toBlock b.1 '' band φ.dim ν))
  have hP : ∀ b, ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K, ∀ x ∈ band φ.dim ν,
      ((lam, e), φ.map (toBlock b.1 x)) ∈ (P b).source ∧
        (P b).fn ((lam, e), φ.map (toBlock b.1 x)) = F.blockValue σ Ψ b (lam, e) x := by
    intro b lam hlam e he x hx
    obtain ⟨h1, -⟩ := hsrc b b.2.1 b.2.2 lam hlam e he x
      (band_subset_closedBand _ (band_mono hν.le hx))
    have hrange : ∀ z : φ.Basic,
        ((lam, e), φ.map z) ∈ (univ : Set (ℝ × E)) ×ˢ range φ.map := fun z => ⟨trivial, z, rfl⟩
    have e1 : ((lam, e), φ.map (toBlock b.1 x)) ∈ (S b).symm.source ∧
        (S b).symm.fn ((lam, e), φ.map (toBlock b.1 x)) = φ.map x :=
      ⟨show _ ∈ (S b).target from hS' b ▸ hrange _, (hSsymm b _ _).trans
        (congrArg φ.map (affineInv_affine (dyadic_ne_zero _) _ x))⟩
    exact trans_eq_of_eq (trans_eq_of_eq (trans_eq_of_eq e1 (H := Ψ b.1)
      ⟨(h.isMove _).mem_source _, (h.map_read_eq b.1 (lam, e) x).symm⟩) (H := S b)
      ⟨hS b ▸ hrange _, hSfn b _ _⟩)
      (H := F.family.pullback _ (contDiff_centreTime hσ (centre b.1))) ⟨h1, rfl⟩
  have hmem : ∀ b p z, (p, z) ∈ O b → ∃ x ∈ band φ.dim ν, z = φ.map (toBlock b.1 x) ∧
      p.1 ∈ Ioo (-a) a ∧ p.2 ∈ interior K := by
    rintro b p z ⟨⟨h1, h2⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl, h1, h2⟩
  obtain ⟨G, hGs, hGt, hG⟩ := exists_glue P O
    (fun b => (isOpen_Ioo.prod isOpen_interior).prod
      ((Y.str.isOpenEmbedding_map F.mem_charts).isOpenMap _ (by
        rw [toBlock, Set.image_eq_preimage_of_inverse (g := affineInv (dyadic b.1.1) (centre b.1))
          (fun x => affineInv_affine (dyadic_ne_zero _) _ x)
          (fun x => affine_affineInv (dyadic_ne_zero _) _ x)]
        exact (isOpen_band ν).preimage (continuous_affineInv _ _))))
    (fun b z hz => by
      obtain ⟨⟨lam, e⟩, z⟩ := z
      obtain ⟨x, hx, rfl, hlam, he⟩ := hmem b _ _ hz
      exact (hP b lam hlam e he x hx).1)
    (fun b b' z hz => by
      obtain ⟨⟨lam, e⟩, z⟩ := z
      obtain ⟨x, hx, rfl, hlam, he⟩ := hmem b _ _ hz.1
      obtain ⟨x', hx', hxx, -, -⟩ := hmem b' _ _ hz.2
      rw [(hP b lam hlam e he x hx).2, hxx, (hP b' lam hlam e he x' hx').2]
      exact h.agree b b' (hC _) (hC _) (hk₀.trans b.2.1) (hk₀.trans b'.2.1) b.2.2 b'.2.2 lam
        (Ioo_subset_Icc_self hlam) e (interior_subset he) x
        (band_subset_closedBand _ (band_mono hν.le hx)) x'
        (band_subset_closedBand _ (band_mono hν.le hx')) (hinjφ hxx))
    (fun b b' p z z' hz hz' heq => by
      obtain ⟨lam, e⟩ := p
      obtain ⟨x₁, hx₁, rfl, hlam, he⟩ := hmem b _ _ hz
      obtain ⟨x₂, hx₂, rfl, -, -⟩ := hmem b' _ _ hz'
      rw [(hP b lam hlam e he x₁ hx₁).2, (hP b' lam hlam e he x₂ hx₂).2] at heq
      have hx₁μ : x₁ ∈ closedBand φ.dim μ := band_subset_closedBand _ (band_mono hν.le hx₁)
      have hx₂μ : x₂ ∈ closedBand φ.dim μ := band_subset_closedBand _ (band_mono hν.le hx₂)
      obtain ⟨hs₁, w₁, hw₁, hn₁, -⟩ := hsrc b b.2.1 b.2.2 lam hlam e he x₁ hx₁μ
      obtain ⟨hs₂, w₂, hw₂, hn₂, -⟩ := hsrc b' b'.2.1 b'.2.2 lam hlam e he x₂ hx₂μ
      obtain rfl : w₁ = w₂ := hinjφ (hw₁.symm.trans (heq.trans hw₂))
      obtain ⟨⟨⟨h12, -⟩, -⟩, h15⟩ := (hk₁ b.1.1 b.2.1).1 b.1.2 (lam, e) x₁
      obtain ⟨⟨⟨-, h2n⟩, -⟩, h25⟩ := (hk₁ b'.1.1 b'.2.1).1 b'.1.2 (lam, e) x₂
      set x₁' := φ.read (Ψ b.1).fn (((lam, e), x₁.1), x₁.2)
      set x₂' := φ.read (Ψ b'.1).fn (((lam, e), x₂.1), x₂.2)
      have hx₁' : x₁' ∈ band φ.dim (1 / 8) :=
        hV₅band x₁ (band_subset_closedBand _ hx₁) x₁' h15
      have hx₂' : x₂' ∈ band φ.dim (1 / 8) :=
        hV₅band x₂ (band_subset_closedBand _ hx₂) x₂' h25
      have hdiff : |lam * σ (e, centre b.1) - lam * σ (e, centre b'.1)| ≤ δ := by
        have hd : dist (e, centre b.1) (e, centre b'.1) < ε := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
          have h1 := norm_sub_le_norm_sub_add_norm_sub (centre b.1) w₁.1 (centre b'.1)
          rw [norm_sub_rev (centre b.1) w₁.1] at h1
          linarith [min_le_left (min (ε / 2) γ) (F.height : ℝ), min_le_left (ε / 2) γ]
        have h4 := huc hd
        rw [Real.dist_eq] at h4
        rw [← mul_sub, abs_mul]
        calc |lam| * |σ (e, centre b.1) - σ (e, centre b'.1)| ≤ 3 * (δ / 4) :=
              mul_le_mul (abs_le.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩) h4.le
                (abs_nonneg _) (by norm_num)
          _ ≤ δ := by linarith
      obtain ⟨-, w, x'', hw, -, hx'', hxV⟩ := (hk₁ b.1.1 b.2.1).2.1 (dyadic_pos _) e
        (interior_subset he) _ b.2.2 x₁' (hband8 hx₁') _ (hI lam hlam (e, centre b'.1)) _
        (hI lam hlam (e, centre b.1)) hdiff
      have hval : F.blockValue σ Ψ b.1 (lam, e) x₁ = φ.map w := hw
      have hback := F.family.symm_fn_fn hs₂
      rw [show F.family.fn ((lam * σ (e, centre b'.1), e), φ.map (toBlock b'.1 x₂')) = φ.map w from
        (heq.symm.trans hval), hx''] at hback
      have hmeet : toBlock b.1 x'' = toBlock b'.1 x₂' := hinjφ hback
      have h1'' : (x₁, x'') ∈ V₁ :=
        hV₂₁ x₁ (band_subset_closedBand _ hx₁) _ _ h12 hxV
      have hx''8 : x'' ∈ closedBand φ.dim (1 / 8) :=
        hband8 (band_mono hμ.le (hV₀μ x₁ (band_subset_closedBand _ hx₁) x''
          (hV₁₀ x₁ (band_subset_closedBand _ hx₁) x'' x'' h1'' (subset_of_mem_nhdsSet hV₁ rfl))))
      obtain ⟨t, ht, hmap, -⟩ := exists_neighbour hx''8 (hband8 hx₂') hmeet
      have hx''t : neighbourMap t x₂' = x'' :=
        toBlock_injective _ ((hmap x₂').trans hmeet.symm)
      have hy : neighbourMap t x₂ ∈ closedBand φ.dim μ := by
        have h2 := h2n t ht
        rw [hx''t] at h2
        exact band_subset_closedBand _ (hV₀μ x₁ (band_subset_closedBand _ hx₁) _
          (hV₁₀ x₁ (band_subset_closedBand _ hx₁) _ _ h1'' h2))
      have hag := h.agree b.1 b'.1 (hC _) (hC _) (hk₀.trans b.2.1) (hk₀.trans b'.2.1) b.2.2 b'.2.2
        lam (Ioo_subset_Icc_self hlam) e (interior_subset he) _ hy x₂ hx₂μ (hmap x₂)
      obtain ⟨hs₃, -⟩ := hsrc b b.2.1 b.2.2 lam hlam e he _ hy
      have h5 := F.family.eq_of_fn_eq hs₁ hs₃ (heq.trans hag.symm)
      rw [h.read_injective (toBlock_injective _ (hinjφ h5)), hmap])
  refine ⟨k₁, hk₀, G, ?_, fun b hb hbB lam hlam e he x hx => ⟨?_, (hsrc b hb hbB lam hlam e he x
    (band_subset_closedBand _ (band_mono hν.le hx))).1⟩, ?_⟩
  · rw [hGs]
    exact iUnion_subtype _ _
  · exact (hG ⟨b, hb, hbB⟩ ⟨⟨hlam, he⟩, _, ⟨x, hx, rfl⟩, rfl⟩).trans
      (hP ⟨b, hb, hbB⟩ lam hlam e he x hx).2
  · intro z hz
    rw [hGt] at hz
    obtain ⟨b, ⟨⟨lam, e⟩, y⟩, hy, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨x, hx, rfl, hlam, he⟩ := hmem b _ _ hy
    obtain ⟨-, w, hw, -, -, hw0⟩ := hsrc b b.2.1 b.2.2 lam hlam e he x
      (band_subset_closedBand _ (band_mono hν.le hx))
    exact ⟨w, (hP b lam hlam e he x hx).2.trans hw, hw0, hlam, he⟩

end IsPatchSystem

end LocusFrame

end Topology
