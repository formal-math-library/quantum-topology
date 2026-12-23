import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence

/-!
# Families of functions given on the two collars

Functions of a parameter and a point on each collar which vanish from some height on extend by
zero to a smooth family on the bordism; and a collar coordinate is squeezed towards the boundary
near it, being kept further in.

## Main definitions

* `Canon.Bordism.endsExtend`: functions on the collars extended by zero.
* `Canon.Bordism.collarSqueeze`: the point of a collar with its coordinate scaled near the boundary.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N Z : ClosedManifold d} (W : UnorientedBordism M N)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Functions on the two collars, extended by zero. -/
def endsExtend (f : M.Collar → G) (g : N.Collar → G) (w : W.carrier) : G :=
  extend W.inCollar f 0 w + extend W.outCollar g 0 w

variable {W} {f : M.Collar → G} {g : N.Collar → G}

omit [NormedSpace ℝ G] in
/-- On the incoming collar the extension is the function given there. -/
@[simp]
theorem endsExtend_inCollar (p : M.Collar) : endsExtend W f g (W.inCollar p) = f p := by
  rw [endsExtend, W.isOpenEmbedding_inCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩]
  simp

omit [NormedSpace ℝ G] in
/-- On the outgoing collar the extension is the function given there. -/
@[simp]
theorem endsExtend_outCollar (p : N.Collar) : endsExtend W f g (W.outCollar p) = g p := by
  rw [endsExtend, W.isOpenEmbedding_outCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨q, hq⟩ ⟨p, rfl⟩]
  simp

omit [NormedSpace ℝ G] in
/-- Off both collars the extension vanishes. -/
theorem endsExtend_of_notMem {w : W.carrier} (hi : w ∉ range W.inCollar)
    (ho : w ∉ range W.outCollar) : endsExtend W f g w = 0 := by
  rw [endsExtend, extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hi ⟨q, hq⟩,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ ho ⟨q, hq⟩]
  simp

/-- Below any height a collar is compact. -/
theorem isCompact_collar_le (r : ℝ) : IsCompact {p : Z.Collar | halfLineCoord p.2 ≤ r} := by
  refine (isCompact_univ.prod (isCompact_Icc.image continuous_halfLineMk)).of_isClosed_subset
    (isClosed_Iic.preimage (continuous_halfLineCoord.comp continuous_snd)) fun p hp ↦
      ⟨trivial, halfLineCoord p.2, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩

/-- A family of functions on a collar vanishing from a height on extends smoothly by zero. -/
theorem contMDiff_extend_family {c : Z.Collar → W.carrier} (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) {h : ℝ → Z.Collar → G}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞ fun q : ℝ × Z.Collar ↦ h q.1 q.2)
    {r : ℝ} (hsupp : ∀ t p, r ≤ halfLineCoord p.2 → h t p = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞
      fun q : ℝ × W.carrier ↦ extend c (h q.1) 0 q.2 := by
  rintro ⟨t, w⟩
  by_cases hw : w ∈ range c
  · obtain ⟨p, rfl⟩ := hw
    have : Nonempty Z.Collar := ⟨p⟩
    have hi : ContMDiffAt (collarModel d) (collarModel d) ∞ (invFun c) (c p) :=
      (contMDiffOn_invFun_of_isLocalDiffeomorph hcd hc.injective).contMDiffAt
        (hc.isOpen_range.mem_nhds ⟨p, rfl⟩)
    have hd : ContMDiffAt (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞
        (fun q : ℝ × W.carrier ↦ h q.1 (invFun c q.2)) (t, c p) :=
      hh.contMDiffAt.comp (t, c p) (contMDiffAt_fst.prodMk (hi.comp (t, c p) contMDiffAt_snd))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(hc.isOpen_range.preimage continuous_snd).mem_nhds
      (show ((t, c p) : ℝ × W.carrier).2 ∈ range c from ⟨p, rfl⟩)] with q hq
    obtain ⟨a, ha⟩ := hq
    rw [← ha, hc.injective.extend_apply, leftInverse_invFun hc.injective]
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [((((isCompact_collar_le (Z := Z) r).image hc.continuous).isClosed
      ).isOpen_compl.preimage continuous_snd).mem_nhds
      (show ((t, w) : ℝ × W.carrier).2 ∈ (c '' {p | halfLineCoord p.2 ≤ r})ᶜ from
        fun h ↦ hw (image_subset_range _ _ h))] with q hq
    by_cases hq' : q.2 ∈ range c
    · obtain ⟨a, ha⟩ := hq'
      rw [← ha, hc.injective.extend_apply]
      exact hsupp _ a (not_le.1 fun h ↦ hq ⟨a, h, ha⟩).le
    · exact extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hq' ⟨a, ha⟩

/-- Families of functions on the collars vanishing far from the ends extend smoothly. -/
theorem contMDiff_endsExtend {f : ℝ → M.Collar → G} {g : ℝ → N.Collar → G}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞ fun q : ℝ × M.Collar ↦ f q.1 q.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞ fun q : ℝ × N.Collar ↦ g q.1 q.2)
    {r : ℝ} (hf0 : ∀ t p, r ≤ halfLineCoord p.2 → f t p = 0)
    (hg0 : ∀ t p, r ≤ halfLineCoord p.2 → g t p = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, G) ∞
      fun q : ℝ × W.carrier ↦ endsExtend W (f q.1) (g q.1) q.2 :=
  (contMDiff_extend_family W.isOpenEmbedding_inCollar W.isLocalDiffeomorph_inCollar hf hf0).add
    (contMDiff_extend_family W.isOpenEmbedding_outCollar W.isLocalDiffeomorph_outCollar hg hg0)

/-- The cutoff at an end is not negative. -/
theorem endCutoff_nonneg (t : ℝ) : 0 ≤ endCutoff t := (endCutoff_mem_Icc t).1

/-- The cutoff at an end is smooth. -/
theorem contDiff_endCutoff : ContDiff ℝ ∞ endCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The point of a collar whose coordinate is scaled by `θ` up to `1 / 4` and kept from `1 / 2`
on. -/
def collarSqueeze (θ : ℝ) (p : Z.Collar) : Z.Collar :=
  (p.1, halfLineMk (halfLineCoord p.2 * (1 - (1 - θ) * endCutoff (halfLineCoord p.2))))

/-- Squeezing by the factor `1` moves nothing. -/
theorem collarSqueeze_one (p : Z.Collar) : collarSqueeze 1 p = p := by simp [collarSqueeze]

/-- Up to `1 / 4` squeezing scales the coordinate by `θ`. -/
theorem collarSqueeze_of_le {θ : ℝ} {p : Z.Collar} (h : halfLineCoord p.2 ≤ 1 / 4) :
    collarSqueeze θ p = (p.1, halfLineMk (θ * halfLineCoord p.2)) := by
  rw [collarSqueeze, endCutoff_eq_one h]
  ring_nf

/-- From `1 / 2` on squeezing moves nothing. -/
theorem collarSqueeze_of_ge {θ : ℝ} {p : Z.Collar} (h : 1 / 2 ≤ halfLineCoord p.2) :
    collarSqueeze θ p = p := by
  simp [collarSqueeze, endCutoff_eq_zero h]

/-- Squeezing is smooth in a factor which stays between `0` and `1`. -/
theorem contMDiff_collarSqueeze {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθI : ∀ t, θ t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) (collarModel d) ∞
      fun q : ℝ × Z.Collar ↦ collarSqueeze (θ q.1) q.2 := by
  refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Z.Collar ↦
      halfLineCoord q.2.2 * (1 - (1 - θ q.1) * endCutoff (halfLineCoord q.2.2)) := by
    have hs : ContDiff ℝ ∞ fun u : ℝ × ℝ ↦ u.2 * (1 - (1 - θ u.1) * endCutoff u.2) :=
      contDiff_snd.mul (contDiff_const.sub ((contDiff_const.sub (hθ.comp contDiff_fst)).mul
        (contDiff_endCutoff.comp contDiff_snd)))
    exact hs.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_halfLineCoord.comp (contMDiff_snd.comp contMDiff_snd)))
  exact contMDiffOn_halfLineMk.comp_contMDiff h fun q ↦
    mul_nonneg (halfLineCoord_nonneg _) (sub_nonneg.2 (mul_le_one₀ (by linarith [(hθI q.1).1])
      (endCutoff_nonneg _) (endCutoff_mem_Icc _).2))

end Canon.Bordism
