/-
The maps of the neighbours of a block, glued.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Glue
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Patches

/-!
# The maps of the neighbours of a block

In the model of a small block, the maps of the neighbouring blocks treated so far, divided by
the isotopy at the time of the centre, glue to an isotopy close to the identity on the overlaps.

## Main results

* `Topology.LocusFrame.IsPatchSystem.eventually_exists_glued`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical

variable {Y : ConicallySmoothStratifiedSpace}

namespace Conical

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- The parts of the model of a block over which neighbours at the positions in `J` lie. -/
def overlap (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × OpenCone X) :=
  ⋃ t ∈ J, band d μ ∩ neighbourInv t ⁻¹' band d μ

/-- The closed parts of the model of a block over which neighbours lie. -/
def closedOverlap (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × OpenCone X) :=
  ⋃ t ∈ J, closedBand d μ ∩ neighbourInv t ⁻¹' closedBand d μ

theorem isOpen_overlap (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    IsOpen (overlap J μ : Set (_ × OpenCone X)) :=
  isOpen_biUnion fun _ _ =>
    (isOpen_band μ).inter ((isOpen_band μ).preimage (continuous_affineInv _ _))

theorem isCompact_closedOverlap [CompactSpace X] (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    IsCompact (closedOverlap J μ : Set (_ × OpenCone X)) :=
  J.isCompact_biUnion fun _ _ => (isCompact_closedBand μ).inter_right
    ((isClosed_closedBand μ).preimage (continuous_affineInv _ _))

omit [TopologicalSpace X] in
theorem closedOverlap_subset_overlap (J : Finset (ℤ × (Fin d → ℤ))) {μ ν : ℝ} (h : μ < ν) :
    closedOverlap J μ ⊆ (overlap J ν : Set (_ × OpenCone X)) :=
  iUnion₂_mono fun _ _ =>
    inter_subset_inter (closedBand_subset_band h) (preimage_mono (closedBand_subset_band h))

omit [TopologicalSpace X] in
theorem overlap_subset_closedOverlap (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    overlap J μ ⊆ (closedOverlap J μ : Set (_ × OpenCone X)) :=
  iUnion₂_mono fun _ _ =>
    inter_subset_inter (band_subset_closedBand μ) (preimage_mono (band_subset_closedBand μ))

omit [TopologicalSpace X] in
theorem closedOverlap_subset_closedBand (J : Finset (ℤ × (Fin d → ℤ))) (μ : ℝ) :
    closedOverlap J μ ⊆ (closedBand d μ : Set (_ × OpenCone X)) :=
  iUnion₂_subset fun _ _ => inter_subset_left

end Conical

namespace PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of a composite at a point. -/
theorem trans_eq_of_eq {G H : PartialFamily E Y} {e : E} {y y' y'' : Y.carrier}
    (hG : (e, y) ∈ G.source ∧ G.fn (e, y) = y')
    (hH : (e, y') ∈ H.source ∧ H.fn (e, y') = y'') :
    (e, y) ∈ (G.trans H).source ∧ (G.trans H).fn (e, y) = y'' := by
  obtain ⟨h1, rfl⟩ := hG
  exact ⟨mem_trans_source.2 ⟨h1, hH.1⟩, (fn_trans h1).trans hH.2⟩

end PartialFamily

namespace LocusFrame

open PartialFamily

variable {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : LocusFrame φ E}
  {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y}

/-- The time of the centre of a block. -/
theorem contDiff_centreTime (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (q : EuclideanSpace ℝ (Fin φ.dim)) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E => (p.1 * σ (p.2, q), p.2) :=
  (contDiff_fst.mul (hσ.comp (contDiff_snd.prodMk contDiff_const))).prodMk contDiff_snd

namespace IsPatchSystem

/-- **The maps of the neighbours glue**: for small blocks and any set of positions of neighbours
treated so far there is an isotopy on the overlaps which gives each neighbour's map in the
coordinates of the block, and it is close to the identity. -/
theorem eventually_exists_glued (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) (ha : a ≤ 3)
    (hK : IsCompact K) (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base)
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1)
    (hμ : μ < 1 / 8) {ν : ℝ} (hν : ν < μ) {W : Set (φ.Basic × φ.Basic)}
    (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∀ᶠ k in atTop, ∀ n, centre (k, n) ∈ B → ∀ J ⊆ neighbours φ.dim,
      ∀ bn : ℤ × (Fin φ.dim → ℤ) → ℕ × (Fin φ.dim → ℤ),
      (∀ t ∈ J, colour (bn t) ∈ C ∧ k₀ ≤ (bn t).1 ∧ centre (bn t) ∈ B ∧
        (∀ y : φ.Basic, toBlock (k, n) (neighbourMap t y) = toBlock (bn t) y) ∧
        (k : ℤ) = (bn t).1 + t.1) →
      ∃ G : PartialFamily (ℝ × E) Y,
        G.source = (Ioo (-a) a ×ˢ interior K) ×ˢ (φ.map '' overlap J ν) ∧
        ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K, ∀ t ∈ J, ∀ x ∈ band φ.dim ν,
          neighbourInv t x ∈ band φ.dim ν →
            ∃ x', G.fn ((lam, e), φ.map x) = φ.map x' ∧ (x, x') ∈ W ∧
              ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) ∈ F.family.source ∧
              F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t x) =
                F.family.fn ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) := by
  classical
  have := Y.str.compactSpace_link F.mem_charts
  have hinjφ := (Y.str.isOpenEmbedding_map F.mem_charts).injective
  -- points close to an overlap are in the larger overlap of the same position
  have hWj : ∀ t ∈ neighbours φ.dim, ∀ᶠ w in 𝓝ˢ (diagonal φ.Basic),
      w.1 ∈ closedBand φ.dim ν ∩ neighbourInv t ⁻¹' closedBand φ.dim ν →
        w.2 ∈ band φ.dim μ ∩ neighbourInv t ⁻¹' band φ.dim μ := fun t _ => by
    obtain ⟨Wt, hWt, hWt'⟩ := exists_nhdsSet_diagonal_mem
      ((isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) ν).inter
        ((isClosed_closedBand ν).preimage (continuous_affineInv _ _)))
      ((isOpen_band μ).inter ((isOpen_band μ).preimage (continuous_affineInv
        ((2 : ℝ≥0) ^ t.1) ((2 : ℝ)⁻¹ • lattice t.2))))
      (inter_subset_inter (closedBand_subset_band hν)
        (preimage_mono (closedBand_subset_band hν)))
    exact mem_of_superset hWt fun w hw h => hWt' w.1 h w.2 hw
  obtain ⟨W₀, hW₀, hW₀j⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8))
    (show {w | ∀ t ∈ neighbours φ.dim,
        w.1 ∈ closedBand φ.dim ν ∩ neighbourInv t ⁻¹' closedBand φ.dim ν →
          w.2 ∈ band φ.dim μ ∩ neighbourInv t ⁻¹' band φ.dim μ} ∈ 𝓝ˢ (diagonal φ.Basic) from
      (Finset.eventually_all _).2 hWj)
  filter_upwards [h.eventually_piece ha hK hKU hB hBF hσ.continuous hσs hσ1 hμ
    (inter_mem hW (inter_mem hW₀ (swap_mem_nhdsSet_diagonal hW₀)))] with k hk n hn J hJ bn hbn
  -- what the piece of one neighbour gives
  have hpt : ∀ t ∈ J, ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K,
      ∀ x ∈ band φ.dim μ, neighbourInv t x ∈ band φ.dim μ →
        ((lam * σ (e, centre (bn t)), e),
          φ.map (toBlock (bn t)
            (φ.read (Ψ (bn t)).fn (((lam, e), (neighbourInv t x).1), (neighbourInv t x).2)))) ∈
            F.family.source ∧
        ((lam * σ (e, centre (k, n)), e), F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t x)) ∈
            F.family.target ∧
        ∃ x', F.family.symm.fn ((lam * σ (e, centre (k, n)), e),
              F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t x)) =
              φ.map (toBlock (k, n) x') ∧
          (x, x') ∈ W ∩ (W₀ ∩ Prod.swap ⁻¹' W₀) ∧
          ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) ∈ F.family.source ∧
          F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t x) =
            F.family.fn ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) := by
    intro t ht lam hlam e he x hx hy
    obtain ⟨-, -, -, hb, hlev⟩ := hbn t ht
    obtain ⟨h1, h2, x', h3, h4⟩ := hk n hn t (hJ ht) (bn t) hb hlev lam (Ioo_subset_Icc_self hlam)
      e (interior_subset he) (neighbourInv t x) (band_subset_closedBand _ hy)
      (by rw [neighbourMap_neighbourInv]; exact band_subset_closedBand _ hx)
    rw [neighbourMap_neighbourInv] at h4
    have h5 := F.family.mk_symm_fn_mem_source h2
    have h6 := F.family.fn_symm_fn h2
    rw [h3] at h5 h6
    exact ⟨h1, h2, x', h3, h4, h5, h6.symm⟩
  -- the piece of a neighbour
  obtain ⟨S, hS, hS', hSfn, hSsymm⟩ := exists_affineFamily (ℝ × E) F.mem_charts
    (dyadic_ne_zero k) (centre (k, n))
  choose S₁ hS₁ hS₁' hS₁fn hS₁symm using fun t : {t // t ∈ J} =>
    exists_affineFamily (ℝ × E) F.mem_charts (dyadic_ne_zero (bn t).1) (centre (bn t))
  let P : {t // t ∈ J} → PartialFamily (ℝ × E) Y := fun t =>
    ((((((S.trans (S₁ t).symm).trans (Ψ (bn t))).trans (S₁ t)).trans
      (F.family.pullback _ (contDiff_centreTime hσ (centre (bn t))))).trans
      (F.family.symm.pullback _ (contDiff_centreTime hσ (centre (k, n))))).trans S.symm)
  have hP : ∀ (t : {t // t ∈ J}), ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K,
      ∀ x ∈ band φ.dim μ, neighbourInv t.1 x ∈ band φ.dim μ →
        ((lam, e), φ.map x) ∈ (P t).source ∧
        ∃ x', (P t).fn ((lam, e), φ.map x) = φ.map x' ∧
          (x, x') ∈ W ∩ (W₀ ∩ Prod.swap ⁻¹' W₀) ∧
          ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) ∈ F.family.source ∧
          F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t.1 x) =
            F.family.fn ((lam * σ (e, centre (k, n)), e), φ.map (toBlock (k, n) x')) := by
    intro t lam hlam e he x hx hy
    obtain ⟨h1, h2, x', h3, hrest⟩ := hpt t t.2 lam hlam e he x hx hy
    obtain ⟨-, -, -, hb, -⟩ := hbn t t.2
    set y := neighbourInv t.1 x
    have hxy : toBlock (k, n) x = toBlock (bn t) y := by
      rw [← hb y, neighbourMap_neighbourInv]
    have hrange : ∀ z : φ.Basic,
        ((lam, e), φ.map z) ∈ (univ : Set (ℝ × E)) ×ˢ range φ.map := fun z => ⟨trivial, z, rfl⟩
    have e1 : ((lam, e), φ.map x) ∈ S.source ∧
        S.fn ((lam, e), φ.map x) = φ.map (toBlock (bn t) y) :=
      ⟨hS ▸ hrange x, (hSfn _ x).trans (congrArg φ.map hxy)⟩
    have e2 : ((lam, e), φ.map (toBlock (bn t) y)) ∈ (S₁ t).symm.source ∧
        (S₁ t).symm.fn ((lam, e), φ.map (toBlock (bn t) y)) = φ.map y :=
      ⟨show _ ∈ (S₁ t).target from hS₁' t ▸ hrange _, (hS₁symm t _ _).trans
        (congrArg φ.map (affineInv_affine (dyadic_ne_zero _) _ y))⟩
    have e3 : ((lam, e), φ.map y) ∈ (Ψ (bn t)).source ∧
        (Ψ (bn t)).fn ((lam, e), φ.map y) =
          φ.map (φ.read (Ψ (bn t)).fn (((lam, e), y.1), y.2)) :=
      ⟨(h.isMove _).mem_source _, (h.map_read_eq (bn t) (lam, e) y).symm⟩
    obtain ⟨e7, e7'⟩ := trans_eq_of_eq (trans_eq_of_eq (trans_eq_of_eq (trans_eq_of_eq
      (trans_eq_of_eq (trans_eq_of_eq e1 e2) e3) (H := S₁ t) ⟨hS₁ t ▸ hrange _, hS₁fn t _ _⟩)
      (H := F.family.pullback _ (contDiff_centreTime hσ (centre (bn t))))
      (y'' := F.blockValue σ Ψ (bn t) (lam, e) y) ⟨h1, rfl⟩)
      (H := F.family.symm.pullback _ (contDiff_centreTime hσ (centre (k, n))))
      (y'' := φ.map (toBlock (k, n) x')) ⟨h2, h3⟩)
      (H := S.symm) ⟨show _ ∈ S.target from hS' ▸ hrange _, (hSsymm _ _).trans
        (congrArg φ.map (affineInv_affine (dyadic_ne_zero k) _ x'))⟩
    exact ⟨e7, x', e7', hrest⟩
  let O : {t // t ∈ J} → Set ((ℝ × E) × Y.carrier) := fun t =>
    (Ioo (-a) a ×ˢ interior K) ×ˢ
      (φ.map '' (band φ.dim ν ∩ neighbourInv t.1 ⁻¹' band φ.dim ν))
  have hmem : ∀ t p z, (p, z) ∈ O t → ∃ x ∈ band φ.dim ν, neighbourInv t.1 x ∈ band φ.dim ν ∧
      z = φ.map x ∧ p.1 ∈ Ioo (-a) a ∧ p.2 ∈ interior K := by
    rintro t p z ⟨⟨h1, h2⟩, x, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, hy, rfl, h1, h2⟩
  have hval : ∀ t t' : {t // t ∈ J}, ∀ lam ∈ Ioo (-a) a, ∀ e ∈ interior K,
      ∀ x ∈ band φ.dim μ, neighbourInv t.1 x ∈ band φ.dim μ →
        neighbourInv t'.1 x ∈ band φ.dim μ →
        F.blockValue σ Ψ (bn t) (lam, e) (neighbourInv t.1 x) =
          F.blockValue σ Ψ (bn t') (lam, e) (neighbourInv t'.1 x) := by
    intro t t' lam hlam e he x _ hy hy'
    obtain ⟨hc, hl, hB₁, hb, -⟩ := hbn t t.2
    obtain ⟨hc', hl', hB₁', hb', -⟩ := hbn t' t'.2
    exact h.agree _ _ hc hc' hl hl' hB₁ hB₁' lam (Ioo_subset_Icc_self hlam) e (interior_subset he)
      _ (band_subset_closedBand _ hy) _ (band_subset_closedBand _ hy')
      (by rw [← hb, ← hb', neighbourMap_neighbourInv, neighbourMap_neighbourInv])
  obtain ⟨G, hGs, -, hG⟩ := exists_glue P O
    (fun t => (isOpen_Ioo.prod isOpen_interior).prod
      ((Y.str.isOpenEmbedding_map F.mem_charts).isOpenMap _
        ((isOpen_band ν).inter ((isOpen_band ν).preimage (continuous_affineInv _ _)))))
    (fun t z hz => by
      obtain ⟨⟨lam, e⟩, z⟩ := z
      obtain ⟨x, hx, hy, rfl, hlam, he⟩ := hmem t _ _ hz
      exact (hP t lam hlam e he x (band_mono hν.le hx) (band_mono hν.le hy)).1)
    (fun t t' z hz => by
      obtain ⟨⟨lam, e⟩, z⟩ := z
      obtain ⟨x, hx, hy, rfl, hlam, he⟩ := hmem t _ _ hz.1
      obtain ⟨x₂, -, hy₂, hxx, -, -⟩ := hmem t' _ _ hz.2
      obtain rfl := hinjφ hxx
      obtain ⟨-, x', hPx, -, hsrc, hv⟩ :=
        hP t lam hlam e he x (band_mono hν.le hx) (band_mono hν.le hy)
      obtain ⟨-, x'', hPx', -, hsrc', hv'⟩ :=
        hP t' lam hlam e he x (band_mono hν.le hx) (band_mono hν.le hy₂)
      have heq := F.family.eq_of_fn_eq hsrc hsrc'
        ((hv.symm.trans (hval t t' lam hlam e he x (band_mono hν.le hx) (band_mono hν.le hy)
          (band_mono hν.le hy₂))).trans hv')
      rw [hPx, hPx', toBlock_injective _ (hinjφ heq)])
    (fun t t' p z z' hz hz' heq => by
      obtain ⟨lam, e⟩ := p
      obtain ⟨x, hx, hy, rfl, hlam, he⟩ := hmem t _ _ hz
      obtain ⟨x₂, hx₂, hy₂, rfl, -, -⟩ := hmem t' _ _ hz'
      have hxμ := band_mono hν.le hx
      have hyμ := band_mono hν.le hy
      obtain ⟨-, x', hPx, hxW, -, hv⟩ := hP t lam hlam e he x hxμ hyμ
      obtain ⟨-, x'', hPx', hxW', -, hv'⟩ :=
        hP t' lam hlam e he x₂ (band_mono hν.le hx₂) (band_mono hν.le hy₂)
      have hx'' : x' = x'' := hinjφ (hPx.symm.trans (heq.trans hPx'))
      subst hx''
      -- the second point is in the piece of the first
      obtain ⟨hx₂', hy₂'⟩ := hW₀j x
        (band_subset_closedBand _ (band_mono (by linarith) hx : x ∈ band φ.dim (1 / 8)))
        x' x₂ hxW.2.1 hxW'.2.2 t.1 (hJ t.2)
        ⟨band_subset_closedBand _ hx, band_subset_closedBand _ hy⟩
      obtain ⟨hsA, -⟩ := hpt t t.2 lam hlam e he x hxμ hyμ
      obtain ⟨hsB, -⟩ := hpt t t.2 lam hlam e he x₂ hx₂' hy₂'
      have hv2 := hval t t' lam hlam e he x₂ hx₂' hy₂' (band_mono hν.le hy₂)
      have h1 := F.family.eq_of_fn_eq hsA hsB (hv.trans (hv'.symm.trans hv2.symm))
      have h2 := h.read_injective (toBlock_injective _ (hinjφ h1))
      have h3 := congrArg (neighbourMap t.1) h2
      rw [neighbourMap_neighbourInv, neighbourMap_neighbourInv] at h3
      rw [h3])
  refine ⟨G, ?_, fun lam hlam e he t ht x hx hy => ?_⟩
  · rw [hGs, overlap, image_iUnion₂, prod_iUnion₂]
    exact iUnion_subtype _ _
  · obtain ⟨-, x', hPx, hxW, hrest⟩ :=
      hP ⟨t, ht⟩ lam hlam e he x (band_mono hν.le hx) (band_mono hν.le hy)
    exact ⟨x', (hG ⟨t, ht⟩ ⟨⟨hlam, he⟩, x, ⟨hx, hy⟩, rfl⟩).trans hPx, hxW.1, hrest⟩

end IsPatchSystem

end LocusFrame

end Topology
