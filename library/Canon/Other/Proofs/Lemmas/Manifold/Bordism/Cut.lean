import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPiece

/-!
# Cutting a bordism along a parametrised regular level

A function on a bordism that is negative on the incoming and positive on the outgoing boundary,
with a parametrised regular level zero, cuts it into two pieces: the sublevel, from the incoming
boundary to the level, and the superlevel, from the level to the outgoing boundary.

## Main results

* `Canon.Bordism.exists_levelPieces`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {X Y S : ClosedOrientedManifold d} (W : Bordism X Y) {f : W.carrier → ℝ}
  {e : S.carrier → W.carrier}

/-- A parametrised regular interior level has, in any open set around it, a two-sided collar on
which the function increases with the coordinate, preserving orientation if the level followed by
a direction of ascent is positive. -/
theorem exists_twoSidedCollar (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f)
    (hint : f ⁻¹' {0} ⊆ (collarModel d).interior W.carrier)
    (he : ContMDiff (𝓡 d) (collarModel d) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 d) (collarModel d) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) ≠ 0)
    (hout : ∀ y v, 0 < differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) v →
      PreservesOrientation
        ((differential (𝓡 d) (collarModel d) e y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (S.orientation.orient y) realOrientation) (W.orientation.orient (e y)))
    {U : Set W.carrier} (hU : IsOpen U) (hlU : f ⁻¹' {0} ⊆ U) :
    ∃ δ > 0, ∃ φ : S.carrier × ℝ → W.carrier,
      IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ φ ∧ Injective φ ∧
      (∀ y, φ (y, 0) = e y) ∧ (∀ q, φ q ∈ U) ∧
      (∀ q, (collarModel d).IsInteriorPoint (φ q)) ∧ (∀ q, f (φ q) = collarHeight δ q.2) ∧
      IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) W.orientation φ := by
  set ι := W.interiorIncl
  have hι := W.isLocalDiffeomorph_interiorIncl
  have hιd : ∀ x, MDifferentiableAt (𝓡 (d + 1)) (collarModel d) ι x := fun x =>
    (hι x).mdifferentiableAt (by simp)
  have hmem : ∀ y, e y ∈ range ι := fun y => W.range_interiorIncl ▸
    hint (hrange ▸ mem_range_self y)
  choose g hg using hmem
  have hge : ι ∘ g = e := funext hg
  have hgc : Continuous g :=
    W.isOpenEmbedding_interiorIncl.isInducing.continuous_iff.2 (hge ▸ he.continuous)
  have hgs : ContMDiff (𝓡 d) (𝓡 (d + 1)) ∞ g := fun y =>
    (hι (g y)).contMDiffAt_of_comp_o hgc.continuousAt (hge ▸ he y)
  have hgd : ∀ y, differential (𝓡 d) (collarModel d) e y =
      (differential (𝓡 (d + 1)) (collarModel d) ι (g y)).comp
        (differential (𝓡 d) (𝓡 (d + 1)) g y) := fun y => by
    rw [← hge]
    exact differential_comp (hιd _) (hgs.mdifferentiableAt (by simp))
  have hdf : ∀ x, differential (𝓡 (d + 1)) 𝓘(ℝ, ℝ) (f ∘ ι) x =
      (differential (collarModel d) 𝓘(ℝ, ℝ) f (ι x)).comp
        (differential (𝓡 (d + 1)) (collarModel d) ι x) := fun x =>
    differential_comp (hf.mdifferentiableAt (by simp)) (hιd x)
  have hC : IsCompact ((f ∘ ι) ⁻¹' {0}) := W.isCompact_preimage_interiorIncl
    (isClosed_singleton.preimage hf.continuous).isCompact hint
  obtain ⟨δ, hδ, c, hc, hci, hc0, hcU, hh⟩ := exists_levelCollar_subset
    (hU.preimage W.contMDiff_interiorIncl.continuous) (preimage_mono hlU) hC
    (hf.comp W.contMDiff_interiorIncl) hgs (fun a b h => hinj (by rw [← hg, ← hg, h]))
    (fun y => Injective.of_comp (f := differential (𝓡 (d + 1)) (collarModel d) ι (g y))
      (by simpa only [← ContinuousLinearMap.coe_comp, ← hgd] using hd y))
    (Subset.antisymm (range_subset_iff.2 fun y => show f (ι (g y)) = 0 by
        rw [hg]; exact hrange.le (mem_range_self y))
      fun x hx => by
        obtain ⟨y, hy⟩ := hrange.ge (show ι x ∈ f ⁻¹' {0} from hx)
        exact ⟨y, W.isOpenEmbedding_interiorIncl.injective ((hg y).trans hy)⟩)
    (fun y h => hreg y (by
      rw [← hg y]
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := (bijective_differential (hι (g y)) (by simp)).2 v
      exact DFunLike.congr_fun ((hdf (g y)).symm.trans h) w))
  have hoc : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      W.interiorOrientation c :=
    isOrientationPreserving_levelCollar hδ (hf.comp W.contMDiff_interiorIncl) hc hc0 hh
      fun y v hv => by
        rw [hdf] at hv
        have h := hout y (differential (𝓡 (d + 1)) (collarModel d) ι (g y) v) (hg y ▸ hv)
        refine PreservesOrientation.of_comp_left
          (B := (differential (𝓡 (d + 1)) (collarModel d) ι (g y)).toLinearMap)
          (W.isOrientationPreserving_interiorIncl (g y)) ?_
        rw [← hg y] at h
        convert h using 1
        refine LinearMap.ext fun q => ?_
        simp [hgd, ι]
  refine ⟨δ, hδ, ι ∘ c, fun q => (hc q).comp (K := collarModel d) (P := W.carrier) (hι _),
    W.isOpenEmbedding_interiorIncl.injective.comp hci, fun y => (congrArg ι (hc0 y)).trans (hg y),
    hcU, fun q => W.isInteriorPoint_interiorIncl _, hh, ?_⟩
  exact W.isOrientationPreserving_interiorIncl.comp hoc
    (W.contMDiff_interiorIncl.mdifferentiable (by simp)) (hc.mdifferentiable (by simp))

/-- A regular level, with the incoming boundary below and the outgoing boundary above it, cuts a
bordism into two pieces along the level. -/
theorem exists_levelPieces (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f)
    (hneg : ∀ x, f (W.inCollar (x, 0)) < 0) (hpos : ∀ z, 0 < f (W.outCollar (z, 0)))
    (he : ContMDiff (𝓡 d) (collarModel d) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 d) (collarModel d) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) ≠ 0)
    (hout : ∀ y v, 0 < differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) v →
      PreservesOrientation
        ((differential (𝓡 d) (collarModel d) e y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (S.orientation.orient y) realOrientation) (W.orientation.orient (e y))) :
    ∃ (P : W.Piece X S) (Q : W.Piece S Y), P.carrier = {w | f w ≤ 0} ∧
      Q.carrier = {w | 0 ≤ f w} ∧
      (∀ x, P.inMap (x, 0) = W.inCollar (x, 0)) ∧ (∀ y, P.outMap (y, 0) = e y) ∧
      (∀ y, Q.inMap (y, 0) = e y) ∧ ∀ z, Q.outMap (z, 0) = W.outCollar (z, 0) := by
  have hbd : ∀ w, f w = 0 → (collarModel d).IsInteriorPoint w := fun w hw => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb => ?_
    rcases W.boundary_eq.le hb with ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ | ⟨⟨z, t⟩, (rfl : t = 0), rfl⟩
    exacts [(hneg x).ne hw, (hpos z).ne' hw]
  -- collars of the outer boundary, shrunk away from the level
  obtain ⟨ε, hε, hεin⟩ := Manifold.exists_collar_subset W.isOpenEmbedding_inCollar.continuous
    (U := f ⁻¹' Iio 0) (isOpen_Iio.preimage hf.continuous) hneg
  obtain ⟨ε', hε', hεout⟩ := Manifold.exists_collar_subset W.isOpenEmbedding_outCollar.continuous
    (U := f ⁻¹' Ioi 0) (isOpen_Ioi.preimage hf.continuous) hpos
  set Wᵢ := W.shrinkIn (half_pos hε)
  set Wₒ := W.shrinkOut (half_pos hε')
  -- the collar of the level, off the closures of the shrunk collars
  set K : Set W.carrier := W.inCollar '' {p | halfLineCoord p.2 ≤ ε / 2} ∪
    W.outCollar '' {p | halfLineCoord p.2 ≤ ε' / 2}
  have hK : IsCompact K := by
    refine .union (.image ?_ W.isOpenEmbedding_inCollar.continuous)
      (.image ?_ W.isOpenEmbedding_outCollar.continuous) <;>
    · refine (isCompact_univ.prod (isCompact_Icc.image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp => ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  have hK0 : f ⁻¹' {0} ⊆ Kᶜ := by
    rintro w hw (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (show f _ < 0 from hεin p.1 p.2 (lt_of_le_of_lt hp (half_lt_self hε))).ne hw
    · exact (show 0 < f _ from hεout p.1 p.2 (lt_of_le_of_lt hp (half_lt_self hε'))).ne' hw
  obtain ⟨δ, hδ, φ, hφ, hφi, hφ0, hφK, hφint, hφh, hφo⟩ := W.exists_twoSidedCollar hf
    hbd he hinj hd hrange hreg hout hK.isClosed.isOpen_compl hK0
  have hinK : ∀ p, Wᵢ.inCollar p ∈ K := fun p =>
    Or.inl ⟨_, (halfLineCoord_shrinkCoord_lt (half_pos hε) p.2).le, rfl⟩
  have houtK : ∀ p, Wₒ.outCollar p ∈ K := fun p =>
    Or.inr ⟨_, (halfLineCoord_shrinkCoord_lt (half_pos hε') p.2).le, rfl⟩
  have hin0 : ∀ p, f (Wᵢ.inCollar p) < 0 := fun p => hεin p.1 _
    ((halfLineCoord_shrinkCoord_lt (half_pos hε) p.2).trans (half_lt_self hε))
  have hout0 : ∀ p, 0 < f (Wₒ.outCollar p) := fun p => hεout p.1 _
    ((halfLineCoord_shrinkCoord_lt (half_pos hε') p.2).trans (half_lt_self hε'))
  -- the two halves of the collar of the level
  obtain ⟨hdm, hdo, hds, hdl⟩ := halfCollar_properties (T := {w | f w ≤ 0}) hφ hφi
    (ContinuousLinearEquiv.neg ℝ) fun q => by
      rw [mem_ofPred_eq, hφh, collarHeight_nonpos_iff hδ]; exact neg_nonneg.symm
  obtain ⟨hum, huo, hus, hul⟩ := halfCollar_properties (T := {w | 0 ≤ f w}) hφ hφi
    (ContinuousLinearEquiv.refl ℝ ℝ) fun q => by
      rw [mem_ofPred_eq, hφh, collarHeight_nonneg_iff hδ]; rfl
  have hsurj : ∀ w, f w = 0 → ∃ y, φ (y, 0) = w := fun w hw => by
    obtain ⟨y, rfl⟩ := hrange.ge (show w ∈ f ⁻¹' {0} from hw)
    exact ⟨y, hφ0 y⟩
  have hi₀ : ∀ x : X.carrier, Wᵢ.inCollar (x, 0) = W.inCollar (x, 0) := fun x =>
    congrArg W.inCollar (Prod.ext rfl (shrinkCoord_zero (half_pos hε)))
  have ho₀ : ∀ z : Y.carrier, Wₒ.outCollar (z, 0) = W.outCollar (z, 0) := fun z =>
    congrArg W.outCollar (Prod.ext rfl (shrinkCoord_zero (half_pos hε')))
  have hboundary : ∀ w : W.carrier, ¬(collarModel d).IsInteriorPoint w →
      (∃ x, W.inCollar (x, 0) = w ∧ f w < 0) ∨ ∃ z, W.outCollar (z, 0) = w ∧ 0 < f w :=
    fun w hb => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
    rcases W.boundary_eq.le hb with ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ | ⟨⟨z, t⟩, (rfl : t = 0), rfl⟩
    exacts [Or.inl ⟨x, rfl, hneg x⟩, Or.inr ⟨z, rfl, hpos z⟩]
  have hbdry : ∀ {A : ClosedOrientedManifold d} (c : A.Collar → W.carrier), Continuous c →
      IsClosed (c '' {p | p.2 = 0}) := fun c hc => by
    refine (((isCompact_univ.prod isCompact_singleton).of_isClosed_subset ?_
      fun p hp => ⟨mem_univ _, hp⟩).image hc).isClosed
    refine (congrArg IsClosed ?_).mpr ((isClosed_singleton (x := (0 : ℝ))).preimage
      (continuous_halfLineCoord.comp continuous_snd))
    ext p
    exact halfLineCoord_eq_zero.symm
  have hemb : ∀ {A : ClosedOrientedManifold d} {c : A.Collar → W.carrier} {s : Set W.carrier},
      IsOpenEmbedding c → ∀ hs : ∀ p, c p ∈ s, IsOpenEmbedding (s.codRestrict c hs) :=
    fun hc hs => ⟨hc.isEmbedding.codRestrict _ hs, by
      rw [range_codRestrict]
      exact hc.isOpen_range.preimage continuous_subtype_val⟩
  let down : S.Collar → W.carrier := fun p => φ (p.1, -halfLineCoord p.2)
  let up : S.Collar → W.carrier := fun p => φ (p.1, halfLineCoord p.2)
  have hline : ∀ {g : ℝ → ℝ} {o : ManifoldOrientation 𝓘(ℝ) ℝ}, Differentiable ℝ g →
      IsOrientationPreserving (ManifoldOrientation.halfSpace 1) o (fun z => g (halfLineCoord z)) →
      IsOrientationPreserving S.collarOrientation (S.orientation.prod o)
        (Prod.map id fun z => g (halfLineCoord z)) := fun hg h =>
    (isOrientationPreserving_id S.orientation).prodMap h mdifferentiable_id
      (hg.mdifferentiable.comp (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp)))
  have hupo : IsOrientationPreserving S.collarOrientation W.orientation up :=
    IsOrientationPreserving.comp (g := φ) hφo
      (hline (g := id) differentiable_id isOrientationPreserving_halfLineCoord)
      (hφ.mdifferentiable (by simp))
      (mdifferentiable_id.prodMap (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp)))
  have hdowno : IsOrientationReversing S.collarOrientation W.orientation down := fun p => by
    refine PreservesOrientationAt.comp (g := φ)
      (o' := -(S.orientation.prod ManifoldOrientation.real))
      (f := Prod.map id fun z => -halfLineCoord z)
      (preservesOrientationAt_neg_neg_iff.2 (hφo _)) ?_ ((hφ _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        (((contMDiff_halfLineCoord (n := ∞)).neg p.2).mdifferentiableAt (by simp)))
    show PreservesOrientation _ _ (-prodOrientation (S.orientation.orient p.1) realOrientation)
    rw [← prodOrientation_neg_right]
    exact hline (g := fun t => -t) (o := -ManifoldOrientation.real) differentiable_id.neg
      (fun z => (preservesOrientationAt_line_of_deriv_neg (g := fun t : ℝ ↦ -t) (by simp)).comp
        (isOrientationPreserving_halfLineCoord z) differentiableAt_id.neg.mdifferentiableAt
        ((contMDiff_halfLineCoord (n := ∞) z).mdifferentiableAt (by simp))) p
  refine ⟨{
    carrier := {w | f w ≤ 0}
    inMap := Wᵢ.inCollar
    outMap := down
    isCompact_carrier := (isClosed_le hf.continuous continuous_const).isCompact
    inMap_mem := fun p => (hin0 p).le
    outMap_mem := hdm
    isOpenEmbedding_inMap := hemb Wᵢ.isOpenEmbedding_inCollar (s := {w | f w ≤ 0})
      fun p => (hin0 p).le
    isOpenEmbedding_outMap := hdo
    contMDiff_inMap := Wᵢ.isLocalDiffeomorph_inCollar.contMDiff
    contMDiff_outMap := hds
    isLocalDiffeomorphAt_inMap := fun p _ => Wᵢ.isLocalDiffeomorph_inCollar p
    isLocalDiffeomorphAt_outMap := hdl
    disjoint_maps := disjoint_left.2 fun w ⟨p, hp⟩ ⟨q, hq⟩ => hφK _ (hq ▸ hp ▸ hinK p)
    isOpen_inner := ?_
    isInteriorPoint := ?_
    isOrientationPreserving_inMap := Wᵢ.isOrientationPreserving_inCollar
    isOrientationReversing_outMap := hdowno }, {
    carrier := {w | 0 ≤ f w}
    inMap := up
    outMap := Wₒ.outCollar
    isCompact_carrier := (isClosed_le continuous_const hf.continuous).isCompact
    inMap_mem := hum
    outMap_mem := fun p => (hout0 p).le
    isOpenEmbedding_inMap := huo
    isOpenEmbedding_outMap := hemb Wₒ.isOpenEmbedding_outCollar (s := {w | 0 ≤ f w})
      fun p => (hout0 p).le
    contMDiff_inMap := hus
    contMDiff_outMap := Wₒ.isLocalDiffeomorph_outCollar.contMDiff
    isLocalDiffeomorphAt_inMap := hul
    isLocalDiffeomorphAt_outMap := fun p _ => Wₒ.isLocalDiffeomorph_outCollar p
    disjoint_maps := disjoint_left.2 fun w ⟨p, hp⟩ ⟨q, hq⟩ => hφK _ (hp ▸ hq ▸ houtK q)
    isOpen_inner := ?_
    isInteriorPoint := ?_
    isOrientationPreserving_inMap := hupo
    isOrientationReversing_outMap := Wₒ.isOrientationReversing_outCollar }, rfl, rfl, hi₀,
    fun y => (show φ (y, -halfLineCoord 0) = e y by rw [halfLineCoord_zero, neg_zero]; exact hφ0 y),
    fun y => (show φ (y, halfLineCoord 0) = e y by rw [halfLineCoord_zero]; exact hφ0 y), ho₀⟩
  · refine (congrArg IsOpen ?_).mpr (((isOpen_Iio (a := (0 : ℝ))).preimage hf.continuous).sdiff
      (hbdry Wᵢ.inCollar Wᵢ.isOpenEmbedding_inCollar.continuous))
    ext w
    refine ⟨fun ⟨hw, hn⟩ => ⟨(lt_of_le_of_ne (show f w ≤ 0 from hw)
        fun h => hn (Or.inr ?_) :),
        fun h => hn (Or.inl h)⟩,
      fun ⟨hw, hn⟩ => ⟨(le_of_lt (show f w < 0 from hw) :), ?_⟩⟩
    · obtain ⟨y, rfl⟩ := hsurj w h
      exact ⟨(y, 0), rfl, by simp [down]⟩
    · rintro (h | ⟨⟨y, t⟩, (rfl : t = 0), rfl⟩)
      · exact hn h
      · exact (show f _ < 0 from hw).ne ((hφh _).trans (by simp [collarHeight_zero]))
  · rintro w ⟨hw, hn⟩
    by_contra hb
    rcases hboundary w hb with ⟨x, rfl, -⟩ | ⟨z, -, hz⟩
    · exact hn (Or.inl ⟨(x, 0), rfl, hi₀ x⟩)
    · exact absurd hw (not_le.2 hz)
  · refine (congrArg IsOpen ?_).mpr (((isOpen_Ioi (a := (0 : ℝ))).preimage hf.continuous).sdiff
      (hbdry Wₒ.outCollar Wₒ.isOpenEmbedding_outCollar.continuous))
    ext w
    refine ⟨fun ⟨hw, hn⟩ => ⟨(lt_of_le_of_ne (show 0 ≤ f w from hw)
        fun h => hn (Or.inl ?_) :),
        fun h => hn (Or.inr h)⟩,
      fun ⟨hw, hn⟩ => ⟨(le_of_lt (show 0 < f w from hw) :), ?_⟩⟩
    · obtain ⟨y, rfl⟩ := hsurj w h.symm
      exact ⟨(y, 0), rfl, by simp [up]⟩
    · rintro (⟨⟨y, t⟩, (rfl : t = 0), rfl⟩ | h)
      · exact (show 0 < f _ from hw).ne' ((hφh _).trans (by simp [collarHeight_zero]))
      · exact hn h
  · rintro w ⟨hw, hn⟩
    by_contra hb
    rcases hboundary w hb with ⟨x, -, hx⟩ | ⟨z, rfl, -⟩
    · exact absurd hw (not_le.2 hx)
    · exact hn (Or.inr ⟨(z, 0), rfl, ho₀ z⟩)

end Canon.Bordism

end
