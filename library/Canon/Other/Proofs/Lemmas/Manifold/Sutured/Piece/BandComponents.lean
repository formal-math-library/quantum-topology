import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands

/-!
# The band about one suture

The band about a suture of one width is the part in it of the band about that suture of any
larger width up to one, and without its ends it is open in the edge. About a filled suture it is
a neighbourhood of it in the edge, the product of the suture and an interval by the suture
function; so its positive half is connected and reaches the suture.

## Main results

* `Canon.Sutured.Piece.connectedComponentIn_band_eq_inter`
* `Canon.Sutured.Piece.isOpen_band_diff_ends`
* `Canon.Sutured.Piece.eventually_mem_bandComponent`
* `Canon.Sutured.Piece.isPreconnected_upper_bandComponent`
* `Canon.Sutured.Piece.exists_annulus_bandComponent`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- Bands about a suture are cut out of the wider ones by the suture function. -/
theorem connectedComponentIn_band_eq_inter {x : N} {c d : ℝ} (hx : x ∈ P.sutures) (hc : 0 ≤ c)
    (hcd : c ≤ d)
    (hd : d ≤ 1) :
    connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ c} x =
      connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ d} x ∩ {z | |P.sign z| ≤ c} := by
  obtain ⟨E, hs, -⟩ := P.exists_band
  set Bd : ℝ → Set N := fun c => {z ∈ P.edge | |P.sign z| ≤ c}
  have hxB : ∀ t : ℝ, 0 ≤ t → x ∈ Bd t := fun t ht =>
    ⟨hx.1, by rwa [show P.sign x = 0 from hx.2, abs_zero]⟩
  refine (subset_inter (connectedComponentIn_mono x
      (show Bd c ⊆ Bd d from fun z hz => ⟨hz.1, hz.2.trans hcd⟩))
    fun z hz => (connectedComponentIn_subset _ _ hz).2).antisymm fun y ⟨hyd, hyc⟩ => ?_
  -- the suture below a point of the band varies continuously
  have hsub : Bd d ⊆ {z | P.height z = 0 ∧ |P.sign z| ≤ 1} := fun z hz => ⟨hz.1, hz.2.trans hd⟩
  set C := connectedComponentIn (Bd d) x
  have hC : C ⊆ {z | P.height z = 0 ∧ |P.sign z| ≤ 1} :=
    (connectedComponentIn_subset _ _).trans hsub
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_connectedComponentIn
  set π : C → ↥P.sutures := fun z => (E.symm ⟨z, hC z.2⟩).1
  have hπ : Continuous π :=
    (E.symm.continuous.comp (continuous_inclusion hC)).fst
  set T : Set ↥P.sutures := range π
  have hT : IsPreconnected T := isPreconnected_range hπ
  -- the union of the short intervals over these sutures
  have hIc : Icc (-c) c ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  set I : Set ↥(Icc (-1 : ℝ) 1) := {t | |(t : ℝ)| ≤ c}
  have hI : IsPreconnected I := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_Icc (a := -c) (b := c)
    ext t
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ abs_le.1 hu, fun ht => ⟨⟨t, hIc ht⟩, abs_le.2 ht, rfl⟩⟩
  set U : Set N := Subtype.val '' (E '' (T ×ˢ I))
  have hU : IsPreconnected U := ((hT.prod hI).image _ E.continuous.continuousOn).image _
    continuous_subtype_val.continuousOn
  have hUB : U ⊆ Bd c := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(E p).2.1, by rw [hs]; exact hp.2⟩
  have hmem : ∀ (z : N) (hz : z ∈ C), |P.sign z| ≤ c → z ∈ U := fun z hz h => by
    refine ⟨⟨z, hC hz⟩, ⟨E.symm ⟨z, hC hz⟩, ⟨⟨⟨z, hz⟩, rfl⟩, ?_⟩, E.apply_symm_apply _⟩, rfl⟩
    show |((E.symm ⟨z, hC hz⟩).2 : ℝ)| ≤ c
    rwa [← hs, E.apply_symm_apply]
  have hxC : x ∈ C := mem_connectedComponentIn (hxB d (hc.trans hcd))
  exact hU.subset_connectedComponentIn (hmem x hxC (hxB c hc).2) hUB (hmem y hyd hyc)

/-- A band about a suture without its ends is open in the edge. -/
theorem isOpen_band_diff_ends (x : N) (d : ℝ) :
    IsOpen ((↑) ⁻¹' (connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ d} x ∩
      {z | |P.sign z| < d}) : Set P.edge) := by
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ d} x
  set S : Set N := P.edge ∩ {z | |P.sign z| < d}
  refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
  refine ⟨(Subtype.val : P.edge → N) ⁻¹' connectedComponentIn S y, fun z hz => ?_,
    isOpen_connectedComponentIn_edge inter_subset_left ?_ (y : N),
    mem_connectedComponentIn (show (y : N) ∈ S from ⟨y.2, hy.2⟩)⟩
  · refine ⟨?_, (connectedComponentIn_subset _ _ hz).2⟩
    show (z : N) ∈ C
    rw [show C = connectedComponentIn _ (y : N) from connectedComponentIn_eq hy.1]
    exact connectedComponentIn_mono (y : N) (show S ⊆ {z ∈ P.edge | |P.sign z| ≤ d} from
      fun w hw => ⟨hw.1, le_of_lt (show |P.sign w| < d from hw.2)⟩) hz
  · rw [show ((↑) ⁻¹' S : Set P.edge) = (fun z : P.edge => |P.sign z|) ⁻¹' Iio d by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩]
    exact isOpen_Iio.preimage (P.continuous_sign.comp continuous_subtype_val).abs

/-- The component is a band cut at the width. -/
private theorem exists_band_param {x : N} (hx : x ∈ P.filled) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ (g : Circle × ℝ → N) (O : Set N), ContinuousOn g (univ ×ˢ Icc (-1) 1) ∧ IsOpen O ∧
      x ∈ O ∧ O ∩ {y ∈ P.edge | |P.sign y| ≤ 1} ⊆ g '' (univ ×ˢ Icc (-1) 1) ∧
      (∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (g (z, t)) = t) ∧ (∃ z, g (z, 0) = x) ∧
      InjOn g (univ ×ˢ Icc (-1) 1) ∧ g '' (univ ×ˢ {0}) ⊆ P.filled ∧
      connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x = g '' (univ ×ˢ Icc (-w) w) := by
  obtain ⟨b, hb, hsign, -, hO⟩ := P.exists_isBands_sign
  set C : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
  obtain ⟨O, hO, hOb⟩ := hO C
  obtain ⟨⟨z₀, t₀⟩, ⟨-, rfl : t₀ = 0⟩, hz₀⟩ :=
    (hb.zero C).superset (mem_connectedComponentIn hx)
  have hxO : x ∈ O := (hOb.superset ⟨(z₀, 0), ⟨trivial, by norm_num⟩, hz₀⟩).1
  have hsub : Icc (-w) w ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hw1) hw1
  have : PreconnectedSpace Circle := inferInstance
  refine ⟨b C, O, hb.continuousOn C, hO, hxO, hOb.subset, hsign C, ⟨z₀, hz₀⟩,
    hb.injOn C, (hb.zero C).subset.trans (filledCircle_subset C),
    Subset.antisymm (fun y hy => ?_) ?_⟩
  · have hS := connectedComponentIn_subset _ _ hy
    have hcl : IsClosed (b C '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hb.continuousOn C)).isClosed
    have hle : ∀ {v : N}, v ∈ {y ∈ P.edge | |P.sign y| ≤ w} →
        v ∈ {y ∈ P.edge | |P.sign y| ≤ 1} :=
      fun hv => ⟨hv.1, hv.2.trans hw1⟩
    have hyb : y ∈ b C '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
      by_contra hyb
      obtain ⟨v, hv, hvO, hvb⟩ := isPreconnected_connectedComponentIn O
        (b C '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ hO hcl.isOpen_compl
        (fun v hv => or_iff_not_imp_right.2 fun h => (hOb.superset (not_not.1 h)).1)
        ⟨x, mem_connectedComponentIn (F := {y ∈ P.edge | |P.sign y| ≤ w})
          ⟨(P.filled_subset hx).1,
            by rw [show P.sign x = 0 from (P.filled_subset hx).2, abs_zero]; exact hw.le⟩, hxO⟩
        ⟨y, hy, hyb⟩
      exact hvb (hOb.subset ⟨hvO, hle (connectedComponentIn_subset _ _ hv)⟩)
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hyb
    exact ⟨(z, t), ⟨trivial, abs_le.1 (hsign C z t ht ▸ hS.2)⟩, rfl⟩
  · refine ((isPreconnected_univ.prod isPreconnected_Icc).image _ ((hb.continuousOn C).mono
      (prod_mono_right hsub))).subset_connectedComponentIn
      ⟨(z₀, 0), ⟨trivial, by linarith, hw.le⟩, hz₀⟩ ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨hb.mapsTo C ⟨trivial, hsub ht⟩, by rw [hsign C z t (hsub ht)]; exact abs_le.2 ht⟩

/-- The component of a filled point in a band is a neighbourhood in the edge. -/
theorem eventually_mem_bandComponent {x : N} (hx : x ∈ P.filled) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) :
    ∀ᶠ y in 𝓝[P.edge] x, y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x := by
  obtain ⟨g, O, -, hO, hxO, hOg, hs, -, -, -, he⟩ := exists_band_param hx hw hw1
  rw [he]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hO.inter
    (isOpen_lt P.continuous_sign.abs continuous_const)).mem_nhds (show x ∈ O ∩ {y | |P.sign y| < w}
      from ⟨hxO, show |P.sign x| < w by
        rwa [show P.sign x = 0 from (P.filled_subset hx).2, abs_zero]⟩))] with y hyE hy
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hOg ⟨hy.1, hyE, le_of_lt (lt_of_lt_of_le hy.2 hw1)⟩
  have h : |P.sign (g (z, t))| < w := hy.2
  rw [hs z t ht] at h
  exact ⟨(z, t), ⟨trivial, abs_le.1 h.le⟩, rfl⟩

/-- The positive half of the component of a filled point in a band is connected and reaches it. -/
theorem isPreconnected_upper_bandComponent {x : N} (hx : x ∈ P.filled) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) :
    IsPreconnected {y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x | 0 < P.sign y} ∧
      x ∈ closure {y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x | 0 < P.sign y} := by
  obtain ⟨g, -, hg, -, -, -, hs, ⟨z₀, hz₀⟩, -, -, he⟩ := exists_band_param hx hw hw1
  have hsub : Icc (-w) w ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hw1) hw1
  have hpos : Ioc 0 w ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    hsub ⟨by linarith [ht.1], ht.2⟩
  have himg : {y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x | 0 < P.sign y} =
      g '' (univ ×ˢ Ioc 0 w) := by
    rw [he]
    ext y
    constructor
    · rintro ⟨⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, hy⟩
      rw [hs z t (hsub ht)] at hy
      exact ⟨(z, t), ⟨trivial, hy, ht.2⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨⟨(z, t), ⟨trivial, by linarith [ht.1], ht.2⟩, rfl⟩,
        by rw [hs z t (hpos ht)]; exact ht.1⟩
  have : PreconnectedSpace Circle := inferInstance
  rw [himg, ← hz₀]
  refine ⟨(isPreconnected_univ.prod isPreconnected_Ioc).image _ (hg.mono (prod_mono_right hpos)),
    ((hg (z₀, 0) ⟨trivial, by norm_num⟩).mono (prod_mono_right hpos)).mem_closure_image ?_⟩
  rw [closure_prod_eq, closure_univ, closure_Ioc hw.ne]
  exact ⟨trivial, le_rfl, hw.le⟩

/-- In the component of a filled point in a band the level `d` cobounds an annulus with the
suture, along which the suture function falls linearly. -/
theorem exists_annulus_bandComponent {x : N} (hx : x ∈ P.filled) {w : ℝ} (hw1 : w ≤ 1) {d : ℝ}
    (hd : 0 < d) (hdw : d ≤ w) :
    ∃ g : Circle × ℝ → N, ContinuousOn g (univ ×ˢ Icc 0 1) ∧ InjOn g (univ ×ˢ Icc 0 1) ∧
      MapsTo g (univ ×ˢ Icc 0 1) (connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x) ∧
      g '' (univ ×ˢ {0}) =
        {y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x | P.sign y = d} ∧
      (∀ z, g (z, 1) ∈ P.filled) ∧
      ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, P.sign (g (z, s)) = d * (1 - s) := by
  obtain ⟨g, -, hg, -, -, -, hs, -, hgi, hg0, he⟩ := exists_band_param hx (hd.trans_le hdw) hw1
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, d * (1 - s) ∈ Icc (-w) w := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2]
  have hI1 : ∀ t ∈ Icc (-w) w, t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans hw1⟩
  have hmap : MapsTo (fun p : Circle × ℝ => (p.1, d * (1 - p.2))) (univ ×ˢ Icc 0 1)
      (univ ×ˢ Icc (-1) 1) := fun p hp => ⟨trivial, hI1 _ (hI _ hp.2)⟩
  refine ⟨fun p => g (p.1, d * (1 - p.2)), hg.comp (by fun_prop) hmap, fun p hp q hq h => ?_,
    fun p hp => he.superset ⟨(p.1, d * (1 - p.2)), ⟨trivial, hI _ hp.2⟩, rfl⟩, Set.ext fun y => ?_,
    fun z => hg0 ⟨(z, 0), ⟨trivial, rfl⟩, by simp⟩, fun z s hs' => hs z _ (hI1 _ (hI _ hs'))⟩
  · have := Prod.ext_iff.1 (hgi (hmap hp) (hmap hq) h)
    exact Prod.ext this.1 (by linarith [mul_left_cancel₀ hd.ne' this.2])
  · rw [he]
    constructor
    · rintro ⟨⟨z, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
      have h0 : d * (1 - 0) ∈ Icc (-w) w := hI 0 ⟨le_rfl, zero_le_one⟩
      refine ⟨⟨(z, d * (1 - 0)), ⟨trivial, h0⟩, rfl⟩, ?_⟩
      rw [hs z _ (hI1 _ h0), sub_zero, mul_one]
    · rintro ⟨⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, hy⟩
      rw [hs z t (hI1 t ht)] at hy
      exact ⟨(z, 0), ⟨trivial, rfl⟩, by simp [hy]⟩

end Canon.Sutured.Piece

end
