/-
Helper lemmas for the infinite image of the quantum representations: the picture of the full
twist of three strands across the bridge in which the strands `far` and `inn` are turned back,
together with the strand `out`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTripleCapB
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCollar
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeShadowB
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockNeck

/-!
# The picture with the turn-backs of `far` and `inn` across the bridge

The full twist of the three strands across the bridge is a combination of five pictures
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`).  In one of them the strands `far`
and `inn` are turned back over the zone `B` of heights and the strand `out`, which belongs to
the annulus `v₁` about the hole `0`, runs straight.  This file shows that a framed link with
this picture has the class of the lift of the annulus `u` round both holes together with the
annulus `v₁`.

The two bands with the turn-backs form a link of a smaller neighbourhood of the handlebody with
the class of `u` (`Surface.StandardModel.exists_mk_bridgeCapB_eq`), but no isotopy of them is
known, so the remaining band cannot be moved next to them by an isotopy of the whole link.
Instead the remaining band is made round and pushed into the collar between the two
neighbourhoods, where it is a spectator of the relation; then it is brought back to `v₁` beside
the annulus `u`.

## Main results

* `Surface.StandardModel.tripleBand_zero_inter_image_cyl`: the first band of the bridge triple
  meets the image of the cylinder of the model chart in the image of the strip `out`.
* `Surface.StandardModel.mk_eq_of_image_val_eq_picB`: the class of a link which shows the three
  bands of the bridge triple outside the cylinder and the picture with the turn-backs of `far`
  and `inn` inside is the class of the lift of `u ∪ v₁`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-! ### The band `out` in the cylinder -/

/-- The first band of the bridge triple meets the image of the cylinder of the model chart of
the bridge arm in the image of the strip `out`. -/
theorem tripleBand_zero_inter_image_cyl (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / (100 * g)) (hδ' : δ ≤ 1 / (10 * g)) :
    tripleBand g w 0 ∩ bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g))) =
      bridgeModelChart g '' ((StripTube.strip (fun _ => outPos (1 / (20 * g)))
        fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 16 * s ≤ 1 := by
    rw [hsdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have hCcyl : cyl (Icc (-δ) δ) (16 * s) = TwoStrand.cylinder δ (16 * s) :=
    cyl_Icc_eq_cylinder δ (by positivity)
  have hcylZ : TwoStrand.cylinder δ (16 * s) ⊆ twistBall (1 / (9 * g)) (4 + ε) :=
    cylinder_subset_twistBall_of_le_one hg hε hδ' (by positivity) hs1
  have hdict := (disjoint_tripleBand_and_mem_iff hg hε hε' hw hw').2 0
  have e1 : (outPos s).im = 0 := by simp [outPos]
  have e2 : (outPos s).re = -(3 * s) := by simp [outPos]
  have key : ∀ m ∈ cyl (Icc (-δ) δ) (16 * s), (bridgeModelChart g m ∈ tripleBand g w 0 ↔
      m ∈ (StripTube.strip (fun _ => outPos s) fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)) := by
    intro m hm
    have hmZ : m ∈ twistBall (1 / (9 * g)) (4 + ε) := hcylZ (hCcyl ▸ hm)
    have hrot : !₂[m 0, -m 2, m 1] ∈ twistBall (1 / (9 * g)) (4 + ε) := by
      rw [← rotAxis_pi_div_two]
      exact rotAxis_mem_twistBall _ hmZ
    have h0 : |m 0| ≤ δ := abs_le.2 hm.1
    rw [bridgeModelChart_apply, hdict _ hrot (h0.trans hδ'), mem_inter_iff,
      mem_strip_const_iff hw, mem_slab]
    have e3 : (3 : ℝ) / (20 * g) = 3 * s := by rw [hsdef]; ring
    rw [e1, e2]
    show (-m 2 = 0 ∧ |m 1 - -(3 / (20 * g))| ≤ w) ↔ _
    rw [neg_eq_zero, e3]
    exact ⟨fun h => ⟨h, hm.1⟩, fun h => h.1⟩
  ext x
  constructor
  · rintro ⟨hx, m, hm, rfl⟩
    exact ⟨m, (key m hm).1 hx, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have hmC : m ∈ cyl (Icc (-δ) δ) (16 * s) := by
      refine ⟨hm.2, ?_⟩
      obtain ⟨h2, h1⟩ := (mem_strip_const_iff hw).1 hm.1
      rw [e1] at h2
      rw [e2] at h1
      have hn : ‖cx m‖ ^ 2 = m 1 ^ 2 + m 2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        show m 1 * m 1 + m 2 * m 2 = _
        ring
      have h3 := abs_le.1 h1
      have hw8 : w ≤ s := by
        have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
        rw [e] at hw'
        linarith
      have : ‖cx m‖ ^ 2 ≤ (16 * s) ^ 2 := by
        rw [hn, h2]
        nlinarith
      exact (abs_le_of_sq_le_sq' this (by positivity)).2
    exact ⟨(key m hmC).2 hm, m, hmC, rfl⟩

/-! ### The link with the turn-backs of `far` and `inn` -/

/-- **The link with the turn-backs of `far` and `inn` is `u ∪ v₁`.**  Let `K₃` be a framed link
of the neighbourhood of the handlebody which, outside the image of the cylinder of the model
chart of the bridge arm, is the three bands of the bridge triple and, inside, shows the picture
with the turn-backs of `far` and `inn`.  If `A⁴ - 1` and `A⁴ + 1` are units, the class of `K₃`
is the class of the lift `N₀` of the annulus round both holes and of the annulus `v₁`. -/
theorem mk_eq_of_image_val_eq_picB (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hw : 0 < w) (hws : 32 * w ≤ 1 / (20 * g)) (hwa : 560 * w ≤ 3 * (1 / (12 * g)))
    (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {K₃ N₀ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hK₃ : Subtype.val '' (K₃ : Set (handleNbhd hg ε)) =
      ((⋃ i, tripleBand g w i) \
          bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' picB (1 / (20 * g)) w (1 / (12 * g)) δ)
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A K₃ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N₀ := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  set a : ℝ := 1 / (12 * g) with hadef
  have ha0 : 0 < a := by positivity
  have hw8 : 8 * w ≤ s := by linarith
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  -- the smaller neighbourhood
  have hε2 : 0 < ε / 2 := by positivity
  have hε2' : ε / 2 ≤ 1 / (3 * g) := by linarith
  have hlt : ε / 2 < ε := by linarith
  have hVU : handleNbhd hg (ε / 2) ≤ handleNbhd hg ε := fun q hq =>
    lt_of_lt_of_le (show defect g q < ε / 2 * handleWeight g q from hq)
      (mul_le_mul_of_nonneg_right hlt.le (handleWeight_pos hg q).le)
  have hU0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε
  have hV0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg (ε / 2) : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε2
  -- the link `u` of the smaller neighbourhood and the pair with its turn-backs
  have hu := annuliInRegion_neckAnnulus hg
  obtain ⟨Nu, hNu⟩ := exists_framedLink_opens_sheet hu.isBandFamily_clampBand hu.clampBand_mem
    (U := handleNbhd hg (ε / 2)) fun i p =>
      sheetChart_mem_of_abs_le_one hV0 (p := (_, 1)) (hu.clampBand_mem i p) (by rw [abs_one])
  rw [hu.bandSet_clampBand] at hNu
  have hNu' : Subtype.val '' (Nu : Set (handleNbhd hg (ε / 2))) = sheet g 1 '' neckAnnulus g := by
    rw [hNu]
    congr 1
    ext z
    simp [neckAnnulus]
  obtain ⟨Xe, hXe, hkey⟩ := exists_mk_bridgeCapB_eq hg hε2 hε2' A hA₁ hA₂ hw hws hwa hδ hδ' hNu'
  -- the link `K₃` is the pair with its turn-backs together with the band `out`
  have hband0 := tripleBand_zero_inter_image_cyl hg hε hε' hw hw100 hδ' (δ := δ)
  have hK₃' : Subtype.val '' (K₃ : Set (handleNbhd hg ε)) =
      Subtype.val '' (Xe : Set (handleNbhd hg (ε / 2))) ∪ tripleBand g w 0 := by
    have h3 : (⋃ i, tripleBand g w i) =
        tripleBand g w 0 ∪ (tripleBand g w 1 ∪ tripleBand g w 2) := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      constructor
      · rintro (h | h | h | ⟨i, -⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact i.elim0
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    rw [hK₃, hXe, bridgeCapB, picB_eq_union_duoCapB hw hw8, image_union, ← hband0, h3]
    ext x
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  -- the ring in the collar and the links of the larger neighbourhood
  obtain ⟨S, hS⟩ := exists_framedLink_collarRing hg hε2.le (U := handleNbhd hg ε)
    (collarRing_subset_handleSet hg hε2.le hlt)
  have hSV : Disjoint ((handleNbhd hg (ε / 2) : TopologicalSpace.Opens _) :
      Set (EuclideanSpace ℝ (Fin 3))) (Subtype.val '' (S : Set (handleNbhd hg ε))) := by
    rw [hS]
    exact disjoint_handleSet_collarRing hg hε2.le
  obtain ⟨M₁, hM₁⟩ := FramedLink.exists_union_of_le hVU Xe S hSV
  obtain ⟨M₂, hM₂⟩ := FramedLink.exists_union_of_le hVU Nu S hSV
  obtain ⟨F, hF⟩ := Xe.exists_opens_of_image_subset (V := handleNbhd hg ε) (by
    rintro _ ⟨q, -, rfl⟩
    exact hVU q.2)
  obtain ⟨NuU, hNuU⟩ := Nu.exists_opens_of_image_subset (V := handleNbhd hg ε) (by
    rintro _ ⟨q, -, rfl⟩
    exact hVU q.2)
  -- the pair with its turn-backs stays away from the band `out`
  have hF₁ : Disjoint (Subtype.val '' (F : Set (handleNbhd hg ε))) (innerSweep g w) := by
    rw [hF, hXe, bridgeCapB]
    refine Disjoint.union_left (Disjoint.mono_left sdiff_subset (Disjoint.union_left ?_ ?_)) ?_
    · exact disjoint_tripleBand_innerSweep hg hw hw100 (by decide)
    · exact disjoint_tripleBand_innerSweep hg hw hw100 (by decide)
    · exact disjoint_image_duoCapB_innerSweep hg hw hws ha0 hδ hδ'
  have hF₂ : ∀ q ∈ Subtype.val '' (F : Set (handleNbhd hg ε)),
      3 / 2 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖ := by
    intro q hq
    rw [hF, hXe, bridgeCapB] at hq
    rcases hq with ⟨h | h, -⟩ | ⟨p, hp, rfl⟩
    · exact le_norm_planeProj_sub_of_mem_tripleBand hg hw hw100 (by decide) h
    · exact le_norm_planeProj_sub_of_mem_tripleBand hg hw hw100 (by decide) h
    · exact le_norm_planeProj_sub_of_mem_duoCapB hg hw hws ha0 hδ hδ' hp
  -- the band `out` is made round, then carried to the collar
  obtain ⟨S₁, hS₁⟩ := exists_framedLink_holeAnnulus_zero hg hε
  have hFS : Disjoint (F : Set (handleNbhd hg ε)) (S₁ : Set (handleNbhd hg ε)) := by
    rw [Set.disjoint_left]
    intro q hqF hqS
    refine Set.disjoint_left.1 hF₁ (mem_image_of_mem _ hqF)
      (image_holeAnnulus_subset_innerSweep hg hw.le ?_)
    rw [← hS₁]
    exact mem_image_of_mem _ hqS
  have hMv : Subtype.val '' ((F.union S₁ : FramedLink (𝓡 3) (handleNbhd hg ε)) :
      Set (handleNbhd hg ε)) = Subtype.val '' (F : Set (handleNbhd hg ε)) ∪
        sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5) := by
    rw [FramedLink.coe_union hFS, image_union, hS₁]
  have iso₁ : K₃.BandIsotopic (F.union S₁) :=
    bandIsotopic_union_holeAnnulus_of_innerSweep hg hw hw100 hU0 hF₁
      (by rw [hK₃', hF]; rfl) hMv
  have iso₂ : M₁.IsotopicB (F.union S₁) := isotopicB_union_holeAnnulus_of_collarRing hg hε2 hlt
    (U := handleNbhd hg ε) subset_rfl hF₂ (by rw [hM₁, hF, hS]) hMv
  -- the relation with the ring as a spectator
  have hmid := SkeinModule.mk_union_eq_of_mk_eq (Manifold.Orientation.euclidean 3) hVU S hSV
    hkey hM₁ hM₂
  -- the ring comes down to the annulus `v₁`
  have hFu : ∀ q ∈ Subtype.val '' (NuU : Set (handleNbhd hg ε)),
      3 / 2 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖ := by
    intro q hq
    rw [hNuU, hNu'] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [planeProj_sheet]
    exact (lt_norm_sub_holeCentre_of_mem_neckAnnulus hg0 hz).le
  have iso₃ : M₂.IsotopicB N₀ := isotopicB_union_holeAnnulus_of_collarRing hg hε2 hlt
    (U := handleNbhd hg ε) subset_rfl hFu (by rw [hM₂, hNuU, hS])
    (by rw [hN₀, hNuU, hNu', image_union])
  rw [SkeinModule.mk_eq_of_isotopic _ R A iso₁.isotopic,
    ← SkeinModule.mk_eq_of_isotopic _ R A iso₂, hmid, SkeinModule.mk_eq_of_isotopic _ R A iso₃]

end Surface.StandardModel
