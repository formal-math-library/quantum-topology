/-
The three strands across the bridge as a picture in the model chart of the bridge arm.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriple
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeDictionary
import Canon.Lemmas.Skein.ChartOfDet
import Canon.Lemmas.Skein.TripleTwistPicture

/-!
# The three strands across the bridge as a setting of the full twist of three strands

The middle link of the three-dimensional block of the standard handlebody is isotopic to a
framed link `K` which crosses the bridge arm in three straight strips
(`Surface.StandardModel.exists_bridge_triple`).  This file reads `K` and its image under the
bridge twist in the language of pictures in a solid cylinder of a chart: in the model chart of
the bridge arm, on the cylinder of radius `16 s`, `s = 1 / (20 g)`, over the heights `[-δ, δ]`,
the bands of `K` are a setting of the full twist of three strands
(`Skein.TripleTwist.IsTripleSetting`): they show the static triple of strips `out`, `far`,
`inn`, with lengthwise windows in all three, and the image of `K` under the bridge twist shows
the image of the static triple under the model twist
`Surface.axisTwist (Surface.twistAngle (1 / (12 g)))`, with the same outside part.

## Main statements

* `Skein.StripTube.cyl_Icc_eq_cylinder`, `Skein.StripTube.mem_strip_const_iff`: the two
  descriptions of a solid cylinder and of a straight strip.
* `Surface.StandardModel.exists_isTripleSetting_bridge`: the setting of the three strands and
  the picture of their twist, with the core lines of the bands.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

/-- The solid cylinder of radius `R` over the heights `[-δ, δ]` is the model cylinder of
half-length `δ` and radius `R`. -/
theorem cyl_Icc_eq_cylinder (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    cyl (Icc (-δ) δ) R = TwoStrand.cylinder δ R := by
  ext p
  have h1 : ‖cx p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show p 1 * p 1 + p 2 * p 2 = _
    ring
  rw [TwoStrand.mem_cylinder, ← h1, abs_le]
  show (p 0 ∈ Icc (-δ) δ ∧ ‖cx p‖ ≤ R) ↔ _
  rw [mem_Icc, sq_le_sq₀ (norm_nonneg _) hR]

/-- The straight strip about the constant centre line `q` with the constant real half-width
`w`: the points of the line through `q` parallel to the real axis within `w` of `q`. -/
theorem mem_strip_const_iff {q : ℂ} {w : ℝ} (hw : 0 < w) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ strip (fun _ => q) (fun _ => (w : ℂ)) ↔ p 2 = q.im ∧ |p 1 - q.re| ≤ w := by
  rw [mem_strip]
  constructor
  · rintro ⟨t, ht, h⟩
    have hre : p 1 = q.re + t * w := by
      have := congrArg Complex.re h
      simpa [cx] using this
    have him : p 2 = q.im := by
      have := congrArg Complex.im h
      simpa [cx] using this
    refine ⟨him, ?_⟩
    rw [hre, add_sub_cancel_left, abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_left hw.le ht
  · rintro ⟨him, hre⟩
    refine ⟨(p 1 - q.re) / w, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact hre
    · apply Complex.ext
      · simp [cx]
        field_simp
        ring
      · simp [cx, him]

end Skein.StripTube

namespace Surface.StandardModel

open Skein Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- The static triple of strips of half-width `w` in coordinates: `out` and `far` lie in the
plane `p 2 = 0` about the lines `p 1 = ∓3s`, and `inn` lies in the plane `p 2 = 4s` about the
line `p 1 = 0`. -/
theorem mem_triPic_pos_iff {s w δ : ℝ} (hw : 0 < w) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ triPic w δ (fun k _ => pos s k) (fun _ _ => 0) ↔ |p 0| ≤ δ ∧
      ((p 2 = 0 ∧ |p 1 + 3 * s| ≤ w) ∨ (p 2 = 0 ∧ |p 1 - 3 * s| ≤ w) ∨
        (p 2 = 4 * s ∧ |p 1| ≤ w)) := by
  have hstrip : ∀ q : ℂ, (p ∈ strip (fun _ => q) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = q.im ∧ |p 1 - q.re| ≤ w := by
    intro q
    have e : (fun _ : ℝ => Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) =
        fun _ => (w : ℂ) := by
      funext y
      simp
    rw [e]
    exact mem_strip_const_iff hw
  have h0 : (p ∈ strip (fun _ => pos s 0) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = 0 ∧ |p 1 + 3 * s| ≤ w := by
    have h := hstrip (pos s 0)
    have e1 : (pos s 0).im = 0 := by simp [outPos]
    have e2 : (pos s 0).re = -(3 * s) := by simp [outPos]
    rw [e1, e2, sub_neg_eq_add] at h
    exact h
  have h1 : (p ∈ strip (fun _ => pos s 1) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = 0 ∧ |p 1 - 3 * s| ≤ w := by
    have h := hstrip (pos s 1)
    have e1 : (pos s 1).im = 0 := by simp [farPos]
    have e2 : (pos s 1).re = 3 * s := by simp [farPos]
    rw [e1, e2] at h
    exact h
  have h2 : (p ∈ strip (fun _ => pos s 2) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = 4 * s ∧ |p 1| ≤ w := by
    have h := hstrip (pos s 2)
    have e1 : (pos s 2).im = 4 * s := by simp [innPos]
    have e2 : (pos s 2).re = 0 := by simp [innPos]
    rw [e1, e2, sub_zero] at h
    exact h
  rw [mem_triPic, mem_Icc, ← abs_le]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (h0.1 hk)
    · exact Or.inr (Or.inl (h1.1 hk))
    · exact Or.inr (Or.inr (h2.1 hk))
  · rintro (h | h | h)
    · exact ⟨0, h0.2 h⟩
    · exact ⟨1, h1.2 h⟩
    · exact ⟨2, h2.2 h⟩

/-- **The three strands across the bridge as a setting of the full twist.**  Let `g ≥ 2`,
`s = 1 / (20 g)`, `0 < w ≤ s / 8` and `1 / (12 g) ≤ δ ≤ 1 / (10 g)`, and let `N` be a framed
link of the neighbourhood of the standard handlebody which is the lift to the upper sheet of the
three round annuli `v₁`, `v₁'` about the hole `0` and `v₂` about the hole `1`.  Then there are a
chart `c` of the neighbourhood on the slab `Surface.twistBall (1 / (9 g)) (4 + ε)` of a ball,
with the values of the model chart of the bridge arm, a framed link `K` isotopic to `N`, swept
out by three bands `β`, and the part `O` of `K` outside the image of the solid cylinder of
radius `16 s` over the heights `[-δ, δ]`, which form a setting of the full twist of three
strands: the bands show in this cylinder the static triple of strips of half-width `w`, each of
them a lengthwise window of a band.  The image `KT` of `K` under the bridge twist shows, with
the same outside part `O`, the image of the static triple under the twist
`Surface.axisTwist (Surface.twistAngle (1 / (12 g)))` of the model.  As a set each band of `K`
is a planar annulus with a straight side about the centre of its hole, with the columns of the
plane rescaled, lifted to the level of the band and bent in the central box; the core line of
each band runs, under the same map, along the core line of the ring band between the two curves
of its annulus. -/
theorem exists_isTripleSetting_bridge (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hw : 0 < w) (hw' : 8 * w ≤ 1 / (20 * g)) (hδ : 1 / (12 * g) ≤ δ)
    (hδ' : δ ≤ 1 / (10 * g)) {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5))) :
    ∃ (c : EuclideanSpace ℝ (Fin 3) → handleNbhd hg ε)
      (c' : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)) (O : Set (handleNbhd hg ε))
      (β : Fin 3 → ℝ × ℝ → handleNbhd hg ε) (K KT : FramedLink (𝓡 3) (handleNbhd hg ε)),
      IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β (1 / (20 * g)) w δ ∧
      (∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
        (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p) ∧
      (K : Set (handleNbhd hg ε)) = bandSet β ∧
      O = (K : Set (handleNbhd hg ε)) \ c '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g))) ∧
      (K : Set (handleNbhd hg ε)) =
        O ∪ c '' triPic w δ (fun k _ => pos (1 / (20 * g)) k) (fun _ _ => 0) ∧
      N.IsotopicB K ∧
      (KT : Set (handleNbhd hg ε)) = bridgeTwist hg hε hε' '' (K : Set (handleNbhd hg ε)) ∧
      (KT : Set (handleNbhd hg ε)) = O ∪ c '' (axisTwist (twistAngle (1 / (12 * g))) ''
        triPic w δ (fun k _ => pos (1 / (20 * g)) k) fun _ _ => 0) ∧
      (∀ i, Subtype.val '' Skein.band β i =
        (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
          (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
          Skein.PlanarAnnuli.starAnnulus (tripleCentre g i)
            (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
            (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i))) ∧
      ∀ (i : Fin 3) (x : ℝ), ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
        sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
          (ringBand (tripleCentre g i)
            (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
            (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)) (σ, 0),
            tripleLevel g i))) := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set Z := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hZdef
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 16 * s ≤ 1 := by
    rw [hsdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have hws : 8 * w ≤ s := hw'
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hsdef]; ring
  have e4 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  set C := cyl (Icc (-δ) δ) (16 * s) with hCdef
  set P := triPic w δ (fun k _ => pos s k) (fun _ _ => 0) with hPdef
  -- the link with three straight strands
  obtain ⟨K, β, hβ, hK, iso, win0, win1, win2, hdict, hplane, hcore⟩ :=
    exists_bridge_triple_cores hg hε hε' hw hw100
    (U := handleNbhd hg ε) (defect_nonpos_subset_handleSet hg hε) hN
  -- the chart
  have hZ0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Z := by
    refine ⟨?_, ?_⟩
    · simp only [PiLp.zero_apply, abs_zero]
      positivity
    · simp only [norm_zero]
      nlinarith
  obtain ⟨c, c', hcχ, hc, -⟩ := IsChartOn.exists_of_contDiffOn_opens (handleNbhd hg ε)
    (isOpen_twistBall _ _) ⟨0, hZ0⟩ (contDiffOn_bridgeModelChart hg hε hε')
    (mapsTo_bridgeModelChart hg hε hε')
    (fun p hp => det_fderiv_bridgeModelChart_pos hg hε hε' hp) (injOn_bridgeModelChart hg hε hε')
  -- the cylinder
  have hCcyl : C = TwoStrand.cylinder δ (16 * s) := cyl_Icc_eq_cylinder δ (by positivity)
  have hcylZ : TwoStrand.cylinder δ (16 * s) ⊆ Z :=
    cylinder_subset_twistBall_of_le_one hg hε hδ' (by positivity) hs1
  have hCZ : C ⊆ Z := hCcyl ▸ hcylZ
  -- the picture in coordinates
  have hPmem : ∀ m : EuclideanSpace ℝ (Fin 3), m ∈ P ↔ |m 0| ≤ δ ∧
      ((m 2 = 0 ∧ |m 1 + 3 * s| ≤ w) ∨ (m 2 = 0 ∧ |m 1 - 3 * s| ≤ w) ∨
        (m 2 = 4 * s ∧ |m 1| ≤ w)) := by
    intro m
    rw [hPdef]
    exact mem_triPic_pos_iff hw
  have hPcyl : P ⊆ TwoStrand.cylinder δ (16 * s) := by
    intro m hm
    obtain ⟨h0, h⟩ := (hPmem m).1 hm
    refine ⟨h0, ?_⟩
    rcases h with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
    · rw [h2]
      obtain ⟨h3, h4⟩ := abs_le.1 h1
      nlinarith
    · rw [h2]
      obtain ⟨h3, h4⟩ := abs_le.1 h1
      nlinarith
    · rw [h2]
      obtain ⟨h3, h4⟩ := abs_le.1 h1
      nlinarith
  have hPC : P ⊆ C := hCcyl ▸ hPcyl
  -- the dictionary in the model chart
  have hdictM : ∀ m ∈ Z, |m 0| ≤ δ →
      (bridgeModelChart g m ∈ Subtype.val '' (K : Set (handleNbhd hg ε)) ↔ m ∈ P) := by
    intro m hm h0
    have hrot : !₂[m 0, -m 2, m 1] ∈ Z := by
      rw [← rotAxis_pi_div_two]
      exact rotAxis_mem_twistBall _ hm
    rw [bridgeModelChart_apply, hdict _ hrot (h0.trans hδ'), hPmem, e3, e4]
    show (-m 2 = 0 ∧ |m 1 + 3 * s| ≤ w) ∨ (-m 2 = -(4 * s) ∧ |m 1| ≤ w) ∨
      (-m 2 = 0 ∧ |m 1 - 3 * s| ≤ w) ↔ _
    rw [neg_eq_zero, neg_inj]
    constructor
    · rintro (h | h | h)
      · exact ⟨h0, Or.inl h⟩
      · exact ⟨h0, Or.inr (Or.inr h)⟩
      · exact ⟨h0, Or.inr (Or.inl h)⟩
    · rintro ⟨-, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  -- the three set conditions
  have hin := image_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (K : Set (handleNbhd hg ε))) hPcyl fun p hp => hdictM p (hcylZ hp) hp.1
  have hinT := image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (K : Set (handleNbhd hg ε))) hε hε' hδ hcylZ hPcyl hdictM
  have hout := image_diff_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (K : Set (handleNbhd hg ε))) hε hε' hδ hcylZ hPcyl hdictM
  have hinj : Function.Injective
      (Subtype.val : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)) := Subtype.val_injective
  have hval : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ Z →
      Subtype.val '' (c '' S) = bridgeModelChart g '' S := fun S hS =>
    image_val_image_of_eqOn hcχ hS
  have hKC : (K : Set (handleNbhd hg ε)) ∩ c '' C = c '' P := by
    apply hinj.image_injective
    rw [image_inter hinj, hval C hCZ, hval P (hPC.trans hCZ), hCcyl]
    exact hin
  -- the twisted link
  have hT := (bridgeTwist hg hε hε').contMDiff
  have hTi := (bridgeTwist hg hε hε').injective
  have hTo := preserves_bridgeTwist hg hε hε'
  have hKT : ((K.map (bridgeTwist hg hε hε') : FramedLink (𝓡 3) (handleNbhd hg ε)) :
      Set (handleNbhd hg ε)) = bridgeTwist hg hε hε' '' (K : Set (handleNbhd hg ε)) :=
    FramedLink.coe_map hT hTi hTo K
  have hTP : axisTwist (twistAngle (1 / (12 * (g : ℝ)))) '' P ⊆ Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact hcylZ ((TwoStrand.axisTwist_mem_cylinder_iff _).2 (hPcyl hp))
  -- the windows
  have hwin : ∀ (ι : Fin 3) (W X : ℝ) (q : ℂ), q = ⟨X, -W⟩ → ‖q‖ + w ≤ 16 * s →
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β ι (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, W, X + w * t]) →
      HasWindow c β (-δ) δ (fun _ => q) fun _ => (w : ℂ) := by
    intro ι W X q hq hqs hβι
    refine ⟨ι, -(5 * g * δ / 2), 5 * g * δ, 1, abs_one, by positivity, fun x hx t ht => ?_⟩
    have hx4 : |-(5 * g * δ / 2) + 5 * g * δ * x| ≤ 1 / 4 := by
      have h1 : 5 * g * δ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hδ' (by positivity : (0 : ℝ) ≤ 5 * g)
        have e : 5 * (g : ℝ) * (1 / (10 * g)) = 1 / 2 := by field_simp; norm_num
        linarith
      have h2 : (0 : ℝ) < 5 * g * δ := by positivity
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    have hy : |-δ + (δ - -δ) * x| ≤ δ := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    have hmem : pt (-δ + (δ - -δ) * x) (q + t * (w : ℂ)) ∈ Z := by
      apply hCZ
      refine ⟨abs_le.1 hy, ?_⟩
      show ‖q + (t : ℂ) * (w : ℂ)‖ ≤ 16 * s
      have h1 : ‖(t : ℂ) * (w : ℂ)‖ ≤ w := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hw]
        exact mul_le_of_le_one_left hw.le (abs_le.2 ht)
      exact (norm_add_le _ _).trans (by linarith)
    apply Subtype.ext
    rw [hcχ _ hmem, one_mul, hβι _ _ hx4 (abs_le.2 ht), bridgeModelChart_apply]
    congr 1
    ext j
    fin_cases j
    · show 2 / (5 * (g : ℝ)) * (-(5 * g * δ / 2) + 5 * g * δ * x) = -δ + (δ - -δ) * x
      field_simp
      ring
    · show W = -(q + (t : ℂ) * (w : ℂ)).im
      rw [hq]
      simp
    · show X + w * t = (q + (t : ℂ) * (w : ℂ)).re
      rw [hq]
      simp [mul_comm]
  have hKO : (K : Set (handleNbhd hg ε)) = (K : Set (handleNbhd hg ε)) \ c '' C ∪ c '' P := by
    rw [← hKC]
    exact (sdiff_union_inter _ _).symm
  have hwins : ∀ k, HasWindow c β (-δ) δ (fun _ => pos s k) fun _ => (w : ℂ) := by
    intro k
    fin_cases k
    · refine hwin 0 0 (-(3 / (20 * g))) (outPos s) ?_ ?_ win0
      · rw [e3]
        apply Complex.ext <;> simp [outPos]
      · have h1 : ‖outPos s‖ = 3 * s := by
          rw [outPos, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          simp
        rw [h1]
        linarith
    · refine hwin 2 0 (3 / (20 * g)) (farPos s) ?_ ?_ win2
      · rw [e3]
        apply Complex.ext <;> simp [farPos]
      · have h1 : ‖farPos s‖ = 3 * s := by
          rw [farPos, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          simp
        rw [h1]
        linarith
    · refine hwin 1 (-(1 / (5 * g))) 0 (innPos s) ?_ ?_ fun x t hx ht => ?_
      · rw [e4]
        apply Complex.ext <;> simp [innPos]
      · have h1 : ‖innPos s‖ = 4 * s := by
          rw [innPos, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          simp
        rw [h1]
        linarith
      · rw [zero_add]
        exact win1 x t hx ht
  refine ⟨c, c', (K : Set (handleNbhd hg ε)) \ c '' C, β, K, K.map (bridgeTwist hg hε hε'),
    ⟨hc, fun p hp => ?_, hCZ, disjoint_sdiff_left, hs0, hw, hws, hδ0, ⟨hβ, ?_, hPC⟩, hwins⟩,
    hcχ, hK, rfl, hKO, iso, hKT, ?_, hplane, hcore⟩
  · have hev : (fun q => (c q : EuclideanSpace ℝ (Fin 3))) =ᶠ[nhds p] bridgeModelChart g := by
      filter_upwards [(isOpen_twistBall _ _).mem_nhds hp] with y hy using hcχ y hy
    rw [hev.fderiv_eq]
    exact det_fderiv_bridgeModelChart_pos hg hε hε' hp
  · rw [← hK]
    exact hKO
  · apply hinj.image_injective
    rw [hKT, image_union, hval _ hTP, image_sdiff hinj, hval C hCZ, hCcyl, ← hinT, hout]
    exact (sdiff_union_inter _ _).symm

end Surface.StandardModel
