/-
Helper lemmas for the infinite image of the quantum representations: the picture of the full
twist of three strands across the bridge in which the strands `far` and `inn` are turned back.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePair
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeAction
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriplePicture
import Canon.Lemmas.Skein.TripleTwistDuoOpens

/-!
# The turn-backs of the strands `far` and `inn` across the bridge

The full twist of the three strands across the bridge is a combination of five pictures
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`).  In one of them the strands `far`
and `inn`, which belong to the annulus `v₂` about the hole `1` and to the lowered annulus `v₁'`
about the hole `0`, are turned back over the zone `B` of heights, and the strand `out` runs
straight.  This file shows that the two bands with the turn-backs, taken alone, form a framed
link with the class of the lift of the annulus round both holes.

No planar isotopy of the turned-back pair is needed.  The relation of the pair twisted about
the axis (`Skein.SkeinModule.exists_mk_duoTwist_eq_opens`), applied to the two bands alone,
expresses the class of the turned-back pair through the classes of the pair and of its image
under the bridge twist; the bridge twist on the annuli `v₁`, `v₂`
(`Surface.StandardModel.map_bridgeTwist_mk_holeAnnuli`) expresses the class of the lift of the
annulus round both holes through the same two classes, the pair of bands being isotopic to
`v₁`, `v₂`.  Since `A⁶ - A²` is a unit the two classes agree.

## Main results

* `Surface.StandardModel.isotopicB_bridge_pair_inn`: the lift of the annuli `v₁` and `v₂` is
  isotopic to the second and the third band of the bridge triple.
* `Surface.StandardModel.bridgeCapB`: the second and the third band of the bridge triple with
  their strands across the bridge turned back over the zone `B`, as a subset of `ℝ³`.
* `Surface.StandardModel.exists_mk_bridgeCapB_eq`: it is a framed link of the neighbourhood of
  the handlebody with the class of the lift of the annulus round both holes.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- **The second and the third band of the bridge, alone.**  The framed link which is the lift
to the upper sheet of the round annuli `v₁` about the hole `0` and `v₂` about the hole `1` is
isotopic to the framed link which is the union of the second and the third band of the bridge
triple: without the annulus `v₁` the annulus `v₁'` shrinks to it. -/
theorem isotopicB_bridge_pair_inn (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N S : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' holeAnnuli g)
    (hS : Subtype.val '' (S : Set U) = tripleBand g η 1 ∪ tripleBand g η 2) :
    N.IsotopicB S := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hι : Injective (![1, 2] : Fin 2 → Fin 3) := by decide
  -- two round regions about the centres of the holes `0` and `1`
  set c : Fin 2 → ℂ := fun j => tripleCentre g (![1, 2] j) with hcdef
  have hc0 : c 0 = (holeCentre g 0 : ℂ) := by
    show ((sideCentre g 1 : ℝ) : ℂ) = _
    rw [sideCentre_one hg0]
  have hc1 : c 1 = (holeCentre g 1 : ℂ) := by
    show ((sideCentre g (-1) : ℝ) : ℂ) = _
    rw [sideCentre_neg_one hg0]
  have hdist : ‖c 0 - c 1‖ = 6 * holeRadius g := by
    rw [hc0, hc1, holeCentre_zero hg0, holeCentre_one hg0, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs,
      show neckCentre g - 3 * holeRadius g - (neckCentre g + 3 * holeRadius g) =
        -(6 * holeRadius g) by ring, abs_neg, abs_of_pos (by positivity)]
  have hreg : IsStarRegion c (fun (_ : Fin 2) (_ : ℝ) => 11 / 10 * holeRadius g)
      fun (_ : Fin 2) (_ : ℝ) => 19 / 10 * holeRadius g := by
    refine isStarRegion_const (fun _ => by positivity) (fun _ => by linarith) ?_
    intro i j z h1 h2 h3 h4
    by_contra hij
    have key : ‖c 0 - c 1‖ ≤ ‖z - c 0‖ + ‖z - c 1‖ := by
      have := norm_sub_le (z - c 1) (z - c 0)
      rw [sub_sub_sub_cancel_left] at this
      linarith
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h2' : ‖z - c 0‖ < 19 / 10 * holeRadius g := h2
      have h4' : ‖z - c 1‖ < 19 / 10 * holeRadius g := h4
      linarith
    · have h2' : ‖z - c 1‖ < 19 / 10 * holeRadius g := h2
      have h4' : ‖z - c 0‖ < 19 / 10 * holeRadius g := h4
      linarith
    · exact hij rfl
  have hΩ : ∀ (i : Fin 2) (s ρ' : ℝ), 11 / 10 * holeRadius g < ρ' →
      ρ' < 19 / 10 * holeRadius g → c i + (ρ' : ℂ) * curve s ∈ sheetRegion g := by
    intro i s ρ' h1 h2
    have key : ∀ e : ℝ, |e| = 1 → (sideCentre g e : ℂ) + (ρ' : ℂ) * curve s ∈ sheetRegion g :=
      fun e he => sideCentre_add_mem_sheetRegion hg he
        (by positivity : (0 : ℝ) ≤ 19 / 10 * holeRadius g) (by linarith) le_rfl (by linarith)
        (by linarith) (h2.trans_le (le_bulge he (by positivity) le_rfl s))
    fin_cases i
    · exact key 1 abs_one
    · exact key (-1) (by rw [abs_neg, abs_one])
  have hUs : ∀ (i : Fin 2) (s ρ' : ℝ), 11 / 10 * holeRadius g < ρ' →
      ρ' < 19 / 10 * holeRadius g → sheet g 1 (c i + (ρ' : ℂ) * curve s) ∈ U :=
    fun i s ρ' h1 h2 =>
      sheetChart_mem_of_abs_le_one hU (p := (_, 1)) (hΩ i s ρ' h1 h2) (by rw [abs_one])
  -- the round annuli `v₁`, `v₂` and the round annuli `v₁'`, `v₂`
  have hr₀ : IsStarRadii (fun (_ : Fin 2) (_ : ℝ) => 11 / 10 * holeRadius g)
      (fun (_ : Fin 2) (_ : ℝ) => 19 / 10 * holeRadius g)
      (fun (_ : Fin 2) (_ : ℝ) => 6 / 5 * holeRadius g)
      fun (_ : Fin 2) (_ : ℝ) => 7 / 5 * holeRadius g :=
    isStarRadii_const (fun _ _ => by linarith) (fun _ => by linarith) fun _ _ => by linarith
  have hr₁ : IsStarRadii (fun (_ : Fin 2) (_ : ℝ) => 11 / 10 * holeRadius g)
      (fun (_ : Fin 2) (_ : ℝ) => 19 / 10 * holeRadius g)
      (fun (j : Fin 2) (_ : ℝ) => tripleInner g (![1, 2] j))
      fun (j : Fin 2) (_ : ℝ) => tripleOuter g (![1, 2] j) := by
    refine isStarRadii_const (fun j _ => ?_) (fun j => ?_) fun j _ => ?_
    · fin_cases j
      · show 11 / 10 * holeRadius g < 8 / 5 * holeRadius g
        linarith
      · show 11 / 10 * holeRadius g < 6 / 5 * holeRadius g
        linarith
    · fin_cases j
      · show 8 / 5 * holeRadius g < 9 / 5 * holeRadius g
        linarith
      · show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g
        linarith
    · fin_cases j
      · show 9 / 5 * holeRadius g < 19 / 10 * holeRadius g
        linarith
      · show 7 / 5 * holeRadius g < 19 / 10 * holeRadius g
        linarith
  obtain ⟨N₁, hN₁⟩ := exists_framedLink_opens_sheet_star hreg hr₁ hΩ (U := U) hUs
  have hN' : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i : Fin 2,
      starAnnulus (c i) (fun _ => 6 / 5 * holeRadius g) fun _ => 7 / 5 * holeRadius g := by
    rw [hN, iUnion_starAnnulus_const c fun _ => by positivity]
    congr 1
    ext z
    simp only [holeAnnuli, mem_ofPred_eq, Fin.exists_fin_two, hc0, hc1, Fin.val_zero,
      Fin.val_one]
  have iso₁ : N.BandIsotopic N₁ := bandIsotopic_sheet_star hreg hr₀ hr₁ hΩ hUs hN' hN₁
  refine Relation.EqvGen.trans _ _ _ iso₁.isotopic
    (isotopicB_bridge_sub hg hη hη' hι hU hN₁ ?_)
  rw [hS, iUnion_fin_two_eq]
  rfl

/-- The static pair of strips `far`, `inn` of half-width `w` in coordinates: `far` lies in the
plane `p 2 = 0` about the line `p 1 = 3s`, and `inn` lies in the plane `p 2 = 4s` about the
line `p 1 = 0`. -/
theorem mem_duoPic_pos_iff {s w δ : ℝ} (hw : 0 < w) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) ↔ |p 0| ≤ δ ∧
      ((p 2 = 0 ∧ |p 1 - 3 * s| ≤ w) ∨ (p 2 = 4 * s ∧ |p 1| ≤ w)) := by
  have hstrip : ∀ q : ℂ, (p ∈ strip (fun _ => q) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = q.im ∧ |p 1 - q.re| ≤ w := by
    intro q
    have e : (fun _ : ℝ => Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) =
        fun _ => (w : ℂ) := by
      funext y
      simp
    rw [e]
    exact mem_strip_const_iff hw
  have h0 : (p ∈ strip (fun _ => duoPos s 0) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = 0 ∧ |p 1 - 3 * s| ≤ w := by
    have h := hstrip (duoPos s 0)
    have e1 : (duoPos s 0).im = 0 := by simp [farPos]
    have e2 : (duoPos s 0).re = 3 * s := by simp [farPos]
    rw [e1, e2] at h
    exact h
  have h1 : (p ∈ strip (fun _ => duoPos s 1) fun _ : ℝ =>
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (w : ℂ)) ↔ p 2 = 4 * s ∧ |p 1| ≤ w := by
    have h := hstrip (duoPos s 1)
    have e1 : (duoPos s 1).im = 4 * s := by simp [innPos]
    have e2 : (duoPos s 1).re = 0 := by simp [innPos]
    rw [e1, e2, sub_zero] at h
    exact h
  rw [mem_duoPic, mem_Icc, ← abs_le]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (h0.1 hk)
    · exact Or.inr (h1.1 hk)
  · rintro (h | h)
    · exact ⟨0, h0.2 h⟩
    · exact ⟨1, h1.2 h⟩

/-- The second and the third band of the bridge triple, of half-width `w` across the bridge,
with their strands `inn` and `far` across the bridge turned back over the zone `B`: the part
of the two bands outside the image under the model chart of the bridge arm of the cylinder of
half-length `δ` and radius `16/(20g)`, together with the image of the picture of the pair with
its turn-backs (`Skein.TripleTwist.duoCapB`). -/
def bridgeCapB (g : ℕ) (w δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ((tripleBand g w 1 ∪ tripleBand g w 2) \
      bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
    bridgeModelChart g '' duoCapB (1 / (20 * g)) w (1 / (12 * g)) δ

/-- **The turned-back pair `far`, `inn` is the annulus round both holes.**  Let `g ≥ 2`, let
`A⁴ - 1` and `A⁴ + 1` be units, `32 w ≤ 1/(20g)`, `560 w ≤ 3/(12g)` and
`1/(12g) < δ ≤ 1/(10g)`.  In the neighbourhood `handleNbhd hg ε` of the standard handlebody the
second and the third band of the bridge triple with their strands across the bridge turned
back over the zone `B` form a framed link, and its class in the skein module is the class of
the lift to the upper sheet of the annulus round the holes `0` and `1`. -/
theorem exists_mk_bridgeCapB_eq (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {w δ : ℝ} (hw : 0 < w) (hw' : 32 * w ≤ 1 / (20 * g))
    (hwa : 560 * w ≤ 3 * (1 / (12 * g))) (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {Nu : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hNu : Subtype.val '' (Nu : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g) :
    ∃ Le : FramedLink (𝓡 3) (handleNbhd hg ε),
      Subtype.val '' (Le : Set (handleNbhd hg ε)) = bridgeCapB g w δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Le =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Nu := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hU0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 16 * s ≤ 1 := by
    rw [hsdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hsdef]; ring
  have e4 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  set Z := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hZdef
  set P := duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) with hPdef
  -- the three bands, their windows and their strips
  obtain ⟨β, hβ, hwin, hplane, -⟩ := exists_tripleBand_bands hg hε hε' hw hw100
    (U := handleNbhd hg ε) hU0
  obtain ⟨-, hdict⟩ := disjoint_tripleBand_and_mem_iff hg hε hε' hw hw100
  -- the pair of the bands `far`, `inn`
  have hι : Injective (![2, 1] : Fin 2 → Fin 3) := by decide
  set b : Fin 2 → ℝ × ℝ → handleNbhd hg ε := fun j => β (![2, 1] j) with hbdef
  have hb : IsBandFamily (𝓡 3) b := hβ.reindex hι
  set J : FramedLink (𝓡 3) (handleNbhd hg ε) := ⟨bandSet b, 2, b, hb, rfl⟩ with hJdef
  have hJb : (J : Set (handleNbhd hg ε)) = bandSet b := rfl
  have hJval : Subtype.val '' (J : Set (handleNbhd hg ε)) =
      tripleBand g w 1 ∪ tripleBand g w 2 := by
    rw [hJb, bandSet_eq_iUnion, image_iUnion, iUnion_fin_two_eq, union_comm, ← hplane 1,
      ← hplane 2]
    rfl
  -- the pair is isotopic to the two round annuli
  have hv := annuliInRegion_holeAnnuli hg
  obtain ⟨Nv, hNv⟩ := exists_framedLink_opens_sheet hv.isBandFamily_clampBand hv.clampBand_mem
    (U := handleNbhd hg ε) fun i p =>
      sheetChart_mem_of_abs_le_one hU0 (p := (_, 1)) (hv.clampBand_mem i p) (by rw [abs_one])
  rw [hv.bandSet_clampBand] at hNv
  have hNv' : Subtype.val '' (Nv : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnuli g := hNv
  have hJN : SkeinModule.mk
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nv =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A J :=
    SkeinModule.mk_eq_of_isotopic _ R A (isotopicB_bridge_pair_inn hg hw hw100 hU0 hNv' hJval)
  -- the cylinder and the static pair
  have hCcyl : cyl (Icc (-δ) δ) (16 * s) = TwoStrand.cylinder δ (16 * s) :=
    cyl_Icc_eq_cylinder δ (by positivity)
  have hcylZ : TwoStrand.cylinder δ (16 * s) ⊆ Z :=
    cylinder_subset_twistBall_of_le_one hg hε hδ' (by positivity) hs1
  have hPC : P ⊆ cyl (Icc (-δ) δ) (16 * s) :=
    duoPic_subset_cyl hw.le (by linarith) fun k _ => (norm_duoPos_le hs0.le k).trans (by linarith)
  have hPcyl : P ⊆ TwoStrand.cylinder δ (16 * s) := hCcyl ▸ hPC
  -- the windows in the model chart
  have hx4 : ∀ t ∈ Icc (-δ) δ, |5 * g / 2 * t| ≤ 1 / 4 := by
    intro t ht
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * g / 2)]
    have h1 := mul_le_mul_of_nonneg_left ((abs_le.2 ht).trans hδ')
      (by positivity : (0 : ℝ) ≤ 5 * g / 2)
    have e : 5 * (g : ℝ) / 2 * (1 / (10 * g)) = 1 / 4 := by field_simp; norm_num
    linarith
  have hwin' : ∀ k : Fin 2, ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc (-1 : ℝ) 1,
      (b (id k) ((fun _ : Fin 2 => (0 : ℝ)) k + (fun _ : Fin 2 => 5 * (g : ℝ) / 2) k * t,
        (fun _ : Fin 2 => (1 : ℝ)) k * x) : EuclideanSpace ℝ (Fin 3)) =
        bridgeModelChart g (pt t (duoPos s k + x * w)) := by
    intro k t ht x hx
    rw [zero_add, one_mul, bridgeModelChart_apply]
    fin_cases k
    · show (β 2 (5 * g / 2 * t, x) : EuclideanSpace ℝ (Fin 3)) = _
      rw [hwin 2 _ _ (hx4 t ht) (abs_le.2 hx)]
      congr 1
      ext j
      fin_cases j
      · show 2 / (5 * (g : ℝ)) * (5 * g / 2 * t) = t
        field_simp
      · show (0 : ℝ) = -(farPos s + (x : ℂ) * (w : ℂ)).im
        simp [farPos]
      · show 3 / (20 * (g : ℝ)) + w * x = (farPos s + (x : ℂ) * (w : ℂ)).re
        rw [e3]
        simp [farPos]
        ring
    · show (β 1 (5 * g / 2 * t, x) : EuclideanSpace ℝ (Fin 3)) = _
      rw [hwin 1 _ _ (hx4 t ht) (abs_le.2 hx)]
      congr 1
      ext j
      fin_cases j
      · show 2 / (5 * (g : ℝ)) * (5 * g / 2 * t) = t
        field_simp
      · show -(1 / (5 * (g : ℝ))) = -(innPos s + (x : ℂ) * (w : ℂ)).im
        rw [e4]
        simp [innPos]
      · show (0 : ℝ) + w * x = (innPos s + (x : ℂ) * (w : ℂ)).re
        simp [innPos]
        ring
  -- the dictionary of the pair in the model chart
  have hdictJ : ∀ m ∈ Z, |m 0| ≤ δ →
      (bridgeModelChart g m ∈ Subtype.val '' (J : Set (handleNbhd hg ε)) ↔ m ∈ P) := by
    intro m hm h0
    have hrot : !₂[m 0, -m 2, m 1] ∈ Z := by
      rw [← rotAxis_pi_div_two]
      exact rotAxis_mem_twistBall _ hm
    rw [bridgeModelChart_apply, hJval, mem_union, hdict 1 _ hrot (h0.trans hδ'),
      hdict 2 _ hrot (h0.trans hδ'), hPdef, mem_duoPic_pos_iff hw]
    show (-m 2 = -(1 / (5 * g)) ∧ |m 1 - 0| ≤ w) ∨ (-m 2 = 0 ∧ |m 1 - 3 / (20 * g)| ≤ w) ↔ _
    rw [neg_inj, neg_eq_zero, sub_zero, e3, e4]
    constructor
    · rintro (h | h)
      · exact ⟨h0, Or.inr h⟩
      · exact ⟨h0, Or.inl h⟩
    · rintro ⟨-, h | h⟩
      · exact Or.inr h
      · exact Or.inl h
  have hin := image_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hPcyl fun p hp => hdictJ p (hcylZ hp) hp.1
  -- the twisted pair
  have hT := (bridgeTwist hg hε hε').contMDiff
  have hTi := (bridgeTwist hg hε hε').injective
  have hTo := preserves_bridgeTwist hg hε hε'
  set LT : FramedLink (𝓡 3) (handleNbhd hg ε) := J.map (bridgeTwist hg hε hε') with hLTdef
  have hLT : (LT : Set (handleNbhd hg ε)) =
      bridgeTwist hg hε hε' '' (J : Set (handleNbhd hg ε)) :=
    FramedLink.coe_map hT hTi hTo J
  have hinT := image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hε hε' hδ.le hcylZ hPcyl hdictJ
  have hout := image_diff_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hε hε' hδ.le hcylZ hPcyl hdictJ
  rw [← hLT] at hinT hout
  rw [← hCcyl] at hin hinT hout hcylZ
  -- the relation of the pair twisted about the axis
  obtain ⟨Le, hcar, hmk⟩ := SkeinModule.exists_mk_duoTwist_eq_opens (handleNbhd hg ε) R A hA₁
    hA₂ (isOpen_twistBall _ _) (contDiffOn_bridgeModelChart hg hε hε')
    (mapsTo_bridgeModelChart hg hε hε')
    (fun p hp => det_fderiv_bridgeModelChart_pos hg hε hε' hp) (injOn_bridgeModelChart hg hε hε')
    (s := s) (w := w) (a := 1 / (12 * g)) (δ := δ) hs0 hw hw' (by positivity) hδ hwa hcylZ hb
    hJb (ι := id) (t₀ := fun _ => 0) (c₀ := fun _ => 5 * g / 2) (e := fun _ => 1)
    (fun _ => abs_one) (fun _ => by positivity) hwin' hin hinT hout
  -- the two expressions of the class of the twisted pair
  have hI3 := map_bridgeTwist_mk_holeAnnuli hg hε hε' A hA₁ hA₂ hNu hNv'
  rw [hJN, SkeinModule.map_mk hT hTi hTo J, hmk] at hI3
  have hu : IsUnit ((A : R) ^ 6 - (A : R) ^ 2) := by
    have e : (A : R) ^ 6 - (A : R) ^ 2 = (A : R) ^ 2 * ((A : R) ^ 4 - 1) := by ring
    rw [e]
    exact ((A.isUnit).pow 2).mul hA₁
  refine ⟨Le, ?_, hu.smul_left_cancel.1 ?_⟩
  · rw [hcar, hJval]
    rfl
  · simp only [Units.val_pow_eq_pow_val] at hI3
    exact add_left_cancel hI3

end Surface.StandardModel
