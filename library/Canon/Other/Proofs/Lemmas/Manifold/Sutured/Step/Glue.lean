import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GlueSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.LevelRetraction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Competitors of the children glued to one more copy

Competitors in all children of an admissible width, glued, give a representative with one more copy
of `R₊` whose sheet is homotopy equivalent to their union. The sheet map is turned by the profile of
a small scale `w`, on the chosen sides of the sutures, and glued to the competitors just under the
edge of the cut. Between the edge and the cut the height is regular on the new sheet below some
level `a` and the weight `|φ - 1|² height` above some level `t`, and the two families of levels
interleave.

## Main results

* `Canon.Sutured.Piece.exists_contMDiff_eq_near`
* `Canon.Sutured.Piece.exists_isRepresentative_succ`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable {P : Piece N} {φ₀ φ : N → ℂ} {o : N → ℝ} {δ ε : ℝ} {k : ℕ}

/-- Functions given near disjoint pieces are those of one smooth function there. -/
theorem exists_contMDiff_eq_near [SigmaCompactSpace N] {m : ℕ} {Q : Fin m → Piece N}
    (hd : Pairwise (Disjoint on fun i => (Q i).side)) {g : Fin m → N → ℝ}
    (hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g i)) :
    ∃ G : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ i, ∀ᶠ y in 𝓝ˢ (Q i).side, G y = g i y := by
  classical
  have := Manifold.metrizableSpace (𝓡 3) N
  have hs : ∀ i, IsClosed (⋃ j ∈ {j | j ≠ i}, (Q j).side) := fun i =>
    (toFinite _).isClosed_biUnion fun j _ => (Q j).isCompact_side.isClosed
  choose χ h0 h1 _ using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hs i) (Q i).isCompact_side.isClosed
    (disjoint_iUnion₂_left.2 fun j (hj : j ≠ i) => hd hj)
  refine ⟨fun y => ∑ i, χ i y * g i y,
    contMDiff_finsetSum fun i _ => (χ i).contMDiff.mul (hg i), fun j => ?_⟩
  have hzero : ∀ i, i ≠ j → ∀ᶠ y in 𝓝ˢ (Q j).side, χ i y = 0 := fun i hij =>
    (h0 i).filter_mono (nhdsSet_mono (subset_biUnion_of_mem (u := fun j => (Q j).side) hij.symm))
  filter_upwards [h1 j, eventually_all.2 fun i : {i // i ≠ j} => hzero i i.2] with y hy hy'
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [hy' ⟨i, hij⟩, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h), hy, one_mul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A deformation that keeps to a set keeps to each of its components. -/
private theorem mem_connectedComponentIn_of_deformation {S : Set N} {Γ : ℝ × N → N}
    (hc : Continuous Γ) (h0 : ∀ x, Γ (0, x) = x) {x z : N} (hz : z ∈ connectedComponentIn S x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, z) ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ (t, z) ∈ connectedComponentIn S x := by
  rw [connectedComponentIn_eq hz]
  exact (isPreconnected_Icc.image (fun s => Γ (s, z))
    (hc.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, h0 z⟩ (image_subset_iff.2 hS) ⟨t, ht, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Below the cut and above a height the sheet turned by the cut angle has positive weight. -/
private theorem exists_pos_le_cutHeight (hφ : P.IsSheet φ) {a : ℝ} (ha : 0 < a) :
    ∃ m > (0 : ℝ), ∀ x, a ≤ P.height x →
      φ x * (Circle.exp (2 * π * cutAngle (P.sign x) (P.height x)) : ℂ) = 1 →
      m ≤ P.cutHeight φ 0 x := by
  set H := {x | a ≤ P.height x}
  set M := {x ∈ H | φ x * (Circle.exp (2 * π * cutAngle (P.sign x) (P.height x)) : ℂ) = 1}
  have hH : IsClosed H := isClosed_le continuous_const P.continuous_height
  have hA : ContinuousOn (fun x => cutAngle (P.sign x) (P.height x)) H :=
    continuousOn_const.add (((continuous_arctan.comp_continuousOn
      ((continuousOn_const.mul P.continuous_sign.continuousOn).div P.continuous_height.continuousOn
        fun x (hx : a ≤ P.height x) => (ha.trans_le hx).ne'))).div_const π)
  have hMc : IsClosed M := by
    have h : ContinuousOn (fun x => φ x * (Circle.exp (2 * π * cutAngle (P.sign x) (P.height x))
        : ℂ)) H := hφ.contMDiff.continuous.continuousOn.mul
      ((continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn
        (continuousOn_const.mul hA))
    exact h.preimage_isClosed_of_isClosed hH isClosed_singleton
  have hM : IsCompact M := P.isCompact_side.of_isClosed_subset hMc fun x hx =>
    show 0 ≤ P.height x from ha.le.trans hx.1
  rcases M.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx h => absurd (he.le ⟨hx, h⟩) (notMem_empty x)⟩
  obtain ⟨z, hz, hmin⟩ := hM.exists_isMinOn hne
    (continuous_cutHeight hφ.contMDiff.continuous 0).continuousOn
  refine ⟨P.cutHeight φ 0 z, ?_, fun x hx h => hmin ⟨hx, h⟩⟩
  have hz0 : 0 < P.height z := ha.trans_le hz.1
  have hz1 : φ z ≠ 1 := fun hp => by
    have h := hz.2
    rw [hp, one_mul, Circle.coe_eq_one, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨h2, h3⟩ := cutAngle_mem_Ioo (P.sign z) (P.height z)
    rw [show cutAngle (P.sign z) (P.height z) = n from
      mul_left_cancel₀ (two_ne_zero' ℝ) (mul_right_cancel₀ pi_ne_zero (by linarith))] at h2 h3
    have h4 : (0 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  simpa [cutHeight, cutGauge] using mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 hz1)) hz0

/-- Competitors of all children, glued, give a representative with one more copy of `R₊`; its
sheet is homotopy equivalent to their union. -/
theorem exists_isRepresentative_succ [SigmaCompactSpace N]
    (hφ : P.IsRepresentative φ₀ δ o k φ) (hδ : 0 < δ) (ho : P.IsSideChoice δ o)
    (hε : P.IsAdmissibleWidth φ ε) {m : ℕ}
    {Q : Fin m → Piece N} (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i))
    (hd : Pairwise (Disjoint on fun i => (Q i).side))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x})
    {g : Fin m → N → ℝ} (hg : ∀ i, (Q i).IsCompetitor (g i)) :
    ∃ φ', P.IsRepresentative φ₀ δ o (k + 1) φ' ∧ Nonempty (ContinuousMap.HomotopyEquiv
      ↥(⋃ i, (Q i).side ∩ g i ⁻¹' {0}) ↥(P.sheet φ')) := by
  classical
  obtain ⟨hs, hshift, -⟩ := hφ
  obtain ⟨G, hG, hGi⟩ := exists_contMDiff_eq_near hd fun i => (hg i).contMDiff
  have hGside : ∀ {i x}, x ∈ (Q i).side → G =ᶠ[𝓝 x] g i := fun hx =>
    (hGi _).filter_mono (nhds_le_nhdsSet hx)
  have hcov : ∀ {x}, 0 ≤ P.cutHeight φ ε x → ∃ i, x ∈ (Q i).side := fun hx =>
    mem_iUnion.1 (hcover.ge hx)
  have hon : ∀ {i x}, x ∈ (Q i).side → P.cutHeight φ ε x = 0 →
      (Q i).height x = 0 := fun {i x} hx h0 => by rw [(hQ i).height_eq hx, h0]
  -- the function has the signs of the suture function on the edge of the cut
  have hzero : ∀ x, P.cutHeight φ ε x = 0 → (G x = 0 ↔ P.cutSign φ x = 0) := fun x hx => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    rw [(hGside hi).eq_of_nhds, (hg i).zero_iff x (hon hi hx)]
    exact ((hQ i).2.2.2.1 x (hon hi hx)).2
  have hpos : ∀ x, P.cutHeight φ ε x = 0 → (0 < G x ↔ 0 < P.cutSign φ x) := fun x hx => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    rw [(hGside hi).eq_of_nhds, (hg i).pos_iff x (hon hi hx)]
    exact ((hQ i).2.2.2.1 x (hon hi hx)).1
  have hGreg : ∀ x, 0 ≤ P.cutHeight φ ε x → G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0 :=
    fun x hx hGx => by
      obtain ⟨i, hi⟩ := hcov hx
      rw [(hGside hi).mfderiv_eq]
      exact (hg i).regular x hi ((hGside hi).eq_of_nhds ▸ hGx)
  have hpair : ∀ x, P.cutHeight φ ε x = 0 → G x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, G y)) x) := fun x hx hGx => by
    obtain ⟨i, hi⟩ := hcov hx.ge
    obtain ⟨U, hU, hsU, he⟩ := (hQ i).2.2.1
    have hev : (fun y => (P.cutHeight φ ε y, G y)) =ᶠ[𝓝 x]
        fun y => ((Q i).height y, g i y) := by
      filter_upwards [hU.mem_nhds (hsU hi), hGside hi] with y hy hy'
      rw [he hy, hy']
    rw [hev.mfderiv_eq]
    exact (hg i).transverse x (hon hi hx) ((hGside hi).eq_of_nhds ▸ hGx)
  obtain ⟨η, hη, hwidth⟩ := hε.exists_glue_width hs hG hzero hpos hpair
  obtain ⟨η₀, hη₀, hshiftReg⟩ := hs.exists_shift_regular hδ.le ho
  -- the levels
  set a := min η₀ ((ε - η) / 8) with hadef
  have ha : 0 < a := lt_min hη₀ (by linarith [hη.2])
  have ha8 : a ≤ (ε - η) / 8 := min_le_right _ _
  have ha4 : 4 * a < ε - η := by linarith [hη.2]
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_le_cutHeight hs ha
  set t := min μ (ε - η)
  have ht : 0 < t := lt_min hμ (by linarith [hη.2])
  have htε : t ≤ ε := (min_le_right _ _).trans (by linarith [hη.1])
  set b := min (t / 4) a with hbdef
  have hb : 0 < b := lt_min (by linarith) ha
  set w := min (b / 2) δ
  have hw : 0 < w := lt_min (by linarith) hδ
  have hwb : w < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hwa : w < a := hwb.trans_le (min_le_right _ _)
  have hedge : ∀ x, P.height x ∈ Icc 0 a → P.shiftedMap φ o w x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (P.shiftedMap φ o w y).im)) x) :=
    fun x hx h1 => hshiftReg w ⟨hw, hwa.le.trans (min_le_left _ _)⟩ x
      ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ h1
  set φ' := P.gluedMap φ G o w ε η
  have hsheet : P.IsSheet φ' :=
    isSheet_gluedMap hs hε hG hδ.le ho hw hη hGreg hwidth hedge ha4 hwa
  set S := P.sheet φ'
  have hSc : IsClosed S := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hsheet.contMDiff.continuous continuous_const)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ' y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hsheet.contMDiff
  set W := {y | 0 < (φ' y).re}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hsheet.contMDiff.continuous)
  have hWS : ∀ y ∈ S, y ∈ W := fun y hy => by
    show 0 < (φ' y).re
    rw [hy.2, Complex.one_re]
    exact one_pos
  have hSiff : ∀ y ∈ W, 0 ≤ P.height y → (y ∈ S ↔ (φ' y).im = 0) := fun y hy hh => by
    refine ⟨fun h => by rw [h.2, Complex.one_im], fun h => ⟨hh, ?_⟩⟩
    have hn := hsheet.norm_eq_one y hh
    rw [Complex.norm_eq_sqrt_sq_add_sq, h] at hn
    refine Complex.ext ?_ h
    rw [Complex.one_re]
    simpa [Real.sqrt_sq (show 0 ≤ (φ' y).re from le_of_lt hy)] using hn
  have hF : ∀ x, P.cutHeight φ ε x = P.cutHeight φ 0 x - ε := fun x => by simp [cutHeight]
  -- the height retracts the sheet into `a ≤ height`
  obtain ⟨Γ, hΓ, hΓ0, hΓfix, hΓS, hΓ1, -⟩ := exists_levelRetraction (a := (0 : ℝ)) (b := a)
    P.isCompactSide.contMDiff him hSc hW (fun y hy => hWS y hy.1)
    (fun y hy h0 _ => hSiff y hy h0)
    (P.isCompact_side.of_isClosed_subset
      (hSc.inter (isClosed_Icc.preimage P.continuous_height)) fun y hy => hy.1.1)
    (fun x hx => surjective_height_gluedMap hs hη hedge ha4 hx.2 hx.1.2)
  -- the weight retracts the part `t ≤ weight` into the cut
  have hbF : ∀ x ∈ S, t - ε ≤ P.cutHeight φ ε x → b ≤ P.height x := fun x hx h => by
    have := hs.cutHeight_le hx.1
    rw [hF x] at h
    linarith [min_le_left (t / 4) a]
  obtain ⟨Θ, hΘ, hΘ0, hΘfix, hΘS, hΘ1, -⟩ := exists_levelRetraction (a := t - ε) (b := 0)
    (contMDiff_cutHeight hs.contMDiff ε) him hSc hW (fun y hy => hWS y hy.1)
    (fun y hy h0 _ => hSiff y hy (by
      by_contra hneg
      have : P.cutHeight φ 0 y ≤ 0 := by
        simpa [cutHeight, cutGauge] using mul_nonpos_of_nonneg_of_nonpos
          (Complex.normSq_nonneg (φ y - 1))
          (not_le.1 hneg).le
      rw [hF y] at h0
      linarith))
    (P.isCompact_side.of_isClosed_subset (hSc.inter
      (isClosed_Icc.preimage (continuous_cutHeight hs.contMDiff.continuous ε))) fun y hy => hy.1.1)
    (fun x hx => by
      have h := hx.2
      simp only [mem_preimage, mem_Icc, hF x] at h
      exact surjective_weight_gluedMap hs hε hG ho.contMDiff hw hη hwidth
        (hwb.trans_le (hbF x hx.1 hx.2.1)) ⟨by linarith, by linarith⟩ hx.1.2)
  -- the levels interleave
  have hTA : ∀ x ∈ S, 0 ≤ P.cutHeight φ ε x → a ≤ P.height x := fun x hx h => by
    have := hs.cutHeight_le hx.1
    rw [hF x] at h
    linarith [hη.1, hη.2]
  have hAB : ∀ x ∈ S, a ≤ P.height x → t - ε ≤ P.cutHeight φ ε x := fun x hx hxa => by
    rw [hF x, sub_le_sub_iff_right]
    by_contra! hlt
    have h1 := hx.2
    rw [show φ' x = P.gluedMap φ G o w ε η x from rfl,
      gluedMap_of_le hη.1 (hlt.le.trans (min_le_right _ _)), shiftedMap,
      sideProfile_of_ge hw (hwa.le.trans hxa)] at h1
    exact hlt.not_ge ((min_le_left _ _).trans (hμle x hxa h1))
  -- the part over the cut is the union of the competitors
  have hT : S ∩ {x | 0 ≤ P.cutHeight φ ε x} = ⋃ i, (Q i).side ∩ g i ⁻¹' {0} := by
    refine Set.ext fun x => ?_
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    have key : ∀ i, x ∈ (Q i).side → (φ' x = 1 ↔ g i x = 0) := fun i hi => by
      have hx0 : 0 ≤ P.cutHeight φ ε x := (hQ i).cutHeight_nonneg hi
      have hF0 : ε ≤ P.cutHeight φ 0 x := by linarith [hF x]
      have hxO := hs.mem_offSheet_of_cutHeight (hε.1.trans_le hF0)
      have hh : w ≤ P.height x := by
        linarith [hs.cutHeight_le hxO.1.le, min_le_left (t / 4) a]
      rw [gluedMap_eq_one_iff hs hw hxO hh, gluedGap, glueWeight_of_ge hη.1 hF0, sub_self,
        zero_mul, zero_add, one_mul, arctan_eq_zero_iff, (hGside hi).eq_of_nhds]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      obtain ⟨i, hi⟩ := hcov h2
      exact ⟨i, hi, (key i hi).1 h1⟩
    · rintro ⟨i, hi, hgx⟩
      have hx0 := (hQ i).cutHeight_nonneg hi
      exact ⟨⟨((hQ i).side_subset hi).1.le, (key i hi).2 hgx⟩, hx0⟩
  -- the shift
  have hwδ : w ≤ δ := min_le_right _ _
  have hshift' : P.IsShifted φ δ o 1 φ' :=
    ⟨_, _, P.gluedShift φ G o w ε η, isProfile_step hw hwδ, isProfile_mirrorStep hw hwδ,
      (contMDiff_gluedShift hs hG ho.contMDiff hw hη).continuous.continuousOn, fun x _ => rfl,
      fun x hx => by
        have hx0 : P.height x = 0 := hx
        rw [gluedShift_of_le hη.1 (by simpa [cutHeight, hx0] using hη.2.le), hx0,
          sideProfile_of_le hw (half_pos hw).le]
        ring_nf⟩
  -- no sphere
  have hfree : SphereFree S := fun x hx => by
    have hsub := connectedComponentIn_subset S x
    set Z := connectedComponentIn S x with hZ
    by_cases h1 : ∃ z ∈ Z, P.height z < a
    · obtain ⟨z, hz, hza⟩ := h1
      refine isEmpty_homeomorph_sphere_of_levelRetraction hΓ hΓ0 (fun y hy s hs' => ?_) hz
        fun y hy he => ?_
      · exact mem_connectedComponentIn_of_deformation hΓ hΓ0 hy
          (fun r hr => (hΓS y (hsub hy) (hsub hy).1 r hr).1) hs'
      · linarith [he ▸ hΓ1 y (hsub hy) (hsub hy).1]
    push Not at h1
    have hZB : ∀ y ∈ Z, t - ε ≤ P.cutHeight φ ε y := fun y hy => hAB y (hsub hy) (h1 y hy)
    by_cases h2 : ∃ z ∈ Z, P.cutHeight φ ε z < 0
    · obtain ⟨z, hz, hz0⟩ := h2
      refine isEmpty_homeomorph_sphere_of_levelRetraction hΘ hΘ0 (fun y hy s hs' => ?_) hz
        fun y hy he => ?_
      · exact mem_connectedComponentIn_of_deformation hΘ hΘ0 hy
          (fun r hr => (hΘS y (hsub hy) (hZB y hy) r hr).1) hs'
      · linarith [he ▸ hΘ1 y (hsub hy) (hZB y hy)]
    push Not at h2
    have hZT : Z ⊆ ⋃ i, (Q i).side ∩ g i ⁻¹' {0} := fun y hy => hT.le ⟨hsub hy, h2 y hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hZT (mem_connectedComponentIn hx))
    -- a connected part of the union lies in one of the competitors
    have hZi : Z ⊆ (Q i).side ∩ g i ⁻¹' {0} := by
      have hcl : ∀ j, IsClosed ((Q j).side ∩ g j ⁻¹' {0}) := fun j =>
        (Q j).isCompact_side.isClosed.inter
          (isClosed_singleton.preimage (hg j).contMDiff.continuous)
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        _ (⋃ j ∈ {j | j ≠ i}, (Q j).side ∩ g j ⁻¹' {0}) (hcl i)
        ((toFinite _).isClosed_biUnion fun j _ => hcl j) (fun y hy => ?_) ?_).resolve_right
          fun h => ?_
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hZT hy)
        exact (eq_or_ne j i).elim (fun e => .inl (e ▸ hj)) fun e => .inr (mem_biUnion e hj)
      · refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy.2.2
        exact (hd hj).le_bot ⟨hyj.1, hy.2.1.1⟩
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hx))
        exact (hd hj).le_bot ⟨hyj.1, hi.1⟩
    have hTi : (Q i).side ∩ g i ⁻¹' {0} ⊆ S := fun y hy =>
      (hT.ge (mem_iUnion.2 ⟨i, hy⟩)).1
    rw [hZ, show connectedComponentIn S x = connectedComponentIn ((Q i).side ∩ g i ⁻¹' {0}) x from
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hZi).antisymm (connectedComponentIn_mono x hTi)]
    exact (hg i).not_sphere x hi
  -- the union is equivalent to `a ≤ height`, and that to the sheet
  set A := S ∩ {x | a ≤ P.height x}
  obtain ⟨ρ, hρ, hρ0, hρfix, hρS, hρ1, -⟩ := exists_levelRetraction (a := b) (b := a)
    P.isCompactSide.contMDiff him hSc hW (fun y hy => hWS y hy.1)
    (fun y hy h0 _ => hSiff y hy (hb.le.trans h0))
    (P.isCompact_side.of_isClosed_subset
      (hSc.inter (isClosed_Icc.preimage P.continuous_height)) fun y hy => hy.1.1)
    (fun x hx => surjective_height_gluedMap hs hη hedge ha4
      ⟨hb.le.trans hx.2.1, hx.2.2⟩ hx.1.2)
  refine ⟨φ', ⟨hsheet, hshift.trans hshift', hfree⟩, ⟨?_⟩⟩
  have e₁ : ContinuousMap.HomotopyEquiv ↥(⋃ i, (Q i).side ∩ g i ⁻¹' {0}) A := by
    rw [← hT]
    refine homotopyEquivOfRetraction (fun x hx => ⟨hx.1, hTA x hx.1 hx.2⟩)
      (fun p => ρ (1, Θ p)) (hρ.comp (continuous_const.prodMk hΘ))
      (fun x hx => (congrArg (fun y => ρ (1, y)) (hΘ0 x)).trans (hρfix x hx.2 1))
      (fun x hx s hs' => ?_) (fun x hx => ?_)
      (fun x hx => (congrArg (fun y => ρ (1, y)) (hΘfix x hx.2 1)).trans
        (hρfix x (hTA x hx.1 hx.2) 1))
    · obtain ⟨h1, h2⟩ := hΘS x hx.1 (hAB x hx.1 hx.2) s hs'
      have h3 := hbF _ h1 ((hAB x hx.1 hx.2).trans h2)
      exact ⟨(hρS _ h1 h3 1 (right_mem_Icc.2 zero_le_one)).1, hρ1 _ h1 h3⟩
    · obtain ⟨h1, -⟩ := hΘS x hx.1 (hAB x hx.1 hx.2) 1 (right_mem_Icc.2 zero_le_one)
      have h2 := hΘ1 x hx.1 (hAB x hx.1 hx.2)
      show ρ (1, Θ (1, x)) ∈ _
      rw [hρfix _ (hTA _ h1 h2) 1]
      exact ⟨h1, h2⟩
  exact e₁.trans (homotopyEquivOfRetraction (fun x hx => hx.1) Γ hΓ (fun x _ => hΓ0 x)
    (fun x hx s hs' => (hΓS x hx hx.1 s hs').1)
    (fun x hx => ⟨(hΓS x hx hx.1 1 (right_mem_Icc.2 zero_le_one)).1, hΓ1 x hx hx.1⟩)
    (fun x hx => hΓfix x hx.2 1))

end Canon.Sutured.Piece

end
