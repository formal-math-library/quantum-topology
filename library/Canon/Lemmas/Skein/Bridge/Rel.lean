/-
The skein relation of flat bands gives the skein relation of ribbons.
-/
import Canon.Lemmas.Skein.Bridge.Norm
import Canon.Lemmas.Skein.Bridge.Turn
import Canon.Lemmas.Skein.Bridge.TurnGerm
import Canon.Lemmas.Skein.Bridge.Strips
import Canon.Lemmas.Skein.Bridge.Chart
import Canon.Lemmas.Skein.Bridge.Triple
import Canon.Lemmas.Skein.Bridge.Ribbon
import Canon.Lemmas.Skein.Bridge.RibbonSet
import Canon.Lemmas.Skein.Bridge.Side
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Lemmas.Skein.Wall.SideSlide
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# From the skein relation of flat bands to the skein relation of ribbons

The skein relation of framed links is stated with flat bands in the plane of a coordinate ball,
the skein relation of tangles with upright ribbons.  A framed link of a thickened surface is a
tangle without ends, and this file shows that the tangles of the three links of a skein triple
of framed links satisfy the skein relation of tangles.

The three links `L₊`, `L₀`, `L∞` are swept out by families of bands `b`, `b₀`, `b∞` which
coincide off the ball.  In the ball the two bands of the crossing are turned about their cores
by a quarter turn (a germ `g` with the cores of `b`), and the bands of the two smoothings are
replaced by ribbons standing on their cores (germs `g₀`, `g∞` with the cores of `b₀`, `b∞`,
equal to `g` off a smaller box).  The thin bands of `g` are isotopic to those of `b`, for the
transversals of `g` are nowhere opposite to those of `b`; the thin bands of `g₀` and `g∞` are
isotopic to those of `b₀` and `b∞`, for their transversals never point to one of the two sides
of the flat bands.  For a small width `w` the thin bands of `g`, `g₀`, `g∞` are, in a chart of
the box, the standard crossing of ribbons and its two smoothings, and they coincide off the
box: a skein triple of tangles.

## Main statements

* `Skein.IsSkeinTriple.exists_isSkeinTriple_ofLink`: the tangles of the three framed links of a
  skein triple are isotopic to the three tangles of a skein triple of tangles.
* `Skein.IsSkeinTriple.tangleSkein_mk_ofLink`: the skein relation of tangles for the tangles of
  a skein triple of framed links.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-- The change of the lengthwise coordinate of the chart of the thin ribbons maps `[-3, 3]`
into `[-5 / 2, 5 / 2]`. -/
theorem abs_le_of_deriv_pos {k : ℝ → ℝ} (hk' : ∀ x, 0 < deriv k x)
    (hk3 : ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x) {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    |k x| ≤ 5 / 2 := by
  have hmono : Monotone k := (strictMono_of_deriv_pos hk').monotone
  have h3 : k 3 = 5 / 2 := by
    rw [hk3 3 (by norm_num [abs_of_pos])]
    norm_num
  have h3' : k (-3) = -(5 / 2) := by
    rw [hk3 (-3) (by norm_num [abs_of_pos])]
    norm_num
  exact abs_le.mpr ⟨h3' ▸ hmono hx.1, h3 ▸ hmono hx.2⟩

end Bridge

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {L : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A germ of bands is a germ of a tangle without arcs. -/
theorem KRel.isTangleGerm_of_isBandGerm (X : Set S) {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) c) (a : Fin 0 → ℝ × ℝ → S × ℝ) :
    KRel.IsTangleGerm I X c a :=
  ⟨hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

omit [FiniteDimensional ℝ E] in
/-- **The tangle of a framed link and the thin bands of another framing of its cores.**  If the
thin bands of a germ `c` are isotopic to the thin bands of a family of bands `b` of the framed
link `K`, then for every small width the thin bands of `c` sweep out a framed link whose tangle
is isotopic to the tangle of `K`. -/
theorem KRel.ThinIsotopic.exists_isotopicB_ofLink [T2Space S] {n : ℕ}
    {b c : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin 0 → ℝ × ℝ → S × ℝ}
    (h : KRel.ThinIsotopic I X L b c a a') (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) c) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hK : (K : Set (S × ℝ)) = bandSet b) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (thinBand w c) ∧
      ∃ K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), (K' : Set (S × ℝ)) = bandSet (thinBand w c) ∧
        (RibbonCurl.ofLink X L K).IsotopicB (RibbonCurl.ofLink X L K') := by
  obtain ⟨w₁, hw₁, h⟩ := h
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => c)
    (fun i => (hc.1 i).comp contDiff_snd.contMDiff) (fun _ _ => hc)
  refine ⟨min (min w₁ ε) 1, lt_min (lt_min hw₁ hε) one_pos, fun w hw hw0 => ?_⟩
  have hw1 : w ≤ 1 := hw0.trans (min_le_right _ _)
  have hww : w ≤ w₁ := hw0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwε : w ≤ ε := hw0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hthin := hfam 0 ⟨le_rfl, zero_le_one⟩ w hw hwε
  refine ⟨hthin, ⟨bandSet (thinBand w c), n, thinBand w c, hthin, rfl⟩, rfl, ?_⟩
  refine (RibbonCurl.isotopic_ofLink_of_bandIsotopic X L
    (FramedLink.bandIsotopic_thinBand hb hw hw1 hK
      (L' := ⟨bandSet (thinBand w b), n, thinBand w b, hb.thinBand hw hw1, rfl⟩) rfl)).trans
    (h w hw hww (fun j => j.elim0) _ _ ?_ ?_)
  · exact Prod.ext (bandSystemSet_fin_zero_right _ _).symm
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)
  · exact Prod.ext (bandSystemSet_fin_zero_right _ _).symm
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)

/-- **From flat bands to ribbons.**  The tangles of the three framed links of a skein triple
of a thickened surface are isotopic to the three tangles of a skein triple of tangles. -/
theorem IsSkeinTriple.exists_isSkeinTriple_ofLink [T2Space S] (hE : Module.finrank ℝ E = 2)
    (X : Set S) (L : Type*) {o : Manifold.Orientation I S}
    {Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation o) Lp L0 Li) :
    ∃ Kp KA KB : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      StatedTangle.IsSkeinTriple o (RibbonCurl.ofLink X L Kp) (RibbonCurl.ofLink X L KA)
        (RibbonCurl.ofLink X L KB) ∧
      (RibbonCurl.ofLink X L Lp).IsotopicB (RibbonCurl.ofLink X L Kp) ∧
      (RibbonCurl.ofLink X L L0).IsotopicB (RibbonCurl.ofLink X L KA) ∧
      (RibbonCurl.ofLink X L Li).IsotopicB (RibbonCurl.ofLink X L KB) := by
  obtain ⟨φ, hφ, hL0, hLi, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hb, hLp, hc₁, hc₂, he₁, he₂,
    hover, hunder, hinter, hside⟩ := h.exists_bands_same_side
  obtain ⟨hφsm, hφpres, hφinj⟩ := id hφ
  have hder : ∀ p ∈ standardBall,
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) φ p) :=
    fun p _ => injective_mfderiv_of_preserves hφpres p
  have hint : ∀ p ∈ standardBall, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (φ p) :=
    fun p _ => isInteriorPoint_of_preserves hφsm hφpres BoundarylessManifold.isInteriorPoint
  -- the bands of the two flat smoothings
  obtain ⟨n0, b0, hb0, hset0, hcore0, hloc0⟩ := exists_bands_of_smoothing hb hφsm hφinj hder
    hint hc₁ hc₂ he₁ he₂ hover hunder hinter (fun _ => hside) (T := zeroSmoothing)
    (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ni, bi, hbi, hseti, hcorei, hloci⟩ := exists_bands_of_smoothing hb hφsm hφinj hder
    hint hc₁ hc₂ he₁ he₂ hover hunder hinter (fun _ => hside) (T := inftySmoothing)
    (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hL0b : (L0 : Set (S × ℝ)) = bandSet b0 := by rw [hset0, hL0, hLp]
  have hLib : (Li : Set (S × ℝ)) = bandSet bi := by rw [hseti, hLi, hLp]
  -- the turned crossing and the two ribbon smoothings
  obtain ⟨g, hgsm, hgper, hgout, hgo, hgu⟩ := Bridge.exists_turnedGerm hb hφsm hφinj hc₁ hc₂
    he₁ he₂ hover hunder hinter
  obtain ⟨hg, hgcore, hgnot⟩ := Bridge.isBandGerm_turned hb hφsm hφinj hder hc₁ hc₂ he₁ he₂
    hover hunder hinter hgsm hgper hgout hgo hgu
  obtain ⟨g0, hg0, hg0core, hg0off, hg0box⟩ := Bridge.exists_ribbonGerm hb hφsm hφinj hder
    hc₁ hc₂ he₁ he₂ hover hunder hinter hg hgcore hgo hgu (Or.inl rfl) hb0 hcore0 hloc0
  obtain ⟨gi, hgi, hgicore, hgioff, hgibox⟩ := Bridge.exists_ribbonGerm hb hφsm hφinj hder
    hc₁ hc₂ he₁ he₂ hover hunder hinter hg hgcore hgo hgu (Or.inr rfl) hbi hcorei hloci
  -- the three isotopies of thin bands
  let a0 : Fin 0 → ℝ × ℝ → S × ℝ := fun j => j.elim0
  have hTp : KRel.ThinIsotopic I X L b g a0 a0 :=
    (KRel.framingHomotopic_of_not_opposite (KRel.isTangleGerm_of_isBandGerm X hb.isBandGerm a0)
      (KRel.isTangleGerm_of_isBandGerm X hg a0)
      (by rintro (i | j) s -; exacts [(hgcore i s).symm, j.elim0])
      hgnot fun j => j.elim0).thinIsotopic
  have hTA : KRel.ThinIsotopic I X L b0 g0 a0 a0 :=
    KRel.thinIsotopic_of_sideDet_lift hE o
      (KRel.isTangleGerm_of_isBandGerm X hb0.isBandGerm a0)
      (KRel.isTangleGerm_of_isBandGerm X hg0 a0)
      (by rintro (i | j) s -; exacts [(hg0core i s).symm, j.elim0])
      (Bridge.sideDet_ribbon hb hφ hc₁ hc₂ he₁ he₂ hover hunder hinter hside hg hgout hgo hgu
        (Or.inl rfl) hb0 hcore0 hloc0 hg0 hg0core hg0off hg0box)
      fun j => j.elim0
  have hTB : KRel.ThinIsotopic I X L bi gi a0 a0 :=
    KRel.thinIsotopic_of_sideDet_lift hE o
      (KRel.isTangleGerm_of_isBandGerm X hbi.isBandGerm a0)
      (KRel.isTangleGerm_of_isBandGerm X hgi a0)
      (by rintro (i | j) s -; exacts [(hgicore i s).symm, j.elim0])
      (Bridge.sideDet_ribbon hb hφ hc₁ hc₂ he₁ he₂ hover hunder hinter hside hg hgout hgo hgu
        (Or.inr rfl) hbi hcorei hloci hgi hgicore hgioff hgibox)
      fun j => j.elim0
  obtain ⟨wp, hwp, hKp⟩ := hTp.exists_isotopicB_ofLink hb hg hLp
  obtain ⟨wA, hwA, hKA⟩ := hTA.exists_isotopicB_ofLink hb0 hg0 hL0b
  obtain ⟨wB, hwB, hKB⟩ := hTB.exists_isotopicB_ofLink hbi hgi hLib
  -- one small width
  obtain ⟨w, hw, hw4, hwwp, hwwA, hwwB⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ w ≤ wp ∧ w ≤ wA ∧
      w ≤ wB :=
    ⟨min (min wp (min wA wB)) (1 / 4), lt_min (lt_min hwp (lt_min hwA hwB)) (by norm_num),
      min_le_right _ _, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hgfam, Kp, hKpset, hKpiso⟩ := hKp w hw hwwp
  obtain ⟨-, KA, hKAset, hKAiso⟩ := hKA w hw hwwA
  obtain ⟨-, KB, hKBset, hKBiso⟩ := hKB w hw hwwB
  refine ⟨Kp, KA, KB, ?_, hKpiso, hKAiso, hKBiso⟩
  -- the chart of the thin ribbons
  obtain ⟨k, hk, hk', -, hk3, hchart⟩ := Bridge.exists_thinRibbonChart hφ
  obtain ⟨ψ, hψ, hψo, hψu, hsub, hP, hA, hB⟩ := hchart hw (hw4.trans (by norm_num))
  have hw2 : w ≤ 1 / 2 := hw4.trans (by norm_num)
  have hturn := Bridge.bandSet_thinBand_turned_inter hb hφinj he₁ he₂ hover hunder hinter hgper
    hgout hgo hgu hw hw2
  have hrib0 := Bridge.bandSet_thinBand_ribbon hb hφinj he₁ he₂ hover hunder hinter hgper
    hgout hgo hgu (Or.inl rfl) hcore0 hg0off hg0box hw hw4
  have hribi := Bridge.bandSet_thinBand_ribbon hb hφinj he₁ he₂ hover hunder hinter hgper
    hgout hgo hgu (Or.inr rfl) hcorei hgioff hgibox hw hw4
  rw [← hP] at hturn
  rw [← hA] at hrib0
  rw [← hB] at hribi
  have hws : ∀ s ∈ Icc (-1 : ℝ) 1, |w * s| ≤ 1 / 2 := fun s hs => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg s, abs_le.mpr hs]
  have h83 : ∀ x ∈ Icc (-3 : ℝ) 3, |k x| ≤ 8 / 3 ∧ k x ∈ Icc (-3 : ℝ) 3 := fun x hx => by
    have h := Bridge.abs_le_of_deriv_pos hk' hk3 hx
    exact ⟨h.trans (by norm_num), abs_le.mp (h.trans (by norm_num))⟩
  -- the cross strips
  obtain ⟨c', hc', hc'set, hc'o, hc'u⟩ := Bridge.exists_crossStrips hgfam hψ.2.2 hk hk' hk3
    hc₁ hc₂ (i₁ := i₁) (i₂ := i₂) (t₁ := t₁) (t₂ := t₂)
    (fun x hx s hs => by
      rw [thinBand_apply, hgo (k x) (h83 x hx).2 (w * s) (hws s hs),
        Bridge.turnedOver_of_abs_le e₁ (h83 x hx).1, hψo x hx s hs])
    (fun y hy s hs => by
      rw [thinBand_apply, hgu (k y) (h83 y hy).2 (w * s) (hws s hs),
        Bridge.turnedUnder_of_abs_le e₂ (h83 y hy).1, hψu y hy s hs])
  refine StatedTangle.isSkeinTriple_of_box hψ hsub ⟨n, 0, c', a0,
    isTangleParam_of_isBandFamily hc' a0, ?_, Or.inl hc'o, Or.inl hc'u⟩ ?_ ?_ ?_ rfl rfl
  · exact hKpset.trans (hc'set.symm.trans (bandSystemSet_fin_zero_right _ _).symm)
  · exact (congrArg (· ∩ φ '' crossBox) hKpset).trans hturn
  · exact hKAset.trans (hrib0.trans (congrArg (fun B => B \ φ '' crossBox ∪ _) hKpset.symm))
  · exact hKBset.trans (hribi.trans (congrArg (fun B => B \ φ '' crossBox ∪ _) hKpset.symm))

/-- The tangles of a flat skein triple of framed links of a thickened surface
satisfy the skein relation of the skein module of tangles, whose pictures are ribbons. -/
theorem IsSkeinTriple.tangleSkein_mk_ofLink [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation o) Lp L0 Li) (X : Set S) (L : Type*) (R : Type*)
    [CommRing R] (A : Rˣ) :
    TangleSkein.mk o X L R A (RibbonCurl.ofLink X L Lp) =
      (A : R) • TangleSkein.mk o X L R A (RibbonCurl.ofLink X L L0) +
        ((A⁻¹ : Rˣ) : R) • TangleSkein.mk o X L R A (RibbonCurl.ofLink X L Li) := by
  obtain ⟨Kp, KA, KB, htri, hp, hA, hB⟩ := h.exists_isSkeinTriple_ofLink hE X L
  rw [TangleSkein.mk_eq_of_isotopicB o X L R A hp, TangleSkein.mk_eq_of_isotopicB o X L R A hA,
    TangleSkein.mk_eq_of_isotopicB o X L R A hB]
  exact TangleSkein.mk_of_isSkeinTriple o X L R A htri

end Surface

end Skein

