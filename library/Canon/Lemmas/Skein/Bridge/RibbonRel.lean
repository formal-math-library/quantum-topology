/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Skein.Bridge.TurnedTriple

/-!
# From the skein relation of ribbons to the skein relation of flat bands

Over a surface without boundary a stated tangle is a framed link of the thickened surface.  The
framed links of a skein triple of tangles, whose pictures are upright ribbons, are isotopic to
the three links of a skein triple of framed links, whose pictures are flat bands.  A quarter
turn of the two arms of the crossing about their middle lines is an ambient isotopy which makes
the crossing flat.  The two flat smoothings of the turned crossing are made upright as in
`Skein.IsSkeinTriple.exists_isSkeinTriple_ofLink`, and what comes out is the image of the two
given smoothings under a second turn, which is the identity in the box of the crossing.  So the
bridge map from the Kauffman bracket skein algebra to the skein algebra of stated tangles is
bijective.

## Main statements

* `Skein.StatedTangle.IsSkeinTriple.exists_isSkeinTriple_of_ofLink`: the converse of
  `Skein.IsSkeinTriple.exists_isSkeinTriple_ofLink`.
* `Skein.exists_algHom_bijective_skeinModule_coarseStatedSkein`: the bridge map is bijective.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **From ribbons to flat bands.**  Over a surface without boundary, if the tangles of three
framed links form a skein triple of tangles, then the framed links are isotopic to the three
links of a skein triple of framed links. -/
theorem StatedTangle.IsSkeinTriple.exists_isSkeinTriple_of_ofLink [T2Space S]
    [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2) {o : Manifold.Orientation I S}
    {Kp KA KB : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : StatedTangle.IsSkeinTriple o (RibbonCurl.ofLink (I.boundary S) ℤˣ Kp)
      (RibbonCurl.ofLink (I.boundary S) ℤˣ KA) (RibbonCurl.ofLink (I.boundary S) ℤˣ KB)) :
    ∃ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      Skein.IsSkeinTriple (thickenedOrientation o) Lp L0 Li ∧
      Lp.IsotopicB Kp ∧ L0.IsotopicB KA ∧ Li.IsotopicB KB := by
  obtain ⟨φ, hφ, hinj, hp, hA, hB, n, d, hd, hKp, hKA, hKB, htr, hrun, hst, i₁, i₂, t₁, c₁, t₂,
    c₂, hc₁, hc₂, hov, hun⟩ := Bridge.exists_standingBands h
  obtain ⟨hφsm, hφpres, hφinj⟩ := id hφ
  have hder : ∀ p ∈ standardBall,
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) φ p) :=
    fun p _ => injective_mfderiv_of_preserves hφpres p
  have hint : ∀ p ∈ standardBall, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (φ p) :=
    fun p _ => isInteriorPoint_of_preserves hφsm hφpres BoundarylessManifold.isInteriorPoint
  -- the sign of the second turn
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c₁ * 1 * (c₂ * ε) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hc₁ hc₂) with hlt | hgt
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨a, ha, ha3, ha4⟩ := Bridge.exists_turnAngle
  have hang4 : ∀ x : ℝ, 4 ≤ |x| → a x - Bridge.angle x = 0 := fun x hx => by
    rw [ha4 x hx, Bridge.angle_of_le_abs (by linarith), sub_zero]
  obtain ⟨Φ, hΦ, hΦapp, hΦout, hΦball⟩ := Bridge.exists_armTurn_diffeotopy hφ hinj ha
    (contDiff_const.mul ha) ha4 (B := fun y => ε * a y) fun y hy => by rw [ha4 y hy, mul_zero]
  obtain ⟨Ψ, hΨ, hΨapp, hΨout, hΨball⟩ := Bridge.exists_armTurn_diffeotopy hφ hinj
    (A := fun x => a x - Bridge.angle x) (B := fun y => ε * (a y - Bridge.angle y))
    (ha.sub Bridge.contDiff_angle) (contDiff_const.mul (ha.sub Bridge.contDiff_angle)) hang4
    fun y hy => by rw [hang4 y hy, mul_zero]
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- off the ball the two turns agree
  have hagree : ∀ y ∉ φ '' standardBall, Ψ 1 y = Φ 1 y := fun y hy => by
    by_cases hyr : y ∈ range φ
    · obtain ⟨p, rfl⟩ := hyr
      rw [hΨapp, hΦapp]
      have hsub : ∀ x : ℝ, 3 ≤ |x| → a x - Bridge.angle x = a x := fun x hx => by
        rw [Bridge.angle_of_le_abs (by linarith), sub_zero]
      exact congrArg φ (Bridge.armTurn_eq_armTurn hsub (fun x hx => by rw [hsub x hx])
        fun hpB => hy (mem_image_of_mem φ hpB))
    · rw [hΨout y hyr, hΦout y hyr]
  -- the flat bands and the turned germ
  let b : Fin (n 0) → ℝ × ℝ → S × ℝ := fun i q => Φ 1 (d 0 i q)
  let g : Fin (n 0) → ℝ × ℝ → S × ℝ := fun i q => Ψ 1 (d 0 i q)
  have hdint : ∀ y ∈ bandSet (d 0), (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint y := by
    rintro y ⟨i, s, t, ht, rfl⟩
    exact (hd 0).2.2.2.2 i s t ht
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b :=
    (hd 0).comp_of_injOn (hΦ.contMDiff_apply 1) (hΦ.injective 1 h11).injOn
      (fun y _ => hΦ.injective_mfderiv 1 h11 y)
      fun y hy => (hΦ.isInteriorPoint_apply_iff h11).2 (hdint y hy)
  have hbset : bandSet b = Φ 1 '' bandSet (d 0) := bandSet_comp _ _
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)) := fun x hx s hs => by
    show Φ 1 (d 0 i₁ (t₁ + c₁ * x, 1 * s)) = _
    rw [one_mul, hov x hx s hs, hΦapp,
      Bridge.armTurn_overRibbon_eq_overStrip (Or.inl rfl)
        (by rw [ha3 x (abs_le.2 hx), one_mul]) (abs_le.2 hs), one_mul]
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, ε * s) = φ (underStrip (y, s)) := fun y hy s hs => by
    have hs' : |ε * s| ≤ 1 := by rw [abs_mul, hεabs, one_mul]; exact abs_le.2 hs
    show Φ 1 (d 0 i₂ (t₂ + c₂ * y, ε * s)) = _
    rw [hun y hy _ (abs_le.1 hs'), hΦapp, Bridge.armTurn_underRibbon_eq_underStrip hε
      (by rw [ha3 y (abs_le.2 hy)]) hs', ← mul_assoc, hεε, one_mul]
  have hball0 : bandSet (d 0) ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) := by
    rw [← hKp]
    exact hp
  have hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    have him : Φ 1 ⁻¹' (φ '' standardBall) = φ '' standardBall := ext hΦball
    rw [hbset, ← image_inter_preimage, him, hball0, image_image,
      ← Bridge.image_armTurn_ribbonCrossing (A := a) (B := fun y => ε * a y) hε
        (fun x hx => by rw [ha3 x hx, one_mul]) (fun y hy => by rw [ha3 y hy]), image_image]
    exact image_congr fun p _ => hΦapp p
  have hgsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (g i) := fun i =>
    (hΨ.contMDiff_apply 1).comp ((hd 0).1 i)
  have hgper : ∀ i s t, g i (s + 1, t) = g i (s, t) := fun i s t =>
    congrArg (Ψ 1) ((hd 0).2.1 i s t)
  have hgout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall →
      g i (s, t) = b i (s, t) := fun i s t ht hcore => by
    refine hagree _ fun hmem => hcore ((hΦball _).2 ?_)
    exact htr 0 i s t (ht.trans (by norm_num)) hmem 0 h0
  have hhalf : ∀ {t : ℝ}, |t| ≤ 1 / 2 → t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    abs_le.1 (ht.trans (by norm_num))
  have hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (Bridge.turnedOver 1 (x, t)) := fun x hx t ht => by
    show Ψ 1 (d 0 i₁ (t₁ + c₁ * x, t)) = _
    rw [hov x hx t (hhalf ht), hΨapp, Bridge.armTurn_overRibbon_eq_turnedOver (Or.inl rfl)
      (by rw [ha3 x (abs_le.2 hx), one_mul]) (abs_le.2 (hhalf ht))]
  have hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (Bridge.turnedUnder ε (y, t)) := fun y hy t ht => by
    show Ψ 1 (d 0 i₂ (t₂ + c₂ * y, t)) = _
    rw [hun y hy t (hhalf ht), hΨapp, Bridge.armTurn_underRibbon_eq_turnedUnder hε
      (by rw [ha3 y (abs_le.2 hy)]) (abs_le.2 (hhalf ht))]
  obtain ⟨hg, hgcore, -⟩ := Bridge.isBandGerm_turned hb hφsm hφinj hder hc₁ hc₂
    abs_one hεabs hover hunder hinter hgsm hgper hgout hgo hgu
  -- the flat crossing
  obtain ⟨Lp, hLp, hLpiso⟩ := CoreComplement.exists_bandIsotopic_image hΦ Kp
  have hLpb : (Lp : Set (S × ℝ)) = bandSet b := by rw [hLp, hbset, hKp]
  -- the two smoothings
  have hΨfix : ∀ y ∈ φ '' crossBox, Ψ 1 y = y := by
    rintro y ⟨p, hp, rfl⟩
    have h0' : ∀ x : ℝ, |x| ≤ 5 / 2 → a x - Bridge.angle x = 0 := fun x hx => by
      rw [ha3 x (hx.trans (by norm_num)), Bridge.angle_of_abs_le (hx.trans (by norm_num)), sub_self]
    rw [hΨapp, Bridge.armTurn_eq_self_of_mem_crossBox h0'
      (fun y hy => by rw [h0' y hy, mul_zero]) hp]
  have hsmooth : ∀ (k : Fin 3), k ≠ 0 → ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (P T C : Set (EuclideanSpace ℝ (Fin 3))), (K : Set (S × ℝ)) = bandSet (d k) →
      ((T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) →
      (∀ p, p ∈ P ↔ |p 2| ≤ 1 / 4 ∧ !₂[p 0, p 1, 0] ∈ C) →
      (K : Set (S × ℝ)) ∩ φ '' standardBall = φ '' (P ∩ standardBall) →
      ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        (L : Set (S × ℝ)) ∩ φ '' standardBall = φ '' (T ∩ standardBall) ∧
        (Lp : Set (S × ℝ)) \ φ '' standardBall = (L : Set (S × ℝ)) \ φ '' standardBall ∧
        L.IsotopicB K := by
    intro k hk K P T C hK hT hPC hKball
    have hC : C = zeroArcs ∨ C = inftyArcs := by tauto
    obtain ⟨n', b', hb', hset', hcore', hloc'⟩ := exists_bands_of_smoothing hb hφsm hφinj hder
      hint hc₁ hc₂ abs_one hεabs hover hunder hinter (fun _ => hεc) hT
    obtain ⟨g', hg', hg'core, hg'off, hg'box⟩ := Bridge.exists_ribbonGerm hb hφsm hφinj hder
      hc₁ hc₂ abs_one hεabs hover hunder hinter hg hgcore hgo hgu hC hb' hcore' hloc'
    let L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := ⟨bandSet b', n', b', hb', rfl⟩
    have hL : (L : Set (S × ℝ)) =
        ((Lp : Set (S × ℝ)) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) := by
      rw [hLpb]
      exact hset'
    have hsub : φ '' (T ∩ standardBall) ⊆ φ '' standardBall := image_mono inter_subset_right
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [hL, union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 hsub]
    · rw [hL, union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 hsub, union_empty]
    let a0 : Fin 0 → ℝ × ℝ → S × ℝ := fun j => j.elim0
    have hTh : KRel.ThinIsotopic I (I.boundary S) ℤˣ b' g' a0 a0 :=
      KRel.thinIsotopic_of_sideDet_lift hE o
        (KRel.isTangleGerm_of_isBandGerm _ hb'.isBandGerm a0)
        (KRel.isTangleGerm_of_isBandGerm _ hg' a0)
        (by rintro (i | j) s -; exacts [(hg'core i s).symm, j.elim0])
        (Bridge.sideDet_ribbon hb hφ hc₁ hc₂ abs_one hεabs hover hunder hinter hεc hg hgout hgo
          hgu hC hb' hcore' hloc' hg' hg'core hg'off hg'box)
        fun j => j.elim0
    obtain ⟨w₀, hw₀, hK'⟩ := hTh.exists_isotopicB_ofLink hb' hg' (K := L) rfl
    set w := min w₀ (1 / 4) with hwdef
    have hw : 0 < w := lt_min hw₀ (by norm_num)
    have hw4 : w ≤ 1 / 4 := min_le_right _ _
    have hw1 : w ≤ 1 := hw4.trans (by norm_num)
    obtain ⟨-, K', hK'set, hK'iso⟩ := hK' w hw (min_le_left _ _)
    -- the given smoothing, made thin and turned
    let Kt : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
      ⟨bandSet (thinBand w (d k)), n k, thinBand w (d k), (hd k).thinBand hw hw1, rfl⟩
    have hKt : K.BandIsotopic Kt := FramedLink.bandIsotopic_thinBand (hd k) hw hw1 hK rfl
    obtain ⟨Ki, hKi, hKiiso⟩ := CoreComplement.exists_bandIsotopic_image hΨ Kt
    have heq : Ki = K' := by
      refine FramedLink.ext ?_
      rw [hKi, hK'set, Bridge.bandSet_thinBand_ribbon hb hφinj abs_one hεabs hover hunder hinter
        hgper hgout hgo hgu hC hcore' hg'off hg'box hw hw4]
      have hthin : bandSet (thinBand w g) = Ψ 1 '' bandSet (thinBand w (d 0)) :=
        bandSet_comp _ _
      show Ψ 1 '' bandSet (thinBand w (d k)) = _
      rw [hthin, Bridge.bandSet_thinBand_standing hinj (htr 0) (htr k) (hrun 0 k) (hrun k 0)
        (fun i s hs => (hst k i s hs).imp fun q h => ⟨h.1, h.2.1 hk, h.2.2⟩) hPC
        (hK ▸ hKball) hw hw1]
      refine Bridge.image_diff_union_eq (hΨ.injective 1 h11) (ball := φ '' standardBall)
        (image_mono crossBox_subset_standardBall) hΨfix ?_ ?_
        (Bridge.bandSet_thinBand_inter_ball (hd 0) hov hun hball0 hw hw1)
      · rw [← image_sdiff hinj, ← image_sdiff hinj, Bridge.thinRibbon_diff_crossBox hC hw1]
      · rw [← image_inter hinj, inter_assoc,
          inter_eq_right.2 crossBox_subset_standardBall]
    subst heq
    exact Relation.EqvGen.trans _ _ _ (RibbonCurl.bandIsotopic_of_ofLink hK'iso).isotopic
      ((hKt.isotopic.trans _ _ _ hKiiso.isotopic).symm _ _)
  obtain ⟨L0, hL0, hL0out, hL0iso⟩ := hsmooth 1 (by decide) KA ribbonASmoothing zeroSmoothing
    zeroArcs hKA (Or.inl ⟨rfl, rfl⟩) (fun p => by simp [zeroArcs]) hA
  obtain ⟨Li, hLi, hLiout, hLiiso⟩ := hsmooth 2 (by decide) KB ribbonBSmoothing inftySmoothing
    inftyArcs hKB (Or.inr ⟨rfl, rfl⟩) (fun p => by simp [inftyArcs]) hB
  exact ⟨Lp, L0, Li, ⟨φ, hφ, ⟨n 0, b, hb, hLpb, ⟨i₁, t₁, c₁, 1, hc₁, abs_one, hover⟩,
    ⟨i₂, t₂, c₂, ε, hc₂, hεabs, hunder⟩⟩, by rw [hLpb]; exact hinter, hL0, hLi, hL0out, hLiout⟩,
    Relation.EqvGen.symm _ _ hLpiso.isotopic, hL0iso, hLiiso⟩

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The bridge map is bijective.**  Without boundary the Kauffman bracket skein algebra of
the thickened surface is isomorphic to the skein algebra of stated tangles, the class of a
framed link going to the class of the stated tangle with the same points. -/
theorem exists_algHom_bijective_skeinModule_coarseStatedSkein [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ B : SkeinModule (thickenedOrientation o) R A →ₐ[R] CoarseStatedSkein o R A,
      Function.Bijective B ∧
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        K.1.1 = (L : Set (S × ℝ)) →
          B (SkeinModule.mk (thickenedOrientation o) R A L) = CoarseStatedSkein.mk o R A K := by
  obtain ⟨B, hsurj, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R A
  refine ⟨B, ⟨?_, hsurj⟩, hB⟩
  choose K₀ hK₀ using fun T : StatedSurfaceTangle (𝓡∂ 2) S =>
    StatedTangle.exists_ofLink_eq ℤˣ T
  have hK₀' : ∀ K, K₀ (RibbonCurl.ofLink _ _ K) = K := fun K =>
    FramedLink.ext (congrArg (fun T => T.1.1) (hK₀ _))
  let f : StatedSurfaceTangle (𝓡∂ 2) S → SkeinModule (thickenedOrientation o) R A := fun T =>
    SkeinModule.mk (thickenedOrientation o) R A (K₀ T)
  have hiso : ∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S, T.IsotopicB T' → f T = f T' := by
    intro T T' h
    rw [← hK₀ T, ← hK₀ T'] at h
    exact SkeinModule.mk_eq_of_isotopic _ R A (RibbonCurl.bandIsotopic_of_ofLink h).isotopic
  let G₀ : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ →₀ R) →ₗ[R]
      SkeinModule (thickenedOrientation o) R A :=
    Finsupp.linearCombination R (Quot.lift f hiso)
  have hsingle : ∀ c, G₀ (Finsupp.single c 1) = Quot.lift f hiso c := fun c =>
    (Finsupp.linearCombination_single R (1 : R) c).trans (one_smul R _)
  have hsub : ∀ (c₁ c₂ c₃ : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) (r₂ r₃ : R),
      G₀ (Finsupp.single c₁ 1 - r₂ • Finsupp.single c₂ 1 - r₃ • Finsupp.single c₃ 1) =
        Quot.lift f hiso c₁ - r₂ • Quot.lift f hiso c₂ - r₃ • Quot.lift f hiso c₃ := by
    intro c₁ c₂ c₃ r₂ r₃
    simp only [map_sub, map_smul, hsingle]
  have hadd : ∀ (c₁ c₂ : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) (r : R),
      G₀ (Finsupp.single c₁ 1 + r • Finsupp.single c₂ 1) =
        Quot.lift f hiso c₁ + r • Quot.lift f hiso c₂ := by
    intro c₁ c₂ r
    simp only [map_add, map_smul, hsingle]
  have hrel : TangleSkein.relSubmodule o ((𝓡∂ 2).boundary S) ℤˣ R A ≤ LinearMap.ker G₀ := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩)
    · rw [← hK₀ Tp, ← hK₀ TA, ← hK₀ TB] at h
      obtain ⟨Lp, L0, Li, h', hp, hA, hBi⟩ :=
        h.exists_isSkeinTriple_of_ofLink (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine (hsub _ _ _ _ _).trans ?_
      show SkeinModule.mk (thickenedOrientation o) R A (K₀ Tp) -
        _ • SkeinModule.mk (thickenedOrientation o) R A (K₀ TA) -
        _ • SkeinModule.mk (thickenedOrientation o) R A (K₀ TB) = 0
      rw [← SkeinModule.mk_eq_of_isotopic _ R A hp, ← SkeinModule.mk_eq_of_isotopic _ R A hA,
        ← SkeinModule.mk_eq_of_isotopic _ R A hBi, SkeinModule.mk_skeinTriple _ R A h']
      abel
    · obtain ⟨φ, hφ, hd, hu, -⟩ := h
      have h' : IsTrivialUnion (thickenedOrientation o) (K₀ T) (K₀ T') := by
        refine ⟨φ, hφ, ?_, ?_⟩
        · rw [← hK₀ T] at hd
          exact hd
        · rw [← hK₀ T, ← hK₀ T'] at hu
          exact hu
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine (hadd _ _ _).trans ?_
      show SkeinModule.mk (thickenedOrientation o) R A (K₀ T') +
        _ • SkeinModule.mk (thickenedOrientation o) R A (K₀ T) = 0
      rw [SkeinModule.mk_trivialUnion _ R A h']
      abel
  let G : CoarseStatedSkein o R A →ₗ[R] SkeinModule (thickenedOrientation o) R A :=
    Submodule.liftQ _ G₀ hrel
  have hG : ∀ K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      G (B (SkeinModule.mk (thickenedOrientation o) R A K)) =
        SkeinModule.mk (thickenedOrientation o) R A K := by
    intro K
    rw [hB K (RibbonCurl.ofLink _ _ K) rfl]
    exact (hsingle _).trans (congrArg (SkeinModule.mk _ R A) (hK₀' K))
  have hcomp : G ∘ₗ B.toLinearMap = LinearMap.id := SkeinModule.hom_ext _ R A hG
  exact LeftInverse.injective (g := G) fun x => LinearMap.congr_fun hcomp x

end Surface

end Skein
