/-
The skein relation of the value of collared relative links.
-/
import Canon.Lemmas.Skein.RelFibred.LinkValue
import Canon.Lemmas.Skein.RelFibred.SkeinPosition
import Canon.Lemmas.Skein.RelFibred.StandardShadow
import Canon.Lemmas.Skein.RelFibred.StandardStable
import Canon.Lemmas.Skein.RelFibred.StandardThin
import Canon.Lemmas.Skein.RelFibred.StandardThinFlat
import Canon.Lemmas.Skein.RelFibred.StandardTwist

/-!
# The skein relation of the value of collared relative links

Let `p : W → F` be a smoothly fibred map from an oriented three-manifold to a surface with
boundary, with a section `s` and framed points in standard position.  The value of a relative
framed link with collared rectangles (`Skein.RelFibred.IsRelLinkValue`) is the class, in the
skein module of loops and arcs of the surface, of the shadow diagram of a regular position of
the link, corrected by its half-twist number.  This file proves that the value satisfies the
Kauffman skein relation: the value of a link with a standard crossing in a coordinate ball is
`A` times the value of its `0`-smoothing plus `A⁻¹` times the value of its `∞`-smoothing.

The proof follows the closed case (`Canon.Lemmas.Skein.Fibred.SkeinRelation`).  One ambient
isotopy, which fixes the points over a zone of the ends, carries the three links to a standard
crossing and its two standard smoothings over a square of a fibre chart
(`Skein.RelFibred.exists_isCrossingGermOn_of_crossing`).  The thin germs of the three moved
links are regular over the square for all small widths
(`Skein.RelFibred.isRegularGermOver_thinGerm_of_crossing`,
`Skein.RelFibred.isRegularGermOver_thinGerm_of_flat`), so a second isotopy, which fixes the
points over a smaller square and over a zone, makes the three thin germs regular at once
(`Skein.RelFibred.exists_forall_diffeomorph_family_isRegularGerm_thinGerm_of_isRegularGermOver`).
The links are then regular themselves (`Skein.RelFibred.isRegularGermOn_of_isRegularGerm_thinGerm`)
and still in standard position over the smaller square
(`Skein.RelFibred.IsCrossingGermOn.comp_diffeomorph`,
`Skein.RelFibred.IsSmoothingGermOn.comp_diffeomorph`); their shadow diagrams form a Kauffman
triple (`Skein.RelFibred.IsCrossingGermOn.isKauffmanTriple`) and their half-twist numbers agree
(`Skein.RelFibred.IsSmoothingGermOn.halfTwistNumber_eq`), and the relation is the skein relation
of the module of diagrams.

## Main results

* `Skein.RelFibred.IsRelLinkValue.eq_of_crossing`: the skein relation of the value.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **The skein relation of the value of collared relative links.**  Let `(bp, ap)` parametrise,
with collared rectangles, a relative framed link which meets the image of the standard ball
under the oriented coordinate ball `φ` in the standard crossing, the two strands of the crossing
being a closed band or a rectangle of the parametrisation run through lengthwise, and let `L0`
and `Li` be relative framed links which agree with it outside the image of the ball and are the
`0`-smoothing and the `∞`-smoothing of the crossing inside.  Then the values of the three links
satisfy the Kauffman skein relation `xp = A • x0 + A⁻¹ • xi`. -/
theorem IsRelLinkValue.eq_of_crossing [T2Space W] [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hξ : IsFramedPoints I univ ξ) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    {np mp : ℕ} {bp : Fin np → ℝ × ℝ → W} {ap : Fin mp → ℝ × ℝ → W} {δ : ℝ}
    (hbp : IsRelLinkParam I univ ξ bp ap) (hcol : IsCollared s χ δ ap)
    (hover : IsCrossStrip bp φ overStrip ∨ IsArcCrossStrip ap φ overStrip)
    (hunder : IsCrossStrip bp φ underStrip ∨ IsArcCrossStrip ap φ underStrip)
    {L0 Li : Set W} (h0 : Directed.IsRelLink I univ ξ L0) (hi : Directed.IsRelLink I univ ξ Li)
    (hP : (bandSet bp ∪ arcSet ap) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hP0 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hPi : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hout0 : (bandSet bp ∪ arcSet ap) \ φ '' standardBall = L0 \ φ '' standardBall)
    (houti : (bandSet bp ∪ arcSet ap) \ φ '' standardBall = Li \ φ '' standardBall)
    {Bd : Set F} {xp x0 xi : LoopSkein T R A Bd}
    (hxp : IsRelLinkValue I R A T o p s ξ χ (bandSet bp ∪ arcSet ap) xp)
    (hx0 : IsRelLinkValue I R A T o p s ξ χ L0 x0)
    (hxi : IsRelLinkValue I R A T o p s ξ χ Li xi) :
    xp = (A : R) • x0 + ((A⁻¹ : Rˣ) : R) • xi := by
  obtain ⟨Ξ, e, ψ, δ', n0, m0, b0, a0, ni, mi, bi, ai, x₁, x₂, t₁, c₁, e₁, t₂, c₂, e₂, hΞ, hΞ0,
    hδ', hδ'δ, hΞZ, hdisj, hb0, hL0, hcol0, hbi, hLi, hcoli, hmp, hm0, hmi, hc, hs0, hsi, hc₁,
    hc₂, he₁, he₂, hE1o, hE1u, hE2, hE30, hE3i⟩ :=
    exists_isCrossingGermOn_of_crossing hp hps hst hξ hφ hbp hcol hover hunder h0 hi hP hP0 hPi
      hout0 houti
  have hψ := hc.chart
  -- the values of the three parametrisations
  obtain ⟨δp, wp, hδp, hwp, hvp⟩ := hxp np mp bp ap δ hbp hcol rfl
  obtain ⟨δ0, w0, hδ0, hw0, hv0⟩ := hx0 n0 m0 b0 a0 δ' hb0 hcol0 hL0
  obtain ⟨δi, wi, hδi, hwi, hvi⟩ := hxi ni mi bi ai δ' hbi hcoli hLi
  -- the collars of the moved links
  have hcolp' : IsCollared s χ δ' fun j q => Ξ 1 (ap j q) :=
    hcol.comp_of_fix hps.proj_section hδ' hδ'δ (hΞZ 1)
  have hcol0' : IsCollared s χ δ' fun j q => Ξ 1 (a0 j q) :=
    hcol0.comp_of_fix hps.proj_section hδ' le_rfl (hΞZ 1)
  have hcoli' : IsCollared s χ δ' fun j q => Ξ 1 (ai j q) :=
    hcoli.comp_of_fix hps.proj_section hδ' le_rfl (hΞZ 1)
  -- the squares
  have hQ : IsClosed (e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5}) :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hW : IsOpen (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) :=
    e.isOpen_image_symm_of_subset_target (isOpen_plane_box _)
      (by rw [hψ.target_eq]; exact subset_univ _)
  have hQW : e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} ⊆
      e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} :=
    image_mono fun v hv => ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  -- the thresholds of the general position
  obtain ⟨δ₁, w₁, hδ₁, hw₁, hGP⟩ :=
    exists_forall_diffeomorph_family_isRegularGerm_thinGerm_of_isRegularGermOver hp hps hst
    (ι := Option Bool)
    (n := fun j => match j with
      | none => np
      | some true => n0
      | some false => ni)
    (m := fun j => match j with
      | none => mp
      | some true => m0
      | some false => mi)
    (b := fun j => match j with
      | none => fun i q => Ξ 1 (bp i q)
      | some true => fun i q => Ξ 1 (b0 i q)
      | some false => fun i q => Ξ 1 (bi i q))
    (a := fun j => match j with
      | none => fun i q => Ξ 1 (ap i q)
      | some true => fun i q => Ξ 1 (a0 i q)
      | some false => fun i q => Ξ 1 (ai i q))
    (δ₀ := δ')
    (by
      rintro (_ | _ | _)
      · exact hmp
      · exact hmi
      · exact hm0)
    (by
      rintro (_ | _ | _)
      · exact hcolp'
      · exact hcoli'
      · exact hcol0')
    hQ hW hQW
  -- the size
  obtain ⟨δ₂, hδ₂, hδ₂def⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      δ₂ = min (min δp (min δ0 δi)) (min δ₁ (δ' / 2)) :=
    ⟨_, lt_min (lt_min hδp (lt_min hδ0 hδi)) (lt_min hδ₁ (by linarith)), rfl⟩
  have hδ₂p : δ₂ ≤ δp := hδ₂def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂0 : δ₂ ≤ δ0 :=
    hδ₂def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂i : δ₂ ≤ δi :=
    hδ₂def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₂1 : δ₂ ≤ δ₁ := hδ₂def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂' : δ₂ ≤ δ' / 2 := hδ₂def ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hδ₂le : δ₂ ≤ δ' := by linarith
  -- the thin germs are regular over the square, for all small widths
  obtain ⟨wX, hwX, hregX⟩ := isRegularGermOver_thinGerm_of_crossing hps hψ hmp hcolp'
    hdisj hc₁ hc₂ he₁ he₂ hE1o hE1u hE2 hδ₂ hδ₂le
  obtain ⟨wS, hwS, hregS⟩ := isRegularGermOver_thinGerm_of_flat hps hψ hm0 hcol0' hE30 hδ₂
    hδ₂le
  obtain ⟨wS', hwS', hregS'⟩ := isRegularGermOver_thinGerm_of_flat hps hψ hmi hcoli' hE3i hδ₂
    hδ₂le
  -- the width
  obtain ⟨w, hw, hwdef⟩ : ∃ w : ℝ, 0 < w ∧
      w = min (min wp (min w0 wi)) (min (min w₁ (δ₂ / 4)) (min wX (min wS wS'))) :=
    ⟨_, lt_min (lt_min hwp (lt_min hw0 hwi))
      (lt_min (lt_min hw₁ (by linarith)) (lt_min hwX (lt_min hwS hwS'))), rfl⟩
  have hwp' : w ≤ wp := hwdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hw0' : w ≤ w0 :=
    hwdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwi' : w ≤ wi :=
    hwdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw1' : w ≤ w₁ :=
    hwdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwδ : w ≤ δ₂ / 4 :=
    hwdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwX' : w ≤ wX :=
    hwdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwS₁ : w ≤ wS := hwdef ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwS₂ : w ≤ wS' := hwdef ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the general position
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, hj⟩ := hGP δ₂ ⟨hδ₂, hδ₂1⟩ w ⟨hw, hw1'⟩ hwδ (by
    rintro (_ | _ | _)
    · exact hregX w ⟨hw, hwX'⟩ hwδ
    · exact hregS' w ⟨hw, hwS₂⟩ hwδ
    · exact hregS w ⟨hw, hwS₁⟩ hwδ)
  obtain ⟨hlp, hclp, hcleanp, hthinp⟩ := hj none
  obtain ⟨hl0, hcl0, hclean0, hthin0⟩ := hj (some true)
  obtain ⟨hli, hcli, hcleani, hthini⟩ := hj (some false)
  -- the composed family
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => ((Ξ z.1).trans (Ψ z.1)) z.2 :=
    hΨ.comp (contMDiff_fst.prodMk hΞ)
  have hΘ0 : ∀ y, ((Ξ 0).trans (Ψ 0)) y = y := fun y => by
    change Ψ 0 (Ξ 0 y) = y
    rw [hΞ0, hΨ0]
  have hΘZ : ∀ v y, p y ∈ zone χ (2 * δ₂) → ((Ξ v).trans (Ψ v)) y = y := fun v y hy => by
    change Ψ v (Ξ v y) = y
    rw [hΞZ v y (zone_mono χ (by linarith) hy)]
    exact hΨQ v y (Or.inl hy)
  -- the three values
  have vp := hvp δ₂ ⟨hδ₂, hδ₂p⟩ w ⟨hw, hwp'⟩ hwδ (fun u => (Ξ u).trans (Ψ u)) hΘ hΘ0 hΘZ hthinp
  have v0 := hv0 δ₂ ⟨hδ₂, hδ₂0⟩ w ⟨hw, hw0'⟩ hwδ (fun u => (Ξ u).trans (Ψ u)) hΘ hΘ0 hΘZ hthin0
  have vi := hvi δ₂ ⟨hδ₂, hδ₂i⟩ w ⟨hw, hwi'⟩ hwδ (fun u => (Ξ u).trans (Ψ u)) hΘ hΘ0 hΘZ hthini
  obtain ⟨Dp, kp, hDp, hkp, rfl⟩ := vp
  obtain ⟨D0, k0, hD0, hk0, rfl⟩ := v0
  obtain ⟨Di, ki, hDi, hki, rfl⟩ := vi
  -- the relative band germs and their regularity
  have gp := hlp.isRelBandGerm hst hclp
  have g0 := hl0.isRelBandGerm hst hcl0
  have gi := hli.isRelBandGerm hst hcli
  have rp := isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw gp hcleanp hthinp
  have r0 := isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw g0 hclean0 hthin0
  have ri := isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw gi hcleani hthini
  -- the standard position survives the general position
  have hΨQ' : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} → Ψ 1 x = x :=
    fun x hx => hΨQ 1 x (Or.inr hx)
  have hc' := hc.comp_diffeomorph (ρ := 13 / 5) (by norm_num) (Ψ 1) hΨQ'
  have hs0' := hs0.comp_diffeomorph hψ hps hst (hm0.isRelBandGerm hst hcol0') (ρ := 13 / 5)
    (by norm_num) (by norm_num) (Ψ 1) hΨQ'
  have hsi' := hsi.comp_diffeomorph hψ hps hst (hmi.isRelBandGerm hst hcoli') (ρ := 13 / 5)
    (by norm_num) (by norm_num) (Ψ 1) hΨQ'
  -- the Kauffman triple and the half-twist numbers
  have hkt : Dp.IsKauffmanTriple D0 Di :=
    hc'.isKauffmanTriple hp hps hst (by norm_num) gp g0 gi hs0' hsi' rp.1 r0.1 ri.1 hDp hD0 hDi
  have e0 : kp = k0 := hs0'.halfTwistNumber_eq hps hst (by norm_num) gp g0 hc' hkp hk0
  have ei : kp = ki := hsi'.halfTwistNumber_eq hps hst (by norm_num) gp gi hc' hkp hki
  subst e0 ei
  rw [LoopSkein.mk_eq_of_isKauffmanTriple T R A hkt, smul_add, smul_comm (A : R),
    smul_comm ((A⁻¹ : Rˣ) : R)]

end Skein.RelFibred
