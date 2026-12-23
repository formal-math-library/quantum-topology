/-
Non-separating cuts of a marked surface are joined by disjoint steps and single crossings.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutCurves
import Canon.Lemmas.Port.Manifold.Surface.Twists.Exchange
import Canon.Lemmas.Port.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Chains of cuts

Non-separating curves off the marked points of a connected surface are chained by isotopies off
the marked points and single crossings.  An isotopy off the marked points is an isotopy of
diffeomorphisms of marked surfaces, and two cuts along one curve are both disjoint from a cut
along a parallel curve.  So a property of cuts which passes along isotopies, disjoint steps and
single crossings passes from one non-separating cut to every other.

## Main results

* `FarTopology.ConformalBlocks.crossesOnce_of_isTransverse`: transverse curves with one common
  point cross once.
* `FarTopology.ConformalBlocks.surfaceCut_induction`: the induction along a chain of cuts.
-/

open Set Function Filter Topology Metric Manifold
open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {Y : MarkedSurface} {γ δ : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier}

/-- **Transverse curves with one common point cross once.** -/
theorem crossesOnce_of_isTransverse (ht : γ.IsTransverse δ)
    (h1 : (γ.range ∩ δ.range).ncard = 1) : CrossesOnce γ.range δ.range := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨x₀, hx₀⟩, y₀, hy₀⟩ : w ∈ γ.range ∩ δ.range := hw ▸ rfl
  obtain ⟨κ, ρ, hρ, hκinj, hκγ, hκδ, hball⟩ := Port.exists_cornerChart Y.surface.orientation.toPort
    ht (hx₀.trans hy₀.symm) isOpen_univ trivial
  let a : ℝ → ℝ := fun x => ρ * (2 / Real.pi) * Real.arctan x
  have hρ0 : ρ * (2 / Real.pi) ≠ 0 := by positivity
  have ha : ∀ x, |a x| < ρ := fun x => by
    have h : |Real.arctan x| < Real.pi / 2 :=
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    calc |a x| = ρ * (2 / Real.pi) * |Real.arctan x| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < ρ * (2 / Real.pi))]
      _ < ρ * (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left h (by positivity)
      _ = ρ := by field_simp
  have ha0 : ∀ {x}, a x = 0 ↔ x = 0 := fun {x} => by simp [a, hρ0]
  let q : E₂ → ℝ × ℝ := fun v => (a (v 0), a (v 1))
  have hq : ∀ v, q v ∈ ball (0 : ℝ × ℝ) ρ := fun v => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (ha _) (ha _)
  have hqinj : Injective q := fun v v' h => by
    have h0 : ∀ {s t : ℝ}, a s = a t → s = t := fun {s t} h =>
      Real.arctan_injective (mul_left_cancel₀ hρ0 h)
    ext i
    fin_cases i
    exacts [h0 (congrArg Prod.fst h), h0 (congrArg Prod.snd h)]
  have hasm : ContDiff ℝ ∞ a := contDiff_const.mul Real.contDiff_arctan
  have hqsm : ContDiff ℝ ∞ q :=
    (hasm.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).prodMk
      (hasm.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
  have hqd : ∀ v, Bijective (fderiv ℝ q v) := fun v => by
    have hd : ∀ x, HasDerivAt a (ρ * (2 / Real.pi) * (1 / (1 + x ^ 2))) x := fun x =>
      (Real.hasDerivAt_arctan x).const_mul _
    let π₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have h : HasFDerivAt q (((ρ * (2 / Real.pi) * (1 / (1 + v 0 ^ 2))) • π₀).prod
        ((ρ * (2 / Real.pi) * (1 / (1 + v 1 ^ 2))) • π₁)) v :=
      ((hd (v 0)).comp_hasFDerivAt (f := ⇑π₀) v π₀.hasFDerivAt).prodMk
        ((hd (v 1)).comp_hasFDerivAt (f := ⇑π₁) v π₁.hasFDerivAt)
    refine ⟨fun u u' hu => ?_, fun z => ?_⟩
    · rw [h.fderiv] at hu
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, smul_apply, π₀, π₁,
        EuclideanSpace.coe_proj, smul_eq_mul] at hu
      ext i
      fin_cases i
      · exact mul_left_cancel₀ (by positivity) hu.1
      · exact mul_left_cancel₀ (by positivity) hu.2
    · refine ⟨!₂[(ρ * (2 / Real.pi) * (1 / (1 + v 0 ^ 2)))⁻¹ * z.1,
        (ρ * (2 / Real.pi) * (1 / (1 + v 1 ^ 2)))⁻¹ * z.2], ?_⟩
      rw [h.fderiv]
      simp only [ContinuousLinearMap.prod_apply, smul_apply, π₀, π₁, EuclideanSpace.coe_proj,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Prod.ext ?_ ?_ <;> exact mul_inv_cancel_left₀ (by positivity) _
  refine ⟨κ ∘ q, ?_, fun v v' h => hqinj (hκinj (hq v) (hq v') h), fun v => ?_, ?_, ?_⟩
  · have h0 : q 0 = (0, 0) := Prod.ext (ha0.2 rfl) (ha0.2 rfl)
    rw [comp_apply, h0, hκγ 0 (by simpa using hρ), add_zero, hx₀, hw]
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (.of_forall fun u => (hball _ (hq u)).1.comp u (hqsm.contMDiff u)) ?_
    rw [mfderiv_comp v ((hball _ (hq v)).1.mdifferentiableAt (by simp))
      (hqsm.contMDiff.mdifferentiableAt (by simp))]
    refine (hball _ (hq v)).2.1.comp ?_
    rw [mfderiv_eq_fderiv]
    exact hqd v
  · ext v
    refine ⟨fun ⟨t, ht'⟩ => ha0.1 ((hball _ (hq v)).2.2.2.1 t ht'), fun h => ?_⟩
    show κ (q v) ∈ γ.range
    rw [show q v = (a (v 0), 0) from Prod.ext rfl (ha0.2 h), hκγ _ (ha _)]
    exact ⟨_, rfl⟩
  · ext v
    refine ⟨fun ⟨t, ht'⟩ => ha0.1 ((hball _ (hq v)).2.2.2.2 t ht'), fun h => ?_⟩
    show κ (q v) ∈ δ.range
    rw [show q v = (0, a (v 1)) from Prod.ext (ha0.2 h) rfl, hκδ _ (ha _)]
    exact ⟨_, rfl⟩

/-- An isotopy off the marked points goes through diffeomorphisms of marked surfaces. -/
theorem isMarkedDiffeo_of_family
    {Φ : ℝ → (Y.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Y.surface.carrier => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × Y.surface.carrier => (Φ p.1).symm p.2)
    (h0 : ∀ x, Φ 0 x = x) {K : Set Y.surface.carrier} (hK : IsCompact K)
    (hKp : K ⊆ (Y.points : Set Y.surface.carrier)ᶜ) (hout : ∀ t, ∀ x ∉ K, Φ t x = x) (t : ℝ) :
    Morphism.IsMarkedDiffeo Y Y (Φ t) := by
  have hfix : ∀ p ∈ Y.points, Φ t p = p := fun p hp => hout t p fun h => hKp h hp
  have hscale : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      fun p : ℝ × Y.surface.carrier => (t * p.1, p.2) :=
    (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨(Manifold.Orientation.preserves_toPort_iff _ _ _).1
    (Port.IsCompactlyIsotopicToId.isOrientationPreserving
      ⟨fun s => Φ (t * s), hΦ.comp hscale, hΦ'.comp hscale, fun x => by simp [h0],
        by simp, K, hK, fun s x hx => hout _ x hx⟩), ?_, fun p hp => ?_⟩
  · exact (image_congr hfix).trans (image_id' _)
  · have heq : ⇑(Φ t) =ᶠ[𝓝 (p : Y.surface.carrier)] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hKp h p.2) fun x hx =>
        hout t x hx
    refine (Morphism.ray_congr Y (hfix p p.2) hp p.2).trans ?_
    generalize Y.ray p = V
    induction V using Module.Ray.ind with
    | h v hv =>
      rw [Module.Ray.map_apply]
      congr 1
      change v = mfderiv (𝓡 2) (𝓡 2) (Φ t) (p : Y.surface.carrier) v
      rw [heq.mfderiv_eq, mfderiv_id]
      rfl

/-- An isotopy off the marked points moves a cut within its isotopy class. -/
theorem exists_isotopic_curve_eq {h : Y.surface.carrier → Y.surface.carrier}
    (hh : Port.IsIsotopicToIdIn (𝓡 2) (Y.points : Set Y.surface.carrier)ᶜ h) (D : SurfaceCut Y) :
    ∃ e : Morphism.MarkedDiffeo Y D.target, Morphism.Isotopic D.diffeo e ∧
      SurfaceCut.curve { D with diffeo := e } = h '' D.curve := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hKp, hout⟩ := hh
  let F : ℝ → Morphism.MarkedDiffeo Y D.target := fun t =>
    ⟨(Φ t).symm.trans D.diffeo.1,
      (isMarkedDiffeo_of_family hΦ hΦ' h0 hK hKp hout t).symm.trans D.diffeo.2⟩
  refine ⟨F 1, ⟨F, D.diffeo.1.contMDiff.comp hΦ', Subtype.ext (Diffeomorph.ext fun x => ?_), rfl⟩,
    ?_⟩
  · show D.diffeo.1 ((Φ 0).symm x) = D.diffeo.1 x
    exact congrArg _ ((congrArg (Φ 0).symm (h0 x)).symm.trans ((Φ 0).symm_apply_apply x))
  · show (fun y => Φ 1 (D.diffeo.1.symm y)) '' Set.range D.glueing.seam = h '' D.curve
    rw [← h1, SurfaceCut.curve, image_image]

variable [ConnectedSpace Y.surface.carrier]

/-- **Non-separating cuts are joined**: a property of cuts with connected cut surface which passes
along isotopies, to disjoint cuts and along single crossings holds for all of them as soon as it
holds for one. -/
theorem surfaceCut_induction (Q : SurfaceCut Y → Prop) (D₀ D₁ : SurfaceCut Y)
    (h₀ : ConnectedSpace D₀.source.surface.carrier) (h₁ : ConnectedSpace D₁.source.surface.carrier)
    (hiso : ∀ (D : SurfaceCut Y) (e : Morphism.MarkedDiffeo Y D.target),
      Morphism.Isotopic D.diffeo e → Q D → Q { D with diffeo := e })
    (hdisj : ∀ D D' : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → Disjoint D.curve D'.curve → Q D → Q D')
    (hcross : ∀ D D' : SurfaceCut Y, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → CrossesOnce D.curve D'.curve → Q D → Q D')
    (h : Q D₀) : Q D₁ := by
  set U := (Y.points : Set Y.surface.carrier)ᶜ with hU'
  have hU : IsOpen U := Y.points.finite_toSet.isClosed.isOpen_compl
  have hc : IsPreconnected U := connectedSpace_iff_isPreconnected_compl.1 inferInstance
  let o := Y.surface.orientation.toPort
  let Ns : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier → Prop :=
    fun a => a.range ⊆ U ∧ IsPreconnected (U \ a.range)
  let All : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier → Prop :=
    fun a => ∀ D : SurfaceCut Y, D.curve = a.range → Q D
  have hconn : ∀ {a} {D : SurfaceCut Y}, Ns a → D.curve = a.range →
      ConnectedSpace D.source.surface.carrier := fun {a D} ha hD =>
    D.connectedSpace_source_iff.2 (hD ▸ ha.2)
  have hsame : ∀ {a} {D : SurfaceCut Y}, Ns a → D.curve = a.range → Q D → All a := by
    intro a D ha hD hQ D' hD'
    obtain ⟨e, he, h0, heU⟩ := Port.exists_annularBand_subset o hU ha.1
    have hb : Ns (he.parallel 1) := ⟨(range_subset_iff.2 fun t => ⟨(t, 1), rfl⟩ :
      (he.parallel 1).range ⊆ Set.range e).trans heU,
      (Port.IsCrossingChainIn.parallel o hU he heU 0 1).isPreconnected_diff o hU (h0 ▸ ha.2)⟩
    have hd : Disjoint a.range (he.parallel 1).range := h0 ▸ he.disjoint_parallel zero_ne_one
    obtain ⟨D'', hD''⟩ := exists_surfaceCut_curve_eq hb.1
    exact hdisj D'' D' (hconn hb hD'') (hconn ha hD') (hD'' ▸ hD' ▸ hd.symm)
      (hdisj D D'' (hconn ha hD) (hconn hb hD'') (hD ▸ hD'' ▸ hd) hQ)
  have hstep : ∀ {a b} {g : Y.surface.carrier → Y.surface.carrier}, Ns a → Ns b →
      Port.IsIsotopicToIdIn (𝓡 2) U g → g '' a.range = b.range → All a → All b := by
    intro a b g ha hb hg him hA
    obtain ⟨D, hD⟩ := exists_surfaceCut_curve_eq ha.1
    obtain ⟨e, he, hcurve⟩ := exists_isotopic_curve_eq hg D
    exact hsame hb (hcurve.trans (by rw [hD, him])) (hiso D e he (hA D hD))
  have hmeet : ∀ {a b : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier}, Ns a → Ns b →
      a.IsTransverse b → (a.range ∩ b.range).ncard = 1 → All a → All b := by
    intro a b ha hb ht h1 hA D' hD'
    obtain ⟨D, hD⟩ := exists_surfaceCut_curve_eq ha.1
    exact hcross D D' (hconn ha hD) (hconn hb hD')
      (hD ▸ hD' ▸ crossesOnce_of_isTransverse ht h1) (hA D hD)
  have main : ∀ {a b}, Port.IsCrossingChainIn U a b →
      (Ns a ↔ Ns b) ∧ (Ns a → (All a ↔ All b)) := by
    intro a b hab
    induction hab with
    | rel a b hl =>
      have hch : Port.IsCrossingChainIn U a b := .rel _ _ hl
      rcases hl with ⟨g, hg, him⟩ | ⟨ha, hb, ht, h1⟩
      · have hsub : a.range ⊆ U ↔ b.range ⊆ U := by
          refine ⟨fun h => him ▸ (hg.mapsTo.mono_left h).image_subset, fun h x hx => ?_⟩
          by_contra hxU
          exact hxU (hg.apply_of_notMem hxU ▸ h (him ▸ mem_image_of_mem g hx))
        obtain ⟨k, hk, hkg, -⟩ := hg.exists_inverse
        have hns : Ns a ↔ Ns b :=
          ⟨fun h => ⟨hsub.1 h.1, hch.isPreconnected_diff o hU h.2⟩,
            fun h => ⟨hsub.2 h.1, hch.symm.isPreconnected_diff o hU h.2⟩⟩
        exact ⟨hns, fun h => ⟨hstep h (hns.1 h) hg him,
          hstep (hns.1 h) h hk (by rw [← him, hkg.image_image])⟩⟩
      · have hns : Ns a ↔ Ns b :=
          ⟨fun h => ⟨hb, hch.isPreconnected_diff o hU h.2⟩,
            fun h => ⟨ha, hch.symm.isPreconnected_diff o hU h.2⟩⟩
        exact ⟨hns, fun h => ⟨hmeet h (hns.1 h) ht h1,
          hmeet (hns.1 h) h ht.symm (by rwa [inter_comm])⟩⟩
    | refl a => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
  obtain ⟨a, haD, ha⟩ := D₀.exists_simpleClosedCurve
  obtain ⟨b, hbD, hb⟩ := D₁.exists_simpleClosedCurve
  have hna : Ns a := ⟨ha, haD ▸ D₀.connectedSpace_source_iff.1 h₀⟩
  have hnb : Ns b := ⟨hb, hbD ▸ D₁.connectedSpace_source_iff.1 h₁⟩
  exact ((main (Port.isCrossingChainIn_of_isPreconnected_diff o hU hc ha hb hna.2 hnb.2)).2 hna).1
    (hsame hna haD.symm h) D₁ hbD.symm

end FarTopology.ConformalBlocks

end
