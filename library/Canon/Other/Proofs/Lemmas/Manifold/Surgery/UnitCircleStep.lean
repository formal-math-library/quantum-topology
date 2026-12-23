import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PhaseIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TwistedCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnitCircleAdded
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Surgery on a unit circle as a step between gluings

A phased twist of the sphere along the unit circle is the full twist of the cylinder near the
other components, so it turns a gluing on the twisted link into one on the link with the circle
framed `±1`. On a compact set off the wall it is the full twist up to an isotopy fixed near the
twisted link.

## Main results

* `Canon.SpatialFramedLink.IsUnitCircleSurgery.exists_isUnitCircleStep`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SpatialFramedLink

open CircleSurgery SphereThree

variable {A B : SpatialFramedLink}

/-- A component covering the horizontal circle may be taken to run along it at constant speed,
with the other components as they are. -/
theorem exists_horizontal_reparam {i : Fin A.numComponents}
    (h : range (A.curve i) = horizontalUnitCircle) :
    ∃ (r : Fin A.numComponents → Bool) (g : Fin A.numComponents → CircleReparam),
      (∀ t, (A.reverseComponents r).curve i ((g i).toFun t) = HopfPair.horizontalCircle t) ∧
      ∀ k ≠ i, r k = false ∧ g k = .id := by
  classical
  have e := curve_unlink_one
  obtain ⟨r, g, hg⟩ := exists_circleReparam (A.smooth i) (e ▸ (Link.unlink 1).smooth _)
    (A.periodic _) HopfPair.periodic_horizontalCircle (A.deriv_ne_zero _)
    (fun t => e ▸ (Link.unlink 1).deriv_ne_zero _ t) (fun s t h => (A.eq_imp _ _ s t h).2)
    (fun s t h => ((Link.unlink 1).eq_imp _ _ s t (e.symm ▸ h)).2)
    (by rw [h, SurgeryExamples.range_horizontalCircle]; rfl)
  refine ⟨fun k => if k = i then r else false, fun k => if k = i then g.symm else .id,
    fun t => ?_, fun k hk => ⟨if_neg hk, if_neg hk⟩⟩
  show (if (if i = i then r else false) then A.curve i (-_) else A.curve i _) = _
  simp only [↓reduceIte]
  have h1 := hg (g.symm.toFun t)
  rw [show g.toFun (g.symm.toFun t) = t by
    simp [CircleReparam.symm, CircleReparam.toFun_symm]] at h1
  cases r <;> exact h1

/-- Surgery on a horizontal unit circle framed `±1` keeps the manifold: after the circle is
parametrised, the two links are glued onto one manifold by a unit circle step. -/
theorem IsUnitCircleSurgery.exists_isUnitCircleStep (h : A.IsUnitCircleSurgery B) :
    ∃ (A₀ : SpatialFramedLink) (X : ClosedOrientedManifold 3) (ψA ψB : SphereThree → X.carrier),
      A.IsIsotopicUnoriented A₀ ∧ A₀.IsGluedBy X.orientation ψA ∧
      B.IsGluedBy X.orientation ψB ∧ A₀.IsUnitCircleStep ψA B ψB := by
  obtain ⟨e, ε, hε, hK, hf, hk⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, ε = twistFraming b :=
    hε.elim (fun h => ⟨true, by simp [h, twistFraming]⟩)
      fun h => ⟨false, by simp [h, twistFraming]⟩
  obtain ⟨r, g, hg, hother⟩ := exists_horizontal_reparam hK
  set A₀ := (A.reverseComponents r).reparameterised g (fun _ => 1) fun _ => one_pos
  have hvia := isIsotopicVia_reparameterised (A.reverseComponents r) g (fun _ => 1)
    fun _ => one_pos
  let e₀ : Option (Fin B.numComponents) ≃ Fin A₀.numComponents := e
  have hnum : A₀.framingNumber (e₀ none) = twistFraming b := by
    obtain ⟨φ, q, H, K⟩ := hvia
    exact (framingNumber_eq_of_isotopy _ φ q H K (e none)).trans
      ((A.framingNumber_reverseComponents r _).trans hf)
  have hcurve : ∀ k t, A₀.curve (e₀ (some k)) t = A.curve (e (some k)) t ∧
      A₀.framing (e₀ (some k)) t = A.framing (e (some k)) t := fun k t => by
    obtain ⟨hr, hg'⟩ := hother _ (e.injective.ne (Option.some_ne_none k))
    refine ⟨?_, ?_⟩
    · show (if r (e (some k)) then A.curve (e (some k)) (-_) else A.curve (e (some k))
        ((g (e (some k))).toFun t)) = _
      simp [hr, hg', CircleReparam.id]
    · show (1 : ℝ) • (if r (e (some k)) then A.framing (e (some k)) (-_) else A.framing (e (some k))
        ((g (e (some k))).toFun t)) = _
      simp [hr, hg', CircleReparam.id]
  -- the second coordinates of the other components avoid the trace of the wall
  let w : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => (toSphereThree p).wCoord
  have hwc : Continuous w := continuous_wCoord.comp continuous_toSphereThree
  have hKc : IsCompact (w '' ⋃ k, range (A.curve (e (some k)))) :=
    (isCompact_iUnion fun k => by
      rw [← (A.periodic _).image_Icc one_pos 0]
      exact isCompact_Icc.image (A.smooth _).continuous).image hwc
  have hKW : Disjoint (w '' ⋃ k, range (A.curve (e (some k)))) wallTrace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hW
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    exact (hk k t).1 (wCoord_toSphereThree_mem_wallTrace_iff.1 hW)
  obtain ⟨α, hα, U, hN, hUo, hKU, hUW, ⟨hIU, hαeq⟩, hUeq⟩ :=
    exists_phasedTwist_eq_fullTwist b hKc.isClosed hKW
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hKc.isClosed.isOpen_compl.mem_nhds (x := (0 : ℂ)) fun h0 =>
      disjoint_left.1 hKW h0 ⟨by simp, by simp⟩)
  let O : Set (EuclideanSpace ℝ (Fin 3)) := w ⁻¹' (U ∩ {z | δ < ‖z‖})
  have hO : IsOpen O := (hUo.inter (isOpen_lt continuous_const continuous_norm)).preimage hwc
  have hcore : ∀ k t, A₀.curve (e₀ (some k)) t ∈ O := fun k t => by
    have hm : w (A.curve (e (some k)) t) ∈ w '' ⋃ k, range (A.curve (e (some k))) :=
      mem_image_of_mem _ (mem_iUnion.2 ⟨k, t, rfl⟩)
    rw [(hcurve k t).1]
    exact ⟨hKU hm, not_le.1 fun hle => hball (mem_closedBall_zero_iff.2 hle) hm⟩
  -- thin tubes along the framings
  obtain ⟨T₁, c, hc, hT₁, hvec⟩ := A₀.exists_hasTubeFramings_along
  choose d hd hthin using fun k : Fin B.numComponents =>
    hT₁.1.exists_thin (e₀ (some k)) hO.isClosed_compl fun t => not_not_intro (hcore k t)
  let ρ : Fin A₀.numComponents → ℝ := fun i => (e₀.symm i).elim 1 d
  have hρ : ∀ i, 0 < ρ i := fun i => by
    obtain ⟨_ | k, rfl⟩ := e₀.surjective i <;> simp [ρ, hd]
  set T := fun i (p : ℝ × ℂ) => T₁ i (p.1, squeeze (ρ i) p.2)
  have hT : A₀.toLink.HasTubeFramings T A₀.framingNumber := hT₁.shrink hρ
  have hmem : ∀ k p, T (e₀ (some k)) p ∈ O := fun k p => not_not.1
    (hthin k _ _ (by simpa [ρ] using norm_squeeze_lt (hd k) p.2))
  have hwall : ∀ k p, T (e₀ (some k)) p ∉ twistWall := fun k p hp =>
    disjoint_left.1 hUW (hmem k p).1 (wCoord_toSphereThree_mem_wallTrace_iff.2 hp)
  -- their images are tubes along the framings of the twisted link
  set τ := fun k (p : ℝ × ℂ) => fullTwist (-twistFraming b) (T (e₀ (some k)) p)
  have hτ : B.toLink.IsOpenTubeFamily τ :=
    { smooth := fun k => contDiff_iff_contDiffAt.2 fun p =>
        (contDiffAt_fullTwist _ (hwall k p)).comp p (hT.1.smooth _).contDiffAt
      periodic := fun k t z =>
        congrArg (fullTwist (-twistFraming b)) (hT.1.periodic (e₀ (some k)) t z)
      deriv_bijective := fun k p => by
        rw [fderiv_fun_comp p ((contDiffAt_fullTwist _ (hwall k p)).differentiableAt (by simp))
          ((hT.1.smooth _).differentiable (by simp) p)]
        have hi := fderiv_fullTwist_injective (-twistFraming b) (hwall k p)
        have hb : Function.Bijective
            (fderiv ℝ (fullTwist (-twistFraming b)) (T (e₀ (some k)) p)) :=
          ⟨hi, LinearMap.surjective_of_injective
            (f := (fderiv ℝ (fullTwist (-twistFraming b)) _).toLinearMap) hi⟩
        exact hb.comp (hT.1.deriv_bijective _ p)
      eq_imp := fun k l p q h => by
        obtain ⟨hkl, hr⟩ := hT.1.eq_imp _ _ p q (fullTwist_injective _ h)
        exact ⟨Option.some_inj.1 (e₀.injective hkl), hr⟩
      core := fun k t => by
        show fullTwist _ (T (e₀ (some k)) (t, 0)) = _
        rw [show T (e₀ (some k)) (t, 0) = _ from hT.1.core _ t, (hcurve k t).1, (hk k t).2.1] }
  have hτf : B.toLink.HasTubeFramings τ B.framingNumber := by
    refine Link.hasTubeFramings_of_hasPushOffLinking hτ fun k => ?_
    have e1 : Link.tubeVector τ k = fun t => (ρ (e₀ (some k)) * c) • B.framing k t := by
      funext t
      have h1 : Link.tubeVector τ k t = fderiv ℝ (fullTwist (-twistFraming b))
          (T (e₀ (some k)) (t, 0)) (Link.tubeVector T (e₀ (some k)) t) := by
        rw [Link.tubeVector, fderiv_fun_comp _
          ((contDiffAt_fullTwist _ (hwall k _)).differentiableAt (by simp))
          ((hT.1.smooth _).differentiable (by simp) _)]
        rfl
      rw [h1, show Link.tubeVector T (e₀ (some k)) t = _ from hT₁.1.tubeVector_shrink hρ _ t,
        hvec, smul_smul, map_smul, show T (e₀ (some k)) (t, 0) = _ from hT.1.core _ t,
        (hcurve k t).1, (hcurve k t).2, (hk k t).2.2]
    rw [e1]
    exact (B.hasPushOffLinking_framingNumber k).smul_pos (mul_pos (hρ _) hc)
  obtain ⟨X, ψ, σ, gX⟩ := hτ.exists_isSurgeryGluing
  obtain ⟨TA, SA, hTA, gA, hout⟩ := gX.add_twistedCircle e₀ (funext hg) hα hN hT
    hnum hδ (fun k p => (hmem k p).2) fun k p => hUeq _ (hmem k p).1
  have hgA : A₀.IsGluedBy X.orientation (ψ ∘ phasedTwist b hα) := ⟨TA, SA, hTA, gA⟩
  refine ⟨A₀, X, ψ ∘ phasedTwist b hα, ψ, ⟨r, _, hvia⟩, hgA, ⟨τ, σ, hτf, gX⟩, e₀,
    twistFraming b, hε, funext hg, hnum, fun k t => ?_, ?_, fun q hq => ?_, fun C hC hCW => ?_⟩
  · rw [(hcurve k t).1, (hcurve k t).2]
    exact hk k t
  · exact congrArg ψ (phasedTwist_northPole b hα hN)
  · exact ⟨phasedTwist b hα q, hout q hq, rfl⟩
  -- a phase for which the twist is the full twist over `C`
  have hC'c : IsCompact (w '' (C ∪ ⋃ k, range (A.curve (e (some k))))) :=
    (hC.union (isCompact_iUnion fun k => by
      rw [← (A.periodic _).image_Icc one_pos 0]
      exact isCompact_Icc.image (A.smooth _).continuous)).image hwc
  have hC'W : Disjoint (w '' (C ∪ ⋃ k, range (A.curve (e (some k))))) wallTrace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp | hp, rfl⟩ hW
    · exact disjoint_left.1 hCW hp (wCoord_toSphereThree_mem_wallTrace_iff.1 hW)
    · exact disjoint_left.1 hKW (mem_image_of_mem _ hp) hW
  obtain ⟨α', hα', U', hN', hU'o, hCU', hU'W, ⟨hIU', hα'eq⟩, hU'eq⟩ :=
    exists_phasedTwist_eq_fullTwist b hC'c.isClosed hC'W
  obtain ⟨φ, hφc, hφV, hφtwist⟩ := exists_ambientIsotopy_phasedTwist b hα hα'
    (hUo.inter hU'o) ⟨hIU, hIU'⟩ fun z hz => (hα'eq z hz.2).trans (hαeq z hz.1).symm
  have hBV : ∀ x ∈ B.toLink.image, (toSphereThree x).wCoord ∈ U ∩ U' := fun x hx => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    rw [(hk k t).2.1, wCoord_toSphereThree_fullTwist]
    exact ⟨hKU (mem_image_of_mem _ (mem_iUnion.2 ⟨k, t, rfl⟩)),
      hCU' (mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨k, t, rfl⟩)))⟩
  refine ⟨φ, hφc, eventually_nhdsSet_iff_exists.2 ⟨w ⁻¹' (U ∩ U'),
    (hUo.inter hU'o).preimage hwc, hBV, fun x hx => hφV x hx⟩, fun p hp hpA => ?_⟩
  have hpU : w p ∈ U' := hCU' (mem_image_of_mem _ (.inl hp))
  have hp0 : (toSphereThree p).wCoord ≠ 0 := fun h0 =>
    disjoint_left.1 hU'W hpU (by rw [show w p = 0 from h0]; exact ⟨by simp, by simp⟩)
  have h1 := hφtwist p _ hp0 (hU'eq p hpU)
  have hpA' : toSphereThree p ∉ A₀.toLink.sphereImage := fun hm => hpA
    (toSphereThree_injective.mem_set_image.1 hm)
  refine ⟨fun hm => hout _ hpA' (h1 ▸ mem_image_of_mem _ hm), ?_⟩
  show ψ _ = ψ _
  rw [h1]

end Canon.SpatialFramedLink

end
