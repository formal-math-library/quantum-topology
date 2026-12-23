/-
Cables of the diagrams of a framed link as diagrams of its cables.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Diagram.CableFamilyLink
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.RefinedNotions.Satellite.BlackboardTube
import Canon.Lemmas.RefinedNotions.Satellite.CableValues
import Canon.Lemmas.FurtherNotions.CableSpaces

/-!
# Cables of diagrams as diagrams of cables

Let an oriented code be a diagram of the mirror image of a link in space with a tube, the writhe of
each component being minus the linking number of the component with its parallel.  Then the cables
of the code are diagrams of the mirror images of the cables along the tube, with alternating
directions, and their writhes are minus the framing numbers of these cables.

## Main results

* `RefinedNotions.exists_isMappedTo_framedCable`: the framed cables along two tubes.
* `RefinedNotions.exists_isDiagramOfSphere_cable`: **cables of diagrams are diagrams of cables**.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set Function FoamCat FoamCat.KirbyColour Lasagna
open _root_.Diagram (PD leftNormal)

noncomputable section

namespace RefinedNotions

variable {n : ℕ}

/-- **The framed cables along two tubes of one framed link**: if two links of space are isotopic and
their components have the same linking numbers with their parallels, the end of an isotopy of the
sphere carries the framed cables along a tube of the one to those along a tube of the other. -/
theorem exists_isMappedTo_framedCable {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (T : Knot.Tube L) (T' : Knot.Tube L')
    (hlk : ∀ i, (T.corePair i).linkingNumber 0 1 = (T'.corePair i).linkingNumber 0 1)
    (m : Fin n → ℕ) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl g ∧ (framedCable T m).IsMappedTo g (framedCable T' m) := by
  obtain ⟨ε, Θ, hΘ, hΘT⟩ := Knot.Tube.exists_supportedFamily_of_linkingNumber_eq h T T' hlk
  obtain ⟨T₀, hT₀⟩ := FurtherNotions.KirbyColour.exists_reflected T ε
  obtain ⟨ρ, hρ⟩ := Lasagna.exists_placeTurns
  let M : ℕ := Finset.univ.sup m
  let σ : Fin n → ℝ → ℂ → ℂ := fun i => if ε i then fun _ w => w else ρ M
  have hσ : ∀ i, Manifold.IsSupportedFamily (Metric.ball (0 : ℂ) 1) (σ i) := fun i => by
    simp only [σ]
    split
    · exact .refl _
    · exact (hρ M).1
  obtain ⟨Λ, hΛ, hΛT⟩ := T.exists_supportedFamily_of_discFamily hσ
  obtain ⟨g, Ξ, hg, hi, hΞ⟩ := hΛ.exists_sphereEnd
  obtain ⟨g', Ξ', hg', hi', hΞ'⟩ := hΘ.exists_sphereEnd
  refine ⟨Ξ.trans Ξ', hi.trans hi', isMappedTo_trans
    (FurtherNotions.KirbyColour.isMappedTo_framedCable_of_turn hT₀ (h := g)
      (fun x => by rw [hΞ, hg]) (σ := fun i => σ i 1) (fun i t w => by rw [hg, hΛT]) m
      fun i j hj => ?_)
    (isMappedTo_framedCable (h := g') (fun i t w hw => ?_) (fun x => by rw [hΞ', hg']) m)⟩
  · simp only [σ]
    split
    · rfl
    · exact ((hρ M).2.2 j (hj.trans_le (Finset.le_sup (Finset.mem_univ i)))).1
  · rw [hg', hT₀]
    exact hΘT i t w hw

/-- Framed cables that the end of an isotopy carries to each other are equivalent links. -/
theorem equivalent_of_isMappedTo {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube L} {T' : Knot.Tube L'} {m : Fin n → ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hg : Manifold.IsSmoothlyIsotopicRefl g)
    (h : (framedCable T m).IsMappedTo g (framedCable T' m)) :
    (alternatingCable T m).toSphere.Equivalent (alternatingCable T' m).toSphere := by
  have htan : GlTwo.RoundLink.tangents ⟨_, (alternatingCable T' m).toSphere⟩ =
      GlTwo.RoundLink.tangents ⟨_, (alternatingCable T m).toSphere.mapDiffeo g⟩ := by
    rw [GlTwo.RoundLink.tangents_mapDiffeo]
    exact h.1.symm
  obtain ⟨e, he⟩ := exists_isotopic_sublink_of_tangents_eq htan
  exact (isotopic_mapDiffeo hg _).equivalent.trans ⟨e, he⟩

/-- The reflection keeps horizontal normals. -/
theorem mirrorMap_add_smul_leftNormal (x v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    Knot.mirrorMap (x + c • leftNormal v) = Knot.mirrorMap x + c • leftNormal v := by
  have h : Knot.mirrorMap (leftNormal v) = leftNormal v := by
    show (!₂[leftNormal v 0, leftNormal v 1, -leftNormal v 2] : EuclideanSpace ℝ (Fin 3)) = _
    simp [leftNormal]
  rw [map_add, map_smul, h]

/-- The parallel of a component in a thin blackboard tube of the mirror image of a drawn link turns
round it minus as often as the component crosses itself, with signs. -/
theorem linkingNumber_corePair_blackboard {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ T : Knot.Tube M.mirror,
      (∀ i t (x : ℝ), T i (t, x) = M.mirror i t +
        (ε * (√(1 + x ^ 2))⁻¹ * x) • leftNormal (deriv (M i) t)) →
      ∀ i, (T.corePair i).linkingNumber 0 1 = -∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  let K := Diagram.horizontalFramed M hD.deriv_horizontal
  obtain ⟨ε₀, hε₀, h⟩ := Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingNumber_pushoff_eq
    (K := K) hD (fun i t => ⟨rfl, Diagram.inner_leftNormal_self _⟩)
  refine ⟨ε₀, hε₀, fun ε hε hle T hT i => ?_⟩
  have hs : ε * (√2)⁻¹ ≤ ε₀ := (mul_le_of_le_one_right hε.le
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))).trans hle
  obtain ⟨Q, h0, h1, h2⟩ := h (ε * (√2)⁻¹) (by positivity) hs i
  have hQ : T.corePair i = Q.mirror := by
    refine Knot.Link.ext fun j t => ?_
    fin_cases j
    · exact (Knot.Tube.corePair_zero T i t).trans (congrArg Knot.mirrorMap (congrFun h0 t)).symm
    · refine (Knot.Tube.corePair_one T i t).trans (Eq.trans ?_
        (congrArg Knot.mirrorMap (congrFun h1 t)).symm)
      have h' := hT i t 1
      rw [Complex.ofReal_one] at h'
      change T i (t, 1) = _
      rw [h', mul_one, one_pow, one_add_one_eq_two]
      exact (mirrorMap_add_smul_leftNormal _ _ _).symm
  rw [hQ, Knot.Link.linkingNumber_mirror, h2]

/-- The mirror image of the mirror image of a link is the link. -/
theorem mirror_mirror_link (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    M.mirror.mirror = M :=
  Knot.Link.ext fun i t => by
    show (!₂[M i t 0, M i t 1, - -M i t 2] : EuclideanSpace ℝ (Fin 3)) = M i t
    ext j
    fin_cases j <;> simp

/-- Later copies lie further outside. -/
theorem copyRadius_strictMono : StrictMono copyRadius := fun i j h => by
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold copyRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The levels of the parallels of a blackboard tube grow with their number. -/
theorem level_lt {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (h : x < y) :
    ε * (√(1 + x ^ 2))⁻¹ * x < ε * (√(1 + y ^ 2))⁻¹ * y := by
  rw [mul_assoc, mul_assoc, inv_mul_eq_div, inv_mul_eq_div]
  refine mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (by positivity) (by positivity)).2 ?_) hε
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hx.trans h.le) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [pow_lt_pow_left₀ h hx two_ne_zero]

/-- They are small in a thin tube. -/
theorem abs_level_le {ε x : ℝ} (hε : 0 < ε) : |ε * (√(1 + x ^ 2))⁻¹ * x| ≤ ε := by
  rw [mul_assoc, abs_mul, abs_of_pos hε, inv_mul_eq_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le ?_))
  rw [sq_abs]
  linarith

/-- **Cables of diagrams are diagrams of cables.**  Let the code `P` be a diagram of the mirror
image of a link in space, its components being numbered as in the link, and let the writhe of each
component be minus the linking number of the component with its parallel in the tube `T`.  Then the
cable of `P` with `m i` copies of the component `i` is, with some directions, a diagram of the
mirror image of the alternating cable along `T`, and its writhe is minus the framing number of
this. -/
theorem exists_isDiagramOfSphere_cable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Knot.Tube L) {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin n}
    (hP : P.IsNumberedDiagramOfSphere o L.toSphere.sphereMirror e)
    (hw : ∀ i, P.linking o (e.symm i) (e.symm i) = -(T.corePair i).linkingNumber 0 1)
    (m : Fin n → ℕ) :
    ∃ od : (P.cable fun c => m (e c)).Orientation,
      (P.cable fun c => m (e c)).writhe od = -GlTwo.framingNumber (framedCable T m) ∧
      (P.cable fun c => m (e c)).IsDiagramOfSphere od
        (alternatingCable T m).toSphere.sphereMirror := by
  obtain ⟨L', D, comp, par, hL', ⟨M, hM, hD⟩, hm, he⟩ := hP
  have hLM : L.IsotopicB M.mirror := by
    have h := LinkPoly.MortonCromwell.isotopic_sphereMirror (hL'.trans hM.toSphere)
    rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq,
      ← LinkPoly.MortonCromwell.toSphere_mirror] at h
    exact Knot.Link.isotopic_of_isotopic_toSphere h
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable (fun c => m (e c)) o
  obtain ⟨ε₀, hε₀, hcab⟩ := hm.exists_pos_presents_cable he hD (fun c => m (e c)) hoE
  obtain ⟨ε₁, hε₁, hlk⟩ := linkingNumber_corePair_blackboard hD
  have hder : ∀ i t, deriv (M.mirror i) t = Knot.mirrorMap (deriv (M i) t) := fun i t =>
    (Knot.mirrorMap.hasFDerivAt.comp_hasDerivAt t
      (((M.contDiff i).differentiable (by simp)) t).hasDerivAt).deriv
  have hnor : ∀ i t, leftNormal (deriv (M.mirror i) t) = leftNormal (deriv (M i) t) := fun i t => by
    rw [hder]
    rfl
  obtain ⟨ε, hε, hle, V, hV⟩ := exists_blackboardTube M.mirror (fun i t => by
    rw [hder]
    exact hD.deriv_horizontal i t) (lt_min hε₀ hε₁)
  have hV' : ∀ i t (x : ℝ), V i (t, x) = M.mirror i t +
      (ε * (√(1 + x ^ 2))⁻¹ * x) • leftNormal (deriv (M i) t) := fun i t x => by
    rw [hV, hnor]
    simp [smul_smul]
  have heq : ∀ i, (T.corePair i).linkingNumber 0 1 = (V.corePair i).linkingNumber 0 1 := fun i => by
    rw [hlk ε hε (hle.trans (min_le_right _ _)) V hV', ← hm.linking_symm_self e he, hw, neg_neg]
  let ι := (Fintype.equivFin (Parallel m)).symm
  let A := alternatingCable V m
  let η : Fin (Fintype.card (Parallel m)) → Bool := fun a => ((ι a).2 : ℕ).bodd
  let C := A.mirror.reorient η
  have hC : ∀ a t, C a t = M (ι a).1 t + (ε * (√(1 + copyRadius (ι a).2 ^ 2))⁻¹ *
      copyRadius (ι a).2) • leftNormal (deriv (M (ι a).1) t) := fun a t => by
    have h : parallelSign (ι a).2 * Knot.Link.flip (η a) t = t := by
      rw [parallelSign, FurtherNotions.KirbyColour.neg_one_pow_bodd]
      cases h : η a <;> simp only [η] at h <;> simp [h, Knot.Link.flip]
    show Knot.mirrorMap (V (ι a).1 (parallelSign (ι a).2 * Knot.Link.flip (η a) t, _)) = _
    rw [h, hV', mirrorMap_add_smul_leftNormal]
    exact congrArg (· + _) (congrArg (fun N : Knot.Link _ _ n => N (ι a).1 t)
      (mirror_mirror_link M))
  obtain ⟨Dk, ⟨comp', par', hm'⟩, hproj, -⟩ := hcab (fun a => (ι a).1) (fun a => (ι a).2)
    (fun a => ε * (√(1 + copyRadius (ι a).2 ^ 2))⁻¹ * copyRadius (ι a).2)
    (fun a => by rw [Equiv.apply_symm_apply]; exact (ι a).2.isLt)
    (fun i j hj => ⟨ι.symm ⟨i, j, by rwa [Equiv.apply_symm_apply] at hj⟩,
      congrArg Sigma.fst (ι.apply_symm_apply _),
      congrArg (fun z : Parallel m => (z.2 : ℕ)) (ι.apply_symm_apply _)⟩)
    (fun a b h1 h2 => ι.injective (Sigma.ext h1 ((Fin.heq_ext_iff (congrArg m h1)).2 h2)))
    (fun a => (abs_level_le hε).trans (hle.trans (min_le_left _ _)))
    (fun a b _ h => level_lt hε (Strand.copyRadius_pos _).le (copyRadius_strictMono h)) C hC
  obtain ⟨od, hod⟩ := hm'.exists_orientation_reorient η
  have hA : C.reorient η = A.mirror := Knot.Link.ext fun a t =>
    congrArg (A.mirror a) (Knot.Link.flip_flip (η a) t)
  have hpres : (P.cable fun c => m (e c)).Presents od (Dk.reorient η) :=
    ⟨comp', _, hm'.reorient η hod⟩
  have hproj' := hproj.reorient η
  rw [hA] at hproj'
  obtain ⟨g, hg, hmap⟩ := exists_isMappedTo_framedCable hLM T V heq m
  refine ⟨od, ?_, ?_⟩
  · have hmir := hproj'.mirror
    rw [mirror_mirror_link] at hmir
    rw [GlTwo.framingNumber_mapped (preserves_of_isotopicRefl hg) hmap,
      framingNumber_blackboard hε hV hmir, _root_.Diagram.PlaneDiagram.writhe_mirror, neg_neg,
      hpres.writhe_eq]
  · have hdiag : (P.cable fun c => m (e c)).IsDiagramOfSphere od A.toSphere.sphereMirror := by
      refine ⟨A.mirror, ?_, Dk.reorient η, hpres, hproj'.isDiagramOf⟩
      rw [LinkPoly.MortonCromwell.toSphere_mirror]
      exact Knot.Link.IsotopicB.refl _
    obtain ⟨σ, hσ⟩ := (equivalent_of_isMappedTo hg hmap).symm
    exact FurtherProofs.RationalSurgery.Diagram.PD.IsDiagramOfSphere.of_equivalent hdiag
      ⟨σ, LinkPoly.MortonCromwell.isotopic_sphereMirror hσ⟩

end RefinedNotions

end
