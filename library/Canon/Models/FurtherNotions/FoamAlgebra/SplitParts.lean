/-
The two halves of the output link of a split diagram.
-/
import Canon.Lemmas.Knot.FramingTurn
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.Twist.Base.SplitDiagram
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Lemmas.Lasagna.Twist.Turn
import Canon.Lemmas.Lasagna.Twist.Winding.LinkParts
import Canon.Lemmas.FurtherNotions.CrossingLink
import Canon.Lemmas.FurtherNotions.FoamAlgebra.SplitCollar
import Canon.Models.LasagnaBall.Radial
import Canon.Models.RoundAnnulus

/-!
# The halves of a split diagram

The surface of a split diagram joins the input links to the output link by segments.  So the output
link consists of the input links seen from the outer sphere, with another framing: the framing of
the surface is a path of fields from one to the other, and an isotopy of the sphere which fixes the
output link turns them into each other.

## Main result

* `FurtherNotions.FoamAlgebra.exists_split_parts`: the isotopy and the halves of the output link.
-/

open Set Function Filter Metric Knot Lasagna FurtherTheory.TreeChart
open scoped ContDiff Topology Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.FoamAlgebra

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : R4) 1

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}

/-- The differential of a parametrised ball of a split diagram. -/
private theorem tangentMap_ball (hE : E.IsSplit) (b : Bool) {v : TangentBundle (𝓡 4) R4}
    (hv : v.proj ∈ closedBall (0 : R4) 1) :
    tangentMap (𝓡 4) (𝓡 4) (E.ball b).toFun v =
      ⟨splitCentre b + (1 / 4 : ℝ) • v.proj, (1 / 4 : ℝ) • v.2⟩ := by
  have hd : HasFDerivAt (fun p : R4 => splitCentre b + (1 / 4 : ℝ) • p)
      ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ R4) v.proj :=
    ((hasFDerivAt_id (𝕜 := ℝ) (v.proj : R4)).const_smul (1 / 4 : ℝ)).const_add (splitCentre b)
  rw [tangentMap_eq_of_eqOn_closedBall (hE.1 b) hv ((E.ball b).mdifferentiableAt_toFun hv)
    hd.hasMFDerivAt.mdifferentiableAt]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans hd.fderiv) v.2

/-- The differential of a parametrised sphere of a split diagram. -/
private theorem tangentMap_sphereMap (hE : E.IsSplit) (b : Bool) (v : TangentBundle (𝓡 3) S3) :
    tangentMap (𝓡 3) (𝓡 4) (E.ball b).sphereMap v =
      ⟨splitCentre b + (1 / 4 : ℝ) • (v.proj : R4), (1 / 4 : ℝ) • sphereVec v⟩ := by
  have h := tangentMap_comp_at (g := (E.ball b).toFun) v
    ((E.ball b).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
  exact h.trans (tangentMap_ball hE b (sphere_subset_closedBall v.proj.2))

/-- The segments of a split diagram are connected. -/
private theorem isPreconnected_splitRay (b : Bool) (p : R4) : IsPreconnected (splitRay b p) := by
  refine Convex.isPreconnected fun x hx y hy a c ha hc hac => ?_
  obtain ⟨hx1, s, hs, rfl⟩ := hx
  obtain ⟨hy1, t, ht, rfl⟩ := hy
  refine ⟨?_, a * s + c * t, by nlinarith, ?_⟩
  · exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : R4) 1 (mem_closedBall_zero_iff.2 hx1)
      (mem_closedBall_zero_iff.2 hy1) ha hc hac)
  · rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_add_add_comm, ← add_smul, hac,
      one_smul]

/-- The surface of a split diagram is oriented along the inner links by an outward vector and the
direction of the link. -/
private theorem exists_frame (hE : E.IsSplit) (b : Bool) {v : TangentBundle (𝓡 3) S3}
    (hv : v ∈ (L b).tangents) : ∃ a : R4, 0 < ⟪(v.proj : R4), a⟫_ℝ ∧
      ((⟨splitCentre b + (1 / 4 : ℝ) • (v.proj : R4), a⟩ : TangentBundle (𝓡 4) R4),
        (⟨splitCentre b + (1 / 4 : ℝ) • (v.proj : R4), (1 / 4 : ℝ) • sphereVec v⟩ :
          TangentBundle (𝓡 4) R4)) ∈ E.surface.frames := by
  obtain ⟨a, ha, hq⟩ := (E.crosses' b).2.1 v hv
  rw [tangentMap_sphereMap hE] at hq
  have h := tangentMap_ball hE b (v := ⟨v.proj, a⟩) (sphere_subset_closedBall v.proj.2)
  change (tangentMap (𝓡 4) (𝓡 4) (E.ball b).toFun ⟨v.proj, a⟩, _) ∈ _ at hq
  rw [h] at hq
  refine ⟨_, ?_, hq⟩
  show 0 < ⟪(v.proj : R4), (1 / 4 : ℝ) • a⟫_ℝ
  rw [inner_smul_right, real_inner_comm]
  exact mul_pos (by norm_num) ha

/-- The inner links of a split diagram, seen from the outer sphere. -/
private theorem exists_seen (hE : E.IsSplit) {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) :
    ∃ (K : Bool → SphereLink) (U : SphereLink), (∀ b, (K b).IsMappedTo (h b) (L b)) ∧
      (∀ b, ∀ q ∈ (K b).carrier, InSplitHemisphere b q) ∧
      U.tangents = (K true).tangents ∪ (K false).tangents ∧
      U.framing = (K true).framing ∪ (K false).framing ∧ U.tangents = T.tangents := by
  choose K hK using fun b => (L b).exists_isMappedTo (h b).symm
  have hK' : ∀ b, (K b).IsMappedTo (h b) (L b) := fun b => (hK b).symm
  have hhemi : ∀ b, ∀ q ∈ (K b).carrier, InSplitHemisphere b q := fun b q hq => by
    have hp : h b q ∈ (L b).carrier := by
      rw [OrientedFramedLink.carrier_eq_image (hK' b)]
      exact mem_image_of_mem _ hq
    have hne : ‖(q : R4) - splitCentre b‖ ≠ 0 := fun e => by
      rw [norm_eq_zero, sub_eq_zero] at e
      have := norm_splitCentre b
      rw [← e, norm_eq_of_mem_sphere] at this
      norm_num at this
    have e := inSplitHemisphere_add_smul (hE.2.1 b _ hp) (norm_nonneg ((q : R4) - splitCentre b))
    rwa [hh, smul_inv_smul₀ hne, add_sub_cancel] at e
  obtain ⟨U, hUt, hUf⟩ := (K true).exists_union (K false) (disjoint_left.2 fun q h1 h2 =>
    Bool.noConfusion (eq_of_inSplitHemisphere (hhemi _ q h1) (hhemi _ q h2)))
  refine ⟨K, U, hK', hhemi, hUt, hUf, ?_⟩
  choose D hD hDb using fun b => Diagram.exists_isRadial (L b) (r := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨E', hE'⟩ := exists_isSplit_of_cylinders hh hK' hE.2.1 D hDb
    (fun b => ((hD b).surface_eq (hDb b)).1) hUt hUf
  have hc : E'.surface.carrier = E.surface.carrier := hE'.2.2.trans hE.2.2.symm
  have hf : E'.surface.frames = E.surface.frames := by
    refine Surface.frames_eq_of_side hc fun x hx => ?_
    rw [hE'.2.2] at hx ⊢
    obtain ⟨b, _, ⟨v, hv, rfl⟩, hx⟩ := hx
    obtain ⟨a, ha, hq⟩ := exists_frame hE' b hv
    obtain ⟨a', ha', hq'⟩ := exists_frame hE b hv
    refine ⟨splitRay b v.proj, fun y hy => ⟨b, v.proj, mem_image_of_mem _ hv, hy⟩,
      isPreconnected_splitRay b _, hx, _, hq, _, hq', rfl, ?_, innerₛₗ ℝ (v.proj : R4), ?_, ha, ha'⟩
    · refine ⟨?_, 1 / 4, le_rfl, rfl⟩
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_splitCentre, norm_eq_of_mem_sphere]
      norm_num
    · show ⟪(v.proj : R4), (1 / 4 : ℝ) • sphereVec v⟫_ℝ = 0
      rw [inner_smul_right, inner_sphereVec, mul_zero]
  exact (CrossingLink.tangents_subset hc hf.ge E'.crosses_standard' E.crosses_standard').antisymm
    (CrossingLink.tangents_subset hc.symm hf.le E.crosses_standard' E'.crosses_standard')

/-- The image of a vector of space under a map of the sphere. -/
private theorem sphereVec_tangentMap_spaceVec {g : S3 → S3} (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (x u : R3) : sphereVec (tangentMap (𝓡 3) (𝓡 3) g (spaceVec x u)) =
      fderiv ℝ (fun y => (g (stereoInv y) : R4)) x u := by
  have h1 := tangentMap_comp_at (g := g) (⟨x, u⟩ : TangentBundle (𝓡 3) R3)
    (hg.mdifferentiable (by simp) _) (contMDiff_stereoInv.mdifferentiable (by simp) x)
  have h2 := tangentMap_comp_at (g := fun q : S3 => (q : R4)) (⟨x, u⟩ : TangentBundle (𝓡 3) R3)
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)
    ((hg.comp contMDiff_stereoInv).mdifferentiable (by simp) x)
  rw [sphereVec, spaceVec, ← h1, ← h2, ← mfderiv_eq_fderiv]
  rfl

/-- The side of a point of space from that of its image in the sphere. -/
theorem side_of_inSplitHemisphere {b : Bool} {x : R3} (h : InSplitHemisphere b (stereoInv x)) :
    x 0 ≠ 0 ∧ side x = b := by
  have h0 : x 0 ≠ 0 := fun e => by
    simp [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left, stereoInv_apply, e] at h
  exact ⟨h0, eq_of_inSplitHemisphere (inSplitHemisphere_stereoInv h0) h⟩

/-- The pole lies on neither side. -/
theorem not_inSplitHemisphere_spherePole (b : Bool) : ¬InSplitHemisphere b spherePole := by
  simp [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left, spherePole]

/-- The framing of a split diagram is a path of fields along the output link. -/
private theorem exists_path (hE : E.IsSplit) {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) {K : Bool → SphereLink}
    (hK : ∀ b, (K b).IsMappedTo (h b) (L b))
    (hKh : ∀ b, ∀ q ∈ (K b).carrier, InSplitHemisphere b q) {P : Set R3} (hP : IsCompact P)
    (hPK : ∀ x ∈ P, ∃ b, stereoInv x ∈ (K b).carrier) :
    ∃ N : ℝ → R3 → R3, ContinuousOn (uncurry N) (Icc (0 : ℝ) 1 ×ˢ P) ∧
      (∀ x ∈ P, ∀ b u, spaceVec x u ∈ (K b).framing → N 0 x = u) ∧
      (∀ x ∈ P, ∀ u, spaceVec x u ∈ T.framing → N 1 x = u) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ (γ : ℝ → R3) (t : ℝ), (∀ r, γ r ∈ P) → DifferentiableAt ℝ γ t →
        ∀ a : ℝ, N s (γ t) ≠ a • deriv γ t := by
  have hside : ∀ x : R3, ∀ b, stereoInv x ∈ (K b).carrier → x 0 ≠ 0 ∧ side x = b :=
    fun x b hb => side_of_inSplitHemisphere (hKh b _ hb)
  have hchart := isCollarChart_coneRay hP fun x hx => (hPK x hx).elim fun b hb => (hside x b hb).1
  set Φ : R3 × ℝ → R4 := fun q => coneRay (splitCentre (side q.1)) q with hΦ
  have hin : ∀ q ∈ P ×ˢ Icc (0 : ℝ) 1, Φ q ∈ E.surface.carrier := fun q hq => by
    obtain ⟨b, hb⟩ := hPK q.1 hq.1
    rw [hE.2.2]
    refine ⟨b, h b (stereoInv q.1), ?_, ?_⟩
    · rw [OrientedFramedLink.carrier_eq_image (hK b)]
      exact mem_image_of_mem _ hb
    · rw [splitRay_eq (hh b _).symm]
      refine ⟨q.2, hq.2, ?_⟩
      show coneRay (splitCentre (side q.1)) q = _
      rw [(hside _ _ hb).2]
  obtain ⟨e, hes, -, hee, hesm, -⟩ := hchart.exists_openPartialHomeomorph
  obtain ⟨ν, hν, hνn, hνt⟩ := E.surface.exists_framingField
  -- the differential of the chart and of its inverse
  have hd : ∀ q ∈ P ×ˢ Icc (0 : ℝ) 1, HasFDerivAt Φ (fderiv ℝ Φ q) q := fun q hq =>
    (hchart.differentiableAt (hchart.subset hq)).hasFDerivAt
  have hd' : ∀ q ∈ P ×ˢ Icc (0 : ℝ) 1, Φ q ∈ e.target := fun q hq => hee ▸ e.map_source (hes hq)
  have hback : ∀ q ∈ P ×ˢ Icc (0 : ℝ) 1, ∀ w, fderiv ℝ e.symm (Φ q) (fderiv ℝ Φ q w) = w :=
    fun q hq w => by
      have h1 := ((hesm.contDiffAt (e.open_target.mem_nhds (hd' q hq))).differentiableAt
        (by simp)).hasFDerivAt.comp q (hd q hq)
      have h2 : e.symm ∘ Φ =ᶠ[𝓝 q] id := by
        filter_upwards [e.open_source.mem_nhds (hes hq)] with y hy
        rw [comp_apply, ← hee, e.left_inv hy, id]
      exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id q)) w
  have hend : ∀ q ∈ P ×ˢ Icc (0 : ℝ) 1, ∀ (G : R3 → R4) (u : R3),
      (fun y => Φ (y, q.2)) =ᶠ[𝓝 q.1] G → ν (Φ q) = fderiv ℝ G q.1 u →
        (fderiv ℝ e.symm (Φ q) (ν (Φ q))).1 = u := fun q hq G u hG hu => by
    have h1 : HasFDerivAt (fun y => Φ (y, q.2))
        ((fderiv ℝ Φ q).comp ((ContinuousLinearMap.id ℝ R3).prod 0)) q.1 :=
      HasFDerivAt.comp (g := Φ) (f := fun y => (y, q.2)) q.1 (hd q hq)
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
    rw [hu, ← hG.fderiv_eq, h1.fderiv]
    exact congrArg Prod.fst (hback q hq _)
  have hfield : ∀ {y w : R4}, (⟨y, w⟩ : TangentBundle (𝓡 4) R4) ∈ E.surface.normal → ν y = w :=
    fun {y w} hy => by
      rw [hνn] at hy
      obtain ⟨z, -, hz⟩ := hy
      obtain rfl : z = y := congrArg Bundle.TotalSpace.proj hz
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.1 hz).2
  have hswap : ContinuousOn (fun r : ℝ × R3 => Φ (r.2, r.1)) (Icc (0 : ℝ) 1 ×ˢ P) :=
    (hchart.contDiffOn.continuousOn.mono hchart.subset).comp continuous_swap.continuousOn
      fun r hr => ⟨hr.2, hr.1⟩
  refine ⟨fun s x => (fderiv ℝ e.symm (Φ (x, s)) (ν (Φ (x, s)))).1, ?_, ?_, ?_, ?_⟩
  · exact continuous_fst.comp_continuousOn
      (((hesm.continuousOn_fderiv_of_isOpen e.open_target (by simp)).comp hswap fun r hr =>
        hd' _ ⟨hr.2, hr.1⟩).clm_apply (hν.comp hswap fun r hr => hin _ ⟨hr.2, hr.1⟩))
  · intro x hx b u hu
    have hv : tangentMap (𝓡 3) (𝓡 3) (h b) (spaceVec x u) ∈ (L b).framing :=
      (hK b).2 ▸ mem_image_of_mem _ hu
    have hn := (E.crosses' b).2.2 (mem_image_of_mem _ hv)
    rw [tangentMap_sphereMap hE, sphereVec_tangentMap_spaceVec (h b).contMDiff] at hn
    have hb : stereoInv x ∈ (K b).carrier := (K b).proj_mem_carrier_of_mem_framing hu
    have hg : DifferentiableAt ℝ (fun y => (h b (stereoInv y) : R4)) x :=
      (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞)).comp
        ((h b).contMDiff.comp contMDiff_stereoInv))).differentiable (by simp) x
    have hG : (fun y => Φ (y, 0)) =ᶠ[𝓝 x]
        fun y => splitCentre b + (1 / 4 : ℝ) • (h b (stereoInv y) : R4) := by
      filter_upwards [eventually_side (hside x b hb).1] with y hy
      show coneRay (splitCentre (side y)) (y, 0) = _
      rw [hy, (hside x b hb).2, hh, smul_smul, coneRay]
      simp only [sub_zero, add_zero]
      rw [one_div, one_div, mul_inv]
    refine hend (x, 0) ⟨hx, by simp⟩ _ u hG (.trans (congrArg ν hG.eq_of_nhds) ?_)
    refine (hfield hn).trans (.trans ?_ (DFunLike.congr_fun
      ((hg.hasFDerivAt.const_smul (1 / 4 : ℝ)).const_add (splitCentre b)).fderiv.symm u))
    rfl
  · intro x hx u hu
    refine hend (x, 1) ⟨hx, by simp⟩ _ u (Eventually.of_forall fun y => coneRay_one _ y)
      (.trans (congrArg ν (coneRay_one _ x)) ?_)
    rw [← sphereVec_spaceVec]
    exact hfield (E.crosses_standard'.2.2 (mem_image_of_mem _ hu))
  · intro s hs γ t hγ hγd a ha
    replace ha : (fderiv ℝ e.symm (Φ (γ t, s)) (ν (Φ (γ t, s)))).1 = a • deriv γ t := ha
    have hq : (γ t, s) ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hγ t, hs⟩
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := E.surface.exists_local_frames (hin _ hq)
    have hfr := hT _ ⟨hin _ hq, mem_of_mem_nhds hO⟩
    refine hνt _ hfr ?_
    have g1 : HasDerivAt (fun r => Φ (γ r, s)) (fderiv ℝ Φ (γ t, s) (deriv γ t, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun r => (γ r, s)) t (hd _ hq)
        (hγd.hasDerivAt.prodMk (hasDerivAt_const t s))
    have g2 : HasDerivAt (fun r => Φ (γ t, r)) (fderiv ℝ Φ (γ t, s) (0, 1)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r => (γ t, r)) s (hd _ hq)
        ((hasDerivAt_const s (γ t)).prodMk (hasDerivAt_id s))
    have h1 := E.surface.mem_span_frames_of_hasDerivWithinAt uniqueDiffWithinAt_univ (mem_univ t)
      g1.hasDerivWithinAt (fun r _ => hin (γ r, s) ⟨hγ r, hs⟩) hfr rfl
    have h2 := E.surface.mem_span_frames_of_hasDerivWithinAt (uniqueDiffOn_Icc zero_lt_one s hs) hs
      g2.hasDerivWithinAt (fun r hr => hin (γ t, r) ⟨hγ t, hr⟩) hfr rfl
    obtain ⟨w, hw⟩ := (hchart.bijective _ hq).2 (ν (Φ (γ t, s)))
    have hw1 : w.1 = a • deriv γ t := by
      rw [← ha, ← hw, hback _ hq]
    have e' : ν (Φ (γ t, s)) = a • fderiv ℝ Φ (γ t, s) (deriv γ t, 0) +
        w.2 • fderiv ℝ Φ (γ t, s) (0, 1) := by
      rw [← hw, ← map_smul, ← map_smul, ← map_add]
      congr 1
      exact Prod.ext (by simp [hw1]) (by simp)
    show ν (Φ (γ t, s)) ∈ _
    rw [e']
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- The inner links, seen from the outer sphere, are turned into the output link. -/
private theorem exists_turned (hE : E.IsSplit) {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) :
    ∃ (K : Bool → SphereLink) (U : SphereLink) (Θ : ℝ → R3 → R3),
      (∀ b, (K b).IsMappedTo (h b) (L b)) ∧
      (∀ b, ∀ q ∈ (K b).carrier, InSplitHemisphere b q) ∧
      U.tangents = (K true).tangents ∪ (K false).tangents ∧
      U.framing = (K true).framing ∪ (K false).framing ∧
      Manifold.IsSupportedFamily {x | x 0 ≠ 0} Θ ∧
      (∀ t x, stereoInv x ∈ T.carrier → Θ t x = x) ∧
      ∀ θ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (∀ x, θ (stereoInv x) = stereoInv (Θ 1 x)) →
        U.IsMappedTo θ T ∧ ∀ q ∈ U.carrier, θ q = q := by
  obtain ⟨K, U, hK, hKh, hUt, hUf, hUT⟩ := exists_seen hE hh
  have hUc : U.carrier = T.carrier := by rw [OrientedFramedLink.carrier, hUT]; rfl
  have hUK : ∀ q ∈ U.carrier, ∃ b, q ∈ (K b).carrier := fun q hq => by
    obtain ⟨v, hv, rfl⟩ := hq
    rw [hUt] at hv
    exact hv.elim (fun h => ⟨true, v, h, rfl⟩) fun h => ⟨false, v, h, rfl⟩
  have hpole : spherePole ∉ U.carrier := fun hp => by
    obtain ⟨b, hb⟩ := hUK _ hp
    exact not_inSplitHemisphere_spherePole b (hKh b _ hb)
  obtain ⟨n, M, hM⟩ := exists_isSphereImage_of_notMem hpole
  obtain ⟨m, M', hM'⟩ := exists_isSphereImage_of_notMem (hUc ▸ hpole)
  have hcar : ∀ {k : ℕ} {Z : SphereLink} {W : FramedLink (EuclideanSpace ℝ (Fin 3)) k},
      IsSphereImage Z W → ∀ x, stereoInv x ∈ Z.carrier ↔ ∃ i t, W.toFun i t = x :=
    fun {k Z W} hZ x => by
      rw [OrientedFramedLink.carrier, hZ.1]
      constructor
      · rintro ⟨_, ⟨i, t, a, -, rfl⟩, e⟩
        exact ⟨i, t, stereoInv_injective e⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hfield : ∀ {k : ℕ} (W : FramedLink (EuclideanSpace ℝ (Fin 3)) k), ∃ V : R3 → R3,
      ContDiff ℝ ∞ V ∧ ∀ i t, V (W.toFun i t) = W.framing i t := fun {k} W =>
    exists_contDiff_extension W.toLink.contDiff W.toLink.periodic W.toLink.deriv_ne_zero
      (fun _ _ _ _ h => W.toLink.injective h) W.contDiff_framing' W.periodic_framing'
  obtain ⟨V₀, hV₀, h0⟩ := hfield M
  obtain ⟨V₁, hV₁, h1⟩ := hfield M'
  set P : Set R3 := M.toLink.carrier with hPdef
  have hP : ∀ x, x ∈ P ↔ stereoInv x ∈ U.carrier := fun x => by
    rw [hcar hM, hPdef, Link.mem_carrier]
  have hPK : ∀ x ∈ P, ∃ b, stereoInv x ∈ (K b).carrier := fun x hx => hUK _ ((hP x).1 hx)
  obtain ⟨N, hN, hN0, hN1, hNt⟩ := exists_path hE hh hK hKh M.toLink.isCompact_carrier hPK
  have hMP : ∀ i t, M.toFun i t ∈ P := fun i t => (hP _).2 ((hcar hM _).2 ⟨i, t, rfl⟩)
  have hMP' : ∀ i t, M'.toFun i t ∈ P := fun i t =>
    (hP _).2 (hUc ▸ (hcar hM' _).2 ⟨i, t, rfl⟩)
  have hM0 : ∀ i t, N 0 (M.toFun i t) = M.framing i t := fun i t => by
    have h : spaceVec (M.toFun i t) (M.framing i t) ∈ U.framing := hM.2 ▸ ⟨i, t, rfl⟩
    rw [hUf] at h
    exact h.elim (hN0 _ (hMP i t) _ _) (hN0 _ (hMP i t) _ _)
  have hN1' : ∀ x ∈ P, N 1 x = V₁ x := fun x hx => by
    obtain ⟨i, t, rfl⟩ := (hcar hM' x).1 (hUc ▸ (hP x).1 hx)
    rw [h1]
    exact hN1 _ hx _ (hM'.2 ▸ ⟨i, t, rfl⟩)
  have hNt' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t (a : ℝ), N s (M.toFun i t) ≠ a • deriv (M.toFun i) t :=
    fun s hs i t a => hNt s hs (M.toFun i) t (hMP i)
      ((M.toLink.contDiff i).differentiable (by simp) t) a
  obtain ⟨Θ, hΘ, hfix, hd⟩ := M.toLink.exists_supportedFamily_turning (O := {x | x 0 ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) (fun x hx => (hPK x hx).elim fun b hb =>
      (side_of_inSplitHemisphere (hKh b _ hb)).1) hV₀ hV₁ hN
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
      exact (hM0 i t).trans (h0 i t).symm) hN1' hNt'
  refine ⟨K, U, Θ, hK, hKh, hUt, hUf, hΘ, fun t x hx => hfix t x ((hP x).2 (hUc ▸ hx)),
    fun θ hθ => ⟨?_, fun q hq => ?_⟩⟩
  swap
  · obtain ⟨v, hv, rfl⟩ := hq
    rw [hM.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    exact (hθ _).trans (congrArg stereoInv (hfix 1 _ (hMP i t)))
  -- the turned link
  let M'' : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    { toLink := M.toLink
      framing := fun i t => V₁ (M.toFun i t)
      contDiff_framing' := fun i => hV₁.comp (M.toLink.contDiff i)
      periodic_framing' := fun i t => congrArg V₁ (M.toLink.periodic i t)
      not_tangent' := fun i t c e => hNt' 1 ⟨zero_le_one, le_rfl⟩ i t c
        ((hN1' _ (hMP i t)).trans e) }
  have hM'' : IsSphereImage T M'' := by
    refine ⟨hUT ▸ hM.1, hM'.2.trans ?_⟩
    ext v
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨j, s, e⟩ := (hcar hM _).1 ((hP _).1 (hMP' i t))
      exact ⟨j, s, by rw [← h1, ← e]⟩
    · rintro ⟨i, t, rfl⟩
      obtain ⟨j, s, e⟩ := (hcar hM' _).1 (hUc ▸ (hP _).1 (hMP i t))
      exact ⟨j, s, by rw [← h1, e]⟩
  exact isMappedTo_of_isSphereImage (M := M) (M' := M'') (θ := Θ 1)
    (fun i t => (hΘ.contDiff 1).differentiable (by simp) _) (fun i t => hfix 1 _ (hMP i t))
    (fun i t => by rw [← h0]; exact hd _ (hMP i t)) (fun i t => Eventually.of_forall hθ) hM hM''

/-- **The halves of the output link of a split diagram.**  An isotopy which fixes the output link
carries the inner links, seen from the outer sphere, to its halves. -/
theorem exists_split_parts (hE : E.IsSplit) {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) :
    ∃ Θ : ℝ → R3 → R3, Manifold.IsSupportedFamily {x | x 0 ≠ 0} Θ ∧
      (∀ t x, stereoInv x ∈ T.carrier → Θ t x = x) ∧
      ∀ θ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (∀ x, θ (stereoInv x) = stereoInv (Θ 1 x)) →
        ∃ P : Bool → SphereLink, (∀ b, (L b).IsMappedTo ((h b).symm.trans θ) (P b)) ∧
          (∀ b, ∀ p ∈ (P b).carrier, InSplitHemisphere b p) ∧
          T.tangents = (P false).tangents ∪ (P true).tangents ∧
          T.framing = (P false).framing ∪ (P true).framing := by
  obtain ⟨K, U, Θ, hK, hKh, hUt, hUf, hΘ, hfix, hU⟩ := exists_turned hE hh
  refine ⟨Θ, hΘ, hfix, fun θ hθ => ?_⟩
  obtain ⟨hUθ, hUfix⟩ := hU θ hθ
  choose Q hQ using fun b => (L b).exists_isMappedTo ((h b).symm.trans θ)
  have hKθ : ∀ b, (K b).IsMappedTo θ (Q b) := fun b => by
    have e : ⇑((h b).trans ((h b).symm.trans θ)) = θ :=
      funext fun q => congrArg θ ((h b).symm_apply_apply q)
    exact e ▸ isMappedTo_trans (hK b) (hQ b)
  refine ⟨Q, hQ, fun b p hp => ?_, ?_, ?_⟩
  · rw [OrientedFramedLink.carrier_eq_image (hKθ b)] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hUfix q]
    · exact hKh b q hq
    · obtain ⟨v, hv, rfl⟩ := hq
      refine ⟨v, ?_, rfl⟩
      rw [hUt]
      cases b
      exacts [Or.inr hv, Or.inl hv]
  · rw [← hUθ.1, hUt, image_union, (hKθ _).1, (hKθ _).1, union_comm]
  · rw [← hUθ.2, hUf, image_union, (hKθ _).2, (hKθ _).2, union_comm]

end FurtherNotions.FoamAlgebra

end
