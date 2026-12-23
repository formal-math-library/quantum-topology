/-
Smooth knots of ℝ³ that are isotopic by homeomorphisms, with their directions, are isotopic.
-/
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Knot.OrientedAmbientStereographic
import Canon.Lemmas.Knot.OrientedComplement.KnotType
import Canon.Lemmas.Port.Compare.OrientedIsotopy
import Canon.Topology.Knot.PeriodicCurve

/-!
# Smooth knots that are topologically isotopic

An isotopy of the 3-sphere by homeomorphisms that carries one smooth knot to another, with the
directions, carries a Seifert-framed tube of the first to a topological tube about the second.  The
exterior of that tube is the exterior of a smooth tube, parameter to parameter on the boundary, and
so the two knots differ by a diffeomorphism that keeps their parameters.  Hence the smooth and the
topological isotopy classes of smooth knots are the same.

## Main results

* `Port.Knot.exists_isSeifertFramedTube_core`: a Seifert-framed tube along a parametrized knot.
* `Knot.Link.isotopicB_iff_toSphere`: smooth knots of `ℝ³` are isotopic exactly when their images in
  the 3-sphere are ambient isotopic as directed knots.
* `Knot.Link.isotopicB_of_orientedLinkAmbientIsotopic`: the same for isotopies of `ℝ³`.
-/

noncomputable section

open Filter Metric Real Set Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

open SolidTorus Chartwise

/-- Every knot has a Seifert-framed tube in the 3-sphere whose core is the knot itself, with its
parametrization. -/
theorem Knot.exists_isSeifertFramedTube_core (K : Knot) (i : Fin K.1.numComponents) :
    ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T ∧
      ∀ t, T (Circle.exp (2 * π * t), 0) = toSphereThree (K.1.curve i t) := by
  choose v hv using fun i => exists_forall_ne_smul_deriv (K.1.smooth i)
  obtain ⟨δ, F, hδ, -, hF, hFc, hc, hg⟩ :=
    K.1.exists_tubeMaps_along (v := fun i _ => v i) (fun _ => contDiff_const) (fun _ _ => rfl) hv
      one_pos
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  obtain ⟨g, hgs, hgq, hgd⟩ := hg i
  let f : Circle × ℂ → SphereThree := toSphereThree ∘ F i
  have hfi : IsOpenEmbedding (F i) := hF.comp (f := fun p : Circle × ℂ => (i, p))
    (.of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ e => (Prod.ext_iff.1 e).2)
      fun s hs => by
        convert (isOpen_discrete ({i} : Set (Fin K.1.numComponents))).prod hs using 1
        ext ⟨j, z, w⟩
        simp [eq_comm, and_comm])
  have hfe : IsOpenEmbedding f := isOpenEmbedding_toSphereThree.comp hfi
  obtain ⟨hf, hfd⟩ := contMDiff_toSphereThree_comp_of_lift hgs hgq fun a => (hgd a).1
  have hfK : range (fun z => f (z, 0)) = K.1.sphereImage := by
    rw [show (fun z => f (z, 0)) = toSphereThree ∘ fun z => F i (z, 0) from rfl, range_comp, hc i,
      Link.sphereImage, Link.image]
    refine congrArg _ (Subset.antisymm (subset_iUnion (fun j => range (K.1.curve j)) i)
      (iUnion_subset fun j => ?_))
    rw [Subsingleton.elim j i]
  have hfc : ∀ t, f (Circle.exp (2 * π * t), 0) = toSphereThree (K.1.curve i t) := fun t => by
    refine congrArg toSphereThree ((hFc i (t, 0)).trans ?_)
    simp [tubeCoordinates]
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := fun p => by
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hf.contMDiffOn hfe.injective.injOn
      (fun y _ => ⟨hfd y, ?_⟩) (mem_univ p)
    let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f y
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).1 (hfd y)
  obtain ⟨T, hT, hTc⟩ : ∃ T, IsOrientedTube (ManifoldOrientation.sphere 3) K.1.sphereImage T ∧
      ∀ z, T (z, 0) = f (z, 0) := by
    rcases isOrientedTube_or_discConj (o := ManifoldOrientation.sphere 3) hfe hl hfK with h | h
    · exact ⟨f, h, fun _ => rfl⟩
    · exact ⟨_, h, fun z => congrArg f (Prod.ext rfl (map_zero _))⟩
  obtain ⟨k, hk⟩ :=
    hT.exists_isSeifertFramedTube_comp_discTwist isIntegralHomologySphere_sphereThree
  refine ⟨_, hk, fun t => ?_⟩
  rw [← hfc, ← hTc]
  exact congrArg T (Prod.ext rfl (mul_zero _))

/-- A topological Seifert-framed tube and a smooth one about one knot, with cores that run in the
same direction: the exterior of the first is carried onto that of the second, parameter to parameter
on the boundary. -/
theorem IsTube.exists_exteriorHomeomorph_of_core {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτo : IsOrientationPreservingTube τ) (hτS : IsSeifertFramed τ) {K : Set SphereThree}
    (hτK : tubeCore τ = K) {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K T)
    {φ : C(Circle, Circle)} (hφ : φ.Homotopic (ContinuousMap.id Circle))
    (hc : ∀ z, τ (core z) = T (φ z, 0)) :
    ∃ (hR : IsTube (closedUnitTube T)) (e : knotExterior τ ≃ₜ knotExterior (closedUnitTube T)),
      ∀ t, e (hτ.isTubeFamily.boundaryTorus () t) = hR.isTubeFamily.boundaryTorus () t := by
  obtain ⟨hTo, -⟩ := id hT
  obtain ⟨hTS, hTK⟩ := hT.isSeifertFramed_restrict
  have hT' : IsTube (closedUnitTube T) := ⟨T, hTo.isOpenEmbedding, fun _ => rfl⟩
  have hTs : IsSmoothTube (closedUnitTube T) :=
    ⟨T, hTo.isOpenEmbedding, hTo.isLocalDiffeomorph.contMDiff,
      fun p => ((hTo.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective,
      fun _ => rfl⟩
  obtain ⟨ρ, hρ, hρs, -, -, ⟨H, hHo, hHb⟩, e₁, he₁⟩ := hτ.exists_smooth hτo
  let E : knotExterior τ ≃ₜ knotExterior ρ := H.subtype fun x => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, ← hHo, H.injective.mem_set_image]
  have hE : ∀ t, E (hτ.isTubeFamily.boundaryTorus () t) = hρ.isTubeFamily.boundaryTorus () t :=
    fun t => Subtype.ext (hHb t)
  obtain ⟨e₀, he₀⟩ := exists_mulEquiv_torusBaseClass hT' hτ
    hTo.isOrientationPreservingTube_restrict hτo hTS hτS (hτK.trans hTK.symm) hφ hc
  obtain ⟨_, k, Θ, ε, -, -, -, -, hk, -, hkb, hΘ⟩ := hρs.exists_exteriorSide hρ
  obtain ⟨O', k', Θ', ε', hO', hOb', hsub', hr', hk', -, hkb', hΘ'⟩ := hTs.exists_exteriorSide hT'
  have hφ' : ∀ a b, (e₁.symm.trans e₀.symm)
      (FundamentalGroup.mapOfEq hρ.torusToCompl rfl (torusBaseClass a b)) =
      1 * FundamentalGroup.mapOfEq hT'.torusToCompl rfl (torusBaseClass a b) * 1⁻¹ := fun a b => by
    rw [MulEquiv.trans_apply, ← he₁, MulEquiv.symm_apply_apply, ← he₀, MulEquiv.symm_apply_apply,
      one_mul, inv_one, mul_one]
  obtain ⟨e, he⟩ := exists_exteriorHomeomorph_of_mulEquiv hρ hT' hk hkb
    (isPeripherallyRigid_of_discsRetreat (standardOrientation 3) hO' hOb' hk' hkb' hsub' hr')
    Θ ε hΘ Θ' ε' hΘ' (e₁.symm.trans e₀.symm) 1 (hφ' 1 0) (hφ' 0 1)
  exact ⟨hT', E.trans e, fun t => by rw [Homeomorph.trans_apply, hE, he]⟩

/-- Two smooth directed knots of the 3-sphere, the cores of Seifert-framed tubes, that an isotopy
of the sphere by homeomorphisms carries one to the other differ by a diffeomorphism that keeps the
orientation and the parameters. -/
theorem IsSeifertFramedTube.exists_diffeomorph_core {K L : Set SphereThree}
    {T T' : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K T)
    (hT' : IsSeifertFramedTube (ManifoldOrientation.sphere 3) L T') {g : SphereThree ≃ₜ SphereThree}
    (hg : AreIsotopic (Homeomorph.refl _) g) {φ : Circle ≃ₜ Circle}
    (hφ : (φ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle))
    (hc : ∀ z, g (T (z, 0)) = T' (φ z, 0)) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
        ∀ z : Circle, D (T (z, 0)) = T' (z, 0) := by
  obtain ⟨hTo, -⟩ := id hT
  obtain ⟨hTo', -⟩ := id hT'
  obtain ⟨hTS, hTK⟩ := hT.isSeifertFramed_restrict
  have hτ : IsTube (g ∘ closedUnitTube T) :=
    IsTube.homeomorph_comp ⟨T, hTo.isOpenEmbedding, fun _ => rfl⟩ g
  have hco : tubeCore (g ∘ closedUnitTube T) = L := by
    rw [← hTo'.range_core, ← φ.surjective.range_comp fun z => T' (z, 0)]
    exact congrArg range (funext hc)
  obtain ⟨hR, e, he⟩ := hτ.exists_exteriorHomeomorph_of_core
    (hTo.isOrientationPreservingTube_restrict.homeomorph_comp
      hg.isOrientationPreservingEmbedding) (hTS.homeomorph_comp g) hco hT' hφ hc
  obtain ⟨H, hH, -⟩ := hτ.exists_fill hR e he
  set h := g.trans H
  have hh : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 → h (T p) = T' p := fun p hp =>
    hH (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩)
  have hlt : IsOpen {p : Circle × ℂ | ‖p.2‖ < 1} := isOpen_lt continuous_snd.norm continuous_const
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  have hP : IsCompact (T '' univ ×ˢ closedBall 0 (1 / 2)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image hTo.isOpenEmbedding.continuous
  obtain ⟨D, hDP⟩ := Smoothing.exists_diffeomorph_eqOn h hP.isClosed (by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    have hp' : ‖p.2‖ < 1 := (mem_closedBall_zero_iff.1 hp).trans_lt (by norm_num)
    exact (hTo.isLocalDiffeomorph p).of_comp_localInverse (J := 𝓡 3)
      ((hTo'.isLocalDiffeomorph p).congr_of_eventuallyEq
        (eventually_of_mem (hlt.mem_nhds hp') fun q hq => hh q (le_of_lt hq))))
  have hD : ∀ p : Circle × ℂ, ‖p.2‖ < 1 / 2 → D (T p) = T' p := fun p hp =>
    (hDP ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.le⟩, rfl⟩).trans
      (hh p (hp.le.trans (by norm_num)))
  refine ⟨D, fun x => ?_, fun z => hD (z, 0) (by simp)⟩
  -- near a point of the core the diffeomorphism turns the one oriented tube into the other
  have hc0 : solidTorusCoord 0 = (Circle.exp 0, 0) :=
    Prod.ext (by simp [solidTorusCoord]) (Complex.ext (by simp [solidTorusCoord])
      (by simp [solidTorusCoord]))
  have hev : D ∘ (T ∘ solidTorusCoord) =ᶠ[𝓝 0] T' ∘ solidTorusCoord := by
    have ho : IsOpen {u : EuclideanSpace ℝ (Fin 3) | ‖(solidTorusCoord u).2‖ < 1 / 2} :=
      isOpen_lt (continuous_snd.comp
        TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous).norm continuous_const
    filter_upwards [ho.mem_nhds (show ‖(solidTorusCoord 0).2‖ < 1 / 2 by rw [hc0]; simp)] with u hu
    exact hD _ hu
  have h0 : PreservesOrientationAt (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) D (T (solidTorusCoord 0)) :=
    (hTo.preservesOrientationAt_coord 0).of_comp_right
      ((hTo'.preservesOrientationAt_coord 0).congr hev)
      (D.contMDiff.mdifferentiableAt (by simp))
      ((hTo.isLocalDiffeomorph.contMDiff.comp
        TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff).mdifferentiableAt (by simp))
  have hcon : IsPreconnected (univ : Set SphereThree) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
    exact isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; simp) (0 : EuclideanSpace ℝ (Fin 4)) 1
  exact h0.of_isPreconnected (s := univ)
    (fun y _ => (D.contMDiff.of_le (by simp)).contMDiffAt)
    (fun y _ => bijective_differential (D.isLocalDiffeomorph y) (by simp)) (mem_univ _)
    (mem_univ x) (hs := hcon)

/-- **Smooth directed knots that are topologically isotopic are smoothly isotopic.**  Let an isotopy
of the 3-sphere by homeomorphisms carry the image of the knot `K` of `ℝ³` to that of `K'`, with the
directions. Then `K` and `K'` are isotopic as directed knots. -/
theorem Knot.isIsotopic_of_areAmbientIsotopic_core {K K' : Knot} (i : Fin K.1.numComponents)
    (j : Fin K'.1.numComponents) {c c' : Circle → SphereThree}
    (hc : ∀ t, c (Circle.exp (2 * π * t)) = toSphereThree (K.1.curve i t))
    (hc' : ∀ t, c' (Circle.exp (2 * π * t)) = toSphereThree (K'.1.curve j t))
    {g : SphereThree ≃ₜ SphereThree} (hg : AreIsotopic (Homeomorph.refl _) g) {φ : Circle ≃ₜ Circle}
    (hφ : (φ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle))
    (hgφ : ∀ z, g (c z) = c' (φ z)) : K.1.IsIsotopic K'.1 := by
  obtain ⟨T, hT, hTc⟩ := K.exists_isSeifertFramedTube_core i
  obtain ⟨T', hT', hTc'⟩ := K'.exists_isSeifertFramedTube_core j
  have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), hs]⟩
  have hTz : ∀ z, T (z, 0) = c z := fun z => by
    obtain ⟨t, rfl⟩ := hexp z
    rw [hTc, hc]
  have hTz' : ∀ z, T' (z, 0) = c' z := fun z => by
    obtain ⟨t, rfl⟩ := hexp z
    rw [hTc', hc']
  obtain ⟨D, hD, hDc⟩ := hT.exists_diffeomorph_core hT' hg hφ fun z => by rw [hTz, hgφ, hTz']
  have hDK : ∀ t, D (toSphereThree (K.1.curve i t)) = toSphereThree (K'.1.curve j t) := fun t => by
    rw [← hTc, hDc, hTc']
  have hi : ∀ a : Fin K.1.numComponents, a = i := fun a =>
    (Fin.subsingleton_iff_le_one.2 K.2.le).elim a i
  have hj : ∀ a : Fin K'.1.numComponents, a = j := fun a =>
    (Fin.subsingleton_iff_le_one.2 K'.2.le).elim a j
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph D.toHomeomorph
    finite_empty K.1.isCompact_image (isPathConnected_iff_pathConnectedSpace.2
      K.1.pathConnectedSpace_compl_sphereImage).isConnected.isPreconnected (empty_disjoint _)
    (fun x hx he => by
      obtain ⟨a, t, rfl⟩ := mem_iUnion.1 hx
      rw [hi a] at he
      exact toSphereThree_ne_northPole _ ((hDK t).symm.trans he))
    fun x _ => ⟨D.isLocalDiffeomorph x, hD x⟩
  refine ⟨finCongr ((K.2 : K.1.numComponents = 1).trans (K'.2 : K'.1.numComponents = 1).symm), ψ,
    fun _ => .id, fun a t => ?_⟩
  rw [hj (finCongr _ a), hi a, (hψ _ (mem_iUnion.2 ⟨i, t, rfl⟩)).self_of_nhds]
  exact (congrArg ofSphereThree (hDK t)).trans (ofSphereThree_toSphereThree _)

end Port

namespace Knot.Link

open Port

/-- **Topological isotopy of smooth knots.**  If an isotopy of the 3-sphere by homeomorphisms
carries the image of the knot `K` of `ℝ³` to that of `K'`, with the directions, then `K` and `K'`
are isotopic. -/
theorem isotopicB_of_toSphere {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : OrientedLinkAmbientIsotopic K.toSphere.toFun K'.toSphere.toFun) : K.IsotopicB K' := by
  obtain ⟨g, σ, θ, hg, hθ, h⟩ := h
  have hσ : toSphereThree = stereoInv := by
    funext x
    refine Subtype.ext ?_
    rw [stereoInv_apply, norm_sq_eq_sum_three]
    rfl
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  refine isotopicB_of_unitPeriodKnot (Knot.isIsotopic_of_areAmbientIsotopic_core (0 : Fin 1)
    (0 : Fin 1) (c := fun z => stereoInv (K 0 (Complex.arg z)))
    (c' := fun z => stereoInv (K' 0 (Complex.arg z))) (fun t => ?_) (fun t => ?_)
    (areIsotopic_iff_isotopicB_of_compactSpace.2 hg)
    (Circle.homotopic_homeomorphOfOrderIso (θ 0) (hθ 0)) fun z => ?_)
  · rw [apply_arg_exp (K.periodic 0), hσ]
    rfl
  · rw [apply_arg_exp (K'.periodic 0), hσ]
    rfl
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Circle.homeomorphOfOrderIso_exp, apply_arg_exp (K.periodic 0),
      apply_arg_exp (K'.periodic 0)]
    exact (h 0 t).trans (by rw [Subsingleton.elim (σ 0) 0]; rfl)

/-- Two smooth knots of `ℝ³` are isotopic exactly when an isotopy of the 3-sphere by homeomorphisms
carries the image of the first to that of the second, with the directions. -/
theorem isotopicB_iff_toSphere {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.IsotopicB K' ↔ OrientedLinkAmbientIsotopic K.toSphere.toFun K'.toSphere.toFun :=
  ⟨fun h => (h.map stereoInv _ _ _).orientedLinkAmbientIsotopic_sphere, isotopicB_of_toSphere⟩

/-- **Topological isotopy of smooth knots of `ℝ³`.**  If an isotopy of `ℝ³` by homeomorphisms
carries the knot `K` to `K'`, with the directions, then `K` and `K'` are isotopic. -/
theorem isotopicB_of_orientedLinkAmbientIsotopic
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : OrientedLinkAmbientIsotopic K.toFun K'.toFun) : K.IsotopicB K' := by
  obtain ⟨g, σ, θ, ⟨F⟩, hθ, h⟩ := h
  have hFs : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
  obtain ⟨H, hH, hHx, hHP⟩ := exists_sphereFamily_of_euclidean
    (fun t => (hFs t).homeomorph _) F.continuous
  refine isotopicB_of_toSphere ⟨H 1, σ, θ, ⟨⟨⟨⟨fun p => H p.1 p.2, hH⟩, fun x => ?_, fun x => rfl⟩,
    fun t => (H t).isHomeomorph⟩⟩, hθ, fun i t => ?_⟩
  · show H 0 x = x
    by_cases hx : x = spherePole
    · rw [hx, hHP]
    · obtain ⟨y, rfl⟩ : x ∈ range stereoInv := by
        rw [range_stereoInv_eq_compl_pole]; exact hx
      rw [hHx]
      exact congrArg stereoInv (F.apply_zero y)
  · show H 1 (stereoInv (K i t)) = stereoInv (K' (σ i) (θ i t))
    rw [hHx]
    exact congrArg stereoInv ((F.apply_one _).trans (h i t))

end Knot.Link
