import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnFrames
import Canon.Lemmas.Manifold.BallChart

/-!
# Discs bounded by circle tubes in a simply connected open set

In a simply connected open set of a closed four-manifold a circle tube bounds the framed disc of a
model as soon as it takes, on every class of the frames over the set which is odd on turns, the
value of the model circle. The cores are then isotopic in the set, and a twist between the tubes
is either excluded by such a class or, when there is none, undone by an isotopy.

## Main results

* `HandleCalculus.Wall.IsCircleTube.exists_diffeomorph_of_apply_eq`: two tubes with equal values.
* `SimplyConnectedFour.exists_bounding_extension`: a model of the whole disc agreeing near the
  circle with a given map.
* `SimplyConnectedFour.exists_model_ball`: small models of the whole plane pair.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {S B : Set Z.carrier}

/-- **Two tubes with equal values.**  In a simply connected open set two circle tubes, one of
which has its core in a simply connected spin open subset, are carried to one another near the
cores by a diffeomorphism fixed off the set, if the classes odd on turns have equal values on
them. -/
theorem IsCircleTube.exists_diffeomorph_of_apply_eq {T U : CircleModel → Z.carrier}
    (hT : IsCircleTube Z T) (hU : IsCircleTube Z U) (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    (hBo : IsOpen B) [SimplyConnectedSpace ↥B] (hBS : B ⊆ S) (hsp : IsSpinOn Z.orientation B)
    (hTB : ∀ θ, T (0, θ) ∈ B) (hUS : ∀ θ, U (0, θ) ∈ S)
    (h : ∀ u : singularHomology 1 ↥(framesOn Z.orientation S) →+ ZMod 2, IsTurnOdd u →
      u (closedCurveClass (hU.frameLoop hUS)) =
        u (closedCurveClass (hT.frameLoop fun θ => hBS (hTB θ)))) :
    ∃ (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ),
      Z.orientation.Preserves Z.orientation φ ∧ (∀ x ∉ S, φ x = x) ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (U p) = T p := by
  have hTS : ∀ θ, T (0, θ) ∈ S := fun θ => hBS (hTB θ)
  -- the cores
  obtain ⟨hU1, hU2⟩ := hU.isEmbeddedLoop_coreMap
  obtain ⟨hT1, hT2⟩ := hT.isEmbeddedLoop_coreMap
  obtain ⟨H⟩ := homotopic_of_simplyConnected
    (⟨fun θ => ⟨U (0, θ), hUS θ⟩, hU.coreMap.continuous.subtype_mk _⟩ : C(Circle, ↥S))
    ⟨fun θ => ⟨T (0, θ), hTS θ⟩, hT.coreMap.continuous.subtype_mk _⟩
  obtain ⟨Φ, hΦ, hcore⟩ := exists_ambientIsotopy_of_homotopy hU1 hT1 hU2 hT2
    ({ toFun := fun x => (H x).1
       continuous_toFun := continuous_subtype_val.comp H.continuous
       map_zero_left := fun θ => congrArg Subtype.val (H.apply_zero θ)
       map_one_left := fun θ => congrArg Subtype.val (H.apply_one θ) } :
      hU.coreMap.Homotopy hT.coreMap) hS fun x => (H x).2
  have hU' := hU.comp_isotopy hΦ 1
  have hsub : circleCore T ⊆ S := by
    rintro _ ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact hTS θ
  have hcore' : ∀ θ, (Φ 1 ∘ U) (0, θ) = T (0, θ) := hcore
  obtain ⟨Ψ, ε, hΨ, -, hε, hend⟩ := hT.exists_isotopy_or_twist hU' hcore' hS hsub
  have hΦΨ := hΦ.trans hΨ
  rcases hend with hend | hend
  · exact ⟨_, ε, hΦΨ.preserves 1, fun x hx => hΦΨ.apply_of_notMem 1 hx, hε, hend⟩
  by_cases hspin : IsSpinOn Z.orientation S
  · exfalso
    obtain ⟨u, hu⟩ := hspin
    have hU'' := hU.comp_isotopy hΦΨ 1
    have hU''S : ∀ θ, ((Φ 1).trans (Ψ 1) ∘ U) (0, θ) ∈ S := fun θ =>
      hΦΨ.mapsTo Subset.rfl 1 (hUS θ)
    have hT'S : ∀ θ, linearTube T axialTwist (0, θ) ∈ S := fun θ => by
      simpa [linearTube] using hTS θ
    have hgerm : ∀ θ : Circle, (Φ 1).trans (Ψ 1) ∘ U =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) :
        CircleModel)] linearTube T axialTwist := fun θ => by
      filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
      exact hend p (le_of_lt hp)
    have h1 : u (closedCurveClass (hU''.frameLoop hU''S)) =
        u (closedCurveClass (hU.frameLoop hUS)) :=
      hΦΨ.apply_moveFrames hS Subset.rfl u 1 fun θ =>
        (hU.pushOn_frameLoop hU'' hS ((Φ 1).trans (Ψ 1)).contMDiff
          (fun x _ => hΦΨ.preserves 1 x) (hΦΨ.mapsTo Subset.rfl 1) hUS hU''S rfl θ).symm
    rw [hT.twist.frameLoop_congr hU'' hT'S hU''S hgerm, hu.apply_frameLoop_twist hS hT hTS hT'S,
      h u hu] at h1
    exact one_ne_zero (add_eq_left.1 h1)
  · obtain ⟨Φ', ε', hΦ', hε', hend'⟩ :=
      exists_isotopy_twist_of_not_isSpinOn hS hspin hT hBS hBo hsp hTB
    refine ⟨((Φ 1).trans (Ψ 1)).trans (Φ' 1).symm, min ε ε', fun x => ?_, fun x hx => ?_,
      lt_min hε hε', fun p hp => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (g := (Φ' 1).symm) (f := (Φ 1).trans (Ψ 1))
        ((hΦ'.preserves 1).diffeomorph_symm _)
        (hΦΨ.preserves 1 x) ((Φ' 1).symm.mdifferentiable (by simp) _)
        (((Φ 1).trans (Ψ 1)).mdifferentiable (by simp) _)
    · show (Φ' 1).symm ((Φ 1).trans (Ψ 1) x) = x
      rw [show (Φ 1).trans (Ψ 1) x = x from hΦΨ.apply_of_notMem 1 hx]
      conv_lhs => rw [← hΦ'.apply_of_notMem 1 hx]
      exact (Φ' 1).symm_apply_apply x
    · show (Φ' 1).symm (Ψ 1 (Φ 1 (U p))) = T p
      rw [show Ψ 1 (Φ 1 (U p)) = linearTube T axialTwist p from hend p (hp.trans (min_le_left _ _)),
        ← hend' p (hp.trans (min_le_right _ _))]
      exact (Φ' 1).symm_apply_apply _

end HandleCalculus.Wall

namespace SimplyConnectedFour

/-- The four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The reflection in a coordinate hyperplane carries the standard orientation of four-space to the
opposite one. -/
private theorem preservesAt_reflection_four_neg (x : R4) :
    (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      (ℝ ∙ (EuclideanSpace.single 0 1 : R4))ᗮ.reflection x := by
  have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 (preservesAt_neg_reflection_four x)
  rwa [Manifold.Orientation.neg_neg] at h

variable {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

/-- Some linear isomorphism of four-space and the pair of planes carries the standard orientation
to a given one. -/
theorem exists_linearEquiv_preserves
    (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    ∃ L : R4 ≃L[ℝ] ℂ × ℂ,
      (Manifold.Orientation.euclidean 4).Preserves (planesOrientation o) L := by
  let L : R4 ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (planesOrientation o)
    ((L.toDiffeomorph.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    with h | h
  · exact ⟨L, Manifold.Orientation.preserves_of_connected L.toDiffeomorph.isLocalDiffeomorph h⟩
  · let r : R4 ≃ₗᵢ[ℝ] R4 := (ℝ ∙ (EuclideanSpace.single 0 1 : R4))ᗮ.reflection
    refine ⟨r.toContinuousLinearEquiv.trans L, Manifold.Orientation.preserves_of_connected
      (r.toContinuousLinearEquiv.trans L).toDiffeomorph.isLocalDiffeomorph (x₀ := 0) ?_⟩
    have hL₀ := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
    rw [Manifold.Orientation.neg_neg] at hL₀
    refine Manifold.Orientation.PreservesAt.comp (g := L) (f := r) ?_
      (preservesAt_reflection_four_neg 0)
      (L.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (r.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [show r 0 = 0 from map_zero r]
    exact hL₀

variable {X : ClosedFour} {S : Set X.carrier}

/-- **A model of the whole disc.**  If a circle tube read through a map of the plane pair has on
every class odd on turns the value of the same tube in a ball, then a positive open embedding
of the whole plane pair into the set agrees with the map near the circle. -/
theorem exists_bounding_extension (hS : IsOpen S) [SimplyConnectedSpace ↥S] {Θ : ℂ × ℂ → X.carrier}
    {Q : CircleModel → ℂ × ℂ} (hQ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q)
    {j : ℂ × ℂ → X.carrier} (hj : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j) (hji : Injective j)
    (hjo : (planesOrientation o).Preserves X.orientation j) (hjS : range j ⊆ S)
    (hU : IsCircleTube X (Θ ∘ Q)) (hUS : ∀ θ, (Θ ∘ Q) (0, θ) ∈ S) (hT : IsCircleTube X (j ∘ Q))
    (h : ∀ u : singularHomology 1 ↥(framesOn X.orientation S) →+ ZMod 2, IsTurnOdd u →
      u (closedCurveClass (hU.frameLoop hUS)) =
        u (closedCurveClass (hT.frameLoop fun θ => hjS (mem_range_self (Q (0, θ)))))) :
    ∃ (E : ℂ × ℂ → X.carrier) (W : Set (ℂ × ℂ)),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧
      (planesOrientation o).Preserves X.orientation E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ, Q (0, θ) ∈ W) ∧ EqOn E Θ W := by
  obtain ⟨L, hL⟩ := exists_linearEquiv_preserves o
  have hj4 : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (j ∘ L) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph v) (hj _)
  have hi4 : Injective (j ∘ L) := hji.comp L.injective
  have hrange : range (j ∘ L) = range j := L.surjective.range_comp j
  have : SimplyConnectedSpace ↥(range (j ∘ L)) := simplyConnectedSpace_range hj4 hi4
  have hsp : IsSpinOn X.orientation (range (j ∘ L)) := isSpinOn_range hj4 hi4 fun v =>
    Manifold.Orientation.PreservesAt.comp (hjo _) (hL v) (hj.contMDiff.mdifferentiableAt (by simp))
      (L.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨φ, ε, hφ, hfix, hε, hend⟩ := hT.exists_diffeomorph_of_apply_eq hU hS
    hj4.isOpen_range (hrange ▸ hjS) hsp (fun θ => hrange ▸ mem_range_self (Q (0, θ))) hUS h
  refine ⟨φ.symm ∘ j, Q '' {p | ‖p.1‖ < ε}, fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hj z) (φ.symm.isLocalDiffeomorph _),
    φ.symm.injective.comp hji, fun z => ?_, ?_,
    hQ.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const),
    fun θ => ⟨(0, θ), by simpa using hε, rfl⟩, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ.diffeomorph_symm _) (hjo z)
      (φ.symm.mdifferentiable (by simp) _) (hj.contMDiff.mdifferentiableAt (by simp))
  · rintro _ ⟨z, rfl⟩
    by_contra hz
    have h' : φ (φ.symm (j z)) = φ.symm (j z) := hfix _ hz
    rw [φ.apply_symm_apply] at h'
    exact hz (show φ.symm (j z) ∈ S from h' ▸ hjS (mem_range_self z))
  · rintro _ ⟨p, hp, rfl⟩
    show φ.symm (j (Q p)) = Θ (Q p)
    rw [show j (Q p) = φ (Θ (Q p)) from (hend p (le_of_lt hp)).symm]
    exact φ.symm_apply_apply _

/-- **Small models.**  A positive open embedding of a neighbourhood of a point of the plane pair
gives one of the whole pair with image in that of the neighbourhood. -/
theorem exists_model_ball {D : Set (ℂ × ℂ)} (hD : IsOpen D) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ D)
    {Θ : ℂ × ℂ → X.carrier} (hd : ∀ z ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z)
    (hi : InjOn Θ D) (ho : ∀ z ∈ D, (planesOrientation o).PreservesAt X.orientation Θ z) :
    ∃ j : ℂ × ℂ → X.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j ∧ Injective j ∧
      (planesOrientation o).Preserves X.orientation j ∧ range j ⊆ Θ '' D := by
  obtain ⟨L, hL⟩ := exists_linearEquiv_preserves o
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hD.preimage L.continuous) (L.symm z₀)
    (by simpa using hz₀)
  let φ := OpenPartialHomeomorph.univBall (L.symm z₀) r
  have hφt : ∀ x : R4, φ x ∈ Metric.ball (L.symm z₀) r := fun x => by
    have := φ.map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target (L.symm z₀) hr] at this
  have hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ := fun x =>
    (Manifold.partialDiffeomorphUnivBall (L.symm z₀) hr).isLocalDiffeomorphAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞
      (by simp [Manifold.partialDiffeomorphUnivBall])
  have hφi : Injective φ := fun x y h => φ.injOn (by simp [φ]) (by simp [φ]) h
  have hg : ∀ g : R4 → R4, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g → Injective g →
      (∀ x, L (g x) ∈ D) →
      (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) g 0 →
      ∃ j : ℂ × ℂ → X.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j ∧ Injective j ∧
        (planesOrientation o).Preserves X.orientation j ∧ range j ⊆ Θ '' D :=
    fun g hg hgi hgD hg0 => by
      have hgp := Manifold.Orientation.preserves_of_connected hg hg0
      have hLs : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (L.symm : ℂ × ℂ → R4) z := fun z =>
        L.symm.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
      have hLd : ∀ x, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (L : R4 → ℂ × ℂ) x := fun x =>
        L.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
      have hgd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) g x := fun x =>
        (hg x).contMDiffAt.mdifferentiableAt (by simp)
      refine ⟨fun z => Θ (L (g (L.symm z))), fun z => ?_, fun z w h => ?_, fun z => ?_, ?_⟩
      · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
          (IsLocalDiffeomorphAt.comp _ _ (L.symm.toDiffeomorph.isLocalDiffeomorph z) (hg _))
          (L.toDiffeomorph.isLocalDiffeomorph _)) (hd _ (hgD _))
      · exact L.symm.injective (hgi (L.injective (hi (hgD _) (hgD _) h)))
      · have hsymm : (planesOrientation o).PreservesAt (Manifold.Orientation.euclidean 4)
            (L.symm : ℂ × ℂ → R4) z :=
          Manifold.Orientation.Preserves.diffeomorph_symm (f := L.toDiffeomorph) hL z
        exact Manifold.Orientation.PreservesAt.comp (ho _ (hgD _))
          (Manifold.Orientation.PreservesAt.comp (hL _)
            (Manifold.Orientation.PreservesAt.comp (hgp _) hsymm (hgd _) (hLs z))
            (hLd _) ((hgd _).comp z (hLs z)))
          ((hd _ (hgD _)).contMDiffAt.mdifferentiableAt (by simp))
          ((hLd _).comp z ((hgd _).comp z (hLs z)))
      · rintro _ ⟨z, rfl⟩
        exact mem_image_of_mem Θ (hgD _)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Manifold.Orientation.euclidean 4)
    ((hφ 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact hg φ hφ hφi (fun x => hball (hφt x)) h
  · let R : R4 ≃ₗᵢ[ℝ] R4 := (ℝ ∙ (EuclideanSpace.single 0 1 : R4))ᗮ.reflection
    refine hg (φ ∘ R) (fun x => IsLocalDiffeomorphAt.comp _ _
      (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hφ _))
      (hφi.comp R.injective) (fun x => hball (hφt _)) ?_
    have hφ₀ := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
    rw [Manifold.Orientation.neg_neg] at hφ₀
    refine Manifold.Orientation.PreservesAt.comp (g := φ) (f := R) ?_
      (preservesAt_reflection_four_neg 0)
      ((hφ _).contMDiffAt.mdifferentiableAt (by simp))
      (R.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [show R 0 = 0 from map_zero R]
    exact hφ₀

end SimplyConnectedFour
