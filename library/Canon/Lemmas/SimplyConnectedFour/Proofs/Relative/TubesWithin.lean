/-
Circle tubes in a simply connected open set of a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small

/-!
# Circle tubes in a simply connected open set

In a simply connected open set of a closed four-manifold a circle tube is carried, near its core,
to any other by a positive diffeomorphism with compact support in the set, provided that every
class on the frames over the set which is one on the turns takes the same value on both.  If there
is no such class the condition is empty, the twist being absorbed by an isotopy in the set.

## Main results

* `SimplyConnectedFour.exists_isotopy_pair_within`: the tubes agree up to a twist.
* `SimplyConnectedFour.exists_diffeomorph_tube_within`: tubes with equal values agree.
-/

open Set Function Filter Topology Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {Z : ClosedFour} {O : Set Z.carrier} {T U : CircleModel → Z.carrier}

/-- The positive diffeomorphisms of `Z` with compact support in `O`. -/
def IsSupportedIn (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (O : Set Z.carrier) : Prop :=
  Z.orientation.Preserves Z.orientation φ ∧ ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, φ x = x

/-- The maps of an isotopy in an open set have compact support there. -/
theorem isSupportedIn_of_isotopy {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}
    (hΦ : IsAmbientIsotopy Z O Φ) (t : ℝ) : IsSupportedIn (Φ t) O :=
  let ⟨C, hC, hCO, hfix⟩ := hΦ.support
  ⟨hΦ.preserves t, C, hC, hCO, hfix t⟩

/-- Supported diffeomorphisms compose. -/
theorem IsSupportedIn.trans {φ ψ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}
    (hφ : IsSupportedIn φ O) (hψ : IsSupportedIn ψ O) : IsSupportedIn (φ.trans ψ) O := by
  obtain ⟨hp, C, hC, hCO, hfix⟩ := hφ
  obtain ⟨hp', C', hC', hC'O, hfix'⟩ := hψ
  refine ⟨hp'.comp hp (ψ.contMDiff.mdifferentiable (by simp))
    (φ.contMDiff.mdifferentiable (by simp)), C ∪ C', hC.union hC', union_subset hCO hC'O,
    fun x hx => ?_⟩
  show ψ (φ x) = x
  rw [hfix x fun h => hx (Or.inl h), hfix' x fun h => hx (Or.inr h)]

/-- The inverse of a supported diffeomorphism is one. -/
theorem IsSupportedIn.symm {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}
    (hφ : IsSupportedIn φ O) : IsSupportedIn φ.symm O := by
  obtain ⟨hp, C, hC, hCO, hfix⟩ := hφ
  refine ⟨hp.diffeomorph_symm, C, hC, hCO, fun x hx => ?_⟩
  conv_lhs => rw [← hfix x hx]
  exact φ.symm_apply_apply x

/-- **Two tubes in a simply connected open set**: after an isotopy in it they agree near the core,
or one is the twist of the other there. -/
theorem exists_isotopy_pair_within (hT : IsCircleTube Z T) (hU : IsCircleTube Z U) (hO : IsOpen O)
    [SimplyConnectedSpace ↥O] (hTO : ∀ θ, T (0, θ) ∈ O) (hUO : ∀ θ, U (0, θ) ∈ O) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z O Φ ∧ 0 < ε ∧
      ((∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = T p) ∨
        ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = linearTube T axialTwist p) := by
  obtain ⟨hU1, hU2⟩ := hU.isEmbeddedLoop_coreMap
  obtain ⟨hT1, hT2⟩ := hT.isEmbeddedLoop_coreMap
  let cT : C(Circle, ↥O) := ⟨fun θ => ⟨T (0, θ), hTO θ⟩, hT.coreMap.continuous.subtype_mk _⟩
  let cU : C(Circle, ↥O) := ⟨fun θ => ⟨U (0, θ), hUO θ⟩, hU.coreMap.continuous.subtype_mk _⟩
  obtain ⟨H⟩ := homotopic_of_simplyConnected cU cT
  obtain ⟨Φ, hΦ, hc⟩ := exists_ambientIsotopy_of_homotopy hU1 hT1 hU2 hT2
    (H := { toFun := fun x => (H x).1
            continuous_toFun := continuous_subtype_val.comp H.continuous
            map_zero_left := fun θ => congrArg Subtype.val (H.apply_zero θ)
            map_one_left := fun θ => congrArg Subtype.val (H.apply_one θ) }) hO fun x => (H x).2
  have hcore : circleCore T ⊆ O := by
    rintro _ ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact hTO θ
  obtain ⟨Ψ, ε, hΨ, -, hε, hend⟩ :=
    hT.exists_isotopy_or_twist (hU.comp_isotopy hΦ 1) hc hO hcore
  exact ⟨_, ε, hΦ.trans hΨ, hε, hend⟩

/-- The value of a class over the set on a tube is kept by an isotopy in the set. -/
theorem apply_frameLoop_of_isotopy (hO : IsOpen O) (hU : IsCircleTube Z U)
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z O Φ)
    (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2) (hT : IsCircleTube Z T)
    (hTO : ∀ θ, T (0, θ) ∈ O) (hUO : ∀ θ, U (0, θ) ∈ O) {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = T p) :
    u (closedCurveClass (hT.frameLoop hTO)) = u (closedCurveClass (hU.frameLoop hUO)) := by
  have hgerm : ∀ θ : Circle,
      T =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel)] Φ 1 ∘ U := fun θ => by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
    exact (heq p (le_of_lt hp)).symm
  have hm : ∀ θ, (Φ 1 ∘ U) (0, θ) ∈ O := fun θ => hΦ.mapsTo Subset.rfl 1 (hUO θ)
  rw [(hU.comp_isotopy hΦ 1).frameLoop_congr hT hm hTO hgerm]
  exact hΦ.apply_moveFrames hO Subset.rfl u 1 fun θ =>
    (hU.pushOn_frameLoop (hU.comp_isotopy hΦ 1) hO (Φ 1).contMDiff
      (fun x _ => hΦ.preserves 1 x) (hΦ.mapsTo Subset.rfl 1) hUO hm rfl θ).symm

/-- **Tubes with equal values**: a positive diffeomorphism with compact support in a simply
connected open set carries one tube near its core to the other. -/
theorem exists_diffeomorph_tube_within (hT : IsCircleTube Z T) (hU : IsCircleTube Z U)
    (hO : IsOpen O) [SimplyConnectedSpace ↥O] (hTO : ∀ θ, T (0, θ) ∈ O)
    (hUO : ∀ θ, U (0, θ) ∈ O)
    (hval : ∀ u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2, IsTurnOdd u →
      u (closedCurveClass (hT.frameLoop hTO)) = u (closedCurveClass (hU.frameLoop hUO))) :
    ∃ (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsSupportedIn φ O ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (U p) = T p := by
  by_cases hsp : IsSpinOn Z.orientation O
  · obtain ⟨u, hu⟩ := hsp
    obtain ⟨Φ, ε, hΦ, hε, heq | heq⟩ := exists_isotopy_pair_within hT hU hO hTO hUO
    · exact ⟨Φ 1, ε, isSupportedIn_of_isotopy hΦ 1, hε, heq⟩
    · have hTO' : ∀ θ, linearTube T axialTwist (0, θ) ∈ O := fun θ => by
        show T (axialTwist θ 0, θ) ∈ O
        rw [map_zero]
        exact hTO θ
      have h := hu.apply_frameLoop_twist hO hT hTO hTO'
      rw [apply_frameLoop_of_isotopy hO hU hΦ u hT.twist hTO' hUO hε heq, ← hval u hu] at h
      exact absurd (add_eq_left.1 h.symm) one_ne_zero
  · obtain ⟨T₀, B, hT₀, hBO, hBo, hBs, hBspin, hB⟩ :=
      exists_circleTube_spin hO ⟨T (0, 1), hTO 1⟩
    obtain ⟨Ψ, δ, hΨ, hδ, hΨT⟩ := exists_isotopy_twist_of_not_isSpinOn hO hsp hT₀ hBO hBo hBspin fun θ => hB (0, θ)
    have key : ∀ V : CircleModel → Z.carrier, IsCircleTube Z V → (∀ θ, V (0, θ) ∈ O) →
        ∃ (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsSupportedIn φ O ∧ 0 < ε ∧
          ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (V p) = T₀ p := fun V hV hVO => by
      obtain ⟨Φ, ε, hΦ, hε, heq | heq⟩ :=
        exists_isotopy_pair_within hT₀ hV hO (fun θ => hBO (hB (0, θ))) hVO
      · exact ⟨Φ 1, ε, isSupportedIn_of_isotopy hΦ 1, hε, heq⟩
      · refine ⟨(Φ 1).trans (Ψ 1).symm, min ε δ,
          (isSupportedIn_of_isotopy hΦ 1).trans (isSupportedIn_of_isotopy hΨ 1).symm,
          lt_min hε hδ, fun p hp => ?_⟩
        show (Ψ 1).symm (Φ 1 (V p)) = T₀ p
        rw [heq p (hp.trans (min_le_left _ _))]
        exact symm_eq_near hΨT p (hp.trans (min_le_right _ _))
    obtain ⟨φ, ε, hφ, hε, hφT⟩ := key T hT hTO
    obtain ⟨ψ, ε', hψ, hε', hψU⟩ := key U hU hUO
    refine ⟨ψ.trans φ.symm, min ε ε', hψ.trans hφ.symm, lt_min hε hε', fun p hp => ?_⟩
    show φ.symm (ψ (U p)) = T p
    rw [hψU p (hp.trans (min_le_right _ _)), ← hφT p (hp.trans (min_le_left _ _)),
      φ.symm_apply_apply]

end SimplyConnectedFour

end
