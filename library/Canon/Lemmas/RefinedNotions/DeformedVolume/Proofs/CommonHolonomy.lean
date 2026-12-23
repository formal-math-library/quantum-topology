/-
The holonomy of cone metrics of small angle along a hyperbolic knot.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Meridian
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeExistence
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.KnotTetrahedra
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.LocalUniqueness
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedBound
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.VolumeLimit
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Rigidity

/-!
# The holonomy of cone metrics of small angle

The holonomy of a cone metric of small angle along a hyperbolic knot has nearly the volume of the
complete structure.  So, after a mirror image and a conjugation, it is near the inclusion of the
group, where the turn of the meridian determines it.  Hence two cone metrics of the same small angle
have developing maps with the same holonomy.

## Main results

* `RefinedNotions.IsConeDevelopment.mirror`, `RefinedNotions.IsConeDevelopment.moebius`: other developing
  maps of the same metric.
* `RefinedNotions.IsConeDevelopment.exists_monoidHom`: the holonomy as a homomorphism.
* `RefinedNotions.exists_forall_dist_lt`: it is near the inclusion.
* `RefinedNotions.exists_forall_isConeDevelopment`: it is unique.
-/

noncomputable section

open Filter FiniteTypeFoundations Hyperbolic Hyperbolic.CompleteStructure Set Topology
open KashaevVolumeConjecture.CornerCount (HasMaximalVolume)
open KashaevVolumeConjecture.DiagramOctahedra
open scoped MatrixGroups OnePoint Manifold

namespace RefinedNotions

variable {N : Type*} [t : TopologicalSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {hΓ : S.IsOriented} {θ : ℝ} {m : MetricSpace N}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {φ : OnePoint ℂ → OnePoint ℂ}

/-- **The mirror image** of a developing map. -/
theorem IsConeDevelopment.mirror (h : IsConeDevelopment hΓ θ m dev φ) :
    IsConeDevelopment hΓ θ m (fun p => reflection (dev p)) fun w => conjPoint (φ w) where
  topology_eq := h.topology_eq
  completeSpace := h.completeSpace
  isConeManifold := h.isConeManifold
  exists_dist_eq p := by
    obtain ⟨U, hU, hd⟩ := h.exists_dist_eq p
    exact ⟨U, hU, fun q hq q' hq' => (reflection.dist_eq _ _).trans (hd q hq q' hq')⟩
  exists_holonomy γ := by
    obtain ⟨A, h1, h2⟩ := h.exists_holonomy γ
    refine ⟨conjMatrix A, fun p => ?_, fun w => by rw [h2, moebiusAtInfinity_conjMatrix]⟩
    have h3 := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection A) (reflection (dev p))
    have h4 : reflection (reflection (dev p)) = dev p :=
      DFunLike.congr_fun reflection_mul_reflection (dev p)
    rw [h1]
    exact (congrArg (fun q => reflection (moebius A q)) h4.symm).trans h3

/-- A developing map may be moved by a Möbius transformation. -/
theorem IsConeDevelopment.moebius (h : IsConeDevelopment hΓ θ m dev φ) (B : SL(2, ℂ)) :
    IsConeDevelopment hΓ θ m (fun p => moebius B (dev p)) fun w => moebiusAtInfinity B (φ w) where
  topology_eq := h.topology_eq
  completeSpace := h.completeSpace
  isConeManifold := h.isConeManifold
  exists_dist_eq p := by
    obtain ⟨U, hU, hd⟩ := h.exists_dist_eq p
    exact ⟨U, hU, fun q hq q' hq' =>
      ((Hyperbolic.moebius B).dist_eq _ _).trans (hd q hq q' hq')⟩
  exists_holonomy γ := by
    obtain ⟨A, h1, h2⟩ := h.exists_holonomy γ
    refine ⟨B * A * B⁻¹, fun p => ?_, fun w => ?_⟩
    · rw [h1, map_mul, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.inv_apply_self]
    · rw [h2, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]

/-- The volume of tetrahedra changes its sign with the orientation. -/
theorem blochWignerHom_sum_conjPoint {ι : Type*} [Fintype ι] (ε : ι → ℤ)
    (x : ι → Fin 4 → OnePoint ℂ) :
    blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol fun i => conjPoint (x t i)) =
      -blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) := by
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := tupleSymbol_conjPoint (x t 0) (x t 1) (x t 2) (x t 3)
  rw [show ![conjPoint (x t 0), conjPoint (x t 1), conjPoint (x t 2), conjPoint (x t 3)] =
      fun i => conjPoint (x t i) from funext fun i => by fin_cases i <;> rfl,
    show ![x t 0, x t 1, x t 2, x t 3] = x t from funext fun i => by fin_cases i <;> rfl] at h
  rw [map_zsmul, map_zsmul, h, smul_neg]

/-- **The holonomy** is a homomorphism that turns the meridians through the cone angle. -/
theorem IsConeDevelopment.exists_monoidHom (hK : IsClosed K)
    (h : IsConeDevelopment hΓ θ m dev φ) : letI := infinityAction hΓ
    ∃ ρ : S.Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (∀ γ : S.Γ, (∀ p, dev (γ.1 p) = ρ γ (dev p)) ∧ ∃ A : SL(2, ℂ), ρ γ = Hyperbolic.moebius A ∧
        ∀ w : OnePoint ℂ, φ (γ • w) = moebiusAtInfinity A (φ w)) ∧
      ∀ γ, IsMeridian S γ → IsTurnBy (ρ γ) θ := by
  let _ := infinityAction hΓ
  obtain ⟨rfl, -, hcone, hdev, hhol⟩ := h
  have hopen : IsOpen (range dev) := (isLocalHomeomorph_of_dist_eq
    (isLiftCover_coverMap S hK hcone) hdev).isOpenMap.isOpen_range
  choose A hA hφ using hhol
  refine ⟨MonoidHom.mk' (fun γ => Hyperbolic.moebius (A γ)) fun γ δ => ?_,
    fun γ => ⟨hA γ, A γ, rfl, hφ γ⟩, fun γ hγ =>
      hγ.exists_turn hK hcone hdev (fun δ => ⟨A δ, hA δ⟩) (hA γ)⟩
  refine Hyperbolic.UpperHalfSpace.isometryEquiv_eq_of_eqOn hopen
    ⟨_, Hyperbolic.UpperHalfSpace.mk 0 1 one_pos, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  rw [IsometryEquiv.mul_apply, ← hA, ← hA, ← hA]
  rfl

section Knot

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  {S : CompleteStructure ↥K.carrierᶜ} (hΓ : S.IsOriented) (hS : S.volume < ⊤)

include hS

/-- **Cone metrics of small angle have a holonomy near the inclusion** of the group of the complete
structure. -/
theorem exists_forall_dist_lt (F : Finset (S.Γ × Hyperbolic.UpperHalfSpace)) {δ : ℝ} (hδ : 0 < δ) :
    letI := infinityAction hΓ
    ∃ θ₀ > 0, ∀ θ m dev φ, 0 < θ → θ < θ₀ → IsConeDevelopment hΓ θ m dev φ →
      ∃ dev' φ', IsConeDevelopment hΓ θ m dev' φ' ∧ ∀ q ∈ F, ∀ A : SL(2, ℂ),
        (∀ w : OnePoint ℂ, φ' (q.1 • w) = moebiusAtInfinity A (φ' w)) →
          dist (moebius A q.2) (q.1.1 q.2) < δ := by
  let _ := infinityAction hΓ
  obtain ⟨M, L, g, a, b, hc, -⟩ := exists_isCuspCoordinates_isMeridian_knot K hΓ hS
  obtain ⟨ι, _, ε, pair, x, y, hpair, hsign, hglue, hmax⟩ := exists_gluedTetrahedra hΓ hS
  set U := blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) with hU
  have hU0 : 0 < |U| := by
    rw [hmax.abs_eq]
    exact ENNReal.toReal_pos S.volume_ne_zero hS.ne
  obtain ⟨η, hη, hnear⟩ :=
    exists_conj_dist_lt hΓ hc 0 hS.ne hpair hsign (abs_pos.1 hU0) F hδ hglue
  obtain ⟨θ₀, hθ₀, hlow⟩ := exists_forall_mul_abs_le (ε := η / (2 * |U|)) (by positivity)
    K.isCompact_carrier ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩⟩ hΓ hc hpair hsign hglue
  refine ⟨θ₀, hθ₀, fun θ m dev φ h0 hθ h => ?_⟩
  have h1 := hlow θ m dev φ h0 hθ h
  have h2 := (hmax.abs_le φ fun γ => (h.exists_holonomy γ).imp fun A hA => hA.2).trans_eq
    hmax.abs_eq.symm
  rw [← hU, show (1 - η / (2 * |U|)) * |U| = |U| - η / 2 by field_simp] at h1
  -- the map or its mirror image has the orientation of the complete structure
  obtain ⟨dev', φ', h', hW⟩ : ∃ dev' φ', IsConeDevelopment hΓ θ m dev' φ' ∧
      |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ' ∘ x t)) - U| < η := by
    set W := blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t))
    have h3 : |W - U| < η ∨ |-W - U| < η := by
      simp only [abs_lt]
      rcases abs_cases W with h4 | h4 <;> rcases abs_cases U with h5 | h5 <;>
        first
          | exact Or.inl ⟨by linarith, by linarith⟩
          | exact Or.inr ⟨by linarith, by linarith⟩
    rcases h3 with h3 | h3
    · exact ⟨dev, φ, h, h3⟩
    · rw [← show _ = -W from blochWignerHom_sum_conjPoint ε fun t => φ ∘ x t] at h3
      exact ⟨_, _, h.mirror, h3⟩
  obtain ⟨B, hB⟩ := hnear φ' (fun γ => (h'.exists_holonomy γ).imp fun A hA => hA.2) hW
  refine ⟨_, _, h'.moebius B, fun q hq A hA => ?_⟩
  have h3 := hB q hq (B⁻¹ * A * B) fun w => by
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← hA, moebiusAtInfinity_inv_apply]
  rwa [show B * (B⁻¹ * A * B) * B⁻¹ = A by group] at h3

/-- **Two cone metrics of one small angle have the same holonomy**, for suitable developing maps. -/
theorem exists_forall_isConeDevelopment : ∃ θ₀ > 0, ∀ θ m m' dev dev' φ φ', 0 < θ → θ < θ₀ →
    IsConeDevelopment hΓ θ m dev φ → IsConeDevelopment hΓ θ m' dev' φ' →
      ∃ dev dev' φ, IsConeDevelopment hΓ θ m dev φ ∧ IsConeDevelopment hΓ θ m' dev' φ := by
  let _ := infinityAction hΓ
  obtain ⟨M, L, g, a, b, hc, hM⟩ := exists_isCuspCoordinates_isMeridian_knot K hΓ hS
  obtain ⟨F, δ, hδ, hconj⟩ := exists_isHolonomyConj_of_turn S
    ⟨fun _ : Fin 1 => M, fun _ => L, _, _, _, hc.linearIndependent, hc.shift_meridian,
      hc.shift_longitude, hc.eq_of_nonempty, hc.exists_cover⟩
  obtain ⟨θ₀, hθ₀, hnear⟩ := exists_forall_dist_lt K hΓ hS F hδ
  refine ⟨min θ₀ δ, lt_min hθ₀ hδ, fun θ m m' dev dev' φ φ' h0 hθ h h' => ?_⟩
  rw [lt_min_iff] at hθ
  obtain ⟨dev, φ, h, hF⟩ := hnear θ m dev φ h0 hθ.1 h
  obtain ⟨dev', φ', h', hF'⟩ := hnear θ m' dev' φ' h0 hθ.1 h'
  obtain ⟨ρ, hρ, hturn⟩ := h.exists_monoidHom K.isClosed_carrier
  obtain ⟨ρ', hρ', hturn'⟩ := h'.exists_monoidHom K.isClosed_carrier
  obtain ⟨C, hC⟩ := hconj (fun _ => θ) ρ ρ' (fun _ => by rw [abs_of_pos h0]; exact hθ.2)
    (fun q hq => let ⟨A, hA, hφ⟩ := (hρ q.1).2; hA ▸ hF q hq A hφ)
    (fun q hq => let ⟨A, hA, hφ⟩ := (hρ' q.1).2; hA ▸ hF' q hq A hφ)
    (fun _ => hturn M hM) fun _ => hturn' M hM
  refine ⟨_, dev', _, h.moebius C, h'.1, h'.2, h'.3, h'.4, fun γ => ?_⟩
  obtain ⟨-, A, hA, hφ⟩ := hρ γ
  refine ⟨C * A * C⁻¹, fun p => ?_, fun w => ?_⟩
  · rw [(hρ' γ).1, hC, hA, map_mul, map_mul, map_inv]
  · rw [hφ, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]

end Knot

end RefinedNotions
