/-
Tubes about circles and spheres in a bordism of dimension four.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Bordism.StableInvariance.Ball
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tubes about circles and spheres in a bordism

The tubes of the surgeries in the four-manifolds with ends, their thinning, and the translation of
the fibres of a sphere tube, cut off far out.

## Main definitions

* `SimplyConnectedFour.IsCircleTubeIn`, `SimplyConnectedFour.IsSphereTubeIn`: positive tubes.

## Main results

* `SimplyConnectedFour.IsSphereTubeIn.exists_parallel_avoiding`: small generic parallels of a
  sphere tube avoid an embedded circle.
* `SimplyConnectedFour.IsSphereTubeIn.exists_translate`: a diffeomorphism translating the fibres.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel squash thinCircle thinSphere)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {A B : BordismB.ClosedOrientedManifold 3}

/-- A positive tube about a circle in a bordism. -/
structure IsCircleTubeIn (W : BordismB A B) (T : CircleModel → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T
  injective : Injective T
  preserves : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
    W.orientation T

/-- A positive tube about a sphere in a bordism. -/
structure IsSphereTubeIn (W : BordismB A B) (F : SphereModel → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F
  injective : Injective F
  preserves : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
    W.orientation F

variable {W V : BordismB A B} {T : CircleModel → W.carrier} {F : SphereModel → W.carrier}

/-- A circle tube is an open embedding. -/
theorem IsCircleTubeIn.isOpenEmbedding (hT : IsCircleTubeIn W T) : IsOpenEmbedding T :=
  hT.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hT.injective

/-- A sphere tube is an open embedding. -/
theorem IsSphereTubeIn.isOpenEmbedding (hF : IsSphereTubeIn W F) : IsOpenEmbedding F :=
  hF.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hF.injective

/-- A map which is a positive local diffeomorphism along a circle tube carries it to one. -/
theorem IsCircleTubeIn.comp (hT : IsCircleTubeIn W T) {g : W.carrier → V.carrier}
    (hg : ∀ p, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (T p))
    (ho : ∀ p, W.orientation.PreservesAt V.orientation g (T p)) (hi : InjOn g (range T)) :
    IsCircleTubeIn V (g ∘ T) where
  isLocalDiffeomorph p := IsLocalDiffeomorphAt.comp _ _ (hT.isLocalDiffeomorph p) (hg p)
  injective p q h := hT.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves p := Manifold.Orientation.PreservesAt.comp (ho p) (hT.preserves p)
    ((hg p).contMDiffAt.mdifferentiableAt (by simp))
    ((hT.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))

/-- A map which is a positive local diffeomorphism along a sphere tube carries it to one. -/
theorem IsSphereTubeIn.comp (hF : IsSphereTubeIn W F) {g : W.carrier → V.carrier}
    (hg : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (F q))
    (ho : ∀ q, W.orientation.PreservesAt V.orientation g (F q)) (hi : InjOn g (range F)) :
    IsSphereTubeIn V (g ∘ F) where
  isLocalDiffeomorph q := IsLocalDiffeomorphAt.comp _ _ (hF.isLocalDiffeomorph q) (hg q)
  injective p q h := hF.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves q := Manifold.Orientation.PreservesAt.comp (ho q) (hF.preserves q)
    ((hg q).contMDiffAt.mdifferentiableAt (by simp))
    ((hF.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))

/-- A thinner circle tube is a circle tube. -/
theorem IsCircleTubeIn.thin (hT : IsCircleTubeIn W T) {r : ℝ} (hr : 0 < r) :
    IsCircleTubeIn W (thinCircle r T) := by
  have hs := HandleCalculus.Wall.isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr
  have hm : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (Prod.map (squash r) id : CircleModel → CircleModel) := fun p =>
    (hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map (squash r) id) _ _ (hm p)
    (hT.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hT.injective hpq
    exact Prod.ext (HandleCalculus.Wall.injective_squash hr (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2
  · exact Manifold.Orientation.PreservesAt.comp (hT.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap (HandleCalculus.Wall.preserves_squash hr p.1)
        (Surface.circleOrientation.preservesAt_id p.2)
        ((hs p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((hm p).contMDiffAt.mdifferentiableAt (by simp))

/-- A thinner sphere tube is a sphere tube. -/
theorem IsSphereTubeIn.thin (hF : IsSphereTubeIn W F) {r : ℝ} (hr : 0 < r) :
    IsSphereTubeIn W (thinSphere r F) := by
  have hs := HandleCalculus.Wall.isLocalDiffeomorph_squash (E := R2) hr
  have hm : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map id (squash r) : SphereModel → SphereModel) := fun p =>
    ((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph p.1).prodMap (hs p.2)
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := F) (f := Prod.map id (squash r)) _ _ (hm p)
    (hF.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hF.injective hpq
    exact Prod.ext (Prod.ext_iff.1 h).1
      (HandleCalculus.Wall.injective_squash hr (Prod.ext_iff.1 h).2)
  · exact Manifold.Orientation.PreservesAt.comp (hF.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id p.1)
        (HandleCalculus.Wall.preserves_squash hr p.2)
        mdifferentiableAt_id ((hs p.2).contMDiffAt.mdifferentiableAt (by simp)))
      (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((hm p).contMDiffAt.mdifferentiableAt (by simp))

/-- A compact set off the core of a circle tube is missed by a thinner one. -/
theorem IsCircleTubeIn.exists_thin_disjoint (hT : IsCircleTubeIn W T) {C : Set W.carrier}
    (hC : IsCompact C) (hd : ∀ θ : Circle, T (0, θ) ∉ C) :
    ∃ r > 0, Disjoint (range (thinCircle r T)) C := by
  obtain ⟨w, u, hw, -, hw0, hu, huw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))) (isCompact_univ (X := Circle))
    (hC.isClosed.isOpen_compl.preimage hT.isOpenEmbedding.continuous)
    (fun p hp => by
      obtain ⟨a, θ⟩ := p
      obtain rfl : a = 0 := hp.1
      exact hd θ)
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hw0 rfl))
  refine ⟨r, hr, disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩
  exact huw (mk_mem_prod (hrw (mem_ball_zero_iff.2
    (HandleCalculus.Wall.norm_squash_lt hr p.1))) (hu (mem_univ _)))

/-- A compact set off the core of a sphere tube is missed by a thinner one. -/
theorem IsSphereTubeIn.exists_thin_disjoint (hF : IsSphereTubeIn W F) {C : Set W.carrier}
    (hC : IsCompact C) (hd : ∀ s : S2, F (s, 0) ∉ C) :
    ∃ r > 0, Disjoint (range (thinSphere r F)) C := by
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : R2)))
    (hC.isClosed.isOpen_compl.preimage hF.isOpenEmbedding.continuous)
    (fun q hq => by
      obtain ⟨s, v⟩ := q
      obtain rfl : v = 0 := hq.2
      exact hd s)
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hw0 rfl))
  refine ⟨r, hr, disjoint_left.2 ?_⟩
  rintro _ ⟨q, rfl⟩
  exact huw (mk_mem_prod (hu (mem_univ _))
    (hrw (mem_ball_zero_iff.2 (HandleCalculus.Wall.norm_squash_lt hr q.2))))

/-- **Generic parallels avoid a circle.**  In every ball of the fibre some vector gives a parallel
of the sphere core which misses a smooth closed curve. -/
theorem IsSphereTubeIn.exists_parallel_avoiding (hF : IsSphereTubeIn W F)
    {γ : Circle → W.carrier} (hγ : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : R2, ‖v‖ < ε ∧ ∀ s : S2, F (s, v) ∉ range γ := by
  have : Nonempty SphereModel := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let D : Set Circle := γ ⁻¹' range F
  have hD : IsOpen D := hF.isOpenEmbedding.isOpen_range.preimage hγ.continuous
  have hinv : ∀ q, ContMDiffAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (invFun F) (F q) := fun q => by
    have hd := hF.isLocalDiffeomorph q
    refine hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with x hx
    calc invFun F x = invFun F (F (hd.localInverse x)) := by exact congrArg (invFun F) hx.symm
      _ = hd.localInverse x := leftInverse_invFun hF.injective _
  have hg : ContMDiffOn (𝓡 1) (𝓡 2) 1 (fun θ => (invFun F (γ θ)).2) D := by
    rintro θ ⟨q, hq⟩
    refine ((contMDiffAt_snd.comp θ (((hinv q).comp_of_eq (hγ θ) hq.symm)))
      |>.of_le (by simp)).contMDiffWithinAt
  obtain ⟨v, hv, hvb⟩ := (Manifold.dense_compl_image_of_contMDiffOn hD hg
    (by simp)).exists_mem_open isOpen_ball ⟨(0 : R2), mem_ball_self hε⟩
  refine ⟨v, mem_ball_zero_iff.1 hvb, fun s => ?_⟩
  rintro ⟨θ, hθ⟩
  exact hv ⟨θ, ⟨_, hθ.symm⟩, by simp [hθ, leftInverse_invFun hF.injective (s, v)]⟩

/-- A translation of the plane by a short vector, cut off outside a ball, as a diffeomorphism. -/
theorem exists_translation_cutOff :
    ∃ δ > 0, ∀ v : R2, ‖v‖ < δ → ∃ D : R2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R2,
      (∀ w, 2 ≤ ‖w‖ → D w = w) ∧ D 0 = v := by
  let χ : ContDiffBump (0 : R2) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχc : HasCompactSupport (χ : R2 → ℝ) := χ.hasCompactSupport
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hχc
    (χ.contDiff (n := (⊤ : ℕ∞))) (by simp)
  refine ⟨1 / ((L : ℝ) + 1), by positivity, fun v hv => ?_⟩
  let g : R2 → R2 := fun w => χ w • v
  have hg : ContDiff ℝ ∞ g := χ.contDiff.smul contDiff_const
  have hgL : LipschitzWith (L * ‖v‖₊) g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm]
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h1
    calc ‖χ x - χ y‖ * ‖v‖ ≤ (L * ‖x - y‖) * ‖v‖ := by gcongr; exact h1
      _ = L * ‖v‖ * ‖x - y‖ := by ring
  have hc : L * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one]
    rw [lt_div_iff₀ (by positivity)] at hv
    nlinarith [norm_nonneg v, L.coe_nonneg]
  let e := LipschitzPerturbation.homeomorph g hgL hc
  refine ⟨{ toEquiv := e.toEquiv
            contMDiff_toFun := (LipschitzPerturbation.contDiff_homeomorph hgL hc hg).contMDiff
            contMDiff_invFun :=
              (LipschitzPerturbation.contDiff_homeomorph_symm hgL hc (by simp) hg).contMDiff },
    fun w hw => ?_, ?_⟩
  · show e w = w
    rw [LipschitzPerturbation.homeomorph_apply]
    simp [g, χ.zero_of_le_dist (show χ.rOut ≤ dist w 0 by simpa [χ] using hw)]
  · show e 0 = v
    rw [LipschitzPerturbation.homeomorph_apply]
    simp [g, χ.one_of_mem_closedBall (show (0 : R2) ∈ closedBall 0 χ.rIn by simp [χ])]

/-- **The fibres translated.**  For a short vector `v` a move of the bordism, fixing the points
off the closed tube of radius two, carries the core of a sphere tube to the parallel by `v`. -/
theorem IsSphereTubeIn.exists_translate (hF : IsSphereTubeIn W F) :
    ∃ δ > 0, ∀ v : R2, ‖v‖ < δ → ∃ φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier,
      W.IsMove φ ∧ (∀ s : S2, φ (F (s, 0)) = F (s, v)) ∧
      ∀ y, y ∉ F '' (univ ×ˢ closedBall 0 2) → φ y = y := by
  obtain ⟨δ, hδ, hD⟩ := exists_translation_cutOff
  refine ⟨δ, hδ, fun v hv => ?_⟩
  obtain ⟨D, hDout, hD0⟩ := hD v hv
  have : Nonempty SphereModel := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let Γ : SphereModel ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ SphereModel :=
    (Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr D
  have hΓo : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Γ := by
    have := BordismB.connectedSpace_sphereTwo
    refine Manifold.Orientation.preserves_of_connected Γ.isLocalDiffeomorph
      (x₀ := ((⟨EuclideanSpace.single 0 1, by simp⟩ : S2), EuclideanSpace.single 0 (3 : ℝ))) ?_
    refine Manifold.Orientation.preservesAt_of_eventuallyEq_id _ ?_
    have hopen : IsOpen {q : SphereModel | 2 < ‖q.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds (x := ((⟨EuclideanSpace.single 0 1, by simp⟩ : S2),
      EuclideanSpace.single 0 (3 : ℝ))) (by simp; norm_num)] with q hq
    exact Prod.ext rfl (hDout _ hq.le)
  let U : TopologicalSpace.Opens W.carrier := ⟨range F, hF.isOpenEmbedding.isOpen_range⟩
  have hmem : ∀ q, F q ∈ U := fun q => mem_range_self q
  have hinvd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (invFun F) y := by
    rintro _ ⟨q, rfl⟩
    have hd := hF.isLocalDiffeomorph q
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      hd.localInverse_isLocalDiffeomorphAt ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with x hx
    calc hd.localInverse x = invFun F (F (hd.localInverse x)) :=
          (leftInverse_invFun hF.injective _).symm
      _ = invFun F x := congrArg (invFun F) hx
  have hsm : ∀ (G : SphereModel ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ SphereModel),
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y : U => (⟨F (G (invFun F y.1)), hmem _⟩ : U) := fun G => by
    refine fun y => (ContMDiffAt.subtypeVal_comp_iff U _ y).1 ?_
    exact ContMDiffAt.comp (g := F) (f := fun y : U => G (invFun F y.1)) y
      hF.isLocalDiffeomorph.contMDiff.contMDiffAt
      (ContMDiffAt.comp y G.contMDiff.contMDiffAt
        ((hinvd y y.2).contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt))
  have hFi : ∀ q, invFun F (F q) = q := leftInverse_invFun hF.injective
  let Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U :=
    { toFun := fun y => ⟨F (Γ (invFun F y.1)), hmem _⟩
      invFun := fun y => ⟨F (Γ.symm (invFun F y.1)), hmem _⟩
      left_inv := fun y => Subtype.ext (by
        show F (Γ.symm (invFun F (F (Γ (invFun F y.1))))) = y.1
        rw [hFi, Γ.symm_apply_apply]
        exact invFun_eq y.2)
      right_inv := fun y => Subtype.ext (by
        show F (Γ (invFun F (F (Γ.symm (invFun F y.1))))) = y.1
        rw [hFi, Γ.apply_symm_apply]
        exact invFun_eq y.2)
      contMDiff_toFun := hsm Γ
      contMDiff_invFun := hsm Γ.symm }
  let C : Set U := Subtype.val ⁻¹' (F '' (univ ×ˢ closedBall 0 2))
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (isCompact_univ.prod (isCompact_closedBall _ _)).image hF.isOpenEmbedding.continuous
    · rintro _ ⟨q, -, rfl⟩
      exact ⟨⟨F q, hmem q⟩, rfl⟩
  have hfix : ∀ p, p ∉ C → Φ p = p := fun p hp => by
    obtain ⟨q, hq⟩ := p.2
    refine Subtype.ext ?_
    show F (Γ (invFun F p.1)) = p.1
    rw [← hq, hFi]
    refine congrArg F (Prod.ext rfl (hDout q.2 ?_))
    by_contra hlt
    exact hp ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hlt).le⟩, hq⟩
  obtain ⟨Ψ, hΨ, hΨout⟩ := Manifold.exists_diffeomorph_extend_opens Φ hC hfix
  have hΨF : ∀ q, Ψ (F q) = F (Γ q) := fun q => by
    rw [show F q = ((⟨F q, hmem q⟩ : U) : W.carrier) from rfl, hΨ]
    exact congrArg (fun x => F (Γ x)) (hFi q)
  have hout : ∀ y, y ∉ F '' (univ ×ˢ closedBall 0 2) → Ψ y = y := fun y hy =>
    hΨout y (by rintro ⟨p, hp, rfl⟩; exact hy hp)
  refine ⟨Ψ, ⟨fun y => ?_, fun x hx => hout x ?_⟩, fun s => ?_, hout⟩
  · by_cases hy : y ∈ U
    · obtain ⟨q, rfl⟩ := hy
      have e : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
          W.orientation (Ψ ∘ F) q :=
        (Manifold.Orientation.PreservesAt.comp (hF.preserves _) (hΓo q)
          (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
          (Γ.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (Eventually.of_forall fun x => (hΨF x).symm)
      exact Manifold.Orientation.PreservesAt.of_comp_right (hF.preserves q) e
        (Ψ.contMDiff.mdifferentiableAt (by simp))
        (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    · refine Manifold.Orientation.preservesAt_of_eventuallyEq_id _ ?_
      have hcl : IsClosed (F '' (univ ×ˢ closedBall (0 : R2) 2)) :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          hF.isOpenEmbedding.continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩] with z hz
      exact hout z hz
  · rintro ⟨q, -, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hF.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint) hx
  · rw [hΨF]
    exact congrArg F (Prod.ext rfl hD0)

end SimplyConnectedFour

end
