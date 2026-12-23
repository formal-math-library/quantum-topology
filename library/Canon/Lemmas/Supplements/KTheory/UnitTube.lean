/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairFrames
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.PushForward.Tubular
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SpinorTube
import Canon.Lemmas.FurtherProofs.PushForward.GroupGenerators

/-!
# The tube of the unit

On a simply connected compact group the push-forward from the unit element is the image along one
tube, for all twistings with a multiplication.  The tube is a standard one, of a radius that the
group determines: a section of frames near the unit extends to balls of any radius by
multiplication.

## Main results

* `Supplements.hasThomProducts`: products of Thom classes are Thom classes.
* `Supplements.exists_isFrameSection_radius`: sections of frames over large balls.
* `Supplements.exists_unitTube`: the tube of the unit.
-/

noncomputable section

open Topology Metric KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
  FurtherNotions.SurfaceComponents LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace Supplements

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section origin

variable {G Y H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G Y H P)

/-- The frames over the zero section. -/
theorem isBundleMap_origin : IsBundleMap σ (σ.prodSpace (Origin G)) (atOrigin Y).1
    fun p => (p, .mk ⟨⟩) :=
  ⟨continuous_id.prodMk continuous_const, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space Y]

/-- **The product with the Thom class of the zero representation** is the push-forward along the
zero section. -/
theorem isProduct_originSpinors {x : equivariantK0 σ.action} (hx : x ∈ σ.twistedK) :
    (σ.prodPairing (Origin G)).IsProduct x (originSpinors G).thomClass
      ((isBundleMap_origin σ).push (isHomeomorph_atOrigin G Y).isOpenEmbedding x) := by
  have h : (unitPairing σ).IsProduct x ((trivialTwisting G (Origin G) ℂ).oneClass
      (isSection_one _)) x :=
    ((Stabilization.refl σ).equiv_eq_iff ⟨x, hx⟩ ⟨x, hx⟩).1
      (Stabilization.refl_equiv σ ⟨x, hx⟩)
  have hid : IsBundleMap (trivialTwisting G (Origin G) ℂ) (trivialTwisting G (Origin G) ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid' : IsBundleMap σ σ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := h.push (μ' := σ.prodPairing (Origin G)) hid' hid (isBundleMap_origin σ)
    .id .id (isHomeomorph_atOrigin G Y).isOpenEmbedding rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl), hid'.push_eq_self .id (fun _ => rfl)] at h'
  exact (originSpinors G).thomClass_eq_oneClass rfl (fun _ => rfl) rfl (isSection_one _) ▸ h'

variable {V X Z Q R : Type} [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Z] [T2Space Z]
  [MulAction G Z] [ContinuousSMul G Z] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R]
  [MulAction G R] {τ : CompactOperatorBundle G X H Q} {ρ : CompactOperatorBundle G Z H R}
  {f : EquivariantMap G Y X}

/-- **The push-forward of a product** along an open embedding is an image along it, followed by the
zero section. -/
theorem isTubeImage_origin {j : EquivariantMap G (Y × V) Z} (hj : IsOpenEmbedding j.1)
    {j' : EquivariantMap G (Y × V) (Z × Origin G)} (hj' : IsOpenEmbedding j'.1)
    (h : ∀ y, j'.1 y = (j.1 y, .mk ⟨⟩))
    {F : τ.PullbackFrames (compFst (V := V) f) → R}
    (hF : IsBundleMap (τ.pullback (compFst (V := V) f)) ρ j.1 F) {a : ScalarK G V}
    {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (hz : (τ.scalarPairing f).IsProduct x a z) {y : equivariantK0 ρ.action}
    (hy : y = hF.push hj z) :
    IsTubeImage (τ.pullback f) ρ hj' a (originSpinors G).thomClass x y := by
  subst hy
  have hA : IsBundleMap ((τ.pullback f).prodSpace V) (τ.pullback (compFst (V := V) f)) id
      fun p => ⟨((p.1.1.1, p.2), p.1.1.2), p.1.2⟩ :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hA' : IsBundleMap (τ.pullback (compFst (V := V) f)) ((τ.pullback f).prodSpace V) id
      fun p => (⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2) :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid₁ : IsBundleMap (τ.pullback f) (τ.pullback f) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid₂ : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hu := hz.push (μ' := (τ.pullback f).prodPairing V) hid₁ hid₂ hA' .id .id .id rfl rfl
    (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [push_id, push_id] at hu
  have hB := isBundleMap_origin ρ
  have hF' : IsBundleMap ((τ.pullback f).prodSpace V) (ρ.prodSpace (Origin G)) j'.1
      fun p => (F ⟨((p.1.1.1, p.2), p.1.1.2), p.1.2⟩, .mk ⟨⟩) := by
    have h' := hB.comp (hF.comp hA)
    exact ⟨h'.continuous_map, fun p => (h'.proj_map p).trans (h _).symm, h'.map_act, h'.map_smul⟩
  refine ⟨_, hF', _, hu, ?_⟩
  have e : hF'.push hj' (hA'.push .id z) =
      hB.push (isHomeomorph_atOrigin G Z).isOpenEmbedding (hF.push hj z) :=
    (hF'.push_push hj' hA' .id z).trans
      (((hF'.comp hA').push_congr _ (hB.comp hF) _ (fun _ => rfl) z).trans
        (hB.push_push _ hF hj z).symm)
  rw [e]
  exact isProduct_originSpinors ρ (hF.push_mem_twistedK _ hz.augmentation_product)

end origin

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]

/-- **Products of Thom classes** are Thom classes for a simply connected compact group, as its
representation ring has no units but signs. -/
theorem hasThomProducts {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
    [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) : HasThomProducts G := by
  intro V W _ _ _ _ _ _ _ _ _ _ _ _ q r S T
  obtain ⟨u, hu, -⟩ := (trivialPairing G V W).existsUnique_isProduct IsHomeomorph.id
    S.augmentation_thomClass_eq_zero T.augmentation_thomClass_eq_zero
  obtain ⟨η, hη⟩ := IsFreeGenerator.exists_eq_smul (fun _ _ => eq_repOne_or_neg hG)
    ((S.isFreeGenerator_thomClass_of_isSimplyConnected hG).mul_thomClass_group hG hu)
    ((S.prod T).isFreeGenerator_thomClass_of_isSimplyConnected hG)
  rcases Int.units_eq_one_or η with rfl | rfl
  · exact ⟨S.prod T, (hη.trans (one_zsmul _)) ▸ hu⟩
  · refine ⟨(S.prod T).opposite, ?_⟩
    rw [SpinorModule.thomClass_opposite, ← neg_one_zsmul]
    exact hη ▸ hu

variable {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {r : ℝ} {p : P}
  {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P}

/-- The exponential is the square of that of the half. -/
theorem expGroup_half_mul_half (X : lieSubmodule G) :
    expGroup ((2⁻¹ : ℝ) • X) * expGroup ((2⁻¹ : ℝ) • X) = expGroup X := by
  refine injective_toMatrix ?_
  rw [toMatrix_mul, toMatrix_expGroup, toMatrix_expGroup,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← Submodule.coe_add, ← add_smul,
    ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- **A section of frames near the unit extends to balls of any radius** when there is a
multiplication: over the ball of twice the radius it is the square of its value at the half. -/
theorem exists_isFrameSection_radius (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (μ : MultiplicationIso τ) (R : ℝ) : ∃ s', IsFrameSection τ R p π s' := by
  have h : ∀ k : ℕ, ∃ s', IsFrameSection τ (2 ^ k * r) p π s' := by
    intro k
    induction k with
    | zero => exact ⟨s, by simpa using hs⟩
    | succ k ih =>
      obtain ⟨s', hs'⟩ := ih
      have hk : 0 < 2 ^ k * r := by positivity
      obtain ⟨σ, hσ, h0, hproj, hsmul, -⟩ := hs'.exists_pairSection hk μ
      have hX : ∀ X : lieSubmodule G, ‖X‖ < 2 ^ (k + 1) * r → ‖(2⁻¹ : ℝ) • X‖ < 2 ^ k * r := by
        intro X hX
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        rw [pow_succ] at hX
        linarith
      refine ⟨fun X => σ ((2⁻¹ : ℝ) • X, (2⁻¹ : ℝ) • X), ?_, fun X h => ?_, ?_, hs'.smul_base,
        fun g X h => ?_⟩
      · refine hσ.comp (by fun_prop) fun X h => ?_
        have := mem_ball_zero_iff.2 (hX X (mem_ball_zero_iff.1 h))
        exact ⟨this, this⟩
      · rw [hproj _ _ (hX X h) (hX X h), expGroup_half_mul_half]
      · rw [smul_zero, h0]
      · rw [hsmul g _ _ (hX X h) (hX X h), map_smul]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
  obtain ⟨s', hs'⟩ := h k
  have hR : R ≤ 2 ^ k * r := ((div_lt_iff₀ hr).1 hk).le
  exact ⟨s', hs'.continuousOn.mono (ball_subset_ball hR), fun X h => hs'.proj_eq X (h.trans_le hR),
    hs'.map_zero, hs'.smul_base, fun g X h => hs'.smul_eq g X (h.trans_le hR)⟩

/-- The push-forward from the unit element of a class of representations is its image along the
standard tube of each radius for which the exponential is injective. -/
theorem exists_isTubeImage {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hinj : Set.InjOn (expGroup : lieSubmodule G → G) (ball 0 δ))
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d)
      (Suspended G (Conjugation G) d × Origin G)} (hj : IsOpenEmbedding j.1)
    (hjq : ∀ y, j.1 y = ((Conjugation.mk (expGroup (squeeze δ (liePoint y.2.1))), y.2.2), .mk ⟨⟩))
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπ : ∀ v, Continuous fun g => (π g).1 v) (μ : MultiplicationIso τ)
    (hχ : ∀ χ : G →* Circle, Continuous χ → χ = 1) (S : SpinOrientation G d) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) :
    ∃ (c : equivariantK0 (fibreTwisting τ).action) (x : τ.TwistedKDegree d),
      (fibreTwisting τ).IsSplitRepresentationClass V c ∧ IsPushforwardOfSplitClass τ S V x ∧
      IsTubeImage (fibreTwisting τ) (τ.suspension d) hj S.lie.thomClass
        (originSpinors G).thomClass c x.1 := by
  refine (exists_isFrameSection_radius hs hr μ δ).elim fun s' hs' => ?_
  refine (hs'.exists_isPushforwardOfSplitClass hδ hχ hπ hinj hδ le_rfl S V hV).elim fun c h => ?_
  refine h.elim fun i h => h.elim fun hi h => h.elim fun F h => h.elim fun hF h => ?_
  refine h.elim fun z h => h.elim fun x h => ⟨c, x, h.1, h.2.2.2.2.2, ?_⟩
  exact isTubeImage_origin (f := Conjugation.oneMap (FixedPoint G)) hi hj
    (fun y => (hjq y).trans (Prod.ext (h.2.1 y).symm rfl)) hF h.2.2.2.1 h.2.2.2.2.1

variable (G) in
/-- **The tube of the unit**: the push-forward from the unit element of a class of representations
is its image along one tube, for all twistings with a multiplication and a section of frames near
the unit. -/
theorem exists_unitTube (d : ℕ) :
    ∃ (j : EquivariantMap G (FixedPoint G × ThomSpace G d)
        (Suspended G (Conjugation G) d × Origin G)) (hj : IsOpenEmbedding j.1),
      (∀ y, (j.1 (y, 0)).1 = (Conjugation.mk 1, WithTrivialAction.mk 0)) ∧
      ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [Nontrivial K] [TopologicalSpace P] [MulAction G P]
        {τ : CompactOperatorBundle G (Conjugation G) K P} {r : ℝ} {p : P}
        {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P},
        IsFrameSection τ r p π s → 0 < r → (∀ v, Continuous fun g => (π g).1 v) →
        MultiplicationIso τ → (∀ χ : G →* Circle, Continuous χ → χ = 1) →
        ∀ (S : SpinOrientation G d) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ), Continuous V →
          ∃ (c : equivariantK0 (fibreTwisting τ).action) (x : τ.TwistedKDegree d),
            (fibreTwisting τ).IsSplitRepresentationClass V c ∧ IsPushforwardOfSplitClass τ S V x ∧
            IsTubeImage (fibreTwisting τ) (τ.suspension d) hj S.lie.thomClass
              (originSpinors G).thomClass c x.1 := by
  refine (exists_injOn_expGroup_ball (G := G)).elim fun δ hδ => ?_
  refine (exists_expEmbedding_of_injOn (d := d) hδ.1 hδ.2).elim fun j hj => ?_
  let i := atOrigin (G := G) (Suspended G (Conjugation G) d)
  have hi : IsOpenEmbedding i.1 := (isHomeomorph_atOrigin G _).isOpenEmbedding
  refine ⟨i.compMap j, hi.comp hj.1, fun y => ?_, fun hs hr hπ μ hχ S k V hV =>
    exists_isTubeImage hδ.1 hδ.2 _ (fun y => Prod.ext (hj.2.1 y) rfl) hs hr hπ μ hχ S hV⟩
  have h0 : expGroup (squeeze δ (0 : lieSubmodule G)) = 1 := injective_toMatrix <| by
    rw [toMatrix_expGroup, squeeze, smul_zero]
    exact NormedSpace.exp_zero
  exact (hj.2.1 (y, 0)).trans (Prod.ext (congrArg Conjugation.mk h0) rfl)

end Supplements
