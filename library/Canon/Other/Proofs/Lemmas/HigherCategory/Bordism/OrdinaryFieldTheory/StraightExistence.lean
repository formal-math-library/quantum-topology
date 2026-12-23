import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionExtension
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Straight embeddings of bordisms exist

Every closed manifold embeds smoothly in some `ℝ^N`, and given such embeddings of its ends every
bordism has a straight embedding between any two times: it runs straight along the collars and
passes into fresh coordinates, where it follows an embedding of the bordism. An injective immersion
which along the collars continues smoothly across the boundary, in particular a straight embedding,
is a smooth embedding up to the boundary.

## Main results

* `Canon.Bordism.exists_isSmoothEmbedding_nat`
* `Canon.Bordism.exists_isStraight`
* `Canon.Bordism.IsImmersedIn.isSmoothEmbedding`,
  `Canon.Bordism.IsStraight.exists_isSmoothEmbedding`
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d N : ℕ}

/-- The weight of a straight collar: one up to `δ`, zero from `2δ`. -/
def collarWeight (δ t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - δ) / δ)

/-- The weight of a collar is `1` less far than `δ` from the end. -/
theorem collarWeight_eq_one {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ) : collarWeight δ t = 1 := by
  rw [collarWeight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), sub_zero]

/-- The weight of a collar is `0` from `2 * δ` on. -/
theorem collarWeight_eq_zero {δ t : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ t) : collarWeight δ t = 0 := by
  rw [collarWeight, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), sub_self]

/-- The weight of a collar lies in the unit interval. -/
theorem collarWeight_mem_Icc (δ t : ℝ) : collarWeight δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The weight of a collar is `1` only less far than `δ` from the end. -/
theorem le_of_collarWeight_eq_one {δ t : ℝ} (hδ : 0 < δ) (h : collarWeight δ t = 1) : t ≤ δ := by
  by_contra ht
  have := Real.smoothTransition.pos_of_pos (div_pos (show 0 < t - δ by linarith) hδ)
  rw [collarWeight] at h
  linarith

/-- The weight of a collar is smooth. -/
theorem contDiff_collarWeight (δ : ℝ) : ContDiff ℝ ∞ (collarWeight δ) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))

/-- What a straight collar with weight contributes: the position and the time from the middle, and
the lack of the embedding of the bordism. -/
def collarContribution {Z : ClosedManifold d} (δ a σ : ℝ) (μ : Z.carrier → Fin N → ℝ)
    (p : Z.Collar) : ((Fin N → ℝ) × ℝ) × ℝ :=
  (collarWeight δ (halfLineCoord p.2) • (μ p.1, a + σ * halfLineCoord p.2),
    collarWeight (δ / 2) (halfLineCoord p.2))

/-- The contribution of a collar is smooth. -/
theorem contMDiff_collarContribution {Z : ClosedManifold d} (δ a σ : ℝ)
    {μ : Z.carrier → Fin N → ℝ} (hμ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ μ) :
    ContMDiff (collarModel d) 𝓘(ℝ, ((Fin N → ℝ) × ℝ) × ℝ) ∞ (collarContribution δ a σ μ) := by
  have ht : ContMDiff (collarModel d) 𝓘(ℝ) ∞ fun p : Z.Collar ↦ halfLineCoord p.2 :=
    contMDiff_halfLineCoord.comp contMDiff_snd
  exact (((contDiff_collarWeight δ).contMDiff.comp ht).smul ((hμ.comp contMDiff_fst).prodMk_space
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp ht))).prodMk_space
    ((contDiff_collarWeight (δ / 2)).contMDiff.comp ht)

/-- Along a straight collar a map has injective differential. -/
theorem injective_mfderiv_of_straight {M₀ M₁ Z : ClosedManifold d} (W : UnorientedBordism M₀ M₁)
    {c : Z.Collar → W.carrier} (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    {g : W.carrier → (Fin N → ℝ) × ℝ}
    (hg : ContMDiff (collarModel d) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ g) {μ : Z.carrier → Fin N → ℝ}
    (hμ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ μ)
    (hμd : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin N → ℝ) μ x)) {a σ : ℝ} (hσ : σ ≠ 0)
    {p : Z.Collar}
    (hform : g ∘ c =ᶠ[𝓝 p] fun q ↦ (μ q.1, a + σ * halfLineCoord q.2)) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin N → ℝ) × ℝ) g (c p)) := by
  have hgc : MDifferentiableAt (collarModel d) 𝓘(ℝ, (Fin N → ℝ) × ℝ) (g ∘ c) p :=
    ((hg.comp hc.contMDiff) p).mdifferentiableAt (by simp)
  suffices h : Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin N → ℝ) × ℝ) (g ∘ c) p) by
    rw [mfderiv_comp p ((hg _).mdifferentiableAt (by simp))
      ((hc p).mdifferentiableAt (by simp))] at h
    intro u v huv
    obtain ⟨u, rfl⟩ := (bijective_differential (hc p) (by simp)).2 u
    obtain ⟨v, rfl⟩ := (bijective_differential (hc p) (by simp)).2 v
    exact congrArg _ (h (show _ = _ from huv))
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Prod.ext ?_ ?_
  · have h1 := ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp p
      hgc.hasMFDerivAt).congr_of_eventuallyEq
      (hform.mono fun q hq ↦ show μ q.1 = ((g ∘ c) q).1 by rw [hq])
    have h2 := ((hμ p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓡 d) (I' := 𝓡∂ 1) p)
    have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) v
    exact hμd p.1 ((h3.symm.trans (congrArg Prod.fst hv)).trans (map_zero _).symm)
  · have h1 := ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp p
      hgc.hasMFDerivAt).congr_of_eventuallyEq
      (hform.mono fun q hq ↦ show a + σ * halfLineCoord q.2 = ((g ∘ c) q).2 by rw [hq])
    have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ a + σ * s) (halfLineCoord p.2)
        (σ • ContinuousLinearMap.id ℝ ℝ) :=
      (((hasFDerivAt_id (halfLineCoord p.2)).const_mul σ).const_add a).hasMFDerivAt
    have h2 := hl.comp p (((contMDiff_halfLineCoord (n := ∞)).mdifferentiable (by simp) p.2
      ).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p))
    have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) v
    have h4 : σ * differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 v.2 = 0 :=
      h3.symm.trans (congrArg Prod.snd hv)
    exact (PreservesOrientation.bijective (isOrientationPreserving_halfLineCoord p.2)).1
      (((mul_eq_zero.1 h4).resolve_left hσ).trans (map_zero _).symm)

variable {M₀ M₁ : ClosedManifold d} (W : UnorientedBordism M₀ M₁) {δ m : ℝ}
  {μ₀ : M₀.carrier → Fin N → ℝ} {μ₁ : M₁.carrier → Fin N → ℝ}

/-- The contributions of both collars, spread over the bordism. -/
def endContributions (δ : ℝ) (μ₀ : M₀.carrier → Fin N → ℝ) (μ₁ : M₁.carrier → Fin N → ℝ) :
    W.carrier → ((Fin N → ℝ) × ℝ) × ℝ :=
  extend W.inCollar (collarContribution δ (-(3 * δ)) 1 μ₀) 0 +
    extend W.outCollar (collarContribution δ (3 * δ) (-1) μ₁) 0

/-- Along the incoming collar the contributions of the ends are that of this collar. -/
theorem endContributions_inCollar (p : M₀.Collar) :
    endContributions W δ μ₀ μ₁ (W.inCollar p) = collarContribution δ (-(3 * δ)) 1 μ₀ p := by
  rw [endContributions, Pi.add_apply, W.isOpenEmbedding_inCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩]
  simp

/-- Along the outgoing collar the contributions of the ends are that of this collar. -/
theorem endContributions_outCollar (p : M₁.Collar) :
    endContributions W δ μ₀ μ₁ (W.outCollar p) = collarContribution δ (3 * δ) (-1) μ₁ p := by
  rw [endContributions, Pi.add_apply, W.isOpenEmbedding_outCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨q, hq⟩ ⟨p, rfl⟩]
  simp

/-- The contributions of the ends are smooth. -/
theorem contMDiff_endContributions (hδ : 0 < δ) (h₀ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ μ₀)
    (h₁ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ μ₁) :
    ContMDiff (collarModel d) 𝓘(ℝ, ((Fin N → ℝ) × ℝ) × ℝ) ∞ (endContributions W δ μ₀ μ₁) := by
  have hK : ∀ Z : ClosedManifold d,
      IsCompact {p : Z.Collar | halfLineCoord p.2 ≤ 2 * δ} := fun Z ↦
    (isCompact_univ.prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * δ)).image continuous_halfLineMk)).of_isClosed_subset
      (isClosed_Iic.preimage (continuous_halfLineCoord.comp continuous_snd)) fun p hp ↦
      ⟨trivial, halfLineCoord p.2, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  have hz : ∀ {Z : ClosedManifold d} (a σ : ℝ) (μ : Z.carrier → Fin N → ℝ) (p : Z.Collar),
      ¬ halfLineCoord p.2 ≤ 2 * δ → collarContribution δ a σ μ p = 0 := fun {Z} a σ μ p hp ↦ by
    simp [collarContribution, collarWeight_eq_zero hδ (le_of_not_ge hp),
      collarWeight_eq_zero (half_pos hδ) (show 2 * (δ / 2) ≤ halfLineCoord p.2 by linarith)]
  exact (contMDiff_extend_zero W.isOpenEmbedding_inCollar W.isLocalDiffeomorph_inCollar
    (contMDiff_collarContribution _ _ _ h₀) (hK _) fun p hp ↦ hz _ _ _ p hp).add
    (contMDiff_extend_zero W.isOpenEmbedding_outCollar W.isLocalDiffeomorph_outCollar
      (contMDiff_collarContribution _ _ _ h₁) (hK _) fun p hp ↦ hz _ _ _ p hp)

/-- The map between the times `m ∓ 3δ` before the bordism fills in. -/
def straightFrame (δ m : ℝ) (μ₀ : M₀.carrier → Fin N → ℝ) (μ₁ : M₁.carrier → Fin N → ℝ)
    (w : W.carrier) : (ℕ → ℝ) × ℝ :=
  (extendByZero (endContributions W δ μ₀ μ₁ w).1.1, m + (endContributions W δ μ₀ μ₁ w).1.2)

/-- Near the incoming end the frame runs straight at the embedded end. -/
theorem straightFrame_inCollar (hδ : 0 < δ) {p : M₀.Collar} (hp : halfLineCoord p.2 ≤ δ) :
    straightFrame W δ m μ₀ μ₁ (W.inCollar p) =
      (extendByZero (μ₀ p.1), m - 3 * δ + halfLineCoord p.2) := by
  rw [straightFrame, endContributions_inCollar, collarContribution, collarWeight_eq_one hδ hp,
    one_smul]
  exact Prod.ext rfl (by ring)

/-- Near the outgoing end the frame runs straight at the embedded end. -/
theorem straightFrame_outCollar (hδ : 0 < δ) {p : M₁.Collar} (hp : halfLineCoord p.2 ≤ δ) :
    straightFrame W δ m μ₀ μ₁ (W.outCollar p) =
      (extendByZero (μ₁ p.1), m + 3 * δ - halfLineCoord p.2) := by
  rw [straightFrame, endContributions_outCollar, collarContribution, collarWeight_eq_one hδ hp,
    one_smul]
  exact Prod.ext rfl (by ring)

/-- A point is near an end, or between the times of the two ends at distance `δ / 2`, with the
bordism filling in. -/
theorem straightFrame_trichotomy (hδ : 0 < δ) (w : W.carrier) :
    (∃ p, halfLineCoord p.2 ≤ δ / 2 ∧ W.inCollar p = w) ∨
    (∃ p, halfLineCoord p.2 ≤ δ / 2 ∧ W.outCollar p = w) ∨
    ((endContributions W δ μ₀ μ₁ w).2 ≠ 1 ∧
      (straightFrame W δ m μ₀ μ₁ w).2 ∈ Icc (m - 5 / 2 * δ) (m + 5 / 2 * δ)) := by
  have key : ∀ t : ℝ, δ / 2 ≤ t → |collarWeight δ t * (3 * δ - t)| ≤ 5 / 2 * δ := fun t ht ↦ by
    obtain ⟨h0, h1⟩ := collarWeight_mem_Icc δ t
    rcases le_or_gt (2 * δ) t with h2 | h2
    · rw [collarWeight_eq_zero hδ h2, zero_mul, abs_zero]
      positivity
    · rw [abs_le]
      constructor <;> nlinarith
  by_cases h1 : ∃ p, W.inCollar p = w
  · obtain ⟨p, rfl⟩ := h1
    rcases le_or_gt (halfLineCoord p.2) (δ / 2) with hp | hp
    · exact .inl ⟨p, hp, rfl⟩
    obtain ⟨hl, hu⟩ := abs_le.1 (key _ hp.le)
    refine .inr (.inr ⟨fun h ↦ ?_, ?_⟩)
    · rw [endContributions_inCollar] at h
      exact absurd (le_of_collarWeight_eq_one (half_pos hδ) h) (not_le.2 hp)
    · rw [straightFrame, endContributions_inCollar]
      simp only [collarContribution, Prod.smul_mk, smul_eq_mul, mem_Icc]
      constructor <;> linarith
  by_cases h2 : ∃ p, W.outCollar p = w
  · obtain ⟨p, rfl⟩ := h2
    rcases le_or_gt (halfLineCoord p.2) (δ / 2) with hp | hp
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    obtain ⟨hl, hu⟩ := abs_le.1 (key _ hp.le)
    refine .inr (.inr ⟨fun h ↦ ?_, ?_⟩)
    · rw [endContributions_outCollar] at h
      exact absurd (le_of_collarWeight_eq_one (half_pos hδ) h) (not_le.2 hp)
    · rw [straightFrame, endContributions_outCollar]
      simp only [collarContribution, Prod.smul_mk, smul_eq_mul, mem_Icc]
      constructor <;> linarith
  refine .inr (.inr ?_)
  rw [straightFrame, endContributions, Pi.add_apply, extend_apply' _ _ _ h1,
    extend_apply' _ _ _ h2]
  simp [hδ.le]

/-- Every closed manifold embeds smoothly in some `ℝ^N`. -/
theorem exists_isSmoothEmbedding_nat (M : ClosedManifold d) :
    ∃ (e : M.carrier → ℕ → ℝ) (N : ℕ), (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j := by
  obtain ⟨n, e, he, hec, hed⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 d) (M := M.carrier)
  set L := EuclideanSpace.equiv (Fin n) ℝ
  refine ⟨fun x ↦ extendByZero (L (e x)), n, fun x j hj ↦ dif_neg (not_lt.2 hj), ?_⟩
  rw [show (fun x (j : Fin n) ↦ extendByZero (L (e x)) j) = L ∘ e from
    funext fun x ↦ funext fun j ↦ by simp [extendByZero]]
  have hs : ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ (L ∘ e) := L.contDiff.contMDiff.comp he
  refine ⟨_root_.Manifold.IsImmersionOfComplement.isImmersion fun x ↦
    isImmersionAtOfComplement_of_isInteriorPoint hs ?_ (BoundarylessManifold.isInteriorPoint),
    (hs.continuous.isClosedEmbedding (L.injective.comp hec.injective)).isEmbedding⟩
  rw [(L.hasFDerivAt.hasMFDerivAt.comp x
    ((he x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  exact L.injective.comp (hed x)

/-- An embedding in the first `K` coordinates is one in any larger number of them. -/
theorem embedding_in_more_coordinates {Z : ClosedManifold d} {e : Z.carrier → ℕ → ℝ} {K R : ℕ}
    (hz : ∀ x j, K ≤ j → e x j = 0) (hK : K ≤ R)
    (he : _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin K → ℝ) ∞
      fun x (j : Fin K) ↦ e x j) :
    (∀ x, extendByZero (fun j : Fin R ↦ e x j) = e x) ∧ Injective e ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ (fun x (j : Fin R) ↦ e x j) ∧
      ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x (j : Fin R) ↦ e x j) x) := by
  have hs' : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ (fun x (j : Fin R) ↦ e x j) :=
    contMDiff_pi_space.2 fun j ↦ by
      by_cases h : (j : ℕ) < K
      · exact contMDiff_pi_space.1 he.contMDiff ⟨j, h⟩
      · simp only [hz _ _ (not_lt.1 h)]
        exact contMDiff_const
  refine ⟨fun x ↦ funext fun j ↦ ?_,
    fun x y h ↦ he.isEmbedding.injective (funext fun j ↦ congrFun h _), hs', fun x ↦ ?_⟩
  · rw [extendByZero]
    split_ifs with h
    · rfl
    · exact (hz x j (by omega)).symm
  · let π : (Fin R → ℝ) →L[ℝ] Fin K → ℝ := .pi fun i ↦ .proj (Fin.castLE hK i)
    have h := injective_mfderiv_of_isImmersionAt (he.isImmersion.isImmersionAt x) (by simp)
    rw [show (fun x (j : Fin K) ↦ e x j) = π ∘ fun x (j : Fin R) ↦ e x j from rfl,
      (π.hasFDerivAt.hasMFDerivAt.comp x
        ((hs' x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h
    exact fun a b hab ↦ h (congrArg π hab)

/-- Given embeddings of the ends, a bordism has a straight embedding between any two times. -/
theorem exists_isStraight {e₀ : M₀.carrier → ℕ → ℝ} {e₁ : M₁.carrier → ℕ → ℝ}
    (h₀ : ∃ N : ℕ, (∀ x j, N ≤ j → e₀ x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e₀ x j)
    (h₁ : ∃ N : ℕ, (∀ x j, N ≤ j → e₁ x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e₁ x j)
    {c₀ c₁ : ℝ} (hc : c₀ < c₁) : ∃ η ι, IsStraight W e₀ e₁ c₀ c₁ η ι := by
  obtain ⟨N₀, hz₀, he₀⟩ := h₀
  obtain ⟨N₁, hz₁, he₁⟩ := h₁
  set N := max N₀ N₁
  obtain ⟨hx₀, hi₀, hs₀, hd₀⟩ := embedding_in_more_coordinates hz₀ (le_max_left N₀ N₁) he₀
  obtain ⟨hx₁, hi₁, hs₁, hd₁⟩ := embedding_in_more_coordinates hz₁ (le_max_right N₀ N₁) he₁
  obtain ⟨K, J₀, hJ₀, hJ₀c, hJ₀d⟩ :=
    exists_embedding_euclidean_of_compact (I := collarModel d) (M := W.carrier)
  set L := EuclideanSpace.equiv (Fin K) ℝ
  set J : W.carrier → ℕ → ℝ := fun w ↦ extendByZero (L (J₀ w))
  have hJe : (fun w (j : Fin K) ↦ J w j) = L ∘ J₀ :=
    funext fun w ↦ funext fun j ↦ by simp [J, extendByZero]
  set δ := (c₁ - c₀) / 6 with hδ'
  have hδ : 0 < δ := by
    simp only [δ]
    linarith
  set m := (c₀ + c₁) / 2 with hm
  set μ₀ : M₀.carrier → Fin N → ℝ := fun x j ↦ e₀ x j
  set μ₁ : M₁.carrier → Fin N → ℝ := fun x j ↦ e₁ x j
  set f := straightFrame W δ m μ₀ μ₁
  set ρ : W.carrier → ℝ := fun w ↦ 1 - (endContributions W δ μ₀ μ₁ w).2
  have hS := contMDiff_endContributions W hδ hs₀ hs₁
  have hρ : ContMDiff (collarModel d) 𝓘(ℝ) ∞ ρ :=
    contMDiff_const.sub (((contMDiff_prod_module_iff _).1 hS).2)
  have hf : ∀ w j, N ≤ j → (f w).1 j = 0 := fun w j hj ↦ dif_neg (not_lt.2 hj)
  have hfs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ (truncate N ∘ f) := by
    have h := (contMDiff_prod_module_iff _).1 ((contMDiff_prod_module_iff _).1 hS).1
    refine (h.1.prodMk_space (contMDiff_const (c := m) |>.add h.2)).congr fun w ↦ ?_
    exact Prod.ext (funext fun j ↦ by simp [truncate, f, straightFrame, extendByZero]) rfl
  have hin : ∀ p : M₀.Collar, halfLineCoord p.2 ≤ δ →
      f (W.inCollar p) = (e₀ p.1, c₀ + halfLineCoord p.2) := fun p hp ↦ by
    refine (straightFrame_inCollar W hδ hp).trans (Prod.ext (hx₀ _) ?_)
    show m - 3 * δ + _ = _
    simp only [m, δ]
    ring
  have hout : ∀ p : M₁.Collar, halfLineCoord p.2 ≤ δ →
      f (W.outCollar p) = (e₁ p.1, c₁ - halfLineCoord p.2) := fun p hp ↦ by
    refine (straightFrame_outCollar W hδ hp).trans (Prod.ext (hx₁ _) ?_)
    show m + 3 * δ - _ = _
    simp only [m, δ]
    ring
  have hρin : ∀ p : M₀.Collar, halfLineCoord p.2 ≤ δ / 2 → ρ (W.inCollar p) = 0 := fun p hp ↦ by
    simp [ρ, endContributions_inCollar, collarContribution,
      collarWeight_eq_one (half_pos hδ) hp]
  have hρout : ∀ p : M₁.Collar, halfLineCoord p.2 ≤ δ / 2 → ρ (W.outCollar p) = 0 := fun p hp ↦ by
    simp [ρ, endContributions_outCollar, collarContribution,
      collarWeight_eq_one (half_pos hδ) hp]
  have hmid : ∀ w, (∃ p, halfLineCoord p.2 ≤ δ / 2 ∧ W.inCollar p = w) ∨
      (∃ p, halfLineCoord p.2 ≤ δ / 2 ∧ W.outCollar p = w) ∨
      (ρ w ≠ 0 ∧ (f w).2 ∈ Icc (c₀ + δ / 2) (c₁ - δ / 2)) := fun w ↦ by
    rcases straightFrame_trichotomy W hδ w (μ₀ := μ₀) (μ₁ := μ₁) (m := m) with
      h | h | ⟨h, hl, hu⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨sub_ne_zero.2 h.symm, ?_, ?_⟩) <;> simp only [f] <;> linarith
  set ι := freshPerturb N f (weighted ρ J)
  have hι : ∀ w, ρ w = 0 → ι w = f w := fun w h ↦ freshPerturb_weighted_of_eq_zero hf h
  have hinj : Injective ι := by
    refine injective_freshPerturb
      (fun a b h ↦ hJ₀c.injective (L.injective (extendByZero_injective h))) hf fun a ha b hb h ↦ ?_
    rcases hmid a with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨h', -⟩ <;>
    rcases hmid b with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨h'', -⟩ <;>
      try first | exact absurd ha h' | exact absurd hb h''
    · rw [hin p (by linarith), hin q (by linarith), Prod.mk.injEq] at h
      exact congrArg _ (Prod.ext (hi₀ h.1) (halfLineCoord_injective (add_left_cancel h.2)))
    · rw [hin p (by linarith), hout q (by linarith), Prod.mk.injEq] at h
      linarith
    · rw [hout p (by linarith), hin q (by linarith), Prod.mk.injEq] at h
      linarith
    · rw [hout p (by linarith), hout q (by linarith), Prod.mk.injEq] at h
      exact congrArg _ (Prod.ext (hi₁ h.1) (halfLineCoord_injective (sub_right_injective h.2)))
  have htime : ∀ w, (ι w).2 = (f w).2 := fun w ↦ rfl
  refine ⟨δ / 2, ι, ⟨⟨⟨N + (K + 1), ?_⟩, hinj, half_pos hδ, ?_, fun x ↦ ?_, fun y ↦ ?_, fun w ↦ ?_,
    fun x t ht ↦ ?_, fun y t ht ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩, fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩⟩
  · refine isImmersedIn_freshPerturb (K := K) hfs (fun w j hj ↦ dif_neg (not_lt.2 hj)) ?_ hρ
      ?_ fun w hw ↦ ?_
    · rw [hJe]
      exact L.contDiff.contMDiff.comp hJ₀
    · intro w
      rw [hJe, (L.hasFDerivAt.hasMFDerivAt.comp w
        ((hJ₀ w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      exact L.injective.comp (hJ₀d w)
    · rcases hmid w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨h', -⟩
      · refine injective_mfderiv_of_straight W W.isLocalDiffeomorph_inCollar hfs hs₀ hd₀
          (a := c₀) one_ne_zero ?_
        filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp
          continuous_snd)).mem_nhds (show halfLineCoord p.2 < δ by linarith)] with q hq
        show truncate N (f (W.inCollar q)) = _
        rw [hin q (le_of_lt hq), one_mul]
        rfl
      · refine injective_mfderiv_of_straight W W.isLocalDiffeomorph_outCollar hfs hs₁ hd₁
          (a := c₁) (σ := -1) (by norm_num) ?_
        filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp
          continuous_snd)).mem_nhds (show halfLineCoord p.2 < δ by linarith)] with q hq
        show truncate N (f (W.outCollar q)) = _
        rw [hout q (le_of_lt hq), sub_eq_add_neg, neg_one_mul]
        rfl
      · exact absurd hw h'
  · simp only [δ]
    linarith
  · rw [hι _ (hρin _ (by simp; linarith)), hin _ (by simp [hδ.le])]
    simp
  · rw [hι _ (hρout _ (by simp; linarith)), hout _ (by simp [hδ.le])]
    simp
  · rw [htime]
    rcases hmid w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨-, hl, hu⟩
    · rw [hin p (by linarith)]
      have := halfLineCoord_nonneg p.2
      simp only [mem_Icc, δ] at hp ⊢
      constructor <;> linarith
    · rw [hout p (by linarith)]
      have := halfLineCoord_nonneg p.2
      simp only [mem_Icc, δ] at hp ⊢
      constructor <;> linarith
    · constructor <;> linarith
  · have h : halfLineCoord (halfLineMk (t - c₀)) = t - c₀ := by
      simp [ht.1]
    refine ⟨W.inCollar (x, halfLineMk (t - c₀)), ?_⟩
    rw [hι _ (hρin _ (by rw [h]; linarith [ht.2])), hin _ (by rw [h]; linarith [ht.2]), h]
    simp
  · have h : halfLineCoord (halfLineMk (c₁ - t)) = c₁ - t := by
      simp [ht.2]
    refine ⟨W.outCollar (y, halfLineMk (c₁ - t)), ?_⟩
    rw [hι _ (hρout _ (by rw [h]; linarith [ht.1])), hout _ (by rw [h]; linarith [ht.1]), h]
    simp
  · rw [htime] at hw
    rcases hmid w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨-, hl, hu⟩
    · rw [hι _ (hρin p hp), hin p (by linarith)]
      exact mem_range_self _
    · rw [hout p (by linarith)] at hw
      simp only [δ] at hp hw
      linarith
    · linarith
  · rw [htime] at hw
    rcases hmid w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨-, hl, hu⟩
    · rw [hin p (by linarith)] at hw
      simp only [δ] at hp hw
      linarith
    · rw [hι _ (hρout p hp), hout p (by linarith)]
      exact mem_range_self _
    · linarith
  · rw [hι _ (hρin p hp.le), hin p (by linarith)]
  · rw [hι _ (hρout p hp.le), hout p (by linarith)]

variable {W}

/-- A map which along a collar continues smoothly across the boundary is an immersion at the
zero section where its differential is injective. -/
theorem isImmersionAtOfComplement_zeroSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : W.carrier → V} {Z : ClosedManifold d}
    {c : Z.Collar → W.carrier} (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    {x : Z.carrier} (hd : Injective (mfderiv (collarModel d) 𝓘(ℝ, V) g (c (x, 0))))
    {G : Z.carrier × ℝ → V} (hG : ContMDiff ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ G)
    (hext : g ∘ c =ᶠ[𝓝 (x, 0)] fun q ↦ G (q.1, halfLineCoord q.2)) :
    _root_.Manifold.IsImmersionAtOfComplement (Fin (finrank ℝ V -
      finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))) → ℝ)
      (collarModel d) 𝓘(ℝ, V) ∞ g (c (x, 0)) := by
  obtain ⟨Φ, hΦ, hcΦ⟩ := hc (x, 0)
  let ψ := chartAt (EuclideanSpace ℝ (Fin d)) x
  let χ := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) ((x, 0) : Z.Collar)
  let C := Φ.symm.toOpenPartialHomeomorph.trans χ
  have hw : Φ (x, 0) = c (x, 0) := (hcΦ hΦ).symm
  have hsymm : Φ.symm (c (x, 0)) = (x, 0) := hw ▸ Φ.left_inv hΦ
  have hwC : c (x, 0) ∈ C.source := by
    refine ⟨hw ▸ Φ.map_source hΦ, ?_⟩
    show Φ.symm (c (x, 0)) ∈ χ.source
    rw [hsymm]
    exact mem_chart_source _ _
  refine isImmersionAtOfComplement_of_extension hd (c := C) ?_ hwC (U := ψ.target ×ˢ univ)
    (ψ.open_target.prod isOpen_univ) ⟨?_, mem_univ _⟩ (G := fun u ↦ G (ψ.symm u.1, u.2 0)) ?_ ?_
  · exact C.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_chart (x := ((x, 0) : Z.Collar))).comp
        (Φ.contMDiffOn_invFun.mono inter_subset_left) fun y hy ↦ hy.2)
      (Φ.contMDiffOn_toFun.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun y hy ↦ hy.2)
  · show ((collarModel d) (χ (Φ.symm (c (x, 0))))).1 ∈ _
    rw [hsymm]
    exact ψ.map_source (mem_chart_source _ x)
  · refine (hG.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)).contDiffOn
    · exact contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn fun u hu ↦ hu.1
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
        contDiff_snd).contMDiff.contMDiffOn
  · have hcont : Tendsto (fun y ↦ Φ.symm y) (𝓝 (c (x, 0))) (𝓝 (x, 0)) := by
      have := (Φ.symm.toOpenPartialHomeomorph.continuousAt hwC.1).tendsto
      rwa [show Φ.symm.toOpenPartialHomeomorph (c (x, 0)) = (x, 0) from hsymm] at this
    filter_upwards [C.open_source.mem_nhds hwC, hcont.eventually hext] with y hy hty
    have hy' : c (Φ.symm y) = y := (hcΦ (Φ.map_target hy.1)).trans (Φ.right_inv hy.1)
    have hy2 : (Φ.symm y).1 ∈ ψ.source := (show Φ.symm y ∈ χ.source from hy.2).1
    rw [← hy']
    refine hty.trans ?_
    rw [hy']
    exact congrArg (fun z ↦ G (z, halfLineCoord (Φ.symm y).2)) (ψ.left_inv hy2).symm

/-- An injective immersion of a bordism into `ℝ^R × ℝ` which along both collars continues smoothly
across the boundary is a smooth embedding. -/
theorem IsImmersedIn.isSmoothEmbedding {ι : W.carrier → (ℕ → ℝ) × ℝ} {R : ℕ}
    (hR : IsImmersedIn W R ι) (hι : Injective ι)
    (hin : ∀ x : M₀.carrier, ∃ G : M₀.carrier × ℝ → (Fin R → ℝ) × ℝ,
      ContMDiff ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G ∧
      ∀ᶠ q in 𝓝 (x, 0), truncate R (ι (W.inCollar q)) = G (q.1, halfLineCoord q.2))
    (hout : ∀ y : M₁.carrier, ∃ G : M₁.carrier × ℝ → (Fin R → ℝ) × ℝ,
      ContMDiff ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G ∧
      ∀ᶠ q in 𝓝 (y, 0), truncate R (ι (W.outCollar q)) = G (q.1, halfLineCoord q.2)) :
    _root_.Manifold.IsSmoothEmbedding (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      fun w ↦ ((fun j : Fin R ↦ (ι w).1 j), (ι w).2) := by
  have hinj : Injective (truncate R ∘ ι) := fun v w hvw ↦ by
    refine hι (Prod.ext (funext fun j ↦ ?_)
      (congrArg (fun q : (Fin R → ℝ) × ℝ ↦ q.2) hvw :))
    rcases lt_or_ge j R with hj | hj
    · exact congrFun (congrArg Prod.fst hvw) ⟨j, hj⟩
    · rw [hR.eq_zero v j hj, hR.eq_zero w j hj]
  refine ⟨_root_.Manifold.IsImmersionOfComplement.isImmersion
      (F := Fin (finrank ℝ ((Fin R → ℝ) × ℝ) -
        finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))) → ℝ) fun w ↦ ?_,
    (hR.contMDiff.continuous.isClosedEmbedding hinj).isEmbedding⟩
  rcases (collarModel d).isInteriorPoint_or_isBoundaryPoint w with hw | hw
  · exact isImmersionAtOfComplement_of_isInteriorPoint hR.contMDiff (hR.injective_mfderiv w) hw
  · have hw' : w ∈ (collarModel d).boundary W.carrier := hw
    rw [W.boundary_eq] at hw'
    rcases hw' with ⟨⟨x, t⟩, rfl : t = 0, rfl⟩ | ⟨⟨y, t⟩, rfl : t = 0, rfl⟩
    · obtain ⟨G, hG, hext⟩ := hin x
      exact isImmersionAtOfComplement_zeroSection W.isLocalDiffeomorph_inCollar
        (hR.injective_mfderiv _) hG hext
    · obtain ⟨G, hG, hext⟩ := hout y
      exact isImmersionAtOfComplement_zeroSection W.isLocalDiffeomorph_outCollar
        (hR.injective_mfderiv _) hG hext

/-- A straight embedding is a smooth embedding, the boundary included. -/
theorem IsStraight.exists_isSmoothEmbedding {e₀ : M₀.carrier → ℕ → ℝ} {e₁ : M₁.carrier → ℕ → ℝ}
    {c₀ c₁ η : ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ} (h : IsStraight W e₀ e₁ c₀ c₁ η ι) :
    ∃ R : ℕ, (∀ w j, R ≤ j → (ι w).1 j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
        fun w ↦ ((fun j : Fin R ↦ (ι w).1 j), (ι w).2) := by
  obtain ⟨R, hR⟩ := h.exists_immersed
  have key : ∀ {Z : ClosedManifold d} {c : Z.Collar → W.carrier} {e : Z.carrier → ℕ → ℝ}
      {a σ : ℝ}, IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c →
      (∀ p : Z.Collar, halfLineCoord p.2 < η → ι (c p) = (e p.1, a + σ * halfLineCoord p.2)) →
      ∀ x, ∃ G : Z.carrier × ℝ → (Fin R → ℝ) × ℝ,
        ContMDiff ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G ∧
        ∀ᶠ q in 𝓝 (x, 0), truncate R (ι (c q)) = G (q.1, halfLineCoord q.2) := by
    intro Z c e a σ hc hform x
    have hμ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun y (j : Fin R) ↦ e y j := by
      refine ((contMDiff_prod_module_iff _).1 ((hR.contMDiff.comp hc.contMDiff).comp
        (contMDiff_id.prodMk (contMDiff_const (c := (0 : EuclideanHalfSpace 1)))))).1.congr
        fun y ↦ funext fun j ↦ ?_
      simp [truncate, hform (y, 0) (by simpa using h.pos)]
    refine ⟨fun q ↦ (fun j : Fin R ↦ e q.1 j, a + σ * q.2), (hμ.comp contMDiff_fst).prodMk_space
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd), ?_⟩
    filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp
      continuous_snd)).mem_nhds (show halfLineCoord ((x, 0) : Z.Collar).2 < η by
        simpa using h.pos)] with q hq
    rw [hform q hq]
    rfl
  exact ⟨R, hR.eq_zero, hR.isSmoothEmbedding h.injective
    (key W.isLocalDiffeomorph_inCollar (a := c₀) (σ := 1)
      fun p hp ↦ by rw [h.straight_in p hp, one_mul])
    (key W.isLocalDiffeomorph_outCollar (a := c₁) (σ := -1)
      fun p hp ↦ by rw [h.straight_out p hp, neg_one_mul, sub_eq_add_neg])⟩

end Canon.Bordism
