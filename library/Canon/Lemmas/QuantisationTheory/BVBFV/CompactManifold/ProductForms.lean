/-
Forms on the product of the compactified configuration spaces of two parts of a manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.ProductSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Transition
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ProductSmooth

/-!
# Forms on the product of two compactified configuration spaces

Let a closed manifold be the disjoint union of two open parts.  The forms on pairs of configurations
in the two parts that are called smooth on the product are the restrictions of the smooth forms on
the product of the two compactified configuration spaces, a manifold with corners.

## Main results

* `QuantisationTheory.BVBFV.isSmoothOnProduct_iff_exists_compactified`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV TopologicalSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m k m₁ m₂ q : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
  {e : EuclideanEmbedding n N} {U V : Opens N}

namespace CompactifiedConfigurations

/-- The derivative of the inclusion at distinct points. -/
theorem hasMFDerivAt_val {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) z
      ((blowupTangent e.toFun (points z)).comp (pointsDeriv z)) :=
  (mfderiv_val hz).subst (motive := fun T => HasMFDerivAt
    (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) z T)
    ((contMDiff_val z).mdifferentiableAt (by simp)).hasMFDerivAt

/-- **Some points of a configuration** that lie in an open and closed part depend smoothly, as a
compactified configuration in that part, on the compactified configuration. -/
theorem exists_forget [CompactSpace U] {σ : Fin k → Fin m} (hσ : Injective σ)
    (c : CompactifiedConfigurations (e.restrict U) k) :
    ∃ F : CompactifiedConfigurations e m → CompactifiedConfigurations (e.restrict U) k,
      ContMDiff (modelWithCornersEuclideanQuadrant (m * n))
        (modelWithCornersEuclideanQuadrant (k * n)) ∞ F ∧
          ∀ z, (∀ i, points z (σ i) ∈ U) → ∀ i, (points (F z) i).1 = points z (σ i) := by
  have hU : IsClopen (U : Set N) := ⟨(isCompact_iff_compactSpace.2 ‹_›).isClosed, U.isOpen⟩
  let W : Set (CompactifiedConfigurations e m) := {z | ∀ i, points z (σ i) ∈ U}
  have hW : IsClopen W := by
    rw [show W = ⋂ i, (fun z => points z (σ i)) ⁻¹' U from by ext; simp [W]]
    exact isClopen_iInter_of_finite fun i => hU.preimage (contMDiff_points (σ i)).continuous
  have hf : ContMDiff (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim k) ∞
      fun z : CompactifiedConfigurations e m => forgetPoints σ z.1 :=
    (forgetPoints (D := e.dim) σ).contMDiff.comp contMDiff_val
  have hF (z : CompactifiedConfigurations e m) : ∃ w : CompactifiedConfigurations (e.restrict U) k,
      (z ∈ W → w.1 = forgetPoints σ z.1) ∧ (z ∉ W → w = c) := by
    by_cases h : z ∈ W
    · have hz : forgetPoints σ z.1 ∈ compactified (e.restrict U).toFun k :=
        map_mem_closure (f := fun z : CompactifiedConfigurations e m => forgetPoints σ z.1)
          hf.continuous (dense_setOf_injective_points.open_subset_closure_inter hW.2 h)
          fun y ⟨hyW, hy⟩ => ⟨fun i => ⟨points y (σ i), hyW i⟩,
            fun i j h => hσ (hy (congrArg Subtype.val h)),
            (forgetPoints_blowupMap hσ _).symm.trans (congrArg _ (blowupMap_points hy))⟩
      exact ⟨⟨_, hz⟩, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨c, fun h' => absurd h' h, fun _ => rfl⟩
  choose F hF hFc using hF
  refine ⟨F, contMDiff_of_val fun z => ?_, fun z hz i => e.isEmbedding.injective ?_⟩
  · by_cases h : z ∈ W
    · exact (hf z).congr_of_eventuallyEq (mem_of_superset (hW.2.mem_nhds h) hF)
    · exact (contMDiffAt_const (c := c.1)).congr_of_eventuallyEq
        (mem_of_superset (hW.compl.2.mem_nhds h) fun z hz => congrArg Subtype.val (hFc z hz))
  · exact (toFun_points (F z) i).trans ((congrArg (fun w : BlowupSpace e.dim k => w.1 i)
      (hF z hz)).trans (toFun_points z (σ i)).symm)

/-- The derivative of some points of a configuration that lie in a part. -/
theorem pointsDeriv_mfderiv [CompactSpace U] {σ : Fin k → Fin m}
    {F : CompactifiedConfigurations e m → CompactifiedConfigurations (e.restrict U) k}
    (hF : ContMDiff (modelWithCornersEuclideanQuadrant (m * n))
      (modelWithCornersEuclideanQuadrant (k * n)) ∞ F) {z : CompactifiedConfigurations e m}
    (h : ∀ᶠ z in 𝓝 z, ∀ i, (points (F z) i).1 = points z (σ i))
    (v : EuclideanSpace ℝ (Fin (m * n))) :
    pointsDeriv (F z) (mfderiv (modelWithCornersEuclideanQuadrant (m * n))
      (modelWithCornersEuclideanQuadrant (k * n)) F z v) = pointsDeriv z v ∘ σ := by
  funext i
  have h1 := (hasMFDerivAt_val_points (F z) i).comp z (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((contMDiff_points (e := e) (σ i)).mdifferentiableAt (x := z)
    (by simp)).hasMFDerivAt.congr_of_eventuallyEq (h.mono fun z hz => hz i)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

end CompactifiedConfigurations

open CompactifiedConfigurations

omit [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] in
/-- The derivative of the blow-up of a configuration in a part. -/
theorem blowupTangent_val {D : ℕ} {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (y : Fin m → U) :
    blowupTangent (n := n) (fun x : U => ε x) y = blowupTangent ε fun i => (y i).1 := by
  have h (x : U) : (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (fun x : U => ε x) x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)) =
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x := by
    have h := HasMFDerivAt.comp x ((hε.mdifferentiableAt (by simp)).hasMFDerivAt (x := (x : N)))
      ((contMDiff_subtype_val (I := 𝓡 n) (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h.mfderiv
  exact congrArg (fun T : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) =>
    (fderiv ℝ blowupMap fun i => ε (y i)).comp
      (ContinuousLinearMap.pi fun i => (T i).comp (ContinuousLinearMap.proj i)))
    (funext fun i => h (y i))

/-- **The smooth forms on the product** of the compactified configuration spaces of two parts of a
closed manifold are the restrictions of the smooth forms on the product of the two manifolds with
corners. -/
theorem isSmoothOnProduct_iff_exists_compactified (e : EuclideanEmbedding n N)
    (hUV : (V : Set N) = (U : Set N)ᶜ) [CompactSpace U] [CompactSpace V]
    {L : (Fin m₁ → N) → (Fin m₂ → N) →
      (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin q]→L[ℝ] ℝ} :
    IsSmoothOnProduct (U : Set N) L ↔
      ∃ θ : (p : CompactifiedConfigurations (e.restrict U) m₁ ×
          CompactifiedConfigurations (e.restrict V) m₂) →
          TangentSpace ((modelWithCornersEuclideanQuadrant (m₁ * n)).prod
            (modelWithCornersEuclideanQuadrant (m₂ * n))) p [⋀^Fin q]→L[ℝ] ℝ,
        Manifold.IsSmoothForm ((modelWithCornersEuclideanQuadrant (m₁ * n)).prod
          (modelWithCornersEuclideanQuadrant (m₂ * n))) θ ∧
          ∀ p, Injective (points p.1) → Injective (points p.2) → ∀ v,
            θ p v = L (fun i => (points p.1 i).1) (fun i => (points p.2 i).1) fun j =>
              (pointsDeriv p.1 (v j).1, pointsDeriv p.2 (v j).2) := by
  set I₁ := modelWithCornersEuclideanQuadrant (m₁ * n)
  set I₂ := modelWithCornersEuclideanQuadrant (m₂ * n)
  constructor
  · intro hL
    obtain ⟨Θ, hΘ, hv⟩ := hL e.dim e.toFun e.contMDiff e.isEmbedding e.injective_mfderiv
    have hG : ContMDiff (I₁.prod I₂)
        𝓘(ℝ, BlowupSpace (e.restrict U).dim m₁ × BlowupSpace (e.restrict V).dim m₂) ∞
        fun p : CompactifiedConfigurations (e.restrict U) m₁ ×
          CompactifiedConfigurations (e.restrict V) m₂ => (p.1.1, p.2.1) :=
      (contMDiff_val.comp contMDiff_fst).prodMk_space (contMDiff_val.comp contMDiff_snd)
    refine ⟨_, ((Manifold.isSmoothForm_self_iff Θ).2 hΘ).pullback hG, fun p h1 h2 v => ?_⟩
    have hp1 := (hasMFDerivAt_val h1).comp p (hasMFDerivAt_fst (I := I₁) (I' := I₂) p)
    have hp2 := (hasMFDerivAt_val h2).comp p (hasMFDerivAt_snd (I := I₁) (I' := I₂) p)
    have hp : HasMFDerivAt (I₁.prod I₂)
        𝓘(ℝ, BlowupSpace (e.restrict U).dim m₁ × BlowupSpace (e.restrict V).dim m₂)
        (fun p : CompactifiedConfigurations (e.restrict U) m₁ ×
          CompactifiedConfigurations (e.restrict V) m₂ => (p.1.1, p.2.1)) p _ :=
      ⟨hp1.1.prodMk hp2.1, hp1.2.prodMk hp2.2⟩
    refine (DFunLike.congr (congrArg Θ (Prod.ext (blowupMap_points h1).symm
      (blowupMap_points h2).symm)) (funext fun j => ?_)).trans
        (DFunLike.congr_fun (hv (fun i => (points p.1 i).1) (Subtype.val_injective.comp h1)
          (fun i => (points p.1 i).2) (fun i => (points p.2 i).1)
            (Subtype.val_injective.comp h2) fun i => hUV.subset (points p.2 i).2) _).symm
    refine (DFunLike.congr_fun hp.mfderiv (v j)).trans ?_
    rw [← blowupTangent_val e.contMDiff, ← blowupTangent_val e.contMDiff]
    rfl
  · rintro ⟨θ, hθ, hθL⟩
    have hU : IsClopen (U : Set N) := ⟨(isCompact_iff_compactSpace.2 ‹_›).isClosed, U.isOpen⟩
    rcases isEmpty_or_nonempty (CompactifiedConfigurations (e.restrict U) m₁ ×
      CompactifiedConfigurations (e.restrict V) m₂) with hE | ⟨⟨c₁, c₂⟩⟩
    · refine fun D ε _ _ _ => ⟨0, contDiff_const (c := 0), fun y hy hyU z hz hzU => ?_⟩
      obtain ⟨c₁, -⟩ := existsUnique_points_eq (e := e.restrict U)
        (y := fun i => (⟨y i, hyU i⟩ : U)) fun i j h => hy (congrArg Subtype.val h)
      obtain ⟨c₂, -⟩ := existsUnique_points_eq (e := e.restrict V)
        (y := fun i => (⟨z i, hUV.superset (hzU i)⟩ : V)) fun i j h => hz (congrArg Subtype.val h)
      exact (hE.false (c₁, c₂)).elim
    refine (isSmoothOnProduct_iff hU).2
      ((isSmoothOnCompactification_iff_exists_compactified e).2 ?_)
    obtain ⟨F₁, h₁, hF₁⟩ := exists_forget (e := e) (Fin.castAdd_injective m₁ m₂) c₁
    obtain ⟨F₂, h₂, hF₂⟩ := exists_forget (e := e) (Fin.natAdd_injective m₂ m₁) c₂
    obtain ⟨φ, hφ, hφv⟩ := exists_contDiff_eq_indicator hU e.contMDiff.continuous
      e.isEmbedding.injective fun i : Fin (m₁ + m₂) => (i : ℕ) < m₁
    refine ⟨_, (hθ.pullback (h₁.prodMk h₂)).fun_smul (hφ.contMDiff.comp contMDiff_val),
      fun z hz v => ?_⟩
    by_cases ht : ∀ i, points z i ∈ (U : Set N) ↔ (i : ℕ) < m₁
    · have hp1 (i) : points z (Fin.castAdd m₂ i) ∈ U := (ht _).2 (by simp)
      have hp2 (i) : points z (Fin.natAdd m₁ i) ∈ V := hUV.superset (mt (ht _).1 (by simp))
      have hd1 := pointsDeriv_mfderiv h₁ (z := z) ((eventually_all.2 fun i => (contMDiff_points
        _).continuous.continuousAt.eventually (U.isOpen.mem_nhds (hp1 i))).mono hF₁)
      have hd2 := pointsDeriv_mfderiv h₂ (z := z) ((eventually_all.2 fun i => (contMDiff_points
        _).continuous.continuousAt.eventually (V.isOpen.mem_nhds (hp2 i))).mono hF₂)
      have hi1 : Injective (points (F₁ z)) := fun i j h => Fin.castAdd_injective m₁ m₂
        (hz ((hF₁ z hp1 i).symm.trans ((congrArg Subtype.val h).trans (hF₁ z hp1 j))))
      have hi2 : Injective (points (F₂ z)) := fun i j h => Fin.natAdd_injective m₂ m₁
        (hz ((hF₂ z hp2 i).symm.trans ((congrArg Subtype.val h).trans (hF₂ z hp2 j))))
      have hF := ((h₁ z).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
        ((h₂ z).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [joinedForm, if_pos ht]
      refine (congrArg (· * _) ((congrArg φ (blowupMap_points hz).symm).trans
        ((hφv (points z)).1 ht))).trans ((one_mul _).trans ((hθL (F₁ z, F₂ z) hi1 hi2 _).trans
          (DFunLike.congr (congrArg₂ L (funext (hF₁ z hp1)) (funext (hF₂ z hp2)))
            (funext fun j => ?_))))
      exact (congrArg ((pointsDeriv (F₁ z)).prodMap (pointsDeriv (F₂ z)))
        (DFunLike.congr_fun hF.mfderiv (v j))).trans (Prod.ext (hd1 (v j)) (hd2 (v j)))
    · rw [joinedForm, if_neg ht]
      exact mul_eq_zero_of_left ((congrArg φ (blowupMap_points hz).symm).trans
        ((hφv (points z)).2 ht)) _

end QuantisationTheory.BVBFV

end
