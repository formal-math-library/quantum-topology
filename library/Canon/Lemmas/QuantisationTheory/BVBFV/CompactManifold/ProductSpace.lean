/-
Products of compactified configuration spaces of parts of a closed manifold.
-/
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Orientation
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Parts

/-!
# Products of compactified configuration spaces

For two disjoint compact open parts of a manifold, the product of their compactified configuration
spaces is a manifold with corners.  Its interior consists of the configurations of distinct points
the first of which lie in the first part and the last in the second.

## Main definitions

* `QuantisationTheory.BVBFV.joinedPoints`: all the points of a pair of configurations.

## Main results

* `QuantisationTheory.BVBFV.isCompactification_prod`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set TopologicalSpace
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m m₁ m₂ : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

open CompactifiedConfigurations

section Frame

variable [CompactSpace N] [T2Space N] {e : EuclideanEmbedding n N}

/-- At distinct points the standard basis of the power of the manifold comes from a basis whose sign
is the product of the signs at the points. -/
theorem exists_basis_frameSign (oN : Manifold.Orientation (𝓡 n) N)
    {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m * n))))) ℝ
        (EuclideanSpace ℝ (Fin (m * n))),
      (∀ i, flatten n m (pointsDeriv z (b i)) = modelBasis (m * n) i) ∧
        Manifold.frameSign ((orientation oN).toFun z) b =
          ∏ i, oN.sign (modelBasis n).orientation (points z i) := by
  obtain ⟨b, hb, -⟩ := exists_basis hz
  have hi := (isInteriorPoint_iff z).2 hz
  obtain ⟨w, hw, hs⟩ := (isCompactification e oN).exists_frame z hi
  obtain rfl : w = fun i => b (Fin.cast (finrank_eq n m) i) := funext fun i =>
    ((isCompactification e oN).bijective hi).1
      ((hw i).trans ((configurationFrame_self_eq _ _ i).trans (hb i).symm))
  refine ⟨b, fun i => ?_, hs.trans (configurationSign_self oN _ _)⟩
  have h := congrArg (fun p => flatten n m p.2) (hb (Fin.cast (finrank_eq n m).symm i))
  exact h.trans (flatten_configurationBasis _)

end Frame

variable {U V : Opens N} [CompactSpace U] [CompactSpace V] [T2Space N] {e : EuclideanEmbedding n N}

/-- **The points** of a configuration in the one part and one in the other. -/
def joinedPoints (p : CompactifiedConfigurations (e.restrict U) m₁ ×
    CompactifiedConfigurations (e.restrict V) m₂) : Fin (m₁ + m₂) → N :=
  Fin.append (fun i => ((points p.1 i : U) : N)) fun i => ((points p.2 i : V) : N)

theorem contMDiff_joinedPoints (i : Fin (m₁ + m₂)) :
    ContMDiff ((modelWithCornersEuclideanQuadrant (m₁ * n)).prod
        (modelWithCornersEuclideanQuadrant (m₂ * n))) (𝓡 n) ∞
      fun p : CompactifiedConfigurations (e.restrict U) m₁ ×
        CompactifiedConfigurations (e.restrict V) m₂ => joinedPoints p i := by
  refine i.addCases (fun i => ?_) fun i => ?_
  · simp only [joinedPoints, Fin.append_left]
    exact contMDiff_subtype_val.comp ((contMDiff_points i).comp contMDiff_fst)
  · simp only [joinedPoints, Fin.append_right]
    exact contMDiff_subtype_val.comp ((contMDiff_points i).comp contMDiff_snd)

/-- The differential of a point of a configuration in a part. -/
theorem hasMFDerivAt_val_points (z : CompactifiedConfigurations (e.restrict U) m) (i : Fin m) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n)
      (fun z : CompactifiedConfigurations (e.restrict U) m => ((points z i : U) : N)) z
      (show EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        (ContinuousLinearMap.proj i).comp (pointsDeriv z)) := by
  have h := HasMFDerivAt.comp z (((contMDiff_subtype_val (I := 𝓡 n) (n := ∞) (U := U)
    (points z i)).mdifferentiableAt (by simp)).hasMFDerivAt)
    (((contMDiff_points i z).mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact h

/-- The differential of the points is that of the two parts. -/
theorem configurationDeriv_joinedPoints (p : CompactifiedConfigurations (e.restrict U) m₁ ×
    CompactifiedConfigurations (e.restrict V) m₂)
    (u : EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) :
    (configurationDeriv (n := n) ((modelWithCornersEuclideanQuadrant (m₁ * n)).prod
      (modelWithCornersEuclideanQuadrant (m₂ * n))) (fun _ => (Fin.elim0 : Fin 0 → Empty))
        joinedPoints p u).2 = Fin.append (pointsDeriv p.1 u.1) (pointsDeriv p.2 u.2) := by
  funext i
  refine i.addCases (fun i => ?_) fun i => ?_
  · have h := HasMFDerivAt.comp p (hasMFDerivAt_val_points p.1 i) (hasMFDerivAt_fst
      (I := modelWithCornersEuclideanQuadrant (m₁ * n))
      (I' := modelWithCornersEuclideanQuadrant (m₂ * n)) p)
    rw [Fin.append_left]
    exact DFunLike.congr_fun (h.congr_of_eventuallyEq (.of_forall fun p =>
      Fin.append_left _ _ i)).mfderiv u
  · have h := HasMFDerivAt.comp p (hasMFDerivAt_val_points p.2 i) (hasMFDerivAt_snd
      (I := modelWithCornersEuclideanQuadrant (m₁ * n))
      (I' := modelWithCornersEuclideanQuadrant (m₂ * n)) p)
    rw [Fin.append_right]
    exact DFunLike.congr_fun (h.congr_of_eventuallyEq (.of_forall fun p =>
      Fin.append_right _ _ i)).mfderiv u

/-- The dimension of the product. -/
theorem finrank_prod_eq (n m₁ m₂ : ℕ) : 0 * (n + 1) + (m₁ + m₂) * n =
    finrank ℝ (EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, zero_mul, zero_add,
    add_mul]

/-- The components of vectors at the points of two configurations. -/
theorem flatten_append (v₁ : PowerVector n m₁) (v₂ : PowerVector n m₂)
    (l : Fin (m₁ * n) ⊕ Fin (m₂ * n)) : flatten n (m₁ + m₂) (Fin.append v₁ v₂)
      (Fin.cast (add_mul m₁ m₂ n).symm (finSumFinEquiv l)) =
        Sum.elim (flatten n m₁ v₁) (flatten n m₂ v₂) l := by
  rcases l with l | l
  · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective l
    have h : Fin.cast (add_mul m₁ m₂ n).symm (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, a)))) =
        finProdFinEquiv (Fin.castAdd m₂ i, a) := by
      ext
      simp
    rw [h, flatten_apply, Fin.append_left, Sum.elim_inl, flatten_apply]
  · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective l
    have h : Fin.cast (add_mul m₁ m₂ n).symm (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, a)))) =
        finProdFinEquiv (Fin.natAdd m₁ i, a) := by
      ext
      simp
      ring
    rw [h, flatten_apply, Fin.append_right, Sum.elim_inr, flatten_apply]

/-- The vectors at the points of two configurations that belong to the standard bases of the two
powers of the manifold are the standard basis of the whole power. -/
theorem flatten_append_basis
    (b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m₁ * n))))) ℝ
      (EuclideanSpace ℝ (Fin (m₁ * n))))
    (b₂ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m₂ * n))))) ℝ
      (EuclideanSpace ℝ (Fin (m₂ * n))))
    {L₁ : EuclideanSpace ℝ (Fin (m₁ * n)) →L[ℝ] PowerVector n m₁}
    {L₂ : EuclideanSpace ℝ (Fin (m₂ * n)) →L[ℝ] PowerVector n m₂}
    (h₁ : ∀ i, flatten n m₁ (L₁ (b₁ i)) = modelBasis (m₁ * n) i)
    (h₂ : ∀ i, flatten n m₂ (L₂ (b₂ i)) = modelBasis (m₂ * n) i)
    (i : Fin (0 * (n + 1) + (m₁ + m₂) * n)) :
    (fun u : EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n)) =>
      flatten n (m₁ + m₂) (Fin.append (L₁ u.1) (L₂ u.2)))
        (((b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _))
          (Fin.cast (finrank_prod_eq n m₁ m₂) i)) =
      modelBasis ((m₁ + m₂) * n) (Fin.cast (finrank_eq n (m₁ + m₂)) i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = Fin.cast (finrank_prod_eq n m₁ m₂).symm
      (_root_.Orientation.finSumFinrankEquiv ℝ _ _ k) :=
    ⟨(_root_.Orientation.finSumFinrankEquiv ℝ _ _).symm (Fin.cast (finrank_prod_eq n m₁ m₂) i), by
      simp⟩
  refine PiLp.ext fun l => ?_
  obtain ⟨l, rfl⟩ : ∃ l', l = Fin.cast (add_mul m₁ m₂ n).symm (finSumFinEquiv l') :=
    ⟨finSumFinEquiv.symm (Fin.cast (add_mul m₁ m₂ n) l), by simp⟩
  simp only [Fin.cast_cast, Fin.cast_eq_self, Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [flatten_append, modelBasis_apply]
  rcases k with k | k <;> rcases l with l | l
  · simp [h₁, modelBasis_apply, Pi.single_apply, Fin.ext_iff,
      _root_.Orientation.finSumFinrankEquiv]
  · have hk := k.2.trans_eq finrank_euclideanSpace_fin
    simp [Fin.ext_iff, _root_.Orientation.finSumFinrankEquiv]
    omega
  · have hl := l.2
    simp [Fin.ext_iff, _root_.Orientation.finSumFinrankEquiv]
    omega
  · simp [h₂, modelBasis_apply, Pi.single_apply, Fin.ext_iff,
      _root_.Orientation.finSumFinrankEquiv]

/-- **The product of the compactified configuration spaces** of two disjoint parts is a compactified
space of the configurations whose first points lie in the first part and whose last points lie in
the second. -/
theorem isCompactification_prod (e : EuclideanEmbedding n N) (hUV : Disjoint (U : Set N) V)
    (oN : Manifold.Orientation (𝓡 n) N) (m₁ m₂ : ℕ) :
    IsCompactification (finrank_prod_eq n m₁ m₂) (emptyOrientation n) oN
      {y : Fin (m₁ + m₂) → N | (∀ i, y (Fin.castAdd m₂ i) ∈ U) ∧ ∀ i, y (Fin.natAdd m₁ i) ∈ V}
      ((orientation (e := e.restrict U) (oN.restrictOpens U)).prod
        (orientation (e := e.restrict V) (oN.restrictOpens V)))
      (fun _ => Fin.elim0) joinedPoints := by
  refine ⟨?_, fun v => v.elim0, contMDiff_joinedPoints, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => U.isOpen.preimage (continuous_apply _)).inter
      (isOpen_iInter_of_finite fun i => V.isOpen.preimage (continuous_apply _))
  · intro p hp
    rw [ModelWithCorners.interior_prod] at hp
    have h1 := (isInteriorPoint_iff p.1).1 hp.1
    have h2 := (isInteriorPoint_iff p.2).1 hp.2
    refine ⟨⟨fun v => v.elim0, Fin.append_injective_iff.2 ⟨Subtype.val_injective.comp h1,
      Subtype.val_injective.comp h2, fun i j h => ?_⟩, fun v => v.elim0⟩, fun i => ?_, fun i => ?_⟩
    · exact hUV.ne_of_mem (points p.1 i).2 (points p.2 j).2 h
    · simp [joinedPoints]
    · simp [joinedPoints]
  · intro p hp p' hp' h
    rw [ModelWithCorners.interior_prod] at hp'
    have h' : joinedPoints p = joinedPoints p' := congrArg Prod.snd h
    refine Prod.ext ((existsUnique_points_eq ((isInteriorPoint_iff p'.1).1 hp'.1)).unique
      (funext fun i => Subtype.ext ?_) rfl) ((existsUnique_points_eq
        ((isInteriorPoint_iff p'.2).1 hp'.2)).unique (funext fun i => Subtype.ext ?_) rfl)
    · simpa [joinedPoints] using congrFun h' (Fin.castAdd m₂ i)
    · simpa [joinedPoints] using congrFun h' (Fin.natAdd m₁ i)
  · rintro ⟨x, y⟩ ⟨⟨-, hy, -⟩, hyU, hyV⟩
    obtain ⟨z₁, h₁, -⟩ := existsUnique_points_eq (e := e.restrict U) (y := fun i : Fin m₁ =>
      (⟨y (Fin.castAdd m₂ i), hyU i⟩ : U)) fun i j h => by
        simpa using hy (congrArg Subtype.val h)
    obtain ⟨z₂, h₂, -⟩ := existsUnique_points_eq (e := e.restrict V) (y := fun i : Fin m₂ =>
      (⟨y (Fin.natAdd m₁ i), hyV i⟩ : V)) fun i j h => by
        simpa using hy (congrArg Subtype.val h)
    refine ⟨(z₁, z₂), ?_, Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)⟩
    · rw [ModelWithCorners.interior_prod]
      refine ⟨(isInteriorPoint_iff z₁).2 ?_, (isInteriorPoint_iff z₂).2 ?_⟩
      · exact h₁ ▸ fun i j h => by simpa using hy (congrArg Subtype.val h)
      · exact h₂ ▸ fun i j h => by simpa using hy (congrArg Subtype.val h)
    · refine i.addCases (fun i => ?_) fun i => ?_
      · simp [joinedPoints, h₁]
      · simp [joinedPoints, h₂]
  · intro p hp
    rw [ModelWithCorners.interior_prod] at hp
    obtain ⟨b₁, hb₁, hs₁⟩ := exists_basis_frameSign (oN.restrictOpens U)
      ((isInteriorPoint_iff p.1).1 hp.1)
    obtain ⟨b₂, hb₂, hs₂⟩ := exists_basis_frameSign (oN.restrictOpens V)
      ((isInteriorPoint_iff p.2).1 hp.2)
    refine ⟨fun i => ((b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _))
      (Fin.cast (finrank_prod_eq n m₁ m₂) i), fun i => ?_, ?_⟩
    · refine (Prod.ext (Subsingleton.elim _ _) ((flatten n (m₁ + m₂)).injective ?_)).trans
        (configurationFrame_self_eq _ _ i).symm
      rw [configurationDeriv_joinedPoints, flatten_configurationBasis]
      exact flatten_append_basis b₁ b₂ hb₁ hb₂ i
    · refine ((Manifold.frameSign_prod _ _ b₁ b₂).trans (congrArg₂ (· * ·) hs₁ hs₂)).trans ?_
      rw [configurationSign_self, Fin.prod_univ_add]
      simp only [joinedPoints, Fin.append_left, Fin.append_right]
      rfl

end QuantisationTheory.BVBFV

end
