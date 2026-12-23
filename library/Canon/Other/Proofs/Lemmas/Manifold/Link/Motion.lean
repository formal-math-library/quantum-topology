import Canon.Other.Proofs.Lemmas.Manifold.Link.Move
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Motions of a manifold with boundary

A motion is a smooth family of diffeomorphisms from the identity that fixes a neighbourhood of
the boundary at every time. Motions are run backwards and composed, they move links by isotopy
and carry positive embeddings to positive embeddings.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A motion: an invertible smooth family of maps from the identity, fixed near the boundary. -/
structure LinkMotion (J : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The maps at each time. -/
  toFun : ℝ → M → M
  /-- Their inverses. -/
  invFun : ℝ → M → M
  contMDiff_toFun : ContMDiff (𝓘(ℝ).prod J) J ∞ fun p : ℝ × M => toFun p.1 p.2
  contMDiff_invFun : ContMDiff (𝓘(ℝ).prod J) J ∞ fun p : ℝ × M => invFun p.1 p.2
  left_inv : ∀ s x, invFun s (toFun s x) = x
  right_inv : ∀ s x, toFun s (invFun s x) = x
  zero : ∀ x, toFun 0 x = x
  boundary : ∀ s x, J.IsBoundaryPoint x → toFun s =ᶠ[𝓝 x] id

namespace LinkMotion

variable {J : ModelWithCorners ℝ E H}

variable (J M) in
/-- The motion that does not move. -/
protected def refl : LinkMotion J M :=
  ⟨fun _ => id, fun _ => id, contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ _ => EventuallyEq.rfl⟩

omit [FiniteDimensional ℝ E] in
lemma contMDiff_toFun_apply (T : LinkMotion J M) (s : ℝ) : ContMDiff J J ∞ (T.toFun s) :=
  T.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] in
lemma contMDiff_invFun_apply (T : LinkMotion J M) (s : ℝ) : ContMDiff J J ∞ (T.invFun s) :=
  T.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] in
/-- The inverses are fixed near the boundary too. -/
lemma invFun_boundary (T : LinkMotion J M) (s : ℝ) {x : M} (hx : J.IsBoundaryPoint x) :
    T.invFun s =ᶠ[𝓝 x] id := by
  filter_upwards [T.boundary s x hx] with y hy
  conv_lhs => rw [show y = T.toFun s y from hy.symm]
  exact T.left_inv s y

/-- The motion run with the inverse maps. -/
protected def symm (T : LinkMotion J M) : LinkMotion J M :=
  ⟨T.invFun, T.toFun, T.contMDiff_invFun, T.contMDiff_toFun, T.right_inv, T.left_inv,
    fun x => by
      conv_lhs => rw [← T.zero x]
      exact T.left_inv 0 x,
    fun s _ hx => T.invFun_boundary s hx⟩

/-- Two motions at the same time. -/
protected def trans (T S : LinkMotion J M) : LinkMotion J M where
  toFun s x := S.toFun s (T.toFun s x)
  invFun s x := T.invFun s (S.invFun s x)
  contMDiff_toFun := S.contMDiff_toFun.comp (contMDiff_fst.prodMk T.contMDiff_toFun)
  contMDiff_invFun := T.contMDiff_invFun.comp (contMDiff_fst.prodMk S.contMDiff_invFun)
  left_inv s x := by rw [S.left_inv, T.left_inv]
  right_inv s x := by rw [T.right_inv, S.right_inv]
  zero x := by rw [T.zero, S.zero]
  boundary s x hx := by
    filter_upwards [T.boundary s x hx, S.boundary s x hx] with y hy hy'
    simp only [id] at hy hy' ⊢
    rw [hy, hy']

omit [FiniteDimensional ℝ E] in
lemma injective_mfderiv (T : LinkMotion J M) (s : ℝ) (x : M) :
    Injective (mfderiv J J (T.toFun s) x) := fun u v huv => by
  have hcomp : (mfderiv J J (T.invFun s) (T.toFun s x)).comp (mfderiv J J (T.toFun s) x) =
      ContinuousLinearMap.id ℝ _ :=
    (mfderiv_comp x ((T.contMDiff_invFun_apply s).mdifferentiableAt (by simp))
      ((T.contMDiff_toFun_apply s).mdifferentiableAt (by simp))).symm.trans
      (by rw [show T.invFun s ∘ T.toFun s = id from funext (T.left_inv s)]; exact mfderiv_id)
  exact ((DFunLike.congr_fun hcomp u).symm.trans
    (congrArg (mfderiv J J (T.invFun s) (T.toFun s x)) huv)).trans (DFunLike.congr_fun hcomp v)

variable [IsManifold J ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- At each time a motion is a move on the whole manifold. -/
lemma isMoveOn (T : LinkMotion J M) (s : ℝ) : IsMoveOn J univ (T.toFun s) where
  isOpen := isOpen_univ
  contMDiffOn := (T.contMDiff_toFun_apply s).contMDiffOn
  injOn := (LeftInverse.injective (T.left_inv s)).injOn
  injective_mfderiv x _ := T.injective_mfderiv s x
  interior x _ hx := by
    rw [J.isInteriorPoint_iff_not_isBoundaryPoint] at hx ⊢
    intro hb
    refine hx ?_
    rw [← T.left_inv s x, show T.invFun s (T.toFun s x) = T.toFun s x from
      (T.invFun_boundary s hb).self_of_nhds]
    exact hb
  boundary x _ hx := T.boundary s x hx

variable [T2Space M] {c a : ℕ}

/-- A motion moves a link to an isotopic one. -/
theorem isIsotopic_map (T : LinkMotion J M) (L : ProperLink J M c a) :
    L.IsIsotopic (L.map (T.isMoveOn 1) (subset_univ _)) :=
  .trans _ _ _ (ProperLink.isIsotopic_of_eqOn (L' := L.map (T.isMoveOn 0) (subset_univ _))
      (fun _ _ => (T.zero _).symm) fun _ _ _ => (T.zero _).symm)
    (ProperLink.isIsotopic_map_family (fun s => T.isMoveOn s) (subset_univ _)
      T.contMDiff_toFun.contMDiffOn)

end LinkMotion

/-- A motion carries positive embeddings of space to positive embeddings. -/
theorem Skein.IsPositiveEmbedding.comp_motion {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsPositiveEmbedding o φ) (T : LinkMotion I M) (s : ℝ) :
    Skein.IsPositiveEmbedding o (T.toFun s ∘ φ) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    ((T.contMDiff_toFun_apply s).comp hφ.2.1)
    ((LeftInverse.injective (T.left_inv s)).comp hφ.1.injective)
    (IsOrientationPreserving.comp ?_ hφ.isOrientationPreserving
      ((T.contMDiff_toFun_apply s).mdifferentiable (by simp))
      (hφ.2.1.mdifferentiable (by simp)))
  intro x
  have key := preservesOrientation_family (x := x) (f := fun z : ℝ × M => T.toFun (s * z.1) z.2)
    (fun t => ((T.contMDiff_toFun.comp
      ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))).of_le (by simp)).contMDiffAt) (fun t => ⟨T.injective_mfderiv (s * t) x,
      LinearMap.surjective_of_injective
        (f := (show E →L[ℝ] E from mfderiv I I (T.toFun (s * t)) x).toLinearMap)
        (T.injective_mfderiv (s * t) x)⟩) (o.orient x) o ?_
  · simp only [mul_one] at key
    exact key
  · simp only [mul_zero]
    rw [show (fun v => T.toFun 0 v) = id from funext T.zero, T.zero]
    exact isOrientationPreserving_id o x

end Canon
