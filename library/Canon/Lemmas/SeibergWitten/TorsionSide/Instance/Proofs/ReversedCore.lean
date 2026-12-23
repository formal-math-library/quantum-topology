/-
Reversing the core of one solid torus changes the parity.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ParityExcision
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityReversed
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SphereCoreModel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SphereReflection

/-!
# The reversed core

Let two fields without zeros on a closed piece agree off a tube, and in it be minus the radial
field plus, and minus, a cut-off field turning the core.  Excision carries them to the sphere,
where a reflection which reverses the orientation carries the one to the other.  As the kernel on
forms and functions of the sphere is a line, their parities are opposite.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_eq_neg_of_reversedCore`: the parities.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Metric

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {g : ℂ → ℝ} {r R : ℝ}

/-- On the sphere, with either orientation, the two fields have opposite parities. -/
private theorem closedParity_field_neg (hg : ContDiff ℝ ∞ g) (hg0 : g 0 ≠ 0)
    (hs : ∀ w, r < ‖w‖ → g w = 0) (o : Manifold.Orientation (𝓡 3) Unknot.S3)
    (ho : o = Manifold.sphereOrientation 3 ∨ o = -Manifold.sphereOrientation 3) :
    (closedPiece o).closedParity (SphereCore.field g R (-1)) =
      -(closedPiece o).closedParity (SphereCore.field g R 1) := by
  have : CompactSpace (closedPiece o).carrier := inferInstanceAs (CompactSpace Unknot.S3)
  have : SimplyConnectedSpace (closedPiece o).carrier := simplyConnectedSpace_sphereThree
  obtain ⟨e, he, hpos⟩ := (closedPiece o).exists_positiveFrame
  have hΦ : o.Preserves (-o) sphereReflection := by
    rcases ho with rfl | rfl
    · exact preserves_neg_sphereReflection
    · exact Manifold.Orientation.preserves_neg_neg_iff.2 preserves_neg_sphereReflection
  have h := closedParity_pushField_reversing (Y := closedPiece o) (Y' := closedPiece o) he hpos
    sphereReflection hΦ (SphereCore.contMDiff_field (R := R) hg hs 1)
    (SphereCore.field_ne_zero hg hs hg0 one_ne_zero)
  have hpush := SphereCore.pushField_field (R := R) hg hs 1 sphereReflection coe_sphereReflection
  exact (congrArg (closedPiece o).closedParity hpush.symm).trans h

/-- If `G ∘ T = S` and two fields are the images of one vector under `T` and under `S`, then `G`
carries the one to the other. -/
private theorem mfderiv_apply_eq_of_comp_eq {𝕜 E₀ H₀ P E H M E' H' N : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners 𝕜 E₀ H₀} [TopologicalSpace P] [ChartedSpace H₀ P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {T : P → M} {G : M → N} {S : P → N} (hS : G ∘ T = S) {q : P}
    (hG : MDifferentiableAt I I' G (T q)) (hT : MDifferentiableAt I₀ I T q)
    {X : ∀ x, TangentSpace I x} {F : ∀ y, TangentSpace I' y} {v : TangentSpace I₀ q}
    (hX : X (T q) = mfderiv I₀ I T q v) (hF : F (S q) = mfderiv I₀ I' S q v) :
    mfderiv I I' G (T q) (X (T q)) = F (G (T q)) := by
  subst hS
  rw [hX]
  exact ((congrArg (fun L => L v) (mfderiv_comp q hG hT)).symm.trans hF.symm)

variable {Y : TorusManifold}

/-- A local diffeomorphism of a preconnected open set to the sphere is positive for one of its
two standard orientations. -/
private theorem exists_orientation_preservesAt {G : Y.carrier → Unknot.S3} {U : Set Y.carrier}
    (hU : IsPreconnected U) (hG : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) :
    ∃ o : Manifold.Orientation (𝓡 3) Unknot.S3,
      (o = Manifold.sphereOrientation 3 ∨ o = -Manifold.sphereOrientation 3) ∧
        ∀ x ∈ U, Y.orientation.PreservesAt o G x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨_, Or.inl rfl, fun x hx => hx.elim⟩
  have hb : ∀ x ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) G x) := fun x hx =>
    ((hG x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hs : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) 1 G x := fun x hx =>
    (hG x hx).contMDiffAt.of_le (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg Y.orientation (Manifold.sphereOrientation 3)
      (hb x₀ hx₀) with h | h
  · exact ⟨_, Or.inl rfl, fun x hx =>
      Manifold.Orientation.PreservesAt.of_isPreconnected hU hs hb hx₀ h hx⟩
  · exact ⟨_, Or.inr rfl, fun x hx =>
      Manifold.Orientation.PreservesAt.of_isPreconnected hU hs hb hx₀ h hx⟩

/-- **Reversing the core of one solid torus changes the parity.** -/
theorem closedParity_eq_neg_of_reversedCore (hY : Y.numEnds = 0) {T : Circle × ℂ → Y.carrier}
    (hT : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ T) (hinj : Injective T) (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 ≠ 0) (hgs : ∀ w, r ≤ ‖w‖ → g w = 0) (hrR : r < R) {X X' : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX0 : ∀ x, X x ≠ 0) (hX0' : ∀ x, X' x ≠ 0)
    (hXT : ∀ q : Circle × ℂ, ‖q.2‖ < R →
      X (T q) = mfderiv tubeModel (𝓡 3) T q (g q.2 • circleDirection q.1, -q.2))
    (hXT' : ∀ q : Circle × ℂ, ‖q.2‖ < R →
      X' (T q) = mfderiv tubeModel (𝓡 3) T q ((-g q.2) • circleDirection q.1, -q.2))
    (hoff : ∀ x ∉ T '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) r), X x = X' x) :
    Y.closedParity X = -Y.closedParity X' := by
  have hs : ∀ w, r < ‖w‖ → g w = 0 := fun w hw => hgs w hw.le
  let G : Y.carrier → Unknot.S3 := SphereCore.tube ∘ invFun T
  have hGT : G ∘ T = SphereCore.tube :=
    funext fun q => congrArg SphereCore.tube (leftInverse_invFun hinj q)
  set V : Set (Circle × ℂ) := univ ×ˢ ball (0 : ℂ) R
  set K : Set (Circle × ℂ) := univ ×ˢ closedBall (0 : ℂ) r
  have hd : ∀ x ∈ T '' V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x := by
    rintro _ ⟨q, -, rfl⟩
    exact isLocalDiffeomorphAt_of_comp_right (I := tubeModel) (j := T) (w := q) (hT q)
      (hGT.symm ▸ SphereCore.isLocalDiffeomorph_tube q)
  have hUo : IsOpen (T '' V) := hT.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hUc : IsPreconnected (T '' V) :=
    have : PreconnectedSpace Circle :=
      Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
    (isPreconnected_univ.prod (convex_ball (0 : ℂ) R).isPreconnected).image T
      hT.contMDiff.continuous.continuousOn
  obtain ⟨o, ho, hGo⟩ := exists_orientation_preservesAt hUc hd
  have hGinj : InjOn G (T '' V) := by
    rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ h
    exact congrArg T (SphereCore.injective_tube
      ((congrFun hGT q).symm.trans (h.trans (congrFun hGT q'))))
  have hGK : G '' (T '' K) = SphereCore.tube '' K := by rw [← image_comp, hGT]
  have hcorr : ∀ x ∈ T '' V,
      mfderiv (𝓡 3) (𝓡 3) G x (X x) = SphereCore.field g R 1 (G x) ∧
        mfderiv (𝓡 3) (𝓡 3) G x (X' x) = SphereCore.field g R (-1) (G x) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : ‖q.2‖ < R := mem_ball_zero_iff.1 hq.2
    have hG := (hd _ (mem_image_of_mem T hq)).mdifferentiableAt (by simp)
    have hT' := (hT q).mdifferentiableAt (by simp)
    exact ⟨mfderiv_apply_eq_of_comp_eq hGT hG hT' (hXT q hq')
        ((SphereCore.field_tube hg hs 1 hq'.le).trans (by rw [one_mul])),
      mfderiv_apply_eq_of_comp_eq hGT hG hT' (hXT' q hq')
        ((SphereCore.field_tube hg hs (-1) hq'.le).trans (by rw [neg_one_mul]))⟩
  have h := closedParity_mul_closedParity_eq hY (Y' := closedPiece o) rfl G (T '' V) (T '' K) hUo
    hGinj hd hGo ((isCompact_univ.prod (isCompact_closedBall _ _)).image hT.contMDiff.continuous)
    (image_mono (prod_mono subset_rfl (closedBall_subset_ball hrR))) X X'
    (SphereCore.field g R 1) (SphereCore.field g R (-1))
    (List.forall_mem_cons.2 ⟨⟨hX, hX0⟩, List.forall_mem_singleton.2 ⟨hX', hX0'⟩⟩)
    (List.forall_mem_cons.2 ⟨⟨SphereCore.contMDiff_field hg hs 1,
      SphereCore.field_ne_zero hg hs hg0 one_ne_zero⟩, List.forall_mem_singleton.2
        ⟨SphereCore.contMDiff_field hg hs (-1),
          SphereCore.field_ne_zero hg hs hg0 (neg_ne_zero.2 one_ne_zero)⟩⟩)
    hoff (fun y hy => SphereCore.field_eq_of_notMem hg hs 1 (-1)
      fun h => hy (hGK.symm.subset h)) hcorr
  rw [closedParity_field_neg hg hg0 hs o ho, mul_neg, Int.units_mul_self] at h
  rw [eq_mul_inv_of_mul_eq h, Int.units_inv_eq_self, neg_one_mul]

end SeibergWitten.TorsionSide.TorusManifold

end
