/-
The vectors of the links of a ball.
-/
import Canon.WRT.BHMVSpace
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition

/-!
# The vectors of links of the first handlebody in genus zero

Where the empty link generates the skein module of the first handlebody, as it does for an open
hemisphere, the vector of a link is its value in the skein module of the 3-sphere, the Kauffman
bracket, times the vector of the empty link.

## Main results

* `WRT.Hemisphere.span_mk_empty`: the skein module of an open hemisphere.
* `WRT.HeegaardSplitting.ofLink_eq_smul_of_span`: the vector of a link.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Function Skein Metric

noncomputable section

namespace WRT

namespace Hemisphere

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {R : Type*} [CommRing R]

/-- An injective local diffeomorphism of `ℝ³` onto a 3-manifold makes the class of the empty link
a generator of the skein module, for either orientation. -/
theorem span_mk_empty_of_bijective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M) {j : EuclideanSpace ℝ (Fin 3) → M}
    (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hbij : Bijective j) (A : Rˣ) :
    Submodule.span R {SkeinModule.mk o R A ∅} = ⊤ := by
  have hd : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) j x) :=
    fun x => (hj.mfderivToContinuousLinearEquiv (by simp) x).bijective
  obtain ⟨f, hf, hfb, hfd, hfo⟩ : ∃ f : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ Bijective f ∧
        (∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) ∧
          (Manifold.Orientation.euclidean 3).Preserves o f := by
    have hc1 : ContMDiff (𝓡 3) (𝓡 3) 1 j := hj.contMDiff.of_le (by simp)
    rcases Manifold.Orientation.eq_or_eq_neg (Manifold.Orientation.euclidean 3)
      (o.comap j hc1 hd) with h | h
    · exact ⟨j, hj.contMDiff, hbij, hd, (Manifold.Orientation.preserves_iff_eq_comap hc1 hd).2 h⟩
    · let n : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
          (Units.mk0 (-1 : ℝ) (by norm_num))).toDiffeomorph
      have hn : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (j ∘ n) := fun x =>
        IsLocalDiffeomorphAt.comp _ _ (n.isLocalDiffeomorph x) (hj (n x))
      refine ⟨j ∘ n, hn.contMDiff, hbij.comp n.bijective,
        fun x => (hn.mfderivToContinuousLinearEquiv (by simp) x).bijective, fun x => ?_⟩
      have h1 : (-Manifold.Orientation.euclidean 3).PreservesAt o j ((-1 : ℝ) • x) := by
        have h2 : (o.comap j hc1 hd).Preserves o j :=
          Manifold.Orientation.preserves_comap o j hc1 hd
        rw [show -Manifold.Orientation.euclidean 3 = o.comap j hc1 hd by
          rw [h]; ext y; exact neg_neg ((o.comap j hc1 hd).toFun y)]
        exact h2 _
      exact Manifold.Orientation.PreservesAt.comp h1 (preservesAt_neg_euclidean_neg_one_smul x)
        (hj.contMDiff.mdifferentiableAt (by simp))
        ((contDiff_const_smul (n := ∞) (-1 : ℝ)).contMDiff.mdifferentiableAt (by simp))
  rw [eq_top_iff, ← SkeinModule.span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨K, hK⟩ := hb.exists_framedLink_image_eq hf hfb.injective hfd
    fun y _ => hfb.surjective y
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (SkeinModule.mk_mem_span_empty (R := R) A K)
  refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
  have h := congrArg (SkeinModule.map (Manifold.Orientation.euclidean 3) o R A f) hr
  rwa [map_smul, SkeinModule.map_mk_of_coe_eq hf hfb.injective hfo (L' := L) (hL.trans hK.symm),
    SkeinModule.map_mk_of_coe_eq hf hfb.injective hfo (L' := ∅)
      (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])] at h

/-- **The empty link generates the skein module of an open hemisphere.** -/
theorem span_mk_empty (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : U = lower v)
    (o : Manifold.Orientation (𝓡 3) U) (A : Rˣ) :
    Submodule.span R {SkeinModule.mk o R A ∅} = ⊤ := by
  subst hU
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hu : ∀ x, ‖u x‖ < 1 := fun x => by
    have h := u.map_source (x := x) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff] at h
  let j : EuclideanSpace ℝ (Fin 3) → lower v := fun x => ⟨Manifold.sphereBall v (u x), by
    show ⟪(Manifold.sphereBall v (u x) : EuclideanSpace ℝ (Fin 4)), _⟫ < (0 : ℝ)
    rw [inner_sphereBall]
    exact div_neg_of_neg_of_pos (by nlinarith [hu x, norm_nonneg (u x)]) (by positivity)⟩
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ j) := fun x =>
    IsLocalDiffeomorphAt.comp _ _
      ((Manifold.partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 3))
        one_pos).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (by simp [Manifold.partialDiffeomorphUnivBall]))
      (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v (u x))
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (lower v) j).1 hval.contMDiff
  have hjd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hj y) (by
        have h : Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ j) x) :=
          (hval.mfderivToContinuousLinearEquiv (by simp) x).bijective
        rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
            (hj.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val] at h
        exact h)
  refine span_mk_empty_of_bijective o hjd ⟨fun x y h => ?_, fun y => ?_⟩ A
  · exact u.injOn (by simp [u]) (by simp [u])
      (Manifold.injective_sphereBall (n := 3) v (congrArg Subtype.val h))
  · have hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ v := fun e => by
      have h : ⟪((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
          (v : EuclideanSpace ℝ (Fin 4))⟫ < (0 : ℝ) := y.2
      rw [e, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h
      norm_num at h
    obtain ⟨z, hz⟩ : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        range (Manifold.sphereBall (n := 3) v) := by
      rw [Manifold.range_sphereBall]
      exact hy
    have hz1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      have h : ⟪((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
          (v : EuclideanSpace ℝ (Fin 4))⟫ < (0 : ℝ) := y.2
      rw [← hz, inner_sphereBall, div_lt_iff₀ (by positivity), zero_mul, sub_neg,
        pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at h
      rwa [mem_ball_zero_iff]
    refine ⟨u.symm z, Subtype.ext ?_⟩
    show Manifold.sphereBall v (u (u.symm z)) = _
    rw [u.right_inv (by rwa [OpenPartialHomeomorph.univBall_target _ one_pos]), hz]

end Hemisphere

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}

/-- **The vector of a link**, where the empty link generates the skein module of the first
handlebody: its class in the skein module of the sphere times the vector of the empty link. -/
theorem HeegaardSplitting.ofLink_eq_smul_of_span {R : Type*} [CommRing R] {A : Rˣ}
    (hspan : Submodule.span R {SkeinModule.mk s.lowerOrientation R A ∅} = ⊤)
    (e : SkeinModule s.orientation R A ≃ₗ[R] R) (he : e (SkeinModule.mk s.orientation R A ∅) = 1)
    (L : FramedLink (𝓡 3) s.lower)
    (K : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (L : Set s.lower)) :
    BHMVSpace.ofLink s R A L =
      e (SkeinModule.mk s.orientation R A K) • BHMVSpace.ofLink s R A ∅ := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (hspan ▸ Submodule.mem_top : SkeinModule.mk s.lowerOrientation R A L ∈ _)
  have hU : ∀ (L' : FramedLink (𝓡 3) s.lower)
      (K' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (L' : Set s.lower) →
      BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A L')
          (SkeinModule.mk s.upperOrientation R A ∅) = SkeinModule.mk s.orientation R A K' :=
    fun L' K' h => s.isUnionPairing_hopfPairing R A L' ∅ K'
      (by rw [h, FramedLink.coe_empty, image_empty, union_empty])
  have h := congrArg (fun x => e (BHMVSpace.hopfPairing s R A x
    (SkeinModule.mk s.upperOrientation R A ∅))) hr
  simp only [map_smul, LinearMap.smul_apply, hU L K hK,
    hU ∅ ∅ (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty]), he, smul_eq_mul,
    mul_one] at h
  rw [← h, BHMVSpace.ofLink, ← hr, map_smul]
  rfl

end WRT

end
