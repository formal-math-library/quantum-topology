/-
The quotients of the three-sphere by finite groups of unit quaternions are spin.
-/
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FramedSpin
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The quotients of the three-sphere by groups of unit quaternions are spin

A finite group of unit quaternions acts on the sphere by left multiplication, and
`(x, w) ↦ x̄ w` sends the tangent vectors of the sphere to imaginary quaternions in a way invariant
under the action.  So a frame of the quotient gives four vectors of `ℝ⁴`, the unit and the images
of its three vectors, with a determinant that never vanishes, and the spin class of the positive
frames of `ℝ⁴` pulls back.

## Main results

* `Manifold3.SphereQuotient.nonempty_spinStructureB`: the quotient has a spin structure at every
  base frame, for each orientation.
-/

open Metric Module Manifold
open scoped Quaternion Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold3.SphereQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere continuousConstSMul

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The imaginary quaternion `x̄ w` of the tangent vector `w` of the sphere at `x`. -/
def translatedVector (u : TangentBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) : ℍ[ℝ] :=
  star (u.proj : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) u.proj u.2

theorem continuous_translatedVector : Continuous translatedVector := by
  have h : Continuous fun u : TangentBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) =>
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) u.proj u.2 :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℍ[ℝ])).continuous).comp
      ((contMDiff_coe_sphere (n := 3) (m := 1)).continuous_tangentMap le_rfl)
  exact (continuous_star.comp (continuous_subtype_val.comp
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3))))).mul h

/-- A translate of a tangent vector by left multiplication gives the same imaginary quaternion. -/
theorem translatedVector_mul_left (g : sphere (0 : ℍ[ℝ]) 1)
    (u : TangentBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) :
    translatedVector (tangentMap (𝓡 3) (𝓡 3) (fun x => g * x) u) = translatedVector u := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) u.proj :=
    (contMDiff_coe_sphere (m := 1) u.proj).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp (I' := 𝓡 3) (f := fun x : sphere (0 : ℍ[ℝ]) 1 => g * x)
    (g := (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ])) u.proj
    ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
    ((Quaternion.contMDiff_mul_left g u.proj).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, ℍ[ℝ])) u.proj
    (g := ⇑(ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])))
    (f := (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]))
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])).mdifferentiableAt hd
  rw [show (⇑(ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])) ∘
      (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ])) =
      Subtype.val ∘ fun x : sphere (0 : ℍ[ℝ]) 1 => g * x from funext fun x => rfl, h1,
    ContinuousLinearMap.mfderiv_eq] at h2
  have hv : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (g * u.proj)
      (mfderiv (𝓡 3) (𝓡 3) (fun x => g * x) u.proj u.2) =
      (g : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) u.proj u.2 :=
    DFunLike.congr_fun h2 u.2
  have hg : star (g : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    simp
  change star ((g : ℍ[ℝ]) * (u.proj : ℍ[ℝ])) *
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (g * u.proj)
      (mfderiv (𝓡 3) (𝓡 3) (fun x => g * x) u.proj u.2) = _
  rw [hv, star_mul, mul_assoc, ← mul_assoc (star (g : ℍ[ℝ])), hg, one_mul]
  rfl

/-- The differential of the projection of the sphere onto the quotient is bijective. -/
theorem bijective_mfderiv_mk (x : sphere (0 : ℍ[ℝ]) 1) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (mk G) x) :=
  (isLocalDiffeomorph_mk G x).bijective_mfderiv (by simp)

/-- Every tangent vector of the quotient comes from one of the sphere. -/
theorem surjective_tangentMap_mk : Function.Surjective (tangentMap (𝓡 3) (𝓡 3) (mk G)) := by
  rintro ⟨y, v⟩
  obtain ⟨x, rfl⟩ := mk_surjective G y
  obtain ⟨a, rfl⟩ := (bijective_mfderiv_mk G x).2 v
  exact ⟨⟨x, a⟩, rfl⟩

/-- Tangent vectors of the sphere over one vector of the quotient give one imaginary
quaternion. -/
theorem translatedVector_eq_of_tangentMap_mk_eq
    {u u' : TangentBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)}
    (h : tangentMap (𝓡 3) (𝓡 3) (mk G) u = tangentMap (𝓡 3) (𝓡 3) (mk G) u') :
    translatedVector u' = translatedVector u := by
  obtain ⟨g, hg, hx⟩ := (mk_eq_mk_iff G).1 (congrArg Bundle.TotalSpace.proj h)
  have hd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) (mk G) y := fun y =>
    ((isLocalDiffeomorph_mk G y).contMDiffAt).mdifferentiableAt (by simp)
  have hu : tangentMap (𝓡 3) (𝓡 3) (mk G) (tangentMap (𝓡 3) (𝓡 3) (fun x => g * x) u) =
      tangentMap (𝓡 3) (𝓡 3) (mk G) u := by
    rw [← tangentMap_comp_at (I' := 𝓡 3) u (hd _)
        ((Quaternion.contMDiff_mul_left g _).mdifferentiableAt (by simp)),
      show mk G ∘ (fun x => g * x) = mk G from
        funext fun x => ((mk_eq_mk_iff G).2 ⟨g, hg, rfl⟩).symm]
  suffices u' = tangentMap (𝓡 3) (𝓡 3) (fun x => g * x) u by
    rw [this, translatedVector_mul_left]
  obtain ⟨x', a'⟩ := u'
  obtain ⟨x, a⟩ := u
  obtain rfl : x' = g * x := hx
  have h' := h.symm.trans hu.symm
  have key : a' = mfderiv (𝓡 3) (𝓡 3) (fun x => g * x) x a :=
    (bijective_mfderiv_mk G (g * x)).1 (eq_of_heq (Bundle.TotalSpace.mk.inj h').2)
  rw [key]
  rfl

/-- The imaginary quaternion of a tangent vector of the quotient. -/
def frameVector (v : TangentBundle (𝓡 3) (SphereQuotient G)) : ℍ[ℝ] :=
  translatedVector (Function.surjInv (surjective_tangentMap_mk G) v)

theorem frameVector_tangentMap_mk (u : TangentBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) :
    frameVector G (tangentMap (𝓡 3) (𝓡 3) (mk G) u) = translatedVector u :=
  translatedVector_eq_of_tangentMap_mk_eq G (Function.surjInv_eq (surjective_tangentMap_mk G) _).symm

theorem continuous_frameVector : Continuous (frameVector G) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  obtain ⟨x, hx⟩ := mk_surjective G v.proj
  refine (isLocalDiffeomorph_mk G x).continuousAt_of_comp_tangentMap (n := ω) le_top (fun u _ => ?_)
    hx.symm
  simp only [frameVector_tangentMap_mk]
  exact continuous_translatedVector.continuousAt

/-- The map to imaginary quaternions is linear and injective on each tangent space. -/
theorem exists_linearMap_frameVector (y : SphereQuotient G) :
    ∃ A : TangentSpace (𝓡 3) y →ₗ[ℝ] ℍ[ℝ], Function.Injective A ∧
      ∀ v, A v = frameVector G ⟨y, v⟩ ∧ (A v).re = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective G y
  let e : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (mk G x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) (mk G) x).toLinearMap (bijective_mfderiv_mk G x)
  let B : TangentSpace (𝓡 3) x →ₗ[ℝ] ℍ[ℝ] := (LinearMap.mulLeft ℝ (star (x : ℍ[ℝ]))).comp
    (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x).toLinearMap
  have hA : ∀ a, B a = frameVector G ⟨mk G x, e a⟩ := fun a =>
    (frameVector_tangentMap_mk G ⟨x, a⟩).symm
  have hx : x.1 * star x.1 = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    simp
  have hre : ∀ a, (B a).re = 0 := by
    intro a
    have h : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x a ∈ (ℝ ∙ (x : ℍ[ℝ]))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 3) x]
      exact LinearMap.mem_range_self _ a
    have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
    rw [Quaternion.inner_def] at h1
    change (star (x : ℍ[ℝ]) * _).re = 0
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, ContinuousLinearMap.coe_coe] at h1 ⊢
    linarith
  refine ⟨B.comp e.symm.toLinearMap, fun v w hvw => e.symm.injective ?_, fun v => ⟨?_, hre _⟩⟩
  · refine injective_mvfderiv_subtypeVal_sphere x ?_
    have h := congrArg (fun q => (x : ℍ[ℝ]) * q) hvw
    simp only [LinearMap.coe_comp, Function.comp_apply, B, LinearMap.mulLeft_apply, ← mul_assoc,
      hx, one_mul] at h
    exact h
  · exact (hA _).trans (congrArg (fun w => frameVector G ⟨mk G x, w⟩) (e.apply_symm_apply v))

variable {G} {o : Manifold.Orientation (𝓡 3) (SphereQuotient G)}

/-- The four vectors of `ℝ⁴` of a frame: `ε` and the imaginary quaternions of its vectors. -/
def fourVectors (ε : ℝ) (p : OrientedFrameBundle o) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  Fin.cons (Quaternion.linearIsometryEquivTuple (ε : ℍ[ℝ])) fun k : Fin 3 =>
    Quaternion.linearIsometryEquivTuple
      (frameVector G (p.1.2 (finCongr finrank_euclideanSpace_fin.symm k)))

theorem linearIndependent_fourVectors {ε : ℝ} (hε : ε ≠ 0) (p : OrientedFrameBundle o) :
    LinearIndependent ℝ (fourVectors ε p) := by
  obtain ⟨b, -, hv⟩ := p.2
  obtain ⟨A, hA, hAv⟩ := exists_linearMap_frameVector G p.1.1
  let s : Fin 3 → ℍ[ℝ] := fun k => A (b (finCongr finrank_euclideanSpace_fin.symm k))
  have hs : fourVectors ε p =
      (Quaternion.linearIsometryEquivTuple.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘
        Fin.cons (ε : ℍ[ℝ]) s := by
    funext k
    refine Fin.cases rfl (fun k => ?_) k
    simp only [fourVectors, Fin.cons_succ, Function.comp_apply, s, (hAv _).1, hv]
    rfl
  rw [hs]
  refine LinearIndependent.map' ?_ _
    (LinearMap.ker_eq_bot.2 Quaternion.linearIsometryEquivTuple.injective)
  refine linearIndependent_finCons.2
    ⟨(b.linearIndependent.comp _ (Equiv.injective _)).map' A (LinearMap.ker_eq_bot.2 hA), ?_⟩
  intro hmem
  have hle : Submodule.span ℝ (Set.range s) ≤
      LinearMap.ker ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl,
                       map_smul' := fun _ _ => rfl } : ℍ[ℝ] →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (hAv _).2
  exact hε (show ((ε : ℍ[ℝ])).re = 0 from hle hmem)

theorem det_fourVectors_ne_zero {ε : ℝ} (hε : ε ≠ 0) (p : OrientedFrameBundle o) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fourVectors ε p) ≠ 0 := by
  have h := linearIndependent_fourVectors hε p
  exact (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
    ⟨h, h.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero

theorem continuous_fourVectors (ε : ℝ) : Continuous (fourVectors (o := o) ε) := by
  refine continuous_pi fun k => Fin.cases ?_ (fun k => ?_) k
  · exact continuous_const
  · simp only [fourVectors, Fin.cons_succ]
    exact Quaternion.linearIsometryEquivTuple.continuous.comp ((continuous_frameVector G).comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))

theorem fourVectors_neg (ε : ℝ) (p : OrientedFrameBundle o) :
    fourVectors (-ε) p = Function.update (fourVectors ε p) 0 (-fourVectors ε p 0) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [fourVectors, map_neg]
  · rw [Function.update_of_ne (Fin.succ_ne_zero k)]
    simp [fourVectors]

/-- For one sign `ε` the four vectors of every frame have positive determinant. -/
theorem exists_mem_positiveFrames (p₀ : OrientedFrameBundle o) :
    ∃ ε : ℝ, ∀ p : OrientedFrameBundle o, fourVectors ε p ∈ ClosedBall.PositiveFrames 4 := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  let d : OrientedFrameBundle o → ℝ := fun p =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fourVectors 1 p)
  have hc : Continuous d := by
    simp only [d, Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    exact (PiLp.continuous_apply 2 _ i).comp
      ((continuous_apply j).comp (continuous_fourVectors 1))
  have key : ∀ p q, 0 < d p → 0 < d q := fun p q hp => by
    by_contra hq
    obtain ⟨r, hr⟩ := intermediate_value_univ q p hc ⟨not_lt.1 hq, hp.le⟩
    exact det_fourVectors_ne_zero one_ne_zero r hr
  by_cases h : 0 < d p₀
  · exact ⟨1, fun p => key p₀ p h⟩
  · refine ⟨-1, fun p => ?_⟩
    have hp : d p < 0 := lt_of_le_of_ne (not_lt.1 fun hp => h (key p p₀ hp))
      (det_fourVectors_ne_zero one_ne_zero p)
    change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fourVectors (-1) p)
    rw [fourVectors_neg, AlternatingMap.map_update_neg, Function.update_eq_self]
    linarith

/-- Turning a plane of a frame turns the corresponding plane of its four vectors. -/
theorem fourVectors_rotationLoop (ε : ℝ) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (h : i ≠ j) (z : Circle) :
    fourVectors ε (OrientedFrameBundle.rotationLoop p i j h z) =
      ClosedBall.PositiveFrames.rotate (fourVectors ε p)
        (finCongr finrank_euclideanSpace_fin i).succ
        (finCongr finrank_euclideanSpace_fin j).succ z := by
  obtain ⟨b, -, hv⟩ := p.2
  obtain ⟨A, -, hAv⟩ := exists_linearMap_frameVector G p.1.1
  have hp : ∀ l, frameVector G (p.1.2 l) = A (b l) := fun l => by rw [hv l, (hAv _).1]
  have hvec : ∀ l, OrientedFrameBundle.vec p l = b l := fun l => by
    change (p.1.2 l).2 = b l
    rw [hv l]
  have hr : ∀ l, (OrientedFrameBundle.rotationLoop p i j h z).1.2 l =
      ⟨p.1.1, OrientedFrameBundle.rotatedVec p i j z l⟩ := fun _ => rfl
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [ClosedBall.PositiveFrames.rotate, fourVectors, Fin.cons_zero,
      if_neg (Fin.succ_ne_zero _).symm]
  · have hk : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm k = l ↔
          k = finCongr finrank_euclideanSpace_fin l :=
      fun l => ⟨fun hl => by rw [← hl]; exact Fin.ext rfl, fun hl => by rw [hl]; exact Fin.ext rfl⟩
    have he : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
          (finCongr finrank_euclideanSpace_fin l) = l :=
      fun _ => Fin.ext rfl
    simp only [ClosedBall.PositiveFrames.rotate, fourVectors, Fin.cons_succ, Fin.succ_inj, he, hr,
      ← (hAv _).1, hp, ← hk, OrientedFrameBundle.rotatedVec, hvec]
    split_ifs <;> simp only [map_add, map_smul]

/-- The map from the frames of the quotient to the positive frames of `ℝ⁴`, for a sign `ε` that
makes all the determinants positive. -/
def fourFrame {ε : ℝ}
    (hε : ∀ p : OrientedFrameBundle o, fourVectors ε p ∈ ClosedBall.PositiveFrames 4) :
    C(OrientedFrameBundle o, ClosedBall.PositiveFrames 4) :=
  ⟨fun p => ⟨fourVectors ε p, hε p⟩, (continuous_fourVectors ε).subtype_mk hε⟩

theorem coe_fourFrame {ε : ℝ}
    (hε : ∀ p : OrientedFrameBundle o, fourVectors ε p ∈ ClosedBall.PositiveFrames 4)
    (p : OrientedFrameBundle o) :
    (fourFrame hε p : Fin 4 → EuclideanSpace ℝ (Fin 4)) = fourVectors ε p := rfl

/-- **The quotient of the three-sphere by a finite group of unit quaternions is spin**: it has a
spin structure at every base frame, for each orientation. -/
theorem nonempty_spinStructureB (p₀ : OrientedFrameBundle o) :
    Nonempty (SpinStructureB o p₀) := by
  obtain ⟨ε, hε⟩ := exists_mem_positiveFrames p₀
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (fourFrame hε p₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map (fourFrame hε) p₀), fun p i j h g hg => ?_⟩⟩
  rw [MonoidHom.comp_apply]
  have hne : (finCongr finrank_euclideanSpace_fin i).succ ≠
      (finCongr finrank_euclideanSpace_fin j).succ :=
    fun hij => h ((finCongr finrank_euclideanSpace_fin).injective (Fin.succ_injective _ hij))
  have hl : (fourFrame hε).comp (OrientedFrameBundle.rotationLoop p i j h) =
      ClosedBall.PositiveFrames.rotationLoop (fourFrame hε p) _ _ hne := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    rw [ContinuousMap.comp_apply, ClosedBall.PositiveFrames.coe_rotationLoop, coe_fourFrame,
      coe_fourFrame]
    exact fourVectors_rotationLoop ε p i j h z
  refine hξ (fourFrame hε p) _ _ hne _ ?_
  rw [← hl]
  exact hg.map (fourFrame hε)

end Manifold3.SphereQuotient

end
