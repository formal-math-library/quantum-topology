/-
The fibre of the round sphere in the half-space and the parallel copies of the sphere.
-/
import Canon.Lemmas.Manifold.HalfSpaceSphereModel
import Canon.Lemmas.Manifold.Intersection
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere

/-!
# The fibre of the framed round sphere meets every parallel copy once

In the half-space of `ℝ⁴` the fibre plane over the pole of the round sphere with its product
framing is transverse to each parallel copy of the sphere and meets it with one sign, the same
at all levels.

## Main statements

* `Manifold.HalfSpace.SphereModel.exists_orientation_fibre`: for one orientation of the
  half-space all these intersection numbers are `1`.
-/

open Set Function Filter Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold.HalfSpace.SphereModel

attribute [local instance] fact_finrank

/-- The framing of the round sphere is smooth. -/
theorem contMDiff_framed : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ framed :=
  contMDiff_symm_comp contMDiff_coord fun p => by
    rw [coord_zero]; exact (Real.exp_pos _).le

/-- The framing of the round sphere has bijective differential. -/
theorem bijective_mfderiv_framed
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) framed p) := by
  have hd := ((contMDiff_coord p).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    (s := univ)
  have h : mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) framed p =
      mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) coord p :=
    (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_symm_comp hd
      (by rw [coord_zero]; exact (Real.exp_pos _).le)
      fun y _ => by rw [coord_zero]; exact (Real.exp_pos _).le)).mfderiv
  rw [h]
  exact bijective_mfderiv_coord p

/-- The parallel copy of the round sphere at level `v`. -/
def level (v : EuclideanSpace ℝ (Fin 2)) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanHalfSpace 4 :=
  framed (x, v)

/-- The orientation of the half-space by the standard basis. -/
def halfSpaceOrientation : Orientation (𝓡∂ 4) (EuclideanHalfSpace 4) :=
  Orientation.ofModel (𝓡∂ 4)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr (by simp))).orientation

/-- The pole of the sphere. -/
def pole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The fibre disc of the round sphere over the pole. -/
def fibre (u : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 := framed (pole, u)

/-- The fibre and the parallel copy at `v` have differentials adding up to that of the framing. -/
theorem sumDeriv_fibre_apply (v u w : EuclideanSpace ℝ (Fin 2)) :
    sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) v pole (u, w) =
      mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) framed (pole, v) (w, u) := by
  rw [sumDeriv_apply]
  have hg := (contMDiff_framed (pole, v)).mdifferentiableAt (by simp)
  exact (add_comm _ _).trans (mfderiv_prod_eq_add_apply (v := (w, u)) hg).symm

/-- The fibre is transverse to the parallel copies. -/
theorem transverse_fibre (v : EuclideanSpace ℝ (Fin 2)) :
    Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) := by
  intro a b h
  have h' : (framed (pole, a)).1 = (framed (b, v)).1 := congrArg Subtype.val h
  rw [val_framed, val_framed] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ injective_coord h'
  intro y
  obtain ⟨⟨w, u⟩, hy⟩ := (bijective_mfderiv_framed (pole, a)).2 y
  exact ⟨(u, w), (sumDeriv_fibre_apply a u w).trans hy⟩

/-- The positive diagonal change of coordinates that moves the level `0` to the level `v`. -/
def levelScale (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun y := WithLp.toLp 2
    ![Real.exp (v 1) * y 0, Real.exp (v 0) * y 1, Real.exp (v 0) * y 2, Real.exp (v 0) * y 3]
  map_add' y z := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c y := by ext i; fin_cases i <;> simp <;> ring
  invFun y := WithLp.toLp 2
    ![(Real.exp (v 1))⁻¹ * y 0, (Real.exp (v 0))⁻¹ * y 1, (Real.exp (v 0))⁻¹ * y 2,
      (Real.exp (v 0))⁻¹ * y 3]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

theorem det_levelScale_pos (v : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (levelScale v : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (levelScale v : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![Real.exp (v 1), Real.exp (v 0), Real.exp (v 0), Real.exp (v 0)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, levelScale]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  positivity

/-- Coordinates of the fibre and of the parallel copy at `v` are those at `0`, rescaled. -/
theorem coord_eq_levelScale (v : EuclideanSpace ℝ (Fin 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : EuclideanSpace ℝ (Fin 2)) :
    coord (x, v + w) = levelScale v (coord (x, w)) := by
  ext i
  fin_cases i <;> simp [coord, ambientCoord, levelScale, Real.exp_add, mul_assoc]

/-- The differential of `(𝓡∂ 4).symm ∘ q` for positive height is that of `q`. -/
theorem mfderiv_symm_comp {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type} [TopologicalSpace A]
    [ChartedSpace H A] {q : A → EuclideanSpace ℝ (Fin 4)}
    (hq : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ q) (h0 : ∀ a, 0 ≤ q a 0) (a : A) :
    mfderiv I (𝓡∂ 4) ((𝓡∂ 4).symm ∘ q) a = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) q a :=
  (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_symm_comp
    ((hq a).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (h0 a)
    fun b _ => h0 b)).mfderiv

theorem contMDiff_fibreCoord : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
    (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u)) :=
  contMDiff_coord.comp (contMDiff_const.prodMk contMDiff_id)

theorem contMDiff_levelCoord (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => coord (x, v)) :=
  contMDiff_coord.comp (contMDiff_id.prodMk contMDiff_const)

theorem coord_height_nonneg
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ coord p 0 := by
  rw [coord_zero]
  exact (Real.exp_pos _).le

/-- The sum of the differentials at level `v` is that at level `0`, rescaled. -/
theorem sumDeriv_fibre_eq (v : EuclideanSpace ℝ (Fin 2)) :
    sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) v pole =
      (levelScale v : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level 0) 0 pole) := by
  let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (levelScale v).toContinuousLinearEquiv
  have h1 : mfderiv (𝓡 2) (𝓡∂ 4) fibre v =
      S.comp (mfderiv (𝓡 2) (𝓡∂ 4) fibre 0) := by
    have e : (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u)) =
        fun u => S (coord (pole, u - v)) := funext fun u => by
      conv_lhs => rw [← add_sub_cancel v u]
      exact coord_eq_levelScale v pole (u - v)
    have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u))
        (S.comp (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u)) 0)) v := by
      have h : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u))
          (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) => coord (pole, u)) 0) (id v - v) := by
        rw [id_eq, sub_self]
        exact ((contMDiff_fibreCoord 0).mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
      have hc := S.hasFDerivAt.comp v (HasFDerivAt.comp (f := fun u : EuclideanSpace ℝ (Fin 2) => id u - v) v h
        ((hasFDerivAt_id v).sub_const v))
      refine HasFDerivAt.congr_fderiv (hc.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)) ?_
      · exact congrFun e u
      · exact ContinuousLinearMap.ext fun _ => rfl
    show mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ fun u => coord (pole, u)) v =
      S.comp (mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ fun u => coord (pole, u)) 0)
    rw [mfderiv_symm_comp contMDiff_fibreCoord (fun _ => coord_height_nonneg _),
      mfderiv_symm_comp contMDiff_fibreCoord (fun _ => coord_height_nonneg _), mfderiv_eq_fderiv,
      mfderiv_eq_fderiv]
    exact hd.fderiv
  have h2 : mfderiv (𝓡 2) (𝓡∂ 4) (level v) pole =
      S.comp (mfderiv (𝓡 2) (𝓡∂ 4) (level 0) pole) := by
    have e : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => coord (x, v)) =
        S ∘ fun x => coord (x, 0) := funext fun x => by
      conv_lhs => rw [← add_zero v]
      exact coord_eq_levelScale v x 0
    show mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ fun x => coord (x, v)) pole =
      S.comp (mfderiv (𝓡 2) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ fun x => coord (x, 0)) pole)
    rw [mfderiv_symm_comp (contMDiff_levelCoord v) (fun _ => coord_height_nonneg _),
      mfderiv_symm_comp (contMDiff_levelCoord 0) (fun _ => coord_height_nonneg _), e,
      mfderiv_comp pole S.differentiableAt.mdifferentiableAt
        ((contMDiff_levelCoord 0 pole).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, S.fderiv]
    rfl
  apply LinearMap.ext
  rintro ⟨u, w⟩
  rw [LinearMap.comp_apply, sumDeriv_apply, sumDeriv_apply, h1, h2]
  exact (map_add S _ _).symm

/-- The fibre meets the parallel copy at `v` only at the pole. -/
theorem fibre_eq_level {v a : EuclideanSpace ℝ (Fin 2)}
    {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : fibre a = level v b) :
    a = v ∧ b = pole := by
  have h' : (framed (pole, a)).1 = (framed (b, v)).1 := congrArg Subtype.val h
  rw [val_framed, val_framed] at h'
  have h'' := injective_coord h'
  exact ⟨congrArg Prod.snd h'', (congrArg Prod.fst h'').symm⟩

theorem bijective_sumDeriv_fibre (v : EuclideanSpace ℝ (Fin 2)) :
    Bijective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) v pole) := by
  have hs := transverse_fibre v v pole rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs, hs⟩

/-- The sign of the meeting is the same at every level. -/
theorem intersectionSign_fibre_eq (v : EuclideanSpace ℝ (Fin 2)) :
    intersectionSign (Orientation.euclidean 2) (sphereOrientation 2) halfSpaceOrientation fibre
        (level v) v pole =
      intersectionSign (Orientation.euclidean 2) (sphereOrientation 2) halfSpaceOrientation fibre
        (level 0) 0 pole := by
  classical
  have hb := bijective_sumDeriv_fibre v
  have hb0 := bijective_sumDeriv_fibre 0
  have h1 : fibre v = level v pole ∧
      Bijective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) v pole) := ⟨rfl, hb⟩
  have h0 : fibre 0 = level 0 pole ∧
      Bijective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level 0) 0 pole) := ⟨rfl, hb0⟩
  have he : LinearEquiv.ofBijective _ hb =
      (LinearEquiv.ofBijective _ hb0).trans (levelScale v) := by
    apply LinearEquiv.toLinearMap_injective
    exact sumDeriv_fibre_eq v
  have hS : ∀ y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      _root_.Orientation.congr (levelScale v) y = y := fun y => by
    show _root_.Orientation.reindex ℝ _ (finCongr (levelScale v).finrank_eq)
      (_root_.Orientation.map _ (levelScale v) y) = y
    rw [Manifold.Orientation.reindex_finCongr_self]
    exact (_root_.Orientation.map_eq_iff_det_pos y (levelScale v) (by simp)).2 (det_levelScale_pos v)
  unfold intersectionSign
  rw [dif_pos h1, dif_pos h0]
  have key : ∀ y, _root_.Orientation.congr (LinearEquiv.ofBijective _ hb) y =
      _root_.Orientation.congr (LinearEquiv.ofBijective _ hb0) y := fun y => by
    rw [he, _root_.Orientation.congr_trans_apply]
    exact hS _
  refine if_congr (Iff.of_eq (congrArg (fun o => o = _) ?_)) rfl rfl
  exact key _
/-- For one orientation of the half-space the fibre is transverse to each parallel copy of the
round sphere and has intersection number `1` with it. -/
theorem exists_orientation_fibre :
    ∃ o : Orientation (𝓡∂ 4) (EuclideanHalfSpace 4), ∀ v,
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) fibre (level v) ∧
        intersectionNumber (Orientation.euclidean 2) (sphereOrientation 2) o fibre (level v) = 1 := by
  have hk : ∀ v, intersectionNumber (Orientation.euclidean 2) (sphereOrientation 2)
      halfSpaceOrientation fibre (level v) =
      intersectionSign (Orientation.euclidean 2) (sphereOrientation 2) halfSpaceOrientation fibre
        (level 0) 0 pole := fun v =>
    (intersectionNumber_eq_single _ _ _ v pole fun a b h => fibre_eq_level h).trans
      (intersectionSign_fibre_eq v)
  rcases (transverse_fibre 0).intersectionSign_eq_one_or (Orientation.euclidean 2)
    (sphereOrientation 2) halfSpaceOrientation (by simp)
    (show fibre 0 = level 0 pole from rfl) with h | h
  · exact ⟨halfSpaceOrientation, fun v => ⟨transverse_fibre v, (hk v).trans h⟩⟩
  · refine ⟨-halfSpaceOrientation, fun v => ⟨transverse_fibre v, ?_⟩⟩
    rw [intersectionNumber_neg_target, hk v, h]
    rfl

end Manifold.HalfSpace.SphereModel
