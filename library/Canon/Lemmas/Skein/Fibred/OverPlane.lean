/-
The space over an open subset of the plane as a fibred manifold.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Skein.Fibred.BallPosition
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Skein.Fibred.RestrictOpens

/-!
# The space over an open subset of the plane

The part of three-space over an open subset `U` of the plane is fibred over `U` by the vertical
projection.  A fibre chart keeps the orientations of the plane and of the vertical direction, or it
reverses both.  A coordinate ball over `U` is put in standard position in a chart of the first kind.

## Main definitions

* `Skein.Fibred.spaceOver U`, `Skein.Fibred.projOver U`: the space over `U` and its projection.
* `Skein.Fibred.IsPositive e`: a chart of `U` that keeps the orientation of the plane.

## Main results

* `Skein.Fibred.isFibred_projOver`: the space over `U` is fibred.
* `Skein.Fibred.IsFibreChart.apply_two_lt_iff`: fibre charts over positive charts keep the order of
  the heights.
* `Skein.Fibred.exists_diffeomorph_family_positive_position`: the standard position of a coordinate
  ball.
-/

open Diagram Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The part of space over the open subset `U` of the plane. -/
def spaceOver (U : Opens (EuclideanSpace ℝ (Fin 2))) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨vertProj ⁻¹' U, U.isOpen.preimage vertProjL.continuous⟩

variable {U : Opens (EuclideanSpace ℝ (Fin 2))}

/-- The vertical projection of the space over `U`. -/
def projOver (U : Opens (EuclideanSpace ℝ (Fin 2))) (x : spaceOver U) : U :=
  ⟨vertProj x, x.2⟩

/-- The orientation of the space over `U`. -/
abbrev orientationOver (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (spaceOver U) :=
  (Manifold.Orientation.euclidean 3).restrictOpens (spaceOver U)

/-- The space over an open subset of the plane is fibred. -/
theorem isFibred_projOver : IsFibred (orientationOver U) (projOver U) := by
  have h : IsFibred (Manifold.Orientation.euclidean 3) vertProj := fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, id,
      { target_eq := rfl
        contMDiff := contMDiff_id
        preserves := Manifold.Orientation.Preserves.id _
        injective := Function.injective_id
        isInteriorPoint := fun _ => BoundarylessManifold.isInteriorPoint
        proj := fun _ => rfl
        mem_range := fun x _ _ => ⟨x, rfl⟩ }, mem_univ _⟩
  exact h.restrict_opens (fun _ => rfl) fun _ hx => hx

/-- The chart `e` of the open subset `U` of the plane keeps the orientation of the plane. -/
def IsPositive (e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ v, 0 < (fderiv ℝ (fun v => (e.symm v : EuclideanSpace ℝ (Fin 2))) v).det

section Chart

variable {e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → spaceOver U}
  (h : IsFibreChart (orientationOver U) (projOver U) e ψ)
include h

/-- A fibre chart is a smooth map to space. -/
theorem IsFibreChart.contDiff_val : ContDiff ℝ ∞ fun q => (ψ q : E3) :=
  (contMDiff_subtype_val.comp h.contMDiff).contDiff

/-- In a fibre chart the vertical projection is the projection of the coordinates. -/
theorem IsFibreChart.vertProj_val (q : E3) : vertProj (ψ q) = e.symm (vertProj q) :=
  congrArg Subtype.val (h.proj q)

/-- The chart of the base of a fibre chart is smooth. -/
theorem IsFibreChart.contDiff_symm_val : ContDiff ℝ ∞ fun v => (e.symm v : E2) := by
  have h1 : (fun v => (e.symm v : E2)) =
      fun v => vertProjL (ψ (Reidemeister.Smooth.horizLift v)) := by
    funext v
    rw [vertProjL_apply, h.vertProj_val]
    congr 2
    ext i
    fin_cases i <;> simp [vertProj, Reidemeister.Smooth.horizLift]
  rw [h1]
  exact vertProjL.contDiff.comp
    (h.contDiff_val.comp Reidemeister.Smooth.horizLift.contDiff)

/-- The differential of a fibre chart lies over the differential of the chart of the base. -/
theorem IsFibreChart.vertProj_fderiv_val (q w : E3) :
    vertProj (fderiv ℝ (fun q => (ψ q : E3)) q w) =
      fderiv ℝ (fun v => (e.symm v : E2)) (vertProj q) (vertProj w) := by
  have h1 := vertProjL.hasFDerivAt.comp q
    (h.contDiff_val.differentiable (by simp) q).hasFDerivAt
  have h2 := (h.contDiff_symm_val.differentiable (by simp) (vertProj q)).hasFDerivAt.comp q
    vertProjL.hasFDerivAt
  have h3 : vertProjL ∘ (fun q => (ψ q : E3)) = (fun v => (e.symm v : E2)) ∘ vertProjL :=
    funext h.vertProj_val
  rw [h3] at h1
  exact congrArg (fun A : E3 →L[ℝ] E2 => A w) (h1.unique h2)

/-- **The two kinds of fibre charts.**  The determinant of the chart of the base and the change of
the heights have the same sign. -/
theorem IsFibreChart.det_mul_pos (q : E3) :
    0 < (fderiv ℝ (fun v => (e.symm v : E2)) (vertProj q)).det *
      fderiv ℝ (fun q => (ψ q : E3)) q (EuclideanSpace.single 2 1) 2 := by
  have hpos : 0 < (fderiv ℝ (fun q => (ψ q : E3)) q).det := by
    rw [← Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos]
    exact (((Manifold.Orientation.euclidean 3).restrictOpens_preserves (spaceOver U)) (ψ q)).comp
      (h.preserves q) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (h.contMDiff.mdifferentiableAt (by simp))
  have hk : ∀ j : Fin 3, ∀ k : Fin 2,
      fderiv ℝ (fun v => (e.symm v : E2)) (vertProj q) (vertProj (EuclideanSpace.single j 1)) k =
        fderiv ℝ (fun q => (ψ q : E3)) q (EuclideanSpace.single j 1) k.castSucc := fun j k => by
    rw [← h.vertProj_fderiv_val]
    fin_cases k <;> rfl
  have e0 : vertProj (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [vertProj]
  have e1 : vertProj (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [vertProj]
  have e2 : vertProj (EuclideanSpace.single 2 1) = 0 := by
    ext i
    fin_cases i <;> simp [vertProj]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_zero, PiLp.zero_apply, Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    at h0 h1 h2
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hpos
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] at hpos ⊢
  rw [h0.1, h0.2, h1.1, h1.2]
  rw [← h2.1, ← h2.2] at hpos
  linarith

/-- A fibre chart keeps the orientation of the plane exactly if the heights grow with the third
coordinate. -/
theorem IsFibreChart.isPositive_iff :
    IsPositive e ↔
      ∀ q, 0 < fderiv ℝ (fun q => (ψ q : E3)) q (EuclideanSpace.single 2 1) 2 := by
  constructor
  · exact fun he q => (pos_iff_pos_of_mul_pos (h.det_mul_pos q)).1 (he _)
  · intro hq v
    have h1 := h.det_mul_pos (Reidemeister.Smooth.horizLift v)
    have h2 : vertProj (Reidemeister.Smooth.horizLift v) = v := by
      ext i
      fin_cases i <;> simp [vertProj, Reidemeister.Smooth.horizLift]
    rw [h2] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 (hq _)

/-- A fibre chart keeps the orientation of the plane, or the heights fall with the third
coordinate. -/
theorem IsFibreChart.isPositive_or :
    IsPositive e ∨ ∀ q, fderiv ℝ (fun q => (ψ q : E3)) q (EuclideanSpace.single 2 1) 2 < 0 := by
  by_contra hn
  rw [h.isPositive_iff] at hn
  push Not at hn
  obtain ⟨⟨q, hq⟩, q', hq'⟩ := hn
  have hc : Continuous fun q => fderiv ℝ (fun q => (ψ q : E3)) q (EuclideanSpace.single 2 1) 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp
      ((h.contDiff_val.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨q₀, h0⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨q, hq⟩ ⟨q', hq'⟩
  have h1 := h.det_mul_pos q₀
  simp only at h0
  rw [h0, mul_zero] at h1
  exact lt_irrefl _ h1

/-- In a fibre chart that keeps the orientation of the plane the third coordinate orders the points
of a vertical line by their heights. -/
theorem IsFibreChart.apply_two_lt_iff (he : IsPositive e) {q q' : E3}
    (hq : vertProj q = vertProj q') : (ψ q : E3) 2 < (ψ q' : E3) 2 ↔ q 2 < q' 2 := by
  have hmono : StrictMono fun t : ℝ => (ψ (q + t • EuclideanSpace.single 2 1) : E3) 2 := by
    refine strictMono_of_hasDerivAt_pos (f' := fun t => fderiv ℝ (fun q => (ψ q : E3))
      (q + t • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 2) (fun t => ?_)
      fun t => h.isPositive_iff.1 he _
    have h1 : HasDerivAt (fun t : ℝ => q + t • (EuclideanSpace.single 2 1 : E3))
        (EuclideanSpace.single 2 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 2 1 : E3)).const_add q
    exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff_val.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1)
  have h0 : q + (0 : ℝ) • (EuclideanSpace.single 2 1 : E3) = q := by simp
  have h1 : q + (q' 2 - q 2) • (EuclideanSpace.single 2 1 : E3) = q' := by
    have e0 : q 0 = q' 0 := congrArg (fun v => v 0) hq
    have e1 : q 1 = q' 1 := congrArg (fun v => v 1) hq
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simp
  have h2 := hmono.lt_iff_lt (a := 0) (b := q' 2 - q 2)
  simp only [h0, h1, sub_pos] at h2
  exact h2

/-- The differential of the chart of the base of a fibre chart is injective. -/
theorem IsFibreChart.injective_fderiv_symm_val (v : E2) :
    Function.Injective (fderiv ℝ (fun v => (e.symm v : E2)) v) := by
  have h1 := left_ne_zero_of_mul (h.det_mul_pos (Reidemeister.Smooth.horizLift v)).ne'
  have h2 : vertProj (Reidemeister.Smooth.horizLift v) = v := by
    ext i
    fin_cases i <;> simp [vertProj, Reidemeister.Smooth.horizLift]
  rw [h2] at h1
  exact (LinearMap.equivOfDetNeZero _ h1).injective

/-- The velocity of the vertical projection of a curve, from the velocity in a chart of the
base. -/
theorem IsFibreChart.vertProj_deriv_val {c : ℝ → spaceOver U} {s : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ c s) (hs : projOver U (c s) ∈ e.source)
    (hd : deriv (fun s => e (projOver U (c s))) s ≠ 0) :
    vertProj (deriv (fun s => (c s : E3)) s) =
      fderiv ℝ (fun v => (e.symm v : E2)) (e (projOver U (c s)))
        (deriv (fun s => e (projOver U (c s))) s) := by
  have hp : Continuous (projOver U) :=
    (vertProjL.continuous.comp continuous_subtype_val).subtype_mk _
  have h1 : (fun s => vertProj (c s)) =ᶠ[𝓝 s] fun s => (e.symm (e (projOver U (c s))) : E2) := by
    filter_upwards [(hp.continuousAt.comp hc.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds hs)] with s' hs'
    exact (congrArg Subtype.val (e.left_inv hs')).symm
  have h2 : DifferentiableAt ℝ (fun s => (c s : E3)) s :=
    ((contMDiff_subtype_val.contMDiffAt.comp s hc).contDiffAt).differentiableAt (by simp)
  rw [← deriv_vertProj_comp h2, h1.deriv_eq]
  exact ((h.contDiff_symm_val.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt).deriv

end Chart

/-- Curves with regular shadows have vertical projections without stops, with transversal double
points. -/
theorem IsRegularOver.vertProj_deriv {n : ℕ} {c : Fin n → ℝ → spaceOver U}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ (c i))
    (h : IsRegularOver (orientationOver U) (projOver U) c univ) :
    (∀ i s, vertProj (deriv (fun s => (c i s : E3)) s) ≠ 0) ∧
      ∀ i j s s', vertProj (c i s) = vertProj (c j s') → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
        LinearIndependent ℝ ![vertProj (deriv (fun s => (c i s : E3)) s),
          vertProj (deriv (fun s => (c j s : E3)) s')] := by
  refine ⟨fun i s h0 => ?_, fun i j s s' hij hne => ?_⟩
  · obtain ⟨e, ψ, hψ, hs⟩ := isFibred_projOver (c i s) BoundarylessManifold.isInteriorPoint
    have h1 := h.1 e ψ hψ i s (mem_univ _) hs
    rw [hψ.vertProj_deriv_val (hc i s) hs h1] at h0
    exact h1 (hψ.injective_fderiv_symm_val _ (h0.trans (map_zero _).symm))
  · obtain ⟨e, ψ, hψ, hs⟩ := isFibred_projOver (c i s) BoundarylessManifold.isInteriorPoint
    have hp : projOver U (c i s) = projOver U (c j s') := Subtype.ext hij
    have h1 := h.2.1 e ψ hψ i j s s' (mem_univ _) hs hp hne
    have hs' : projOver U (c j s') ∈ e.source := hp ▸ hs
    rw [hψ.vertProj_deriv_val (hc i s) hs (h1.ne_zero 0),
      hψ.vertProj_deriv_val (hc j s') hs' (h1.ne_zero 1), ← hp]
    rw [LinearIndependent.pair_iff] at h1 ⊢
    exact fun a b hab => h1 a b (hψ.injective_fderiv_symm_val (e (projOver U (c i s)))
      (by rw [map_add, map_smul, map_smul, hab, map_zero]))

/-- The half turn of space round the first axis. -/
private theorem exists_halfTurn : ∃ B : E3 ≃L[ℝ] E3, (∀ x, B x = !₂[x 0, -x 1, -x 2]) ∧
    0 < (B : E3 →L[ℝ] E3).det := by
  let B : E3 ≃L[ℝ] E3 := (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
  have hB : ∀ x, B x = !₂[x 0, -x 1, -x 2] := fun x => by
    ext i
    fin_cases i <;> rfl
  refine ⟨B, hB, ?_⟩
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hB]

/-- **A coordinate ball is moved into a chart that keeps the orientation of the plane.** -/
theorem exists_diffeomorph_family_comp_eq_positive {φ : E3 → spaceOver U}
    (hφ : IsOrientedBall (orientationOver U) φ) :
    ∃ (Ξ : ℝ → spaceOver U ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ spaceOver U)
      (e : OpenPartialHomeomorph U E2) (ψ : E3 → spaceOver U),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun z : ℝ × spaceOver U => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ IsFibreChart (orientationOver U) (projOver U) e ψ ∧ IsPositive e ∧
      ∀ x ∈ standardBall, Ξ 1 (φ x) = ψ x := by
  obtain ⟨Ξ, e, ψ, hΞ, hΞ0, h, hΞφ, -⟩ := exists_diffeomorph_family_comp_eq_fibreChart
    isFibred_projOver hφ
  rcases h.isPositive_or with he | hneg
  · exact ⟨Ξ, e, ψ, hΞ, hΞ0, h, he, hΞφ⟩
  -- a half turn exchanges the two kinds of charts
  obtain ⟨B, hB, hdet⟩ := exists_halfTurn
  obtain ⟨D, K, hD, hD1⟩ := exists_isCompactIsotopy_linear B hdet 6
  obtain ⟨Ξ', hΞ', hΞ'0, hΞ'ψ, -⟩ := exists_diffeomorph_family_of_isCompactIsotopy h.injective
    h.isLocalDiffeomorph hD
  have hB2 : B (EuclideanSpace.single 2 1) = -EuclideanSpace.single 2 1 := by
    rw [hB]
    ext i
    fin_cases i <;> simp
  obtain ⟨e', h'⟩ := h.exists_comp_affine B
    (by rw [hB2]; ext i; fin_cases i <;> simp) hdet 0 one_pos
  simp only [zero_add, one_smul] at h'
  refine ⟨fun s => (Ξ s).trans (Ξ' s), e', fun x => ψ (B x), ?_, fun x => ?_, h', ?_,
    fun x hx => ?_⟩
  · exact hΞ'.comp (contMDiff_fst.prodMk hΞ)
  · change Ξ' 0 (Ξ 0 x) = x
    rw [hΞ0, hΞ'0]
  · rw [h'.isPositive_iff]
    intro q
    have h1 := ((h.contDiff_val.differentiable (by simp) (B q)).hasFDerivAt.comp q
      (B : E3 →L[ℝ] E3).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun q => (ψ (B q) : E3)) q (EuclideanSpace.single 2 1) =
        -fderiv ℝ (fun q => (ψ q : E3)) (B q) (EuclideanSpace.single 2 1) := by
      rw [← map_neg, ← hB2]
      exact congrArg (fun A : E3 →L[ℝ] E3 => A (EuclideanSpace.single 2 1)) h1
    rw [h2]
    simpa using hneg (B q)
  · change Ξ' 1 (Ξ 1 (φ x)) = ψ (B x)
    rw [hΞφ x hx, hΞ'ψ, hD1]
    have h1 : ‖x‖ ^ 2 ≤ 27 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h2 : ∀ k, x k ^ 2 ≤ 9 := fun k => by
        have := sq_le_sq' (abs_le.1 (hx k)).1 (abs_le.1 (hx k)).2
        linarith
      linarith [h2 0, h2 1, h2 2]
    nlinarith [norm_nonneg x]

/-- **Standard position of a coordinate ball over an open subset of the plane.**  Closed curves
`c j` meet the ball `φ` only in flat points or close to its centre.  Then a smooth family of
diffeomorphisms carries the ball, on the cube of half side `14 / 5`, to a fibre chart `ψ` that keeps
the orientation of the plane, and over the open square of half side `27 / 10` of the chart the
curves have only points that come from this cube. -/
theorem exists_diffeomorph_family_positive_position {φ : E3 → spaceOver U}
    (hφ : IsOrientedBall (orientationOver U) φ) {ι : Type*} [Finite ι] {c : ι → ℝ → spaceOver U}
    (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ (c j)) (hper : ∀ j s, c j (s + 1) = c j s)
    (hflat : ∀ j s x, x ∈ standardBall → c j s = φ x → x 2 = 0 ∨ ∀ k, |x k| ≤ 1) :
    ∃ (Ξ : ℝ → spaceOver U ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ spaceOver U)
      (e : OpenPartialHomeomorph U E2) (ψ : E3 → spaceOver U),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun z : ℝ × spaceOver U => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ IsFibreChart (orientationOver U) (projOver U) e ψ ∧ IsPositive e ∧
      (∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → Ξ 1 (φ x) = ψ x) ∧
      ∀ j s (q : E3), Ξ 1 (c j s) = ψ q → |q 0| < 27 / 10 → |q 1| < 27 / 10 →
        ∃ x : E3, (∀ k, |x k| ≤ 14 / 5) ∧ c j s = φ x := by
  obtain ⟨Ξ₀, e₁, ψ₁, hΞ₀, hΞ₀0, h₁, he₁, hΞ₀φ⟩ := exists_diffeomorph_family_comp_eq_positive hφ
  have hc' : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ fun s => Ξ₀ 1 (c j s) := fun j =>
    (Ξ₀ 1).contMDiff.comp (hc j)
  have hint : ∀ x : spaceOver U, 𝓘(ℝ, E3).IsInteriorPoint x := fun _ =>
    BoundarylessManifold.isInteriorPoint
  have hback : ∀ j s x, x ∈ standardBall → Ξ₀ 1 (c j s) = ψ₁ x → c j s = φ x := fun j s x hx hcx =>
    (Ξ₀ 1).injective (hcx.trans (hΞ₀φ x hx).symm)
  obtain ⟨Ξ₁, z₀, r, K₁, hr, hΞ₁, hΞ₁0, hΞ₁ψ, hfree, -, -⟩ :=
    h₁.exists_diffeomorph_family_free_square (c := fun j s => Ξ₀ 1 (c j s))
      (fun j => (hc' j).contMDiffOn)
      (fun j => (isFibred_projOver.continuous_comp (hc' j).continuous
        fun s => hint _).continuousOn) (fun j s _ => hint _)
      fun j s _ x hx hcx => hflat j s x hx (hback j s x hx hcx)
  have hdet : 0 < ((ContinuousLinearEquiv.refl ℝ E3 : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).det := by
    simp [ContinuousLinearMap.det]
  obtain ⟨e, h⟩ := h₁.exists_comp_affine (ContinuousLinearEquiv.refl ℝ E3)
    (by ext k; fin_cases k <;> simp) hdet z₀ hr
  simp only [ContinuousLinearEquiv.refl_apply] at h
  have hstd : ∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall := fun x hx k =>
    (hx k).trans (by norm_num)
  refine ⟨fun s => (Ξ₀ s).trans (Ξ₁ s), e, fun x => ψ₁ (z₀ + r • x), ?_, fun x => ?_, h, ?_,
    fun x hx => ?_, fun j s q hq hq0 hq1 => ?_⟩
  · exact hΞ₁.comp (contMDiff_fst.prodMk hΞ₀)
  · change Ξ₁ 0 (Ξ₀ 0 x) = x
    rw [hΞ₀0, hΞ₁0]
  · rw [h.isPositive_iff]
    intro q
    have h1 : HasFDerivAt (fun q : E3 => z₀ + r • q) (r • ContinuousLinearMap.id ℝ E3) q :=
      ((hasFDerivAt_id q).const_smul r).const_add z₀
    have h2 := ((h₁.contDiff_val.differentiable (by simp) (z₀ + r • q)).hasFDerivAt.comp q h1).fderiv
    have h3 : fderiv ℝ (fun q => (ψ₁ (z₀ + r • q) : E3)) q (EuclideanSpace.single 2 1) =
        r • fderiv ℝ (fun q => (ψ₁ q : E3)) (z₀ + r • q) (EuclideanSpace.single 2 1) := by
      rw [← map_smul]
      exact congrArg (fun A : E3 →L[ℝ] E3 => A (EuclideanSpace.single 2 1)) h2
    rw [h3]
    exact mul_pos hr (h₁.isPositive_iff.1 he₁ _)
  · change Ξ₁ 1 (Ξ₀ 1 (φ x)) = ψ₁ (z₀ + r • x)
    rw [hΞ₀φ x (hstd x hx), hΞ₁ψ x hx]
  · -- reduce the parameter to `[0, 1]`
    have hfr : c j (Int.fract s) = c j s := by
      have := (show Function.Periodic (c j) 1 from hper j).sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at this
    obtain ⟨x, hx, hcx⟩ := hfree j (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ q
      (by rw [hfr]; exact hq) hq0 hq1
    rw [hfr] at hcx
    exact ⟨x, hx, hback j s x (hstd x hx) hcx⟩

end Skein.Fibred
