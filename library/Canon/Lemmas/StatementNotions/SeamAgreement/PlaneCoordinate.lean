/-
A complex coordinate of a glued surface at a point of its seam.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.PlaneAngle
import Canon.Lemmas.StatementNotions.SeamAgreement.Reflection
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamGeometry
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamLimit
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamTangent

/-!
# A complex coordinate at a point of a seam

The tangent plane of a glued surface at a point of the seam has a complex coordinate in which the
pieces are half-planes.  In it the leading form of image charges is that of the propagators of
half-planes.

## Main definitions

* `StatementNotions.IsPlaneCoordinate`: such a coordinate.

## Main results

* `StatementNotions.exists_isPlaneCoordinate`: it exists.
* `StatementNotions.IsPlaneCoordinate.tendsto_image_fst`,
  `StatementNotions.IsPlaneCoordinate.tendsto_image_snd`: the leading forms of image charges.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

section Height

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {e : P.M → EuclideanSpace ℝ (Fin N)}

/-- **The height over the seam** grows into the first piece and falls into the second. -/
theorem inner_differentialAt_pos (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : Injective e) (hde : ∀ x, Injective (differentialAt e x)) {ν : EuclideanSpace ℝ (Fin N)}
    (hν : ‖ν‖ = 1) (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
    (hnear : ∀ᶠ x in 𝓝ˢ (range G.seam), e x - ⟪ν, e x⟫ • ν ∈ range (e ∘ G.seam))
    (hside : ∀ᶠ x in 𝓝ˢ (range (P₁.incl ∘ G.seam₁)), 0 ≤ ⟪ν, e (G.fold (Sum.inl x))⟫) (s : G.S)
    {D₁ D₂ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hD₁ : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) = D₁)
    (hD₂ : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (P₂.incl (G.seam₂ s)) = D₂) :
    0 < ⟪ν, differentialAt e (G.seam s) (D₁ (EuclideanSpace.single 0 1))⟫ ∧
      ⟪ν, differentialAt e (G.seam s) (D₂ (EuclideanSpace.single 0 1))⟫ < 0 := by
  have : Nonempty G.S := ⟨s⟩
  obtain ⟨A, es, t, r, W, p, rfl, -, hS⟩ := exists_isSeamGeometry_of_product he hinj hde hν hν0
    hnear hside univ_mem
  have key : ∀ {Q : PolarisedManifold n} {f : Q.M → P.M} {b : Q.M}
      {D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))},
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f → f b = G.seam s →
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f b = D → ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        mvfderiv (𝓡∂ (n + 1)) (t ∘ f) b v = ⟪ν, differentialAt A.e (G.seam s) (D v)⟫ := by
    intro Q f b D hf hfb hD v
    subst hD
    have hed : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) A.e (f b) :=
      he.mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f b := hf.mdifferentiableAt (by simp)
    have h : t ∘ f =ᶠ[𝓝 b] fun y => innerSL ℝ ν ((A.e ∘ f) y) := by
      filter_upwards [hf.continuous.continuousAt (hS.frame.isOpen.mem_nhds
        (hfb ▸ hS.range_subset (mem_range_self s)))] with y hy
      have h1 := hS.immersion_eq _ hy
      show t (f y) = ⟪ν, A.e (f y)⟫
      rw [h1, inner_add_right, hS.frame.inner_horizontal _ hy, inner_smul_right,
        real_inner_self_eq_norm_sq, hν]
      ring
    rw [mvfderiv, h.mfderiv_eq]
    have h2 := DFunLike.congr_fun (Manifold.mvfderiv_clm_comp (innerSL ℝ ν) (g := A.e ∘ f)
      (hed.comp b hfd)) v
    have h3 := DFunLike.congr_fun (Manifold.mvfderiv_comp_mfderiv hed hfd) v
    have h4 : ∀ x, x = G.seam s → ∀ u, mvfderiv (𝓡∂ (n + 1)) A.e x u =
        differentialAt A.e (G.seam s) u := by
      rintro _ rfl u
      rfl
    exact h2.trans (congrArg (inner ℝ ν) (h3.trans (h4 _ hfb _)))
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hfolds, hfolds', -⟩, -⟩ := G.isCutAlong
  refine ⟨?_, ?_⟩
  · exact (hS.height_fst s).trans_eq (key (hfold.comp ContMDiff.inl) (congrFun hfolds s) hD₁ _)
  · exact (key (hfold.comp ContMDiff.inr) (congrFun hfolds' s) hD₂ _).symm.trans_lt
      (hS.height_snd s)

end Height

section Plane

variable {N : ℕ} {P₁ P₂ P : PolarisedManifold 1}

/-- A **complex coordinate** `T` of the tangent plane of a glued surface at a point of the seam: the
solid angle is the angle, the lines orthogonal to the seam are vertical, and the first piece is the
lower half-plane. -/
structure IsPlaneCoordinate (G : BoundaryGluing P₁ P₂ P) (e : P.M → EuclideanSpace ℝ (Fin N))
    (ν : EuclideanSpace ℝ (Fin N)) (s : G.S) (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ) : Prop where
  /-- The solid angle form. -/
  angleForm_eq (d : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    angleForm e (G.seam s) d ξ = (2 * Real.pi)⁻¹ * (T (ξ 0) / T d).im
  /-- Vectors on a line orthogonal to the seam. -/
  apply_eq {c : ℝ} {v w : EuclideanSpace ℝ (Fin 2)} (h : differentialAt e (G.seam s) w =
    differentialAt e (G.seam s) v - (c * ⟪ν, differentialAt e (G.seam s) v⟫) • ν) :
    T w = ⟨(T v).re, (1 - c) * (T v).im⟩
  /-- The first piece. -/
  im_fst : ∃ k : ℝ, 0 < k ∧ ∀ v : EuclideanSpace ℝ (Fin 2), (T (mfderiv (𝓡∂ 2) (𝓡∂ 2)
    (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) v)).im = -(k * v 0)
  /-- The second piece. -/
  im_snd : ∃ k : ℝ, 0 < k ∧ ∀ v : EuclideanSpace ℝ (Fin 2), (T (mfderiv (𝓡∂ 2) (𝓡∂ 2)
    (G.fold ∘ Sum.inr) (P₂.incl (G.seam₂ s)) v)).im = k * v 0

variable {G : BoundaryGluing P₁ P₂ P} {e : P.M → EuclideanSpace ℝ (Fin N)}

/-- **The tangent plane of a glued surface has a complex coordinate.** -/
theorem exists_isPlaneCoordinate (he : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : Injective e) (hde : ∀ x, Injective (differentialAt e x)) {ν : EuclideanSpace ℝ (Fin N)}
    (hν : ‖ν‖ = 1) (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
    (hnear : ∀ᶠ x in 𝓝ˢ (range G.seam), e x - ⟪ν, e x⟫ • ν ∈ range (e ∘ G.seam))
    (hside : ∀ᶠ x in 𝓝ˢ (range (P₁.incl ∘ G.seam₁)), 0 ≤ ⟪ν, e (G.fold (Sum.inl x))⟫) (s : G.S) :
    ∃ T, IsPlaneCoordinate G e ν s T := by
  have : Nonempty G.S := ⟨s⟩
  obtain ⟨A, es, t, r, W, p, rfl, -, hS⟩ := exists_isSeamGeometry_of_product he hinj hde hν hν0
    hnear hside univ_mem
  set B := differentialAt A.e (G.seam s)
  obtain ⟨τ, hτ, hτν, hB⟩ := exists_unit_orthogonal (B := B) (hde _) hν
    (hS.frame.mem_range _ (hS.range_subset (mem_range_self s)))
  set χ := chartSign P (G.seam s)
  have hχ : χ * χ = 1 := _root_.BVBFV.chartSign_mul_self P (G.seam s)
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      0 ≤ χ * (ε * (⟪ν, B e₀⟫ * ⟪τ, B e₁⟫ - ⟪τ, B e₀⟫ * ⟪ν, B e₁⟫)) := by
    rcases le_total 0 (χ * (⟪ν, B e₀⟫ * ⟪τ, B e₁⟫ - ⟪τ, B e₀⟫ * ⟪ν, B e₁⟫)) with h | h
    · exact ⟨1, one_mul 1, by rwa [one_mul]⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := Complex.equivRealProdLm.symm.toLinearMap ∘ₗ
    ((innerSL ℝ (ε • τ) ∘L B).toLinearMap.prod (-(innerSL ℝ ν ∘L B).toLinearMap))
  have hre : ∀ v, (T v).re = ⟪ε • τ, B v⟫ := fun v => rfl
  have him : ∀ v, (T v).im = -⟪ν, B v⟫ := fun v => rfl
  have hT : ∀ v, B v = (T v).re • ε • τ + (T v).im • -ν := fun v => by
    rw [hre, him, real_inner_smul_left, smul_smul, mul_right_comm, hε, one_mul, neg_smul_neg]
    exact hB v
  have hTi : Injective T := (injective_iff_map_eq_zero T).2 fun v hv => hde (G.seam s) (by
    rw [map_zero]
    exact (hT v).trans (by simp [hv]))
  obtain ⟨hpos, hneg⟩ := inner_differentialAt_pos he hinj hde hν hν0 hnear hside s rfl rfl
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hfolds, hfolds', -⟩, -⟩ := G.isCutAlong
  refine ⟨(LinearMap.linearEquivOfInjective T hTi (by simp)).toContinuousLinearEquiv,
    fun d ξ => ?_, fun {c v w} h => Complex.ext ?_ ?_, ⟨_, hpos, fun v => ?_⟩,
    ⟨_, neg_pos.2 hneg, fun v => ?_⟩⟩
  · exact solidAngle_mul_detForm (τ := ε • τ) (ν := -ν) (T := T)
      (by rw [norm_smul, hτ, mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq, hε,
        Real.sqrt_one])
      (by rw [norm_neg, hν]) (by rw [inner_neg_right, real_inner_smul_left, hτν]; simp) hT hχ
      (by
        rw [hre, hre, him, him, real_inner_smul_left, real_inner_smul_left]
        refine hε'.trans_eq (congrArg _ ?_)
        ring) d ξ
  · show ⟪ε • τ, B w⟫ = ⟪ε • τ, B v⟫
    rw [h, inner_sub_right, inner_smul_right, real_inner_smul_left _ ν, hτν, mul_zero, mul_zero,
      sub_zero]
  · show -⟪ν, B w⟫ = (1 - c) * -⟪ν, B v⟫
    rw [h, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  · refine (congrArg Neg.neg (inner_differentialAt_piece (hfold.comp ContMDiff.inl)
      (P₁.smooth_incl.comp G.seam₁_spec.1) (congrFun hfolds) rfl he hν0
      (fun s => isBoundaryPoint_incl P₁ _) v)).trans ?_
    exact congrArg Neg.neg (mul_comm _ _)
  · refine (congrArg Neg.neg (inner_differentialAt_piece (hfold.comp ContMDiff.inr)
      (P₂.smooth_incl.comp G.seam₂_spec.1) (congrFun hfolds') rfl he hν0
      (fun s => isBoundaryPoint_incl P₂ _) v)).trans ?_
    exact (congrArg Neg.neg (mul_comm _ _)).trans (neg_mul _ _).symm

variable {Q : PolarisedManifold 1} {f : Q.M → P.M} {b : Q.M} {s : G.S}
  {ν : EuclideanSpace ℝ (Fin N)} {T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ} {r : P.M → P.M} {c κ : ℝ}
  {η γ : Q.PairForm 1} {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {x y : EuclideanSpace ℝ (Fin 2)} (hT : IsPlaneCoordinate G e ν s T)
  (he : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
  (hde : ∀ x, Injective (differentialAt e x)) (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
  (hr : ∀ᶠ x in 𝓝 (G.seam s), e (r x) = e x - (c * ⟪ν, e x⟫) • ν)
  (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfb : f b = G.seam s)
  (hD : mfderiv (𝓡∂ 2) (𝓡∂ 2) f b = D)
include hT he hinj hde hν0 hr hf hfb hD

/-- The map of a piece followed by a motion along the lines orthogonal to the seam. -/
theorem IsPlaneCoordinate.moved :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 (r ∘ f) b ∧ (r ∘ f) b = G.seam s ∧
      ∃ M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (r ∘ f) b = M ∧
          ∀ v, T (M v) = ⟨(T (D v)).re, (1 - c) * (T (D v)).im⟩ := by
  obtain ⟨hrs, hr1, hR⟩ := contMDiffAt_of_embedding he hinj hde (hν0 s) hr
  set R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) r (G.seam s) with hRd
  have hr2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ r (f b) := hfb ▸ hr1
  refine ⟨(hr2.comp b (hf b)).of_le (by simp), (congrArg r hfb).trans hrs, R ∘L D, ?_,
    fun v => hT.apply_eq (hR (D v))⟩
  have h1 : ∀ x, x = G.seam s → (mfderiv (𝓡∂ 2) (𝓡∂ 2) r x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = R := by
    rintro _ rfl
    rfl
  subst hD
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun (mfderiv_comp b (hr2.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))) v).trans (DFunLike.congr_fun (h1 (f b) hfb) _)

/-- **The leading form of image charges in the second point**, in the complex coordinate. -/
theorem IsPlaneCoordinate.tendsto_image_snd
    (hγ : Manifold.IsSmoothForm ((𝓡∂ 2).prod (𝓡∂ 2)) γ)
    (hη : ∀ᶠ q in 𝓝 (b, b), q.1 ≠ q.2 → η q = (pairPullback f f (symmetricAngularForm e) +
      κ • pairPullback f (r ∘ f) (symmetricAngularForm e)) q + γ q)
    (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (hxy : D x ≠ D y)
    (hxy' : T (D x) ≠ ⟨(T (D y)).re, (1 - c) * (T (D y)).im⟩) (v w : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2)) (b, b) η
        (extChartAt (𝓡∂ 2) b b + ρ • x, extChartAt (𝓡∂ 2) b b + ρ • y) fun _ => (v, w))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ * (((T (D v) - T (D w)) / (T (D x) - T (D y))).im +
        κ * ((T (D v) - ⟨(T (D w)).re, (1 - c) * (T (D w)).im⟩) /
          (T (D x) - ⟨(T (D y)).re, (1 - c) * (T (D y)).im⟩)).im))) := by
  obtain ⟨h1, h2, M, hM, hMT⟩ := hT.moved he hinj hde hν0 hr hf hfb hD
  have hf1 := (hf b).of_le (m := 1) (by simp)
  have h := tendsto_scaled_singularity one_pos he hde hf1 hf1 h1 hfb hfb h2
    (G.isCutAlong.2.1.2.2.2 ⟨s, rfl⟩) hD hD hM hγ hη hx hy hxy
    (fun h0 => hxy' ((congrArg T h0).trans (hMT y))) fun _ => (v, w)
  simp only [pow_one, hT.angleForm_eq, map_sub, hMT] at h
  refine h.trans_eq (congrArg 𝓝 ?_)
  ring

/-- **The leading form of image charges in the first point**, in the complex coordinate. -/
theorem IsPlaneCoordinate.tendsto_image_fst
    (hγ : Manifold.IsSmoothForm ((𝓡∂ 2).prod (𝓡∂ 2)) γ)
    (hη : ∀ᶠ q in 𝓝 (b, b), q.1 ≠ q.2 → η q = (pairPullback f f (symmetricAngularForm e) +
      κ • pairPullback (r ∘ f) f (symmetricAngularForm e)) q + γ q)
    (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (hxy : D x ≠ D y)
    (hxy' : ⟨(T (D x)).re, (1 - c) * (T (D x)).im⟩ ≠ T (D y)) (v w : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2)) (b, b) η
        (extChartAt (𝓡∂ 2) b b + ρ • x, extChartAt (𝓡∂ 2) b b + ρ • y) fun _ => (v, w))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ * (((T (D v) - T (D w)) / (T (D x) - T (D y))).im +
        κ * ((⟨(T (D v)).re, (1 - c) * (T (D v)).im⟩ - T (D w)) /
          (⟨(T (D x)).re, (1 - c) * (T (D x)).im⟩ - T (D y))).im))) := by
  obtain ⟨h1, h2, M, hM, hMT⟩ := hT.moved he hinj hde hν0 hr hf hfb hD
  have hf1 := (hf b).of_le (m := 1) (by simp)
  have h := tendsto_scaled_singularity one_pos he hde hf1 h1 hf1 hfb h2 hfb
    (G.isCutAlong.2.1.2.2.2 ⟨s, rfl⟩) hD hM hD hγ hη hx hy hxy
    (fun h0 => hxy' ((hMT x).symm.trans (congrArg T h0))) fun _ => (v, w)
  simp only [pow_one, hT.angleForm_eq, map_sub, hMT] at h
  refine h.trans_eq (congrArg 𝓝 ?_)
  ring

end Plane

end StatementNotions
