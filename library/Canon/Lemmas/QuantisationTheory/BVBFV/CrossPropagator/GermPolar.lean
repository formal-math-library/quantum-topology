/-
The polar extension of the image germ.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# The image germ in polar coordinates

The image germ at a seam extends to a kernel in polar coordinates about the seam point: the
angular forms in both directions, pulled back along the differences of the images divided by the
radius, minus their reflection.  At radius zero it is the flat germ on the motions of the normal
vectors and the sheared velocities, so it is even under the reflection of the seam directions.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.polarPullback`: the polar form along a map.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_germKernel_polar`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function AngularForm
open scoped ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {g : Coord N → ℝ} {εg : ℝ} {U : Set (Coord (n + 1))}

/-- The polar angular form of a field, pulled back along a map. -/
def polarPullback (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : ℝ)
    (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N)
    (P : PolarVector n → ℝ × (Coord (n + 1) × Coord N)) (q : PolarVector n) :
    PolarVector n [⋀^Fin n]→L[ℝ] ℝ :=
  (fieldPolar g U (fun _ => c) A (P q)).compContinuousLinearMap (fderiv ℝ P q)

/-- The map to the base at the seam point, for the difference `ρ V`. -/
def forwardPoint (V : PolarVector n → Coord N) (q : PolarVector n) :
    ℝ × (Coord (n + 1) × Coord N) :=
  (q.1, (seamInclusion q.2.1, V q))

/-- The map to the base at the other point, for the opposite difference. -/
def backwardPoint (V : PolarVector n → Coord N) (q : PolarVector n) :
    ℝ × (Coord (n + 1) × Coord N) :=
  (q.1, (seamInclusion q.2.1 + q.1 • q.2.2, -V q))

/-- The polar angular form in both directions. -/
def symmetrisedPolar (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : ℝ)
    (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N) (V : PolarVector n → Coord N)
    (q : PolarVector n) : PolarVector n [⋀^Fin n]→L[ℝ] ℝ :=
  polarPullback g U c A (backwardPoint V) q +
    (-1 : ℝ) ^ (n + 1) • polarPullback g U c A (forwardPoint V) q

/-- The velocities of the two maps. -/
theorem fderiv_endPoints {V : PolarVector n → Coord N} (hV : ContDiff ℝ ∞ V)
    (q v : PolarVector n) :
    fderiv ℝ (forwardPoint V) q v = (v.1, (seamInclusion v.2.1, fderiv ℝ V q v)) ∧
      fderiv ℝ (backwardPoint V) q v =
        (v.1, (seamInclusion v.2.1 + (v.1 • q.2.2 + q.1 • v.2.2), -fderiv ℝ V q v)) := by
  let pz : PolarVector n →L[ℝ] Coord (n + 1) := seamInclusion.comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × Coord (n + 1))))
  let pθ : PolarVector n →L[ℝ] Coord (n + 1) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × Coord (n + 1)))
  have hDV := ((hV.differentiable (by simp)) q).hasFDerivAt
  have h1 : HasFDerivAt (forwardPoint V) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (pz.hasFDerivAt.prodMk hDV)
  have h2 : HasFDerivAt (backwardPoint V) _ q := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((pz.hasFDerivAt.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul pθ.hasFDerivAt)).prodMk
      hDV.neg)
  rw [h1.fderiv, h2.fderiv]
  refine ⟨rfl, Prod.ext rfl (Prod.ext ?_ rfl)⟩
  show seamInclusion v.2.1 + (q.1 • v.2.2 + v.1 • q.2.2) = _
  rw [add_comm (q.1 • v.2.2)]

variable (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ εg)
include hg hε

/-- The polar angular form at radius zero. -/
theorem fieldPolar_zero_apply (c : ℝ) {A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N}
    {b : Coord (n + 1)} (hA : A b ∈ immersive) {u : Coord N} (hu : rangeProj (A b) u ≠ 0)
    (v : Fin n → ℝ × (Coord (n + 1) × Coord N)) :
    fieldPolar g U (fun _ => c) A (0, (b, u)) v =
      c * universalEdge g (A b) u fun i => (normalMotion U A b (v i).2.1, (v i).2.2) :=
  congrArg (c * ·) (radialValue_thomValue_eq hg hε (δ := jetField U A 0 b) hA
    (by simp [jetField]) hu fun i => (v i).2)

/-- The polar angular form is smooth along a map into its domain. -/
theorem contDiffOn_polarPullback (c : ℝ) {A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hAi : ∀ x ∈ U, A x ∈ immersive)
    {P : PolarVector n → ℝ × (Coord (n + 1) × Coord N)} (hP : ContDiff ℝ ∞ P)
    {O : Set (PolarVector n)}
    (hO : ∀ q ∈ O, (P q).2.1 ∈ U ∧ rangeProj (A (P q).2.1) (P q).2.2 ≠ 0) :
    ContDiffOn ℝ ∞ (polarPullback g U c A P) O := by
  have h : ContDiffOn ℝ ∞ (fieldPolar g U (fun _ => c) A) (univ ×ˢ localDomain U A) :=
    ((Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((contDiffOn_polarLocal hg hε hU.uniqueDiffOn hA hAi
        (contDiffOn_const (c := (0 : Coord N)))).prodMk
          (contDiffOn_const
            (c := ContinuousLinearMap.snd ℝ ℝ (Coord (n + 1) × Coord N))))).const_smul c)
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((h.comp hP.contDiffOn fun q hq =>
      ⟨mem_univ _, ⟨(hO q hq).1, mem_univ _⟩, (hO q hq).2⟩).prodMk
        (hP.fderiv_right (by simp)).contDiffOn)

variable {G : Coord (n + 1) → Coord N} {ν : Coord N} {V : PolarVector n → Coord N}
  (hV : ContDiff ℝ ∞ V) (hF : IsSeamChart G ν (heightForm n) U) (c : ℝ)

include hV hF

/-- The forms in both directions extend the mean of the angular form. -/
theorem germPair_eq_symmetrisedPolar {q : PolarVector n} (hρ : 0 < q.1)
    (hb₁ : seamInclusion q.2.1 ∈ U) (hb₂ : seamInclusion q.2.1 + q.1 • q.2.2 ∈ U)
    (hn₁ : rangeProj (imageDeriv G ν (seamInclusion q.2.1)) (V q) ≠ 0)
    (hn₂ : rangeProj (imageDeriv G ν (seamInclusion q.2.1 + q.1 • q.2.2)) (-V q) ≠ 0)
    (himg : seamImage G ν (seamInclusion q.2.1 + q.1 • q.2.2) -
      seamImage G ν (seamInclusion q.2.1) = q.1 • V q)
    (hvel : ∀ v : PolarVector n, imageDeriv G ν (seamInclusion q.2.1 + q.1 • q.2.2)
        (seamInclusion v.2.1 + (v.1 • q.2.2 + q.1 • v.2.2)) -
          imageDeriv G ν (seamInclusion q.2.1) (seamInclusion v.2.1) =
        v.1 • V q + q.1 • fderiv ℝ V q v)
    (v : Fin n → PolarVector n) :
    germPair g U c G ν (q.2.1, q.1 • q.2.2)
        (fun i => ((v i).2.1, (v i).1 • q.2.2 + q.1 • (v i).2.2)) =
      symmetrisedPolar g U c (imageDeriv G ν) V q v := by
  set A := imageDeriv G ν
  set s : ℝ := (-1) ^ (n + 1)
  have hpol : ∀ b ∈ U, ∀ W, rangeProj (A b) W ≠ 0 →
      ∀ u : Fin n → ℝ × (Coord (n + 1) × Coord N),
        fieldAngular g U (fun _ => c) A (b, q.1 • W)
            (fun i => ((u i).2.1, (u i).1 • W + q.1 • (u i).2.2)) =
          fieldPolar g U (fun _ => c) A (q.1, (b, W)) u := fun b hb W hW u =>
    (isPairModel_field hg hε continuousOn_const (convex_singleton b) isCompact_singleton
      (singleton_subset_iff.2 hb) hF.isOpen hF.contDiffOn_seamDeriv hF.immersive
      hF.contDiffOn).polar_law q.1 hρ b rfl W hW u
  refine congrArg₂ (fun x y => x + s * y) ?_ ?_
  · refine Eq.trans ?_ (hpol _ hb₂ (-V q) hn₂ fun i => fderiv ℝ (backwardPoint V) q (v i))
    refine (congrArg₂ (fun (x : Coord N) (y : Fin n → Coord (n + 1) × Coord N) =>
        fieldAngular g U (fun _ => c) A (seamInclusion q.2.1 + q.1 • q.2.2, x) y)
      (show seamImage G ν (seamInclusion q.2.1) -
        seamImage G ν (seamInclusion q.2.1 + q.1 • q.2.2) = q.1 • -V q by
          rw [smul_neg, ← himg, neg_sub]) (funext fun i => ?_) :)
    rw [(fderiv_endPoints hV q (v i)).2]
    refine Prod.ext rfl ?_
    show A (seamInclusion q.2.1) (seamInclusion (v i).2.1) -
      A (seamInclusion q.2.1 + q.1 • q.2.2) _ = _
    rw [smul_neg, smul_neg, ← neg_add, ← hvel (v i), neg_sub]
    rfl
  · refine Eq.trans ?_ (hpol _ hb₁ (V q) hn₁ fun i => fderiv ℝ (forwardPoint V) q (v i))
    refine (congrArg₂ (fun (x : Coord N) (y : Fin n → Coord (n + 1) × Coord N) =>
        fieldAngular g U (fun _ => c) A (seamInclusion q.2.1, x) y)
      himg (funext fun i => ?_) :)
    rw [(fderiv_endPoints hV q (v i)).1]
    refine Prod.ext rfl ?_
    show A (seamInclusion q.2.1 + q.1 • q.2.2) _ - A (seamInclusion q.2.1) _ = _
    rw [← hvel (v i)]
    rfl

/-- At radius zero they are the flat edge in both directions. -/
theorem symmetrisedPolar_zero {z : EuclideanSpace ℝ (Fin n)} {θ : Coord (n + 1)}
    (hb : seamInclusion z ∈ U)
    (hn₁ : rangeProj (imageDeriv G ν (seamInclusion z)) (V (0, (z, θ))) ≠ 0)
    (hV0 : V (0, (z, θ)) = imageDeriv G ν (seamInclusion z) θ)
    (hDV : ∀ (ż : EuclideanSpace ℝ (Fin n)) (θ' : Coord (n + 1)),
      leftInv (imageDeriv G ν (seamInclusion z)) (fderiv ℝ V (0, (z, θ)) (0, (ż, θ'))) =
        θ' + germShear G ν z θ ż)
    (ξ : Fin n → SeamPair n) :
    symmetrisedPolar g U c (imageDeriv G ν) V (0, (z, θ)) (fun i => (0, ξ i)) =
      c * symmetricPolar g (imageDeriv G ν (seamInclusion z)) ((-1) ^ (n + 1)) θ fun i =>
        (normalMotion U (imageDeriv G ν) (seamInclusion z) (seamInclusion (ξ i).1),
          (ξ i).2 + germShear G ν z θ (ξ i).1) := by
  set A := imageDeriv G ν
  set s : ℝ := (-1) ^ (n + 1)
  have hA : A (seamInclusion z) ∈ immersive := hF.immersive _ hb
  rw [hV0] at hn₁
  have hn₂ : rangeProj (A (seamInclusion z)) (-A (seamInclusion z) θ) ≠ 0 := by simpa using hn₁
  rw [symmetricPolar_apply, mul_add, mul_left_comm]
  have hv₁ : (fun i => fderiv ℝ (forwardPoint V) (0, (z, θ)) (0, ξ i)) = fun i =>
      ((0 : ℝ), (seamInclusion (ξ i).1, fderiv ℝ V (0, (z, θ)) (0, ξ i))) :=
    funext fun i => (fderiv_endPoints hV _ _).1
  have hv₂ : (fun i => fderiv ℝ (backwardPoint V) (0, (z, θ)) (0, ξ i)) = fun i =>
      ((0 : ℝ), (seamInclusion (ξ i).1, -fderiv ℝ V (0, (z, θ)) (0, ξ i))) :=
    funext fun i => (fderiv_endPoints hV _ _).2.trans (by simp)
  show fieldPolar g U (fun _ => c) A (backwardPoint V (0, (z, θ)))
      (fun i => fderiv ℝ (backwardPoint V) (0, (z, θ)) (0, ξ i)) +
    s * fieldPolar g U (fun _ => c) A (forwardPoint V (0, (z, θ)))
      (fun i => fderiv ℝ (forwardPoint V) (0, (z, θ)) (0, ξ i)) = _
  rw [hv₁, hv₂, show backwardPoint V (0, (z, θ)) =
      ((0 : ℝ), (seamInclusion z, -A (seamInclusion z) θ)) by simp [backwardPoint, hV0],
    show forwardPoint V (0, (z, θ)) = ((0 : ℝ), (seamInclusion z, A (seamInclusion z) θ)) by
      simp [forwardPoint, hV0],
    fieldPolar_zero_apply hg hε c hA hn₂, fieldPolar_zero_apply hg hε c hA hn₁]
  refine congrArg₂ (fun x y => x + s * (c * y))
    (congrArg (c * ·) (universalEdge_congr hg hε hA hn₂ (fun i => rfl) fun i => ?_))
    (universalEdge_congr hg hε hA hn₁ (fun i => rfl) fun i => ?_)
  · rw [map_neg, map_neg, leftInv_apply_self hA]
    exact congrArg Neg.neg (hDV (ξ i).1 (ξ i).2)
  · rw [leftInv_apply_self hA]
    exact hDV (ξ i).1 (ξ i).2

omit hV in
/-- **The image germ in polar coordinates**: it extends to a polar kernel, and over every seam
point near `z₀` it is at radius zero the flat germ. -/
theorem exists_germKernel_polar (hGh : ∀ x, G x = G (seamInclusion (horizontal x)))
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : seamInclusion z₀ ∈ U) :
    ∃ (ε : ℝ) (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (L : ℝ),
      0 < ε ∧ IsPolarKernel Φ ε z₀ L ∧ HasPolarLaw (germKernel g U c G ν) Φ ε z₀ ∧
      ∀ w ∈ closedBall z₀ ε, seamInclusion w ∈ U ∧
        HasFlatPart Φ
          (fun θ => c • germFlat g (imageDeriv G ν (seamInclusion w)) ((-1) ^ (n + 1)) θ)
          ((normalMotion U (imageDeriv G ν) (seamInclusion w)).comp seamInclusion)
          (germShear G ν w) w := by
  set A := imageDeriv G ν
  set s : ℝ := (-1) ^ (n + 1)
  obtain ⟨V, O, hV, hO, hK, hq⟩ := exists_seamQuotient hF hGh hz₀
  set Φs := symmetrisedPolar g U c A V
  let M : PolarVector n →L[ℝ] PolarVector n :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap reflectPair
  let Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ := fun q =>
    Φs q - (Φs (M q)).compContinuousLinearMap M
  have hflat : ∀ (z : EuclideanSpace ℝ (Fin n)) (θ : Coord (n + 1)), (0, (z, θ)) ∈ O →
      ∀ ξ : Fin n → SeamPair n, Φs (0, (z, θ)) (fun i => (0, ξ i)) =
        c * symmetricPolar g (A (seamInclusion z)) s θ fun i =>
          (normalMotion U A (seamInclusion z) (seamInclusion (ξ i).1),
            (ξ i).2 + germShear G ν z θ (ξ i).1) := fun z θ h =>
    symmetrisedPolar_zero hg hε hV hF c (hq _ h).1.1 (hq _ h).2.1.1 ((hq _ h).2.2.2.2 rfl).1
      ((hq _ h).2.2.2.2 rfl).2
  have hlaw : ∀ q ∈ O, 0 < q.1 → ∀ v : Fin n → PolarVector n,
      germPair g U c G ν (q.2.1, q.1 • q.2.2)
        (fun i => ((v i).2.1, (v i).1 • q.2.2 + q.1 • (v i).2.2)) = Φs q v := fun q h hρ =>
    germPair_eq_symmetrisedPolar hg hε hV hF c hρ (hq q h).1.1 (hq q h).1.2 (hq q h).2.1.1
      (hq q h).2.1.2 (hq q h).2.2.1 (hq q h).2.2.2.1
  set O' := O ∩ M ⁻¹' O
  have hO' : IsOpen O' := hO.inter (hO.preimage M.continuous)
  have hflat' : ∀ (z : EuclideanSpace ℝ (Fin n)) (θ : Coord (n + 1)), (0, (z, θ)) ∈ O' →
      ∀ ξ : Fin n → SeamPair n, Φ (0, (z, θ)) (fun i => (0, ξ i)) =
        c * germFlat g (A (seamInclusion z)) s θ fun i =>
          (normalMotion U A (seamInclusion z) (seamInclusion (ξ i).1),
            (ξ i).2 + germShear G ν z θ (ξ i).1) := by
    intro z θ hqO ξ
    have hb := (hq _ hqO.1).1.1
    have hM : M (0, (z, θ)) = (0, (z, mirror θ)) := rfl
    have hO₂ : (0, (z, mirror θ)) ∈ O := hqO.2
    show Φs _ _ - Φs (M (0, (z, θ))) (fun i => M (0, ξ i)) = _
    rw [hM, hflat z θ hqO.1, show (fun i => M (0, ξ i)) = fun i => (0, ((ξ i).1, mirror (ξ i).2))
      from rfl, hflat z (mirror θ) hO₂ fun i => ((ξ i).1, mirror (ξ i).2), germFlat_apply, mul_sub]
    refine congrArg₂ (· - ·) rfl (congrArg (c * ·) (congrArg _ (funext fun i => Prod.ext rfl ?_)))
    obtain ⟨hΓ0, hΓ⟩ := germShear_mirror hF hGh (w := z) hb θ (ξ i).1
    simp only [hΓ, map_add, mirror_eq_self hΓ0]
  have hsmooth : ContDiffOn ℝ ∞ Φ O' := by
    have hs : ContDiffOn ℝ ∞ Φs O := by
      have hPs : ContDiff ℝ ∞ (forwardPoint V) ∧ ContDiff ℝ ∞ (backwardPoint V) :=
        ⟨by unfold forwardPoint; fun_prop, by unfold backwardPoint; fun_prop⟩
      exact (contDiffOn_polarPullback hg hε c hF.isOpen hF.contDiffOn_seamDeriv hF.immersive hPs.2
          fun q h => ⟨(hq q h).1.2, (hq q h).2.1.2⟩).add
        ((contDiffOn_polarPullback hg hε c hF.isOpen hF.contDiffOn_seamDeriv hF.immersive hPs.1
          fun q h => ⟨(hq q h).1.1, (hq q h).2.1.1⟩).const_smul s)
    exact (hs.mono inter_subset_left).sub
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hs.comp M.contDiff.contDiffOn inter_subset_right).prodMk (contDiffOn_const (c := M))))
  -- the tube
  obtain ⟨ε, hε0, hεO⟩ := (isCompact_singleton (x := (0 : ℝ))).prod
    ((isCompact_singleton (x := z₀)).prod (isCompact_sphere (0 : Coord (n + 1)) 1))
    |>.exists_cthickening_subset_open hO' (by
      rintro ⟨ρ, z, θ⟩ ⟨hρ, hz, hθ⟩
      obtain rfl : ρ = 0 := hρ
      obtain rfl : z = z₀ := hz
      rw [mem_sphere_zero_iff_norm] at hθ
      exact ⟨hK θ hθ, hK (mirror θ) ((norm_mirror θ).trans hθ)⟩)
  have hdom : polarDomain ε z₀ ⊆ O' := by
    rintro ⟨ρ, z, θ⟩ ⟨⟨hρ0, hρ1⟩, hz, hθ, -⟩
    refine hεO (mem_cthickening_of_dist_le _ (0, (z₀, θ)) ε _
      ⟨rfl, rfl, mem_sphere_zero_iff_norm.2 hθ⟩ ?_)
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hρ0]
    exact max_le hρ1 (max_le (mem_closedBall.1 hz) hε0.le)
  have hcpt : IsCompact (polarDomain ε z₀) := by
    refine isCompact_Icc.prod ((isCompact_closedBall z₀ ε).prod ?_)
    have h : {θ : Coord (n + 1) | ‖θ‖ = 1 ∧ 0 ≤ θ 0} = sphere 0 1 ∩ {θ | 0 ≤ θ 0} := by
      ext θ
      simp
    rw [h]
    exact (isCompact_sphere 0 1).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn (hsmooth.continuousOn.mono hdom)
  obtain ⟨K, hK'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcpt
    (f := Φ) fun x hx => by
      obtain ⟨K, t, ht, hKt⟩ :=
        ((hsmooth.contDiffAt (hO'.mem_nhds (hdom hx))).of_le (by simp)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
  refine ⟨ε, Φ, max B K, hε0, ⟨le_max_of_le_right K.2,
    fun p hp => (hB p hp).trans (le_max_left _ _),
    fun p hp q hq => (hK'.norm_sub_le hp hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_, ?_⟩, ?_, ?_⟩
  · intro p _ hp0 u hu
    have hMp : M p = p := Prod.ext rfl (Prod.ext rfl (mirror_eq_self hp0))
    have hMu : (fun i => M (u i)) = u :=
      funext fun i => Prod.ext rfl (Prod.ext rfl (mirror_eq_self (hu i)))
    show Φs p u - Φs (M p) (fun i => M (u i)) = 0
    rw [hMp, hMu, sub_self]
  · intro b hb θ hθ hθ0 w
    have h1 : ((0 : ℝ), (b, θ)) ∈ O' := hdom ⟨⟨le_rfl, hε0.le⟩, hb, hθ, hθ0⟩
    have h2 : ((0 : ℝ), (b, -mirror θ)) ∈ O' :=
      hdom ⟨⟨le_rfl, hε0.le⟩, hb, by simpa using hθ, by simpa using hθ0⟩
    rw [hflat' b _ h2 fun i => (0, mirror (w i)), hflat' b _ h1 fun i => (0, w i)]
    simp only [map_zero, add_zero]
    rw [germFlat_neg_mirror]
  · intro p hp hρ _ v
    obtain ⟨hp1, hp2⟩ := hdom hp
    show _ = Φs p v - Φs (M p) (fun i => M (v i))
    rw [← hlaw p hp1 hρ v, ← hlaw (M p) hp2 hρ fun i => M (v i)]
    simp [germKernel, M, reflectPair, Function.comp_def, map_add, map_smul]
  · intro w hw
    have hn : ((0 : ℝ), (w, (normalVector : Coord (n + 1)))) ∈ O' :=
      hdom ⟨⟨le_rfl, hε0.le⟩, hw, norm_normalVector, by simp⟩
    refine ⟨(hq _ hn.1).1.1, fun θ hθ hθ0 ξ => ?_⟩
    exact hflat' w θ (hdom ⟨⟨le_rfl, hε0.le⟩, hw, hθ, hθ0.le⟩) ξ

end QuantisationTheory.BVBFV.CrossPropagator

end
