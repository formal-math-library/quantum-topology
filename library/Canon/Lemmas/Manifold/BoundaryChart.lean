import Canon.Lemmas.Manifold.Morse

/-!
# The index at a boundary point, read in any chart

At a boundary point `x` of a manifold of class `C²` modelled on the closed half-space
`{y | 0 ≤ y 0}` where the restriction of a `C²` function `f` to the boundary is critical, the
index of `f`, the number of negative eigenvalues of the second derivative on the boundary
hyperplane, can be read in any chart of the atlas around `x`.

* `Manifold.fderivWithin_fderivWithin_comp_apply`: the chain rule for the second derivative
  within sets with unique differentials.
* `Manifold.fderivWithin_fderivWithin_apply_zero_eq_zero`: a map of class `C²` of the half-space
  that preserves the boundary hyperplane has a second derivative that maps pairs of vectors of
  the hyperplane into the hyperplane.
* `Manifold.halfSpace_sigNeg_restrict_comp`: the number of negative eigenvalues of the second
  derivative on the boundary hyperplane is invariant under a change of coordinates of the
  half-space, at a point where the first derivative vanishes on the hyperplane.
* `Manifold.morseIndex_eq_of_mem_atlas_of_isBoundaryPoint`: the statement.
* `Manifold.morseIndex_comp_val_halfSpace_eq_restrict`: on the half-space, the index at a boundary
  point is the index of the restriction to the boundary hyperplane.
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

section Within

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Chain rule for the second derivative within sets with unique differentials: if `ψ` maps `s`
into `t` near `p`, then
`D² (g ∘ ψ) (p) (u, v) = D² g (ψ p) (Dψ u, Dψ v) + Dg (ψ p) (D²ψ (p) (u, v))`, all derivatives
being taken within `s` and `t`. -/
theorem fderivWithin_fderivWithin_comp_apply {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) {g : F → ℝ} {ψ : E → F} {p : E} (hp : p ∈ s)
    (hψ : ContDiffWithinAt ℝ 2 ψ s p) (hg : ContDiffWithinAt ℝ 2 g t (ψ p))
    (hst : ∀ᶠ y in 𝓝[s] p, ψ y ∈ t) (u v : E) :
    fderivWithin ℝ (fderivWithin ℝ (g ∘ ψ) s) s p u v =
      fderivWithin ℝ (fderivWithin ℝ g t) t (ψ p) (fderivWithin ℝ ψ s p u)
          (fderivWithin ℝ ψ s p v) +
        fderivWithin ℝ g t (ψ p) (fderivWithin ℝ (fderivWithin ℝ ψ s) s p u v) := by
  have hpt : ψ p ∈ t := hst.self_of_nhdsWithin hp
  have hψ1 : ∀ᶠ y in 𝓝[s] p, DifferentiableWithinAt ℝ ψ s y := by
    have h := hψ.eventually (by simp)
    rw [insert_eq_of_mem hp] at h
    filter_upwards [h] with y hy
    exact hy.differentiableWithinAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝[t] (ψ p), DifferentiableWithinAt ℝ g t z := by
    have h := hg.eventually (by simp)
    rw [insert_eq_of_mem hpt] at h
    filter_upwards [h] with y hy
    exact hy.differentiableWithinAt (by norm_num)
  have htend : Tendsto ψ (𝓝[s] p) (𝓝[t] (ψ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hψ.continuousWithinAt, hst⟩
  have hg1' : ∀ᶠ y in 𝓝[s] p, DifferentiableWithinAt ℝ g t (ψ y) := htend.eventually hg1
  have hst' : ∀ᶠ y in 𝓝[s] p, ∀ᶠ z in 𝓝[s] y, ψ z ∈ t := eventually_eventually_nhdsWithin.2 hst
  have heq : fderivWithin ℝ (g ∘ ψ) s =ᶠ[𝓝[s] p]
      fun y => (fderivWithin ℝ g t (ψ y)).comp (fderivWithin ℝ ψ s y) := by
    filter_upwards [hψ1, hg1', hst', self_mem_nhdsWithin] with y hy hy' hyt hys
    have ht' : Tendsto ψ (𝓝[s] y) (𝓝[t] (ψ y)) :=
      tendsto_nhdsWithin_iff.2 ⟨hy.continuousWithinAt, hyt⟩
    exact (hy'.hasFDerivWithinAt.comp_of_tendsto y hy.hasFDerivWithinAt ht').fderivWithin
      (hs y hys)
  rw [heq.fderivWithin_eq (heq.self_of_nhdsWithin hp)]
  have hA : HasFDerivWithinAt (fun y => fderivWithin ℝ g t (ψ y))
      ((fderivWithin ℝ (fderivWithin ℝ g t) t (ψ p)).comp (fderivWithin ℝ ψ s p)) s p := by
    have h1 : DifferentiableWithinAt ℝ (fderivWithin ℝ g t) t (ψ p) :=
      (hg.fderivWithin_right ht (m := 1) (by norm_num) hpt).differentiableWithinAt (by norm_num)
    exact h1.hasFDerivWithinAt.comp_of_tendsto p
      (hψ.differentiableWithinAt (by norm_num)).hasFDerivWithinAt htend
  have hL : HasFDerivWithinAt (fun y => fderivWithin ℝ ψ s y)
      (fderivWithin ℝ (fderivWithin ℝ ψ s) s p) s p :=
    ((hψ.fderivWithin_right hs (m := 1) (by norm_num) hp).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
  have := (hA.clm_comp hL).fderivWithin (hs p hp)
  rw [this]
  simp [add_comm]

/-- If the line `t ↦ p + t • v` stays in the set `s` for small `t`, and the derivative of `ψ`
within `s` in the direction `u` stays in the kernel of the linear form `ℓ` along it for small
`t`, then the second derivative of `ψ` within `s` at `p` maps the pair `(v, u)` into the kernel
of `ℓ`. -/
theorem apply_fderivWithin_fderivWithin_eq_zero {s : Set E} {ψ : E → F} (ℓ : F →L[ℝ] ℝ)
    {p u v : E} (hs' : UniqueDiffOn ℝ s) (hp : p ∈ s) (hψ : ContDiffWithinAt ℝ 2 ψ s p)
    (hs : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ s)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, ℓ (fderivWithin ℝ ψ s (p + t • v) u) = 0) :
    ℓ (fderivWithin ℝ (fderivWithin ℝ ψ s) s p v u) = 0 := by
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ ψ s) s p :=
    (hψ.fderivWithin_right (m := 1) hs' (by norm_num) hp).differentiableWithinAt (by norm_num)
  have h : HasFDerivWithinAt (fun y => ℓ (fderivWithin ℝ ψ s y u))
      ((ℓ.comp (ContinuousLinearMap.apply ℝ F u)).comp
        (fderivWithin ℝ (fderivWithin ℝ ψ s) s p)) s p :=
    (ℓ.comp (ContinuousLinearMap.apply ℝ F u)).hasFDerivAt.comp_hasFDerivWithinAt p
      hd.hasFDerivWithinAt
  simpa using apply_eq_zero_of_eventually_const (u := v) (c := 0) h hs hc

end Within

section HalfSpace

variable {n : ℕ} [NeZero n]

/-- A point of the boundary hyperplane of the closed half-space, moved in a direction of the
hyperplane, stays in the hyperplane and in the half-space. -/
theorem add_smul_mem_range_halfSpace {q w : EuclideanSpace ℝ (Fin n)} (hq : q 0 = 0)
    (hw : w 0 = 0) (t : ℝ) : (q + t • w) 0 = 0 ∧ q + t • w ∈ range (𝓡∂ n) := by
  have h0 : (q + t • w) 0 = 0 := by simp [hq, hw]
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact ⟨h0, h0.ge⟩

/-- A line through a point of the boundary hyperplane of the closed half-space, in a direction
of the hyperplane, tends to the point within the half-space. -/
theorem tendsto_add_smul_nhdsWithin_range_halfSpace {q w : EuclideanSpace ℝ (Fin n)}
    (hq : q 0 = 0) (hw : w 0 = 0) :
    Tendsto (fun t : ℝ => q + t • w) (𝓝 0) (𝓝[range (𝓡∂ n)] q) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun t => (add_smul_mem_range_halfSpace hq hw t).2)
  have hcont : Continuous fun t : ℝ => q + t • w := by fun_prop
  simpa using hcont.tendsto 0

/-- If a map `ψ` of the closed half-space, differentiable within the half-space at the boundary
point `q`, maps the boundary hyperplane into itself near `q`, then its derivative at `q` maps
the directions of the hyperplane into the hyperplane. -/
theorem fderivWithin_apply_zero_eq_zero {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q u : EuclideanSpace ℝ (Fin n)} (hq : q 0 = 0) (hu : u 0 = 0)
    (hψ : DifferentiableWithinAt ℝ ψ (range (𝓡∂ n)) q)
    (hb : ∀ᶠ y in 𝓝[range (𝓡∂ n)] q, y 0 = 0 → ψ y 0 = 0) :
    fderivWithin ℝ ψ (range (𝓡∂ n)) q u 0 = 0 := by
  have h : HasFDerivWithinAt (fun y => ψ y 0)
      ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (fderivWithin ℝ ψ (range (𝓡∂ n)) q)) (range (𝓡∂ n)) q :=
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasFDerivWithinAt q hψ.hasFDerivWithinAt
  refine apply_eq_zero_of_eventually_const (c := 0) h
    (Eventually.of_forall fun t => (add_smul_mem_range_halfSpace hq hu t).2) ?_
  exact ((tendsto_add_smul_nhdsWithin_range_halfSpace hq hu).eventually hb).mono
    fun t ht => ht (add_smul_mem_range_halfSpace hq hu t).1

/-- If a map `ψ` of the closed half-space, of class `C²` within the half-space at the boundary
point `p`, maps the boundary hyperplane into itself near `p`, then its second derivative at `p`
maps the pairs of directions of the hyperplane into the hyperplane. -/
theorem fderivWithin_fderivWithin_apply_zero_eq_zero
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p u v : EuclideanSpace ℝ (Fin n)} (hp : p 0 = 0) (hu : u 0 = 0) (hv : v 0 = 0)
    (hψ : ContDiffWithinAt ℝ 2 ψ (range (𝓡∂ n)) p)
    (hb : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, y 0 = 0 → ψ y 0 = 0) :
    fderivWithin ℝ (fderivWithin ℝ ψ (range (𝓡∂ n))) (range (𝓡∂ n)) p v u 0 = 0 := by
  have hpS : p ∈ range (𝓡∂ n) := by
    simpa using (add_smul_mem_range_halfSpace hp hp 0).2
  have hdiff : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, DifferentiableWithinAt ℝ ψ (range (𝓡∂ n)) y := by
    have h := hψ.eventually (by simp)
    rw [insert_eq_of_mem hpS] at h
    exact h.mono fun y hy => hy.differentiableWithinAt (by norm_num)
  have hder : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, y 0 = 0 →
      fderivWithin ℝ ψ (range (𝓡∂ n)) y u 0 = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hb, hdiff] with y hy hyd hy0
    exact fderivWithin_apply_zero_eq_zero hy0 hu hyd hy
  refine apply_fderivWithin_fderivWithin_eq_zero
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (𝓡∂ n).uniqueDiffOn hpS
    hψ (Eventually.of_forall fun t => (add_smul_mem_range_halfSpace hp hv t).2) ?_
  exact ((tendsto_add_smul_nhdsWithin_range_halfSpace hp hv).eventually hder).mono
    fun t ht => ht (add_smul_mem_range_halfSpace hp hv t).1

/-- **The derivatives of a change of coordinates at a boundary point.**  Let `ψ` be a map of
the closed half-space, differentiable at the boundary point `p`, with a differentiable inverse
`χ` near `ψ p`, such that `ψ` and `χ` preserve the boundary hyperplane.  Then the derivatives of
`ψ` at `p` and of `χ` at `ψ p` are inverse to each other, and they map the directions of the
boundary hyperplane into the hyperplane.  All derivatives are taken within the half-space. -/
theorem halfSpace_coordChange_fderivWithin
    {ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p 0 = 0) (hq : ψ p 0 = 0)
    (hψ : DifferentiableWithinAt ℝ ψ (range (𝓡∂ n)) p)
    (hχ : DifferentiableWithinAt ℝ χ (range (𝓡∂ n)) (ψ p))
    (hst : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, ψ y ∈ range (𝓡∂ n))
    (hts : ∀ᶠ z in 𝓝[range (𝓡∂ n)] (ψ p), χ z ∈ range (𝓡∂ n))
    (h1 : χ ∘ ψ =ᶠ[𝓝[range (𝓡∂ n)] p] id) (h2 : ψ ∘ χ =ᶠ[𝓝[range (𝓡∂ n)] (ψ p)] id)
    (hb : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, y 0 = 0 → ψ y 0 = 0)
    (hb' : ∀ᶠ z in 𝓝[range (𝓡∂ n)] (ψ p), z 0 = 0 → χ z 0 = 0) :
    (∀ u, fderivWithin ℝ χ (range (𝓡∂ n)) (ψ p) (fderivWithin ℝ ψ (range (𝓡∂ n)) p u) = u) ∧
      (∀ w, fderivWithin ℝ ψ (range (𝓡∂ n)) p (fderivWithin ℝ χ (range (𝓡∂ n)) (ψ p) w) = w) ∧
      (∀ u : EuclideanSpace ℝ (Fin n), u 0 = 0 →
        fderivWithin ℝ ψ (range (𝓡∂ n)) p u 0 = 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin n), w 0 = 0 →
        fderivWithin ℝ χ (range (𝓡∂ n)) (ψ p) w 0 = 0 := by
  have hS : UniqueDiffOn ℝ (range (𝓡∂ n)) := (𝓡∂ n).uniqueDiffOn
  have hpS : p ∈ range (𝓡∂ n) := by simpa using (add_smul_mem_range_halfSpace hp hp 0).2
  have hqS : ψ p ∈ range (𝓡∂ n) := hst.self_of_nhdsWithin hpS
  have hχp : χ (ψ p) = p := h1.self_of_nhdsWithin hpS
  have htend : Tendsto ψ (𝓝[range (𝓡∂ n)] p) (𝓝[range (𝓡∂ n)] (ψ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hψ.continuousWithinAt, hst⟩
  have htend' : Tendsto χ (𝓝[range (𝓡∂ n)] (ψ p)) (𝓝[range (𝓡∂ n)] (χ (ψ p))) :=
    tendsto_nhdsWithin_iff.2 ⟨hχ.continuousWithinAt, hts⟩
  refine ⟨fun u => ?_, fun w => ?_, fun u hu => fderivWithin_apply_zero_eq_zero hp hu hψ hb,
    fun w hw => fderivWithin_apply_zero_eq_zero hq hw hχ hb'⟩
  · have h := h1.fderivWithin_eq (𝕜 := ℝ) (h1.self_of_nhdsWithin hpS)
    rw [(hχ.hasFDerivWithinAt.comp_of_tendsto p hψ.hasFDerivWithinAt htend).fderivWithin
      (hS p hpS), fderivWithin_id (hS p hpS)] at h
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h
  · have h := h2.fderivWithin_eq (𝕜 := ℝ) (h2.self_of_nhdsWithin hqS)
    have hψd' : DifferentiableWithinAt ℝ ψ (range (𝓡∂ n)) (χ (ψ p)) := by rw [hχp]; exact hψ
    rw [(hψd'.hasFDerivWithinAt.comp_of_tendsto (ψ p) hχ.hasFDerivWithinAt htend').fderivWithin
      (hS _ hqS), fderivWithin_id (hS _ hqS), hχp] at h
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w) h

/-- **Change of coordinates at a boundary point: the index.**  Let `ψ` be a map of the closed
half-space, of class `C²` at the boundary point `p`, with a differentiable inverse `χ` near
`q = ψ p`, such that `ψ` and `χ` preserve the boundary hyperplane, and let `G` be a function of
class `C²` at `q`.  If the derivative of `G ∘ ψ` at `p` vanishes on the boundary hyperplane, then
the restrictions to the boundary hyperplane of the second derivatives of `G ∘ ψ` at `p` and of
`G` at `q` have the same number of negative eigenvalues.  All derivatives are taken within the
half-space. -/
theorem halfSpace_sigNeg_restrict_comp {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p q : EuclideanSpace ℝ (Fin n)}
    (hp : p 0 = 0) (hq : q 0 = 0) (hψp : ψ p = q)
    (hψ : ContDiffWithinAt ℝ 2 ψ (range (𝓡∂ n)) p)
    (hχ : DifferentiableWithinAt ℝ χ (range (𝓡∂ n)) q)
    (hG : ContDiffWithinAt ℝ 2 G (range (𝓡∂ n)) q)
    (hst : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, ψ y ∈ range (𝓡∂ n))
    (hts : ∀ᶠ z in 𝓝[range (𝓡∂ n)] q, χ z ∈ range (𝓡∂ n))
    (h1 : χ ∘ ψ =ᶠ[𝓝[range (𝓡∂ n)] p] id) (h2 : ψ ∘ χ =ᶠ[𝓝[range (𝓡∂ n)] q] id)
    (hb : ∀ᶠ y in 𝓝[range (𝓡∂ n)] p, y 0 = 0 → ψ y 0 = 0)
    (hb' : ∀ᶠ z in 𝓝[range (𝓡∂ n)] q, z 0 = 0 → χ z 0 = 0)
    (hc : ∀ v : EuclideanSpace ℝ (Fin n), v 0 = 0 →
      fderivWithin ℝ (G ∘ ψ) (range (𝓡∂ n)) p v = 0) :
    sigNeg ((LinearMap.BilinMap.toQuadraticMap (fderivWithin ℝ (fderivWithin ℝ (G ∘ ψ)
        (range (𝓡∂ n))) (range (𝓡∂ n)) p).toLinearMap₁₂).restrict (LinearMap.ker
          (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))) =
      sigNeg ((LinearMap.BilinMap.toQuadraticMap (fderivWithin ℝ (fderivWithin ℝ G
        (range (𝓡∂ n))) (range (𝓡∂ n)) q).toLinearMap₁₂).restrict (LinearMap.ker
          (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))) := by
  subst hψp
  set P := LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    with hP
  have hmem : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ P ↔ v 0 = 0 := fun v => by
    rw [hP, LinearMap.mem_ker]
    rfl
  have hS : UniqueDiffOn ℝ (range (𝓡∂ n)) := (𝓡∂ n).uniqueDiffOn
  have hpS : p ∈ range (𝓡∂ n) := by simpa using (add_smul_mem_range_halfSpace hp hp 0).2
  have hψd : DifferentiableWithinAt ℝ ψ (range (𝓡∂ n)) p := hψ.differentiableWithinAt (by norm_num)
  have hGd : DifferentiableWithinAt ℝ G (range (𝓡∂ n)) (ψ p) :=
    hG.differentiableWithinAt (by norm_num)
  have htend : Tendsto ψ (𝓝[range (𝓡∂ n)] p) (𝓝[range (𝓡∂ n)] (ψ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hψd.continuousWithinAt, hst⟩
  obtain ⟨hBA, hAB, hA0, hB0⟩ :=
    halfSpace_coordChange_fderivWithin hp hq hψd hχ hst hts h1 h2 hb hb'
  have hD : fderivWithin ℝ (G ∘ ψ) (range (𝓡∂ n)) p =
      (fderivWithin ℝ G (range (𝓡∂ n)) (ψ p)).comp (fderivWithin ℝ ψ (range (𝓡∂ n)) p) :=
    (hGd.hasFDerivWithinAt.comp_of_tendsto p hψd.hasFDerivWithinAt htend).fderivWithin (hS p hpS)
  -- the derivative of `G` vanishes on the boundary hyperplane
  have hc' : ∀ w : EuclideanSpace ℝ (Fin n), w 0 = 0 →
      fderivWithin ℝ G (range (𝓡∂ n)) (ψ p) w = 0 := by
    intro w hw
    have h := hc _ (hB0 w hw)
    rwa [hD, ContinuousLinearMap.comp_apply, hAB] at h
  -- the derivative of `ψ`, a linear equivalence of the boundary hyperplane
  let A : P ≃ₗ[ℝ] P :=
    { toFun := fun u => ⟨fderivWithin ℝ ψ (range (𝓡∂ n)) p u,
        (hmem _).2 (hA0 u ((hmem _).1 u.2))⟩
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun c u => Subtype.ext (map_smul _ _ _)
      invFun := fun w => ⟨fderivWithin ℝ χ (range (𝓡∂ n)) (ψ p) w,
        (hmem _).2 (hB0 w ((hmem _).1 w.2))⟩
      left_inv := fun u => Subtype.ext (hBA u)
      right_inv := fun w => Subtype.ext (hAB w) }
  refine QuadraticMap.Equivalent.sigNeg_eq ⟨⟨A, fun u => ?_⟩⟩
  have h := fderivWithin_fderivWithin_comp_apply hS hS hpS hψ hG hst
    (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
  rw [hc' _ (fderivWithin_fderivWithin_apply_zero_eq_zero hp ((hmem _).1 u.2) ((hmem _).1 u.2)
    hψ hb), add_zero] at h
  exact h.symm

end HalfSpace

section Chart

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] {f : W → ℝ} {x : W}

/-- A point of a manifold of class `C¹` modelled on the closed half-space `{y | 0 ≤ y 0}` is a
boundary point exactly when the coordinate `0` of its image in a chart of the atlas vanishes. -/
theorem isBoundaryPoint_halfSpace_iff_of_mem_atlas [IsManifold (𝓡∂ n) 1 W]
    {e : OpenPartialHomeomorph W (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) W)
    (hx : x ∈ e.source) : (𝓡∂ n).IsBoundaryPoint x ↔ e.extend (𝓡∂ n) x 0 = 0 := by
  have hxt : e.extend (𝓡∂ n) x ∈ (e.extend (𝓡∂ n)).target :=
    (e.extend (𝓡∂ n)).map_source (by rwa [e.extend_source])
  have hcoe : e.extend (𝓡∂ n) x = (𝓡∂ n) (e x) := rfl
  rw [(𝓡∂ n).isBoundaryPoint_iff_of_mem_atlas (n := 1) one_ne_zero he hx]
  constructor
  · intro h
    by_contra hne
    refine h.2 ?_
    rw [hcoe]
    refine e.mem_interior_extend_target (e.map_source hx) ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    have h0 : (0 : ℝ) ≤ (𝓡∂ n) (e x) 0 := (e x).2
    exact lt_of_le_of_ne h0 (Ne.symm (hcoe ▸ hne))
  · intro h0
    refine ⟨subset_closure hxt, fun hint => ?_⟩
    have h2 : e.extend (𝓡∂ n) x ∈ interior (range (𝓡∂ n)) :=
      interior_mono (e.extend_target_subset_range (I := 𝓡∂ n)) hint
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h2
    exact (ne_of_gt h2) h0

/-- **Change of chart at a boundary point.**  Let `x` be a boundary point of a manifold of class
`C²` modelled on the closed half-space `{y | 0 ≤ y 0}`, `e` a chart of the atlas around `x` and
`f` a function of class `C²` at `x`.  Then `f` read in the preferred chart at `x` is, near the
image `p` of `x`, the composition of `f` read in the chart `e`, a function of class `C²` at the
image `q` of `x` in `e`, with a map `ψ` of the half-space of class `C²` at `p` that sends `p` to
`q`, has an inverse `χ` of class `C²` near `q`, and preserves the boundary hyperplane, as does
`χ`. -/
theorem exists_coordChange_of_mem_atlas_of_isBoundaryPoint [IsManifold (𝓡∂ n) 2 W]
    {e : OpenPartialHomeomorph W (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) W)
    (hx : x ∈ e.source) (hb : (𝓡∂ n).IsBoundaryPoint x)
    (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) 2 f x) :
    ∃ ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      extChartAt (𝓡∂ n) x x 0 = 0 ∧ e.extend (𝓡∂ n) x 0 = 0 ∧
      ψ (extChartAt (𝓡∂ n) x x) = e.extend (𝓡∂ n) x ∧
      ContDiffWithinAt ℝ 2 ψ (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) ∧
      ContDiffWithinAt ℝ 2 χ (range (𝓡∂ n)) (e.extend (𝓡∂ n) x) ∧
      ContDiffWithinAt ℝ 2 (f ∘ (e.extend (𝓡∂ n)).symm) (range (𝓡∂ n)) (e.extend (𝓡∂ n) x) ∧
      (∀ᶠ y in 𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x), ψ y ∈ range (𝓡∂ n)) ∧
      (∀ᶠ z in 𝓝[range (𝓡∂ n)] (e.extend (𝓡∂ n) x), χ z ∈ range (𝓡∂ n)) ∧
      χ ∘ ψ =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)] id ∧
      ψ ∘ χ =ᶠ[𝓝[range (𝓡∂ n)] (e.extend (𝓡∂ n) x)] id ∧
      (∀ᶠ y in 𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x), y 0 = 0 → ψ y 0 = 0) ∧
      (∀ᶠ z in 𝓝[range (𝓡∂ n)] (e.extend (𝓡∂ n) x), z 0 = 0 → χ z 0 = 0) ∧
      f ∘ (extChartAt (𝓡∂ n) x).symm =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)]
        (f ∘ (e.extend (𝓡∂ n)).symm) ∘ ψ := by
  have hc : chartAt (EuclideanHalfSpace n) x ∈ atlas (EuclideanHalfSpace n) W :=
    chart_mem_atlas _ x
  have hxc : x ∈ (chartAt (EuclideanHalfSpace n) x).source := mem_chart_source _ x
  have hφ : extChartAt (𝓡∂ n) x = (chartAt (EuclideanHalfSpace n) x).extend (𝓡∂ n) := rfl
  have : IsManifold (𝓡∂ n) 1 W := IsManifold.of_le (n := 2) (by norm_num)
  have hp0 : extChartAt (𝓡∂ n) x x 0 = 0 := isBoundaryPoint_halfSpace_iff.1 hb
  have hq0 : e.extend (𝓡∂ n) x 0 = 0 := (isBoundaryPoint_halfSpace_iff_of_mem_atlas he hx).1 hb
  -- the transition maps
  have hψp : (𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) x) e
      (extChartAt (𝓡∂ n) x x) = e.extend (𝓡∂ n) x := by
    show e.extend (𝓡∂ n) ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x)) = _
    rw [extChartAt_to_inv]
  have hψ : ContDiffWithinAt ℝ 2 ((𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) x) e)
      (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) :=
    (𝓡∂ n).contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas hc)
      (IsManifold.subset_maximalAtlas he) hxc hx
  have hχ : ContDiffWithinAt ℝ 2 ((𝓡∂ n).extendCoordChange e (chartAt (EuclideanHalfSpace n) x))
      (range (𝓡∂ n)) (e.extend (𝓡∂ n) x) :=
    (𝓡∂ n).contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas he)
      (IsManifold.subset_maximalAtlas hc) hx hxc
  have hs1 : ((𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) x) e).source ∈
      𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x) :=
    (𝓡∂ n).extendCoordChange_source_mem_nhdsWithin' hxc hx
  have hs2 : ((𝓡∂ n).extendCoordChange e (chartAt (EuclideanHalfSpace n) x)).source ∈
      𝓝[range (𝓡∂ n)] (e.extend (𝓡∂ n) x) :=
    (𝓡∂ n).extendCoordChange_source_mem_nhdsWithin' hx hxc
  -- a transition map sends the boundary hyperplane into itself
  have hbd : ∀ {e₁ e₂ : OpenPartialHomeomorph W (EuclideanHalfSpace n)},
      e₁ ∈ atlas (EuclideanHalfSpace n) W → e₂ ∈ atlas (EuclideanHalfSpace n) W →
      ∀ y ∈ ((𝓡∂ n).extendCoordChange e₁ e₂).source, y 0 = 0 →
        (𝓡∂ n).extendCoordChange e₁ e₂ y 0 = 0 := by
    intro e₁ e₂ he₁ he₂ y hy hy0
    have hy1 : y ∈ (e₁.extend (𝓡∂ n)).target := hy.1
    have hy2 : (e₁.extend (𝓡∂ n)).symm y ∈ (e₂.extend (𝓡∂ n)).source := hy.2
    have hz1 : (e₁.extend (𝓡∂ n)).symm y ∈ e₁.source := by
      have := (e₁.extend (𝓡∂ n)).map_target hy1
      rwa [e₁.extend_source] at this
    have hz2 : (e₁.extend (𝓡∂ n)).symm y ∈ e₂.source := by rwa [e₂.extend_source] at hy2
    have hzb : (𝓡∂ n).IsBoundaryPoint ((e₁.extend (𝓡∂ n)).symm y) := by
      rw [isBoundaryPoint_halfSpace_iff_of_mem_atlas he₁ hz1, (e₁.extend (𝓡∂ n)).right_inv hy1]
      exact hy0
    exact (isBoundaryPoint_halfSpace_iff_of_mem_atlas he₂ hz2).1 hzb
  -- the function read in the chart `e`
  have hG : ContDiffWithinAt ℝ 2 (f ∘ (e.extend (𝓡∂ n)).symm) (range (𝓡∂ n))
      (e.extend (𝓡∂ n) x) := by
    have h := ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
      (IsManifold.chart_mem_maximalAtlas (f x)) hx (mem_chart_source ℝ (f x))).1 hf).2
    have hw : (chartAt ℝ (f x)).extend 𝓘(ℝ, ℝ) ∘ f ∘ (e.extend (𝓡∂ n)).symm =
        f ∘ (e.extend (𝓡∂ n)).symm := by
      ext y; simp [chartAt_self_eq]
    rwa [hw] at h
  have hge : f ∘ (extChartAt (𝓡∂ n) x).symm =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)]
      (f ∘ (e.extend (𝓡∂ n)).symm) ∘
        (𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) x) e := by
    filter_upwards [hs1] with y hy
    have hy' : (extChartAt (𝓡∂ n) x).symm y ∈ (e.extend (𝓡∂ n)).source := hy.2
    simp only [Function.comp_apply, ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans]
    rw [← hφ, (e.extend (𝓡∂ n)).left_inv hy']
  refine ⟨_, _, hp0, hq0, hψp, hψ, hχ, hG, Eventually.of_forall fun y => mem_range_self _,
    Eventually.of_forall fun y => mem_range_self _, ?_, ?_, ?_, ?_, hge⟩
  · filter_upwards [hs1] with y hy
    exact ((𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) x) e).left_inv hy
  · filter_upwards [hs2] with y hy
    exact ((𝓡∂ n).extendCoordChange e (chartAt (EuclideanHalfSpace n) x)).left_inv hy
  · filter_upwards [hs1] with y hy using hbd hc he y hy
  · filter_upwards [hs2] with y hy using hbd he hc y hy

/-- **The index at a boundary point, in any chart.**  Let `x` be a boundary point of a manifold
of class `C²` modelled on the closed half-space `{y | 0 ≤ y 0}` and `f` a function of class `C²`
at `x` whose differential vanishes on the directions tangent to the boundary: `x` is a critical
point of the restriction of `f` to the boundary.  Then the index of `f` at `x` does not depend
on the chart: for every chart `e` of the atlas around `x` it is the number of negative
eigenvalues of the restriction to the boundary hyperplane of the second derivative of `f` read
in the chart `e`.  The derivatives are taken within the half-space. -/
theorem morseIndex_eq_of_mem_atlas_of_isBoundaryPoint [IsManifold (𝓡∂ n) 2 W]
    {e : OpenPartialHomeomorph W (EuclideanHalfSpace n)} (he : e ∈ atlas (EuclideanHalfSpace n) W)
    (hx : x ∈ e.source) (hb : (𝓡∂ n).IsBoundaryPoint x)
    (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) 2 f x)
    (hc : ∀ v ∈ boundaryDirections (𝓡∂ n) x, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x v = 0) :
    morseIndexB (𝓡∂ n) f x =
      sigNeg ((LinearMap.BilinMap.toQuadraticMap (fderivWithin ℝ (fderivWithin ℝ
        (f ∘ (e.extend (𝓡∂ n)).symm) (range (𝓡∂ n))) (range (𝓡∂ n))
          (e.extend (𝓡∂ n) x)).toLinearMap₁₂).restrict (LinearMap.ker
            (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))) := by
  obtain ⟨ψ, χ, hp0, hq0, hψp, hψ, hχ, hG, hst, hts, h1, h2, hbψ, hbχ, hge⟩ :=
    exists_coordChange_of_mem_atlas_of_isBoundaryPoint he hx hb hf
  have hpS : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := mem_range_self _
  have he1 := hge.fderivWithin_eq (𝕜 := ℝ) (hge.self_of_nhdsWithin hpS)
  have he2 : chartHessianB (𝓡∂ n) f x = _ := (hge.fderivWithin (𝕜 := ℝ)).fderivWithin_eq (𝕜 := ℝ)
    ((hge.fderivWithin (𝕜 := ℝ)).self_of_nhdsWithin hpS)
  have hd : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x = fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ n) x).symm)
      (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) := by
    rw [(hf.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt_real]
  have hK : boundaryDirections (𝓡∂ n) x = ((LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    rw [boundaryDirections_halfSpace hb]
    ext v
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  rw [morseIndex_eq_sigNeg_restrict f hb hK, he2]
  refine halfSpace_sigNeg_restrict_comp hp0 hq0 hψp hψ (hχ.differentiableWithinAt (by norm_num))
    hG hst hts h1 h2 hbψ hbχ fun v hv => ?_
  rw [← he1, ← hd]
  exact hc v (by rw [boundaryDirections_halfSpace hb]; exact hv)

end Chart

section Restriction

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Submodule ℝ E) {F : E → ℝ}
  {x : E}

/-- The restriction `w ↦ F (x + w)` of a function `F` to the affine subspace through `x`
directed by the subspace `P` has, at the origin, the restriction to `P` of the derivative of `F`
at `x` as derivative. -/
theorem hasFDerivAt_add_subtype (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt (fun w : P => F (x + w)) ((fderiv ℝ F x).comp P.subtypeL) 0 := by
  have hA : HasFDerivAt (fun w : P => x + (w : E)) P.subtypeL 0 := by
    simpa using (P.subtypeL.hasFDerivAt (x := (0 : P))).const_add x
  have hx0 : (fun w : P => x + (w : E)) 0 = x := by simp
  have hF' : DifferentiableAt ℝ F ((fun w : P => x + (w : E)) 0) := by rwa [hx0]
  have h := hF'.hasFDerivAt.comp (0 : P) hA
  rw [hx0] at h
  exact h

/-- The second derivative at the origin of the restriction `w ↦ F (x + w)` of a function `F` of
class `C²` to the affine subspace through `x` directed by the subspace `P` is the restriction to
`P` of the second derivative of `F` at `x`. -/
theorem fderiv_fderiv_add_subtype (hF : ContDiffAt ℝ 2 F x) (u v : P) :
    fderiv ℝ (fderiv ℝ (fun w : P => F (x + w))) 0 u v = fderiv ℝ (fderiv ℝ F) x u v := by
  have hA : ∀ w : P, HasFDerivAt (fun w : P => x + (w : E)) P.subtypeL w := fun w => by
    simpa using (P.subtypeL.hasFDerivAt (x := w)).const_add x
  have hA0 : (fun w : P => x + (w : E)) 0 = x := by simp
  have hA2 : ContDiffAt ℝ 2 (fun w : P => x + (w : E)) 0 :=
    (contDiff_const.add P.subtypeL.contDiff).contDiffAt
  have hFA : ContDiffAt ℝ 2 F ((fun w : P => x + (w : E)) 0) := by
    rw [hA0]
    exact hF
  have hd1 : fderiv ℝ (fun w : P => x + (w : E)) = fun _ => P.subtypeL :=
    funext fun w => (hA w).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (fun w : P => x + (w : E))) 0 = 0 := by
    rw [hd1]
    exact fderiv_const_apply _
  have h := fderivWithin_fderivWithin_comp_apply (s := univ) (t := univ) uniqueDiffOn_univ
    uniqueDiffOn_univ (g := F) (ψ := fun w : P => x + (w : E))
    (p := (0 : P)) (mem_univ _) hA2.contDiffWithinAt hFA.contDiffWithinAt
    (Eventually.of_forall fun _ => mem_univ _) u v
  have hx0 : x + ((0 : P) : E) = x := by simp
  simp only [fderivWithin_univ, hd2] at h
  rw [hx0, (hA 0).fderiv] at h
  have h' : fderiv ℝ (fderiv ℝ (F ∘ fun w : P => x + (w : E))) 0 u v =
      fderiv ℝ (fderiv ℝ F) x u v := by
    simpa using h
  exact h'

end Subspace

variable {n : ℕ} [NeZero n]

/-- **The index at a boundary point of the half-space and the restriction to the boundary.**
Let `F` be a function of class `C²` on `ℝⁿ` and `x` a point of the boundary hyperplane `y 0 = 0`
of the closed half-space `{y | 0 ≤ y 0}`.  Then the index at `x` of the restriction of `F` to the
half-space is the index at the origin of the restriction `w ↦ F (x + w)` of `F` to the boundary
hyperplane through `x`, a function on the vector space of the `w` with `w 0 = 0`. -/
theorem morseIndex_comp_val_halfSpace_eq_restrict
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanHalfSpace n} (hx : x.1 0 = 0)
    (hF : ContDiffAt ℝ 2 F x.1) :
    morseIndexB (𝓡∂ n) (fun y : EuclideanHalfSpace n => F y.1) x =
      morseIndexB
        𝓘(ℝ, LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))
        (fun w : LinearMap.ker
          (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) =>
            F (x.1 + w)) 0 := by
  rw [morseIndex_comp_val_halfSpace hx hF, morseIndex_eq_sigNeg_fderiv]
  congr 1
  ext w
  exact (fderiv_fderiv_add_subtype _ hF w w).symm

end Restriction

end Manifold
