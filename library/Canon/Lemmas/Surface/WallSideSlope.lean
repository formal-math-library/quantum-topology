/-
The change of parameter between two side curves on opposite sides of a wall is increasing.
-/
import Canon.Lemmas.QuantumTrace.Reindex.BoundaryTransition

/-!
# Two faces on the two sides of a curve

Two triangles of the plane are mapped to the plane, smoothly up to their sides and with
Jacobian determinants of the same sign, so that the image of one side of the first is the image
of one side of the second, and the two images of the triangles lie on different sides of that
common curve.  Then the two parametrisations of the curve run in opposite directions: read with
the parameter of the second side reversed, the change of parameter is smooth with positive
derivative.

This is the local computation behind the gluing of two boundary edges of a triangulated
surface: in a chart at a point of the seam the two faces next to the seam are such a pair.
For two faces on the same side of a common boundary edge the corresponding statement is
`Surface.IdealTriangulation.IsSmooth.exists_hasDerivAt_pos_of_isSidePoint`.

## Main statements

* `Surface.exists_hasDerivAt_pos_of_opposite_sides`: the change of parameter across a wall is
  smooth with positive derivative.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Surface

/-- **The change of parameter across a wall is increasing.**  Let `G₁` and `G₂` be two maps of the
plane triangle to the plane, smooth up to the sides, whose differentials at the point `u t` of
the side `k₁` and at the point `1 - t` of the side `k₂` have determinants of the same sign.  Let
the curve of the side `k₁` under `G₁`, at the parameter `u τ`, be the curve of the side `k₂`
under `G₂`, at the parameter `1 - τ`, for `τ` near `t`, with `u` continuous at `t`.  Suppose that
the two images of the triangle lie on the two sides of that common curve: a function `γ` with
non-zero differential at the common point vanishes on the curve, is non-negative on the first
image and non-positive on the second.  Then `u` is smooth at `t` and its derivative there is
positive. -/
theorem exists_hasDerivAt_pos_of_opposite_sides {k₁ k₂ : Fin 3} {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hut : u t ∈ Ioo (0 : ℝ) 1) (hu : ContinuousAt u t)
    {G₁ G₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hG₁ : ContDiffWithinAt ℝ ∞ G₁ (planeToTriangle ⁻¹' idealTriangle) (sideLine k₁ (u t)))
    (hD₁ : HasFDerivWithinAt G₁ D₁ (planeToTriangle ⁻¹' idealTriangle) (sideLine k₁ (u t)))
    (hG₂ : ContDiffWithinAt ℝ ∞ G₂ (planeToTriangle ⁻¹' idealTriangle) (sideLine k₂ (1 - t)))
    (hD₂ : HasFDerivWithinAt G₂ D₂ (planeToTriangle ⁻¹' idealTriangle) (sideLine k₂ (1 - t)))
    (hdet : 0 < D₁.det * D₂.det)
    (hrel : ∀ᶠ τ in 𝓝 t, G₁ (sideLine k₁ (u τ)) = G₂ (sideLine k₂ (1 - τ)))
    {γ : EuclideanSpace ℝ (Fin 2) → ℝ} {ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hγ : HasFDerivAt γ ℓ (G₁ (sideLine k₁ (u t)))) (hℓ : ℓ ≠ 0)
    (hγ₀ : ∀ᶠ τ in 𝓝 (u t), γ (G₁ (sideLine k₁ τ)) = 0)
    (hγ₁ : ∀ᶠ q in 𝓝[planeToTriangle ⁻¹' idealTriangle] (sideLine k₁ (u t)), 0 ≤ γ (G₁ q))
    (hγ₂ : ∀ᶠ q in 𝓝[planeToTriangle ⁻¹' idealTriangle] (sideLine k₂ (1 - t)), γ (G₂ q) ≤ 0) :
    ∃ c, 0 < c ∧ HasDerivAt u c t ∧ ContDiffAt ℝ ∞ u t := by
  set A : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hA
  obtain ⟨ht0, ht1⟩ := ht
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht0 ht1
  have hIoo' : Ioo (0 : ℝ) 1 ∈ 𝓝 (u t) := Ioo_mem_nhds hut.1 hut.2
  have hflip : ∀ τ ∈ Ioo (0 : ℝ) 1, 1 - τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  set p₁ : EuclideanSpace ℝ (Fin 2) := sideLine k₁ (u t) with hp₁
  set p₂ : EuclideanSpace ℝ (Fin 2) := sideLine k₂ (1 - t) with hp₂
  have hp₁A : p₁ ∈ A := sideLine_mem k₁ hut
  have hp₂A : p₂ ∈ A := sideLine_mem k₂ (hflip t ⟨ht0, ht1⟩)
  set v₁ : EuclideanSpace ℝ (Fin 2) := sideLine k₁ 1 - sideLine k₁ 0 with hv₁
  set v₂ : EuclideanSpace ℝ (Fin 2) := sideLine k₂ 1 - sideLine k₂ 0 with hv₂
  have hq : G₁ p₁ = G₂ p₂ := hrel.self_of_nhds
  have hD₁ne : D₁.det ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet
    exact lt_irrefl _ hdet
  -- the two side curves
  have hc₁ : HasDerivAt (G₁ ∘ sideLine k₁) (D₁ v₁) (u t) :=
    (hD₁.comp_hasDerivWithinAt (u t) (hasDerivAt_sideLine k₁ (u t)).hasDerivWithinAt
      fun τ hτ => sideLine_mem k₁ hτ).hasDerivAt hIoo'
  have hrev : HasDerivAt (fun τ : ℝ => sideLine k₂ (1 - τ)) (-v₂) t := by
    have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (sideLine k₂ ∘ fun τ : ℝ => 1 - τ) ((-1 : ℝ) • v₂) t :=
      (hasDerivAt_sideLine k₂ (1 - t)).scomp t h1
    rw [neg_one_smul] at h2
    exact h2
  have hc₂ : HasDerivAt (G₂ ∘ fun τ : ℝ => sideLine k₂ (1 - τ)) (D₂ (-v₂)) t :=
    (hD₂.comp_hasDerivWithinAt t hrev.hasDerivWithinAt
      fun τ hτ => sideLine_mem k₂ (hflip τ hτ)).hasDerivAt hIoo
  -- smoothness, by the inverse function theorem in one variable
  have hDv : D₁ v₁ ≠ 0 := by
    intro h0
    have h1 : v₁ = 0 := by
      have h2 := (D₁.toContinuousLinearEquivOfDetNeZero hD₁ne).symm_apply_apply v₁
      rw [D₁.toContinuousLinearEquivOfDetNeZero_apply hD₁ne, h0, map_zero] at h2
      exact h2.symm
    have h2 : planeLin (k₁ + 1) v₁ = 1 := by
      rw [hv₁, planeLin_sideLine, sideAt_add_one, sideAt_add_one]
      ring
    rw [h1, map_zero] at h2
    exact zero_ne_one h2
  obtain ⟨i, hi⟩ : ∃ i, D₁ v₁ i ≠ 0 := by
    by_contra hcon
    refine hDv ?_
    ext i
    by_contra hi'
    exact hcon ⟨i, by simpa using hi'⟩
  have hH : ContDiffAt ℝ ∞ (fun τ => G₁ (sideLine k₁ τ) i) (u t) := by
    have h1 : ContDiffWithinAt ℝ ∞ (G₁ ∘ sideLine k₁) (Ioo (0 : ℝ) 1) (u t) :=
      hG₁.comp (u t) (contDiff_sideLine k₁).contDiffAt.contDiffWithinAt fun τ hτ =>
        sideLine_mem k₁ hτ
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp
      (u t) (h1.contDiffAt hIoo')
  have hHd : HasDerivAt (fun τ => G₁ (sideLine k₁ τ) i) (D₁ v₁ i) (u t) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (u t) hc₁
  have hH' : ContDiffAt ℝ ∞ (fun τ => G₂ (sideLine k₂ (1 - τ)) i) t := by
    have h0 : ContDiff ℝ ∞ fun τ : ℝ => sideLine k₂ (1 - τ) :=
      (contDiff_sideLine k₂).comp (contDiff_const.sub contDiff_id)
    have h1 : ContDiffWithinAt ℝ ∞ (G₂ ∘ fun τ : ℝ => sideLine k₂ (1 - τ)) (Ioo (0 : ℝ) 1) t :=
      hG₂.comp t h0.contDiffAt.contDiffWithinAt fun τ hτ => sideLine_mem k₂ (hflip τ hτ)
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp
      t (h1.contDiffAt hIoo)
  have hsm : ContDiffAt ℝ ∞ u t :=
    contDiffAt_of_comp_eventuallyEq_real (by simp) hH hHd hi hH' hu
      (hrel.mono fun τ hτ => by rw [hτ])
  have hud : HasDerivAt u (deriv u t) t := (hsm.differentiableAt (by simp)).hasDerivAt
  refine ⟨deriv u t, ?_, hud, hsm⟩
  -- the two curves have proportional velocities
  have hvel : deriv u t • D₁ v₁ = D₂ (-v₂) :=
    ((hc₁.scomp t hud).congr_of_eventuallyEq (hrel.mono fun τ hτ => hτ.symm)).unique hc₂
  -- the differential of the wall function on the velocities and on the inward directions
  have hγ0 : γ (G₁ p₁) = 0 := hγ₀.self_of_nhds
  have hℓw : ℓ (D₁ v₁) = 0 := by
    have h1 : HasDerivAt (γ ∘ (G₁ ∘ sideLine k₁)) (ℓ (D₁ v₁)) (u t) :=
      hγ.comp_hasDerivAt (u t) hc₁
    have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (ℓ (D₁ v₁)) (u t) :=
      h1.congr_of_eventuallyEq (hγ₀.mono fun τ hτ => hτ.symm)
    exact h2.unique (hasDerivAt_const (u t) (0 : ℝ))
  set c₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3] with hc₀
  have hc₀j : ∀ j, planeToTriangle c₀ j = 1 / 3 := by
    intro j
    fin_cases j <;> norm_num [planeToTriangle, hc₀]
  have hc₀A : c₀ ∈ A := planeToTriangle_mem_of_pos fun j => by rw [hc₀j]; norm_num
  have hℓm₁ : 0 ≤ ℓ (D₁ (c₀ - p₁)) := by
    have hmin : IsLocalMinOn (fun q => γ (G₁ q)) A p₁ := by
      filter_upwards [hγ₁] with q hq'
      rw [hγ0]
      exact hq'
    have hder : HasFDerivWithinAt (fun q => γ (G₁ q)) (ℓ.comp D₁) A p₁ :=
      hγ.comp_hasFDerivWithinAt p₁ hD₁
    have h := hmin.hasFDerivWithinAt_nonneg hder
      (sub_mem_posTangentConeAt_of_segment_subset (convex_planeTriangle.segment_subset hp₁A hc₀A))
    exact h
  have hℓm₂ : ℓ (D₂ (c₀ - p₂)) ≤ 0 := by
    have hmax : IsLocalMaxOn (fun q => γ (G₂ q)) A p₂ := by
      filter_upwards [hγ₂] with q hq'
      change γ (G₂ q) ≤ γ (G₂ p₂)
      rw [← hq, hγ0]
      exact hq'
    have hder : HasFDerivWithinAt (fun q => γ (G₂ q)) (ℓ.comp D₂) A p₂ :=
      (hq ▸ hγ).comp_hasFDerivWithinAt p₂ hD₂
    have h := hmax.hasFDerivWithinAt_nonpos hder
      (sub_mem_posTangentConeAt_of_segment_subset (convex_planeTriangle.segment_subset hp₂A hc₀A))
    exact h
  -- the area form on the side direction and the inward direction of each side
  have harea : ∀ (k : Fin 3) (τ : ℝ),
      (sideLine k 1 - sideLine k 0) 0 * (c₀ - sideLine k τ) 1 -
        (sideLine k 1 - sideLine k 0) 1 * (c₀ - sideLine k τ) 0 = 1 / 3 := by
    intro k τ
    have hw := planeLin_wedge k (sideLine k 1 - sideLine k 0) (c₀ - sideLine k τ)
    have e1 : planeLin (k + 1) (sideLine k 1 - sideLine k 0) = 1 := by
      rw [planeLin_sideLine, sideAt_add_one, sideAt_add_one]
      ring
    have e2 : planeLin (k + 2) (sideLine k 1 - sideLine k 0) = 0 := by
      rw [planeLin_sideLine, sideAt_add_two, sideAt_add_two]
      ring
    have e3 : planeLin (k + 2) (c₀ - sideLine k τ) = 1 / 3 := by
      rw [← planeToTriangle_sub, hc₀j, planeToTriangle_sideLine, sideAt_add_two]
      ring
    rw [e1, e2, e3, mul_zero, sub_zero, one_mul] at hw
    exact hw.symm
  have hX := det_mul_wedge D₁ v₁ (c₀ - p₁)
  rw [harea k₁ (u t)] at hX
  have hZ := det_mul_wedge D₂ v₂ (c₀ - p₂)
  rw [harea k₂ (1 - t)] at hZ
  -- the differential of the wall function in coordinates
  have hℓz : ∀ z : EuclideanSpace ℝ (Fin 2),
      ℓ z = z 0 * ℓ (EuclideanSpace.single 0 1) + z 1 * ℓ (EuclideanSpace.single 1 1) := by
    intro z
    have hz : z =
        z 0 • EuclideanSpace.single 0 (1 : ℝ) + z 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv0 : D₂ v₂ 0 = -(deriv u t * D₁ v₁ 0) := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvel
    simp only [map_neg, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h1
    linarith
  have hv1 : D₂ v₂ 1 = -(deriv u t * D₁ v₁ 1) := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hvel
    simp only [map_neg, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h1
    linarith
  rw [hv0, hv1] at hZ
  have hab : ℓ (EuclideanSpace.single 0 1) ≠ 0 ∨ ℓ (EuclideanSpace.single 1 1) ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hℓ (ContinuousLinearMap.ext fun z => by rw [hℓz z, h.1, h.2]; simp)
  -- the computation in coordinates
  have key : ∀ w0 w1 m0 m1 n0 n1 a b c d₁ d₂ : ℝ, w0 * m1 - w1 * m0 = d₁ * (1 / 3) →
      -(c * w0) * n1 - -(c * w1) * n0 = d₂ * (1 / 3) → 0 < d₁ * d₂ → 0 = w0 * a + w1 * b →
      0 ≤ m0 * a + m1 * b → n0 * a + n1 * b ≤ 0 → (a ≠ 0 ∨ b ≠ 0) → 0 < c := by
    intro w0 w1 m0 m1 n0 n1 a b c d₁ d₂ hX hZ hdet hW hP hQ hab
    have hd₁ : d₁ ≠ 0 := left_ne_zero_of_mul hdet.ne'
    have hXne : w0 * m1 - w1 * m0 ≠ 0 := by
      rw [hX]
      exact mul_ne_zero hd₁ (by norm_num)
    have hPpos : 0 < m0 * a + m1 * b := by
      rcases hP.eq_or_lt with h0 | h0
      · exfalso
        have ha : a * (w0 * m1 - w1 * m0) = 0 := by linear_combination (-m1) * hW + w1 * h0
        have hb : b * (w0 * m1 - w1 * m0) = 0 := by linear_combination m0 * hW - w0 * h0
        rcases hab with h | h
        · exact h ((mul_eq_zero.1 ha).resolve_right hXne)
        · exact h ((mul_eq_zero.1 hb).resolve_right hXne)
      · exact h0
    have hid : (w0 * m1 - w1 * m0) * (n0 * a + n1 * b) =
        (w0 * n1 - w1 * n0) * (m0 * a + m1 * b) := by
      linear_combination (-(m1 * n0 - m0 * n1)) * hW
    have hneg : c * ((w0 * m1 - w1 * m0) * (w0 * n1 - w1 * n0)) < 0 := by
      have h9 : d₁ * d₂ = -9 * (c * ((w0 * m1 - w1 * m0) * (w0 * n1 - w1 * n0))) := by
        have e1 : d₁ = 3 * (w0 * m1 - w1 * m0) := by linarith
        have e2 : d₂ = 3 * (-(c * w0) * n1 - -(c * w1) * n0) := by linarith
        rw [e1, e2]
        ring
      linarith
    by_contra hc
    have h1 : 0 ≤ c * (n0 * a + n1 * b) := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hQ
    have h2 : 0 ≤ (w0 * m1 - w1 * m0) ^ 2 * (c * (n0 * a + n1 * b)) :=
      mul_nonneg (sq_nonneg _) h1
    have h3 : (w0 * m1 - w1 * m0) ^ 2 * (c * (n0 * a + n1 * b)) =
        c * ((w0 * m1 - w1 * m0) * (w0 * n1 - w1 * n0)) * (m0 * a + m1 * b) := by
      linear_combination c * (w0 * m1 - w1 * m0) * hid
    have h4 : c * ((w0 * m1 - w1 * m0) * (w0 * n1 - w1 * n0)) * (m0 * a + m1 * b) < 0 :=
      mul_neg_of_neg_of_pos hneg hPpos
    linarith
  refine key _ _ _ _ _ _ _ _ _ _ _ hX hZ hdet (hℓw.symm.trans (hℓz _)) ?_ ?_ hab
  · rw [← hℓz]
    exact hℓm₁
  · rw [← hℓz]
    exact hℓm₂

end Surface
