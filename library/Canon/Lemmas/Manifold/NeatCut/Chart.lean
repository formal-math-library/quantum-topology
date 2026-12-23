/-
Charts of a surface with boundary in which a given function is a coordinate.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Charts adapted to a function

A smooth function on a surface with boundary is neat at a point when its derivative does not vanish
there, at a boundary point on the boundary.  Then it is a coordinate of a chart at the point.

## Main definitions

* `Manifold.IsNeatAt h x`: the function `h` is neat at the point `x`.

## Main results

* `Manifold.IsNeatAt.exists_partialDiffeomorph`: the chart.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The function `h` is neat at `x`: some vector, tangent to the boundary if `x` is a boundary
point, does not lie in the kernel of its derivative. -/
def IsNeatAt (h : N → ℝ) (x : N) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin 2), ((𝓡∂ 2).IsBoundaryPoint x → v 0 = 0) ∧
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v ≠ 0

/-- The point of the plane with given coordinates. -/
def planePoint : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

@[simp]
theorem planePoint_apply_zero (p : ℝ × ℝ) : planePoint p 0 = p.1 := by simp [planePoint]

@[simp]
theorem planePoint_apply_one (p : ℝ × ℝ) : planePoint p 1 = p.2 := by simp [planePoint]

variable [IsManifold (𝓡∂ 2) ∞ N]

/-- Two functions with independent derivatives, the first of which is nonnegative and vanishes on
the boundary, are the coordinates of a chart. -/
theorem exists_partialDiffeomorph_of_coordinates {O : Set N} (hO : IsOpen O) {x : N} (hx : x ∈ O)
    {a h : N → ℝ} (ha : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a O) (hh : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O)
    (ha0 : ∀ y ∈ O, 0 ≤ a y) (hab : ∀ y ∈ O, (𝓡∂ 2).IsBoundaryPoint y → a y = 0)
    (hi : ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = 0 →
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = 0 → v = 0) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) N (EuclideanHalfSpace 2) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ O ∧ ∀ y ∈ Φ.source, (Φ y).1 0 = a y ∧ (Φ y).1 1 = h y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let U : TopologicalSpace.Opens N := ⟨O, hO⟩
  let p : N → EuclideanSpace ℝ (Fin 2) := fun y => planePoint (a y, h y)
  have hp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ p O :=
    planePoint.contMDiff.comp_contMDiffOn (ha.prodMk_space hh)
  have hp0 : ∀ y ∈ O, 0 ≤ p y 0 := fun y hy => by simpa [p] using ha0 y hy
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U
  let f : U → EuclideanHalfSpace 2 := (𝓡∂ 2).symm ∘ (p ∘ Subtype.val)
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f :=
    HalfSpace.contMDiff_symm_comp (hp.comp_contMDiff hval.contMDiff fun y => y.2) fun y => hp0 y y.2
  have hfp : ∀ y : U, (f y).1 = p y := fun y => HalfSpace.val_symm (hp0 y y.2)
  have hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f ⟨x, hx⟩) := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) a x (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a x) :=
      ((ha.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) h x (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x) :=
      ((hh.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (a y, h y)) x
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a x).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x)) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    have h4 := (planePoint.hasMFDerivAt.comp x h3).comp (⟨x, hx⟩ : U)
      ((hval ⟨x, hx⟩).mdifferentiableAt hn).hasMFDerivAt
    have h5 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) f ⟨x, hx⟩ _ :=
      hasMFDerivWithinAt_univ.1 (HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
        h4.hasMFDerivWithinAt (hp0 x hx) fun y _ => hp0 y y.2)
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f ⟨x, hx⟩
    have hL : ∀ v, L v = planePoint
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v,
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v) := fun v => by
      refine (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v)
        h5.mfderiv).trans ?_
      have h6 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v)
        (mfderiv_opens_subtype_val (I := 𝓡∂ 2) U ⟨x, hx⟩)
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => planePoint
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w,
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w)) h6
    have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      rw [hL] at hv
      exact hi v ((planePoint_apply_zero _).symm.trans
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv))
        ((planePoint_apply_one _).symm.trans
          (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf hbij
    (Eventually.of_forall fun y hy => by
      rw [HalfSpace.mem_boundary_iff, hfp]
      refine (planePoint_apply_zero _).trans (hab y y.2 ?_)
      exact ((hval y).isBoundaryPoint_iff hn).1 hy)
  obtain ⟨Ψ, hxΨ, hΨ⟩ := hval ⟨x, hx⟩
  have hs : ∀ y ∈ (Ψ.symm.trans Φ).source, ∃ h : y ∈ O, (Ψ.symm.trans Φ) y = f ⟨y, h⟩ := by
    rintro y ⟨hy, hy'⟩
    have h1 : Ψ.symm y ∈ Ψ.source := Ψ.map_target hy
    have h2 : (Ψ.symm y : N) = y := (hΨ h1).trans (Ψ.right_inv hy)
    refine ⟨h2 ▸ (Ψ.symm y).2, ?_⟩
    have h3 : (⟨y, h2 ▸ (Ψ.symm y).2⟩ : U) = Ψ.symm y := Subtype.ext h2.symm
    rw [h3]
    exact (hΦ hy').symm
  refine ⟨Ψ.symm.trans Φ, ?_, fun y hy => (hs y hy).1, fun y hy => ?_⟩
  · have h1 : Ψ ⟨x, hx⟩ = x := (hΨ hxΨ).symm
    have h2 : Ψ.symm x = ⟨x, hx⟩ := (congrArg Ψ.symm h1).symm.trans (Ψ.left_inv hxΨ)
    exact ⟨h1 ▸ Ψ.map_source hxΨ, show Ψ.symm x ∈ Φ.source from h2 ▸ hxΦ⟩
  · obtain ⟨h, e⟩ := hs y hy
    rw [e, hfp]
    exact ⟨planePoint_apply_zero _, planePoint_apply_one _⟩

/-- **The chart adapted to a neat function.**  It is the second coordinate of a chart. -/
theorem IsNeatAt.exists_partialDiffeomorph {h : N → ℝ} {x : N} (hx : IsNeatAt h x) {O : Set N}
    (hO : O ∈ 𝓝 x) (hh : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) N (EuclideanHalfSpace 2) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ O ∧ ∀ y ∈ Φ.source, (Φ y).1 1 = h y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨v, hv, hvh⟩ := hx
  set c := extChartAt (𝓡∂ 2) x with hc
  have hcx : x ∈ c.source := mem_extChartAt_source x
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x
  have hvD : D v ≠ 0 := hvh
  have hD : ∀ u, D u = u 0 * D (EuclideanSpace.single 0 1) + u 1 * D (EuclideanSpace.single 1 1) :=
    fun u => by
      have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [hu]
      simp
  have hcs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c c.source := by
    rw [hc, extChartAt_source]
    exact contMDiffOn_extChartAt
  -- a function of the coordinates has the derivative one expects
  have hder : ∀ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (F' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      HasFDerivAt F F' (c x) → ∀ u : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (F ∘ c) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u = F' u := by
    intro F F' hF u
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c x
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c x) :=
      ((hcs.contMDiffAt (isOpen_extChartAt_source (I := 𝓡∂ 2) x |>.mem_nhds hcx)).mdifferentiableAt
        hn).hasMFDerivAt
    have h2 := (hF.hasMFDerivAt.comp x h1).mfderiv
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L u) h2).trans ?_
    exact congrArg F' (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L u)
      (mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := x)))
  have hOo : IsOpen (interior O ∩ c.source) := isOpen_interior.inter (isOpen_extChartAt_source x)
  have hxO : x ∈ interior O := mem_interior_iff_mem_nhds.2 hO
  by_cases hb : (𝓡∂ 2).IsBoundaryPoint x
  · let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    obtain ⟨Φ, hxΦ, hΦ, hΦh⟩ := exists_partialDiffeomorph_of_coordinates hOo ⟨hxO, hcx⟩
      (a := p ∘ c) (h := h) (p.contMDiff.comp_contMDiffOn (hcs.mono inter_subset_right))
      (hh.mono (inter_subset_left.trans interior_subset))
      (fun y _ => zero_le_extChartAt_apply_zero x y)
      (fun y hy hyb => (isBoundaryPoint_iff_extChartAt_apply_zero hy.2).1 hyb) fun u hu hu' => by
        have h0 : u 0 = 0 := (hder p p p.hasFDerivAt u).symm.trans hu
        have h1 : D v = v 1 * D (EuclideanSpace.single 1 1) := by rw [hD, hv hb, zero_mul, zero_add]
        have h2 : u 1 * D (EuclideanSpace.single 1 1) = 0 := by
          have h3 : D u = 0 := hu'
          rwa [hD, h0, zero_mul, zero_add] at h3
        have h4 : D (EuclideanSpace.single 1 1) ≠ 0 := fun h => hvD (by rw [h1, h, mul_zero])
        ext i
        fin_cases i
        exacts [h0, (mul_eq_zero.1 h2).resolve_right h4]
    exact ⟨Φ, hxΦ, hΦ.trans (inter_subset_left.trans interior_subset), fun y hy => (hΦh y hy).2⟩
  · let l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      D (EuclideanSpace.single 0 1) • EuclideanSpace.proj 1 -
        D (EuclideanSpace.single 1 1) • EuclideanSpace.proj 0
    have hi : x ∈ (𝓡∂ 2).interior N := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hb
    have hNo : IsOpen ((𝓡∂ 2).interior N) := (𝓡∂ 2).isOpen_interior hn
    obtain ⟨Φ, hxΦ, hΦ, hΦh⟩ := exists_partialDiffeomorph_of_coordinates (hOo.inter hNo)
      ⟨⟨hxO, hcx⟩, hi⟩ (a := (Real.exp ∘ l) ∘ c) (h := h)
      ((Real.contDiff_exp.comp l.contDiff).contMDiff.comp_contMDiffOn
        (hcs.mono fun y hy => hy.1.2))
      (hh.mono fun y hy => interior_subset hy.1.1) (fun y _ => (Real.exp_pos _).le)
      (fun y hy hyb => absurd hy.2 (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y).1 hyb))
      fun u hu hu' => by
        have h0 : l u = 0 := by
          have h1 := (hder _ _ ((Real.hasDerivAt_exp (l (c x))).comp_hasFDerivAt (c x)
            l.hasFDerivAt) u).symm.trans hu
          exact (mul_eq_zero.1 (show Real.exp (l (c x)) * l u = 0 from h1)).resolve_left
            (Real.exp_pos _).ne'
        have h1 : D (EuclideanSpace.single 0 1) * u 1 - D (EuclideanSpace.single 1 1) * u 0 = 0 :=
          h0
        have h2 : u 0 * D (EuclideanSpace.single 0 1) + u 1 * D (EuclideanSpace.single 1 1) = 0 :=
          (hD u).symm.trans hu'
        have h3 : 0 < D (EuclideanSpace.single 0 1) ^ 2 + D (EuclideanSpace.single 1 1) ^ 2 := by
          refine lt_of_le_of_ne (by positivity) fun h => hvD ?_
          have h4 : D (EuclideanSpace.single 0 1) = 0 := by
            nlinarith [sq_nonneg (D (EuclideanSpace.single 1 1))]
          have h5 : D (EuclideanSpace.single 1 1) = 0 := by
            nlinarith [sq_nonneg (D (EuclideanSpace.single 0 1))]
          rw [hD, h4, h5, mul_zero, mul_zero, add_zero]
        ext i
        fin_cases i
        · refine (mul_eq_zero.1 (?_ : (D (EuclideanSpace.single 0 1) ^ 2 +
            D (EuclideanSpace.single 1 1) ^ 2) * u 0 = 0)).resolve_left h3.ne'
          linear_combination D (EuclideanSpace.single 0 1) * h2 - D (EuclideanSpace.single 1 1) * h1
        · refine (mul_eq_zero.1 (?_ : (D (EuclideanSpace.single 0 1) ^ 2 +
            D (EuclideanSpace.single 1 1) ^ 2) * u 1 = 0)).resolve_left h3.ne'
          linear_combination D (EuclideanSpace.single 0 1) * h1 + D (EuclideanSpace.single 1 1) * h2
    exact ⟨Φ, hxΦ, fun y hy => interior_subset (hΦ hy).1.1, fun y hy => (hΦh y hy).2⟩

end Manifold
