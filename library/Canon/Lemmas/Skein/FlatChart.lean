/-
Flat strip charts along the core of a band of an oriented 3-manifold.
-/
import Canon.Lemmas.Skein.CoverTube
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.PreservesLocalDiffeo

/-!
# Flat strip charts along the core of a band

The local moves of the skein theory of an oriented 3-manifold `M` (a twist of the framing, the
surgery of a strip of a band inside a coordinate ball, `Skein.StripSurgery`) start from an
oriented coordinate ball through which a band of the link runs as the flat strip
(`Skein.StripSurgery.IsWide`).  This file shows that such balls exist along every piece of the
core of every band which lies in a coordinate patch: after the bands have been made thin, the
band runs through an oriented coordinate ball as the flat strip, with the prescribed interval
of parameters as its window.

The ball is the *tube map* of the band: if `β` is the band read in the coordinates of a patch
`ψ : ℝ³ → M`, the point `(x, y, z)` is sent to `β (x, y) + z • (∂ₓ β × ∂ᵧ β) (x, 0)`.  Along the
axis the tube map has positive Jacobian determinant, and it is injective on the axis, hence on a
box about a compact piece of the axis; scaled to the window and to the width of the thin band,
and precomposed with the compression of `ℝ³` into a cube, it gives the ball.  The rest of the
thin bands stays away from the ball because the cores are embedded and pairwise disjoint.

## Main definitions and results

* `Skein.stripTube`: the tube map of a strip of `ℝ³`; `Skein.exists_pos_stripTube`: it is an
  orientation-preserving chart on a box about a piece of the axis along which the strip is an
  embedding.
* `Skein.exists_contDiff_lift_strip`: a map of the plane into `M` read in a coordinate patch,
  near a segment which the patch contains.
* `Skein.IsBandGerm.exists_separation`: a piece of a core and the rest of the thin bands have
  disjoint neighbourhoods.
* `Skein.exists_isWide_thinBand`: flat strip charts over a prescribed window;
  `Skein.exists_isWide_thinBand_at`: about a prescribed point of a core.
* `Skein.FramedLink.exists_isFramingTwist`: every nonempty framed link of an oriented Hausdorff
  3-manifold is isotopic to a framed link which has a positive twist of the framing.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

/-! ### The tube map of a strip -/

/-- The tube map of a strip `β` of `ℝ³`: the point `(x, y, z)` is sent to the point `β (x, y)`
of the strip moved by `z` times the cross product of the two partial derivatives of the strip
at the point `(x, 0)` of its axis. -/
def stripTube (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  β (q 0, q 1) + q 2 • Knot.cross (fderiv ℝ β (q 0, 0) (1, 0)) (fderiv ℝ β (q 0, 0) (0, 1))

variable {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The tube map of a smooth strip is smooth. -/
theorem contDiff_stripTube (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (stripTube β) := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hD : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => fderiv ℝ β (q 0, 0) :=
    (hβ.fderiv_right (m := ∞) (by simp)).comp (h0.prodMk contDiff_const)
  exact (hβ.comp (h0.prodMk h1)).add (h2.smul
    (Knot.contDiff_cross (hD.clm_apply contDiff_const) (hD.clm_apply contDiff_const)))

/-- On the plane `z = 0` the tube map of a strip is the strip. -/
theorem stripTube_apply_zero (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    stripTube β !₂[x, y, 0] = β (x, y) := by
  simp [stripTube]

/-- The derivative of the tube map of a strip at a point of the axis: the three coordinate
directions are sent to the two partial derivatives of the strip and their cross product. -/
theorem fderiv_stripTube_axis (hβ : ContDiff ℝ ∞ β) (x : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (stripTube β) !₂[x, 0, 0] v =
      v 0 • fderiv ℝ β (x, 0) (1, 0) + v 1 • fderiv ℝ β (x, 0) (0, 1) +
        v 2 • Knot.cross (fderiv ℝ β (x, 0) (1, 0)) (fderiv ℝ β (x, 0) (0, 1)) := by
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[x, 0, 0] with hq₀
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hβd : HasFDerivAt β (fderiv ℝ β (x, 0))
      ((fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1)) q₀) := by
    have : ((fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1)) q₀) = (x, 0) := by simp [hq₀]
    rw [this]
    exact (hβ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc := hβd.comp q₀ (hp0.prodMk hp1)
  set N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    Knot.cross (fderiv ℝ β (q 0, 0) (1, 0)) (fderiv ℝ β (q 0, 0) (0, 1)) with hN
  have hNs : ContDiff ℝ ∞ N := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have hD : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => fderiv ℝ β (q 0, 0) :=
      (hβ.fderiv_right (m := ∞) (by simp)).comp (h0.prodMk contDiff_const)
    exact Knot.contDiff_cross (hD.clm_apply contDiff_const) (hD.clm_apply contDiff_const)
  have hNd : HasFDerivAt N (fderiv ℝ N q₀) q₀ :=
    (hNs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hall := hc.add (hp2.smul hNd)
  have e : fderiv ℝ (stripTube β) q₀ = _ := hall.fderiv
  rw [e]
  have hv : ((v 0, v 1) : ℝ × ℝ) = v 0 • ((1 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ)) := by
    simp
  have e0 : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v 0 := rfl
  have e1 : (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v 1 := rfl
  have e2 : (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v 2 := rfl
  have hz : q₀ 2 = 0 := by simp [hq₀]
  have hx : q₀ 0 = x := by simp [hq₀]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, e0, e1, e2, hz, zero_smul, zero_add]
  rw [hv, map_add, map_smul, map_smul, hN]
  simp only [hx]

/-- The cross product of the images of the two coordinate vectors under an injective linear map
of the plane into `ℝ³` is not zero. -/
theorem inner_cross_self_pos_of_injective {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : Function.Injective D) :
    0 < ⟪Knot.cross (D (1, 0)) (D (0, 1)), Knot.cross (D (1, 0)) (D (0, 1))⟫_ℝ := by
  set a := D (1, 0) with ha
  set b := D (0, 1) with hb
  have ha0 : a ≠ 0 := by
    intro h
    have := hD (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by rw [map_zero]; exact h)
    simp at this
  have haa : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha0
  set w : EuclideanSpace ℝ (Fin 3) := ⟪a, a⟫_ℝ • b - ⟪a, b⟫_ℝ • a with hw
  have hw0 : w ≠ 0 := by
    intro h
    have e : D (-⟪a, b⟫_ℝ, ⟪a, a⟫_ℝ) = w := by
      have e1 : ((-⟪a, b⟫_ℝ, ⟪a, a⟫_ℝ) : ℝ × ℝ) =
          (-⟪a, b⟫_ℝ) • ((1 : ℝ), (0 : ℝ)) + ⟪a, a⟫_ℝ • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [e1, map_add, map_smul, map_smul, hw]
      module
    have := hD (a₁ := (-⟪a, b⟫_ℝ, ⟪a, a⟫_ℝ)) (a₂ := 0) (by rw [map_zero, e, h])
    rw [Prod.mk_eq_zero] at this
    exact haa.ne' this.2
  have hww : ⟪w, w⟫_ℝ = ⟪a, a⟫_ℝ * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ ^ 2) := by
    rw [hw]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm a b]
    ring
  rw [Knot.inner_cross_cross]
  have h1 : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.2 hw0
  rw [hww] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 haa

/-- At the points of the axis where the strip has injective derivative, the Jacobian determinant
of its tube map is positive. -/
theorem det_fderiv_stripTube_axis_pos (hβ : ContDiff ℝ ∞ β) {x : ℝ}
    (hinj : Function.Injective (fderiv ℝ β (x, 0))) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (stripTube β) !₂[x, 0, 0] (EuclideanSpace.single j (1 : ℝ)) := by
  have h0 : (fun j => fderiv ℝ (stripTube β) !₂[x, 0, 0] (EuclideanSpace.single j (1 : ℝ))) =
      ![fderiv ℝ β (x, 0) (1, 0), fderiv ℝ β (x, 0) (0, 1),
        Knot.cross (fderiv ℝ β (x, 0) (1, 0)) (fderiv ℝ β (x, 0) (0, 1))] := by
    funext j
    rw [fderiv_stripTube_axis hβ]
    fin_cases j <;> simp
  rw [h0, basisFun_det_eq_inner_cross]
  exact inner_cross_self_pos_of_injective hinj

/-- At the points of the axis where the strip has injective derivative, the derivative of its
tube map is injective. -/
theorem injective_fderiv_stripTube_axis (hβ : ContDiff ℝ ∞ β) {x : ℝ}
    (hinj : Function.Injective (fderiv ℝ β (x, 0))) :
    Function.Injective (fderiv ℝ (stripTube β) !₂[x, 0, 0]) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_stripTube_axis hβ] at hv
  have hpos := inner_cross_self_pos_of_injective hinj
  set a := fderiv ℝ β (x, 0) (1, 0) with ha
  set b := fderiv ℝ β (x, 0) (0, 1) with hb
  have h2 := congrArg (fun u => ⟪Knot.cross a b, u⟫_ℝ) hv
  simp only [inner_add_right, inner_smul_right, Knot.inner_cross_left, Knot.inner_cross_right,
    mul_zero, zero_add, inner_zero_right] at h2
  have hv2 : v 2 = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
  rw [hv2, zero_smul, add_zero] at hv
  have e : fderiv ℝ β (x, 0) (v 0, v 1) = 0 := by
    have e1 : ((v 0, v 1) : ℝ × ℝ) = v 0 • ((1 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e1, map_add, map_smul, map_smul]
    exact hv
  have h3 := hinj (a₁ := (v 0, v 1)) (a₂ := 0) (by rw [map_zero, e])
  rw [Prod.mk_eq_zero] at h3
  ext j
  fin_cases j
  · exact h3.1
  · exact h3.2
  · exact hv2

/-- The box of the points of `ℝ³` whose first coordinate lies in `[a, b]` and whose other two
coordinates have absolute value at most `ρ`. -/
def tubeBox (a b ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Icc a b ∧ |q 1| ≤ ρ ∧ |q 2| ≤ ρ}

/-- An open set which contains the segment `[a, b]` of the first axis contains a box about
it. -/
theorem exists_pos_tubeBox_subset {a b : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hsub : ∀ x ∈ Icc a b, (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ tubeBox a b ρ ⊆ U := by
  set ax : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => !₂[x, 0, 0] with hax
  have haxc : Continuous ax := by
    have : ContDiff ℝ ∞ ax := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    exact this.continuous
  have hA₀c : IsCompact (ax '' Icc a b) := isCompact_Icc.image haxc
  have hAU : ax '' Icc a b ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub x hx
  obtain ⟨δ, hδ, hthick⟩ := hA₀c.exists_thickening_subset_open hU hAU
  refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
  refine hthick (Metric.mem_thickening_iff.2 ⟨ax (q 0), ⟨q 0, hq.1, rfl⟩, ?_⟩)
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
  have h1 := hq.2.1
  have h2 := hq.2.2
  have e1 : q 1 ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 : q 2 ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp only [hax, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, dist_self, Real.dist_eq, sub_zero, sq_abs]
  nlinarith

/-- **The tube map of a strip is a chart near the axis.**  Let `β` be a smooth strip of `ℝ³`
which along the segment `[a, b]` of its axis has injective derivative and is injective.  Then on
a box about this segment the tube map of `β` is injective and has positive Jacobian
determinant. -/
theorem exists_pos_stripTube (hβ : ContDiff ℝ ∞ β) {a b : ℝ}
    (hD : ∀ x ∈ Icc a b, Function.Injective (fderiv ℝ β (x, 0)))
    (hinj : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, β (x, 0) = β (x', 0) → x = x') :
    ∃ ρ : ℝ, 0 < ρ ∧ InjOn (stripTube β) (tubeBox a b ρ) ∧
      ∀ q ∈ tubeBox a b ρ, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (stripTube β) q (EuclideanSpace.single j (1 : ℝ)) := by
  have hT := contDiff_stripTube hβ
  set ax : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => !₂[x, 0, 0] with hax
  have haxc : Continuous ax := by
    have : ContDiff ℝ ∞ ax := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    exact this.continuous
  set A₀ : Set (EuclideanSpace ℝ (Fin 3)) := ax '' Icc a b with hA₀
  have hA₀c : IsCompact A₀ := isCompact_Icc.image haxc
  have hinjA : InjOn (stripTube β) A₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    simp only [hax, stripTube_apply_zero] at h
    rw [hinj x hx x' hx' h]
  obtain ⟨t, ht, htinj⟩ := hinjA.exists_mem_nhdsSet hA₀c (fun q _ => hT.continuous.continuousAt)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt
        (hT.contDiffAt.hasStrictFDerivAt (by simp)) (injective_fderiv_stripTube_axis hβ (hD x hx)))
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (stripTube β) q (EuclideanSpace.single j (1 : ℝ)) :=
    (Manifold.continuous_basis_det _).comp (continuous_pi fun j =>
      (hT.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hPo : IsOpen {q : EuclideanSpace ℝ (Fin 3) |
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (stripTube β) q (EuclideanSpace.single j (1 : ℝ))} :=
    isOpen_lt continuous_const hcont
  have hPA : A₀ ⊆ {q : EuclideanSpace ℝ (Fin 3) |
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (stripTube β) q (EuclideanSpace.single j (1 : ℝ))} := by
    rintro _ ⟨x, hx, rfl⟩
    exact det_fderiv_stripTube_axis_pos hβ (hD x hx)
  obtain ⟨U, hUo, hAU, hUt⟩ := mem_nhdsSet_iff_exists.1
    (Filter.inter_mem ht (hPo.mem_nhdsSet.2 hPA))
  obtain ⟨ρ, hρ, hbox⟩ := exists_pos_tubeBox_subset hUo fun x hx => hAU ⟨x, hx, rfl⟩
  exact ⟨ρ, hρ, htinj.mono fun q hq => (hUt (hbox hq)).1, fun q hq => (hUt (hbox hq)).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
/-! ### Lifting a strip to a coordinate patch -/

/-- **A strip in a coordinate patch.**  Let `ψ` be a smooth injective orientation-preserving map
of `ℝ³` into `M` and `g` a smooth map of the plane into `M` which sends the segment `|x| ≤ L` of
the first axis into the image of `ψ`.  Then there is a smooth map `β` of the plane into `ℝ³`
with `ψ ∘ β = g` on a rectangle about the segment. -/
theorem exists_contDiff_lift_strip {o : Manifold.Orientation I M} {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψinj : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) {L : ℝ} (hL : 0 ≤ L)
    (hmem : ∀ x, |x| ≤ L → g (x, 0) ∈ range ψ) :
    ∃ (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧ ContDiff ℝ ∞ β ∧
      ∀ x y, |x| ≤ L + η → |y| ≤ η → ψ (β (x, y)) = g (x, y) := by
  have hloc := isLocalDiffeomorph_of_preserves hψ hψo
  have hopen : IsOpen (range ψ) := hloc.isOpen_range
  set Ω : Set (ℝ × ℝ) := g ⁻¹' range ψ with hΩ
  have hΩo : IsOpen Ω := hopen.preimage hg.continuous
  set K : Set (ℝ × ℝ) := Icc (-L) L ×ˢ {0} with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKΩ : K ⊆ Ω := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    exact hmem x (abs_le.2 hx)
  obtain ⟨δ, hδ, hthick⟩ := hKc.exists_thickening_subset_open hΩo hKΩ
  set η : ℝ := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  have hLη : 0 < L + η := by linarith
  obtain ⟨κ₀, hκ₀, hκ₀id, hκ₀lt⟩ := exists_contDiff_stripClamp (η := η / (L + η)) (by positivity)
  obtain ⟨κ₁, hκ₁, hκ₁id, hκ₁lt⟩ := exists_contDiff_stripClamp (η := 1) one_pos
  set κ : ℝ → ℝ := fun x => (L + η) * κ₀ (x / (L + η)) with hκ
  set ς : ℝ → ℝ := fun y => η * κ₁ (y / η) with hς
  have hκs : ContDiff ℝ ∞ κ := contDiff_const.mul (hκ₀.comp (contDiff_id.div_const _))
  have hςs : ContDiff ℝ ∞ ς := contDiff_const.mul (hκ₁.comp (contDiff_id.div_const _))
  have hκlt : ∀ x, |κ x| < L + 2 * η := by
    intro x
    have h1 := hκ₀lt (x / (L + η))
    rw [hκ, abs_mul, abs_of_pos hLη]
    calc (L + η) * |κ₀ (x / (L + η))| < (L + η) * (1 + η / (L + η)) :=
          mul_lt_mul_of_pos_left h1 hLη
      _ = L + 2 * η := by field_simp; ring
  have hςlt : ∀ y, |ς y| < 2 * η := by
    intro y
    have h1 := hκ₁lt (y / η)
    rw [hς, abs_mul, abs_of_pos hη0]
    nlinarith
  have hκid : ∀ x, |x| ≤ L + η → κ x = x := by
    intro x hx
    have h1 : |x / (L + η)| ≤ 1 := by
      rw [abs_div, abs_of_pos hLη]
      exact (div_le_one hLη).2 hx
    rw [hκ]
    simp only
    rw [hκ₀id _ h1]
    field_simp
  have hςid : ∀ y, |y| ≤ η → ς y = y := by
    intro y hy
    have h1 : |y / η| ≤ 1 := by
      rw [abs_div, abs_of_pos hη0]
      exact (div_le_one hη0).2 hy
    rw [hς]
    simp only
    rw [hκ₁id _ h1]
    field_simp
  have hmaps : ∀ p : ℝ × ℝ, (κ p.1, ς p.2) ∈ Ω := by
    intro p
    apply hthick
    rw [Metric.mem_thickening_iff]
    have h1 := abs_lt.1 (hκlt p.1)
    have h2 := abs_lt.1 (hςlt p.2)
    refine ⟨(max (-L) (min L (κ p.1)), 0),
      ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    refine ⟨?_, by rw [abs_lt]; constructor <;> linarith⟩
    rcases le_total (κ p.1) L with h | h
    · rw [min_eq_right h]
      rcases le_total (-L) (κ p.1) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]
        exact hδ
      · rw [max_eq_left h', abs_lt]
        constructor <;> linarith
    · rw [min_eq_left h, max_eq_right (by linarith), abs_lt]
      constructor <;> linarith
  set G : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ψ univ with hG
  have hGψ : ∀ y ∈ range ψ, ψ (G y) = y := by
    rintro _ ⟨x, rfl⟩
    exact Function.invFunOn_eq ⟨x, mem_univ x, rfl⟩
  refine ⟨fun p => G (g (κ p.1, ς p.2)), η, hη0, ?_, fun x y hx hy => ?_⟩
  · rw [← contMDiff_iff_contDiff]
    intro p
    obtain ⟨x₀, hx₀⟩ := hmaps p
    have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G (g (κ p.1, ς p.2)) := by
      rw [← hx₀]
      exact contMDiffAt_invFunOn isOpen_univ hψinj.injOn (mem_univ x₀) (hloc x₀)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => g (κ p.1, ς p.2) :=
      hg.comp ((hκs.comp contDiff_fst).prodMk (hςs.comp contDiff_snd)).contMDiff
    exact h1.comp p h2.contMDiffAt
  · have := hGψ _ (hmaps (x, y))
    simp only at this
    rw [this, hκid x hx, hςid y hy]

omit [IsManifold I ∞ M] in
/-- If `ψ ∘ β` agrees near a point of the plane with a map into `M` whose differential at the
point is injective, then the derivative of `β` at the point is injective. -/
theorem injective_fderiv_of_eventuallyEq_comp {g : ℝ × ℝ → M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiff ℝ ∞ β) {p : ℝ × ℝ}
    (h : (fun q => ψ (β q)) =ᶠ[𝓝 p] g)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g p)) :
    Function.Injective (fderiv ℝ β p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (β p) :=
    hψ.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β p :=
    ((hβ.differentiable (by simp)).differentiableAt).mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => ψ (β q)) p =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (β p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β p) :=
    mfderiv_comp p h1 h2
  rw [← h.mfderiv_eq, h3, mfderiv_eq_fderiv] at hinj
  exact Function.Injective.of_comp hinj

/-! ### Separating a piece of a core from the rest of the cores -/

omit [IsManifold I ∞ M] in
/-- **A piece of a core has a neighbourhood which the far parts of thin bands avoid.**  Let `h`
be a family of germs of bands in a Hausdorff manifold.  The piece `|x| ≤ r` of the core of the
band `h i₀` about the parameter `m` and the rest of the cores, at the parameters of the other
bands and at the parameters of `h i₀` at distance at least `r' > r` from `m` modulo the period,
have disjoint open neighbourhoods `U` and `V`, and the bands of small width about the rest of
the cores lie in `V`. -/
theorem IsBandGerm.exists_separation [T2Space M] {n : ℕ} {h : Fin n → ℝ × ℝ → M}
    (hh : IsBandGerm I h) (i₀ : Fin n) (m : ℝ) {r r' : ℝ} (hr : r < r') :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      (∀ x, |x| ≤ r → h i₀ (m + x, 0) ∈ U) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i τ y, |y| ≤ δ → (i ≠ i₀ ∨ ∀ k : ℤ, r' ≤ |τ - k - m|) →
        h i (τ, y) ∈ V := by
  obtain ⟨hsm, hper, -, hcore, -⟩ := hh
  have hcont : ∀ i, Continuous fun τ : ℝ => h i (τ, 0) := fun i =>
    (hsm i).continuous.comp (continuous_id.prodMk continuous_const)
  set C : Set M := (fun x : ℝ => h i₀ (m + x, 0)) '' Icc (-r) r with hC
  have hCc : IsCompact C :=
    isCompact_Icc.image ((hcont i₀).comp (continuous_const.add continuous_id))
  set P : Fin n → Set ℝ := fun i =>
    {τ | τ ∈ Icc (0 : ℝ) 1 ∧ (i ≠ i₀ ∨ ∀ k : ℤ, r' ≤ |τ - k - m|)} with hP
  have hPc : ∀ i, IsCompact (P i) := by
    intro i
    refine isCompact_Icc.of_isClosed_subset ?_ (fun τ hτ => hτ.1)
    by_cases hi : i = i₀
    · have e : P i = Icc (0 : ℝ) 1 ∩ ⋂ k : ℤ, {τ | r' ≤ |τ - k - m|} := by
        ext τ
        simp [hP, hi]
      rw [e]
      exact isClosed_Icc.inter (isClosed_iInter fun k =>
        isClosed_le continuous_const (by fun_prop))
    · have e : P i = Icc (0 : ℝ) 1 := by
        ext τ
        simp [hP, hi]
      rw [e]
      exact isClosed_Icc
  set F : Set M := ⋃ i, (fun τ : ℝ => h i (τ, 0)) '' P i with hF
  have hFc : IsCompact F := isCompact_iUnion fun i => (hPc i).image (hcont i)
  have hdisj : Disjoint C F := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxF
    obtain ⟨i, τ, ⟨-, hfar⟩, hτ⟩ := mem_iUnion.1 hxF
    obtain ⟨hi, k, hk⟩ := hcore i₀ i (m + x) τ hτ.symm
    rcases hfar with h1 | h1
    · exact h1 hi.symm
    · have h2 := h1 k
      rw [hk] at h2
      have e : m + x + (k : ℝ) - k - m = x := by ring
      rw [e] at h2
      have := abs_le.2 hx
      linarith
  obtain ⟨U, V, hU, hV, hCU, hFV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hCc hFc hdisj
  have hδ : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ P i, ∀ y, |y| < δ → h i (τ, y) ∈ V := by
    intro i
    have hopen : IsOpen (h i ⁻¹' V) := hV.preimage (hsm i).continuous
    have hsub : P i ×ˢ ({0} : Set ℝ) ⊆ h i ⁻¹' V := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      have hy0 : y = 0 := hy
      subst hy0
      exact hFV (mem_iUnion.2 ⟨i, τ, hτ, rfl⟩)
    obtain ⟨δ, hδ, hth⟩ :=
      ((hPc i).prod isCompact_singleton).exists_thickening_subset_open hopen hsub
    refine ⟨δ, hδ, fun τ hτ y hy =>
      hth (Metric.mem_thickening_iff.2 ⟨(τ, 0), ⟨hτ, rfl⟩, ?_⟩)⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ hy
  choose δ hδ0 hδV using hδ
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min δ
  refine ⟨U, V, hU, hV, hUV, fun x hx => hCU ⟨x, abs_le.1 hx, rfl⟩, δ i₁ / 2,
    half_pos (hδ0 i₁), fun i τ y hy hfar => ?_⟩
  have hτ' : Int.fract τ ∈ P i := by
    refine ⟨⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, hfar.imp id fun hk k => ?_⟩
    have h1 := hk (k + ⌊τ⌋)
    have e : τ - ((k + ⌊τ⌋ : ℤ) : ℝ) - m = Int.fract τ - k - m := by
      rw [Int.fract]
      push_cast
      ring
    rwa [e] at h1
  have e : h i (τ, y) = h i (Int.fract τ, y) := by
    have h1 := apply_add_int_of_periodic (hper i) ⌊τ⌋ (Int.fract τ) y
    rwa [Int.fract_add_floor] at h1
  rw [e]
  exact hδV i _ hτ' y (lt_of_le_of_lt hy (by linarith [hi₁ i, hδ0 i₁]))


omit [IsManifold I ∞ M] in
/-- The differential of a smooth map of the plane into a manifold, precomposed with a
translation of the plane, is injective where the differential of the map is. -/
theorem injective_mfderiv_comp_const_add {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (c p : ℝ × ℝ) (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c + p))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (c + q)) p) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun q => c + q with hT
  have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := (hasFDerivAt_id p).const_add c
  have hTm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T p :=
    hTd.differentiableAt.mdifferentiableAt
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (T p) := hf.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hfd hTm
  rw [mfderiv_eq_fderiv, hTd.fderiv] at hcomp
  have e : (fun q => f (c + q)) = f ∘ T := rfl
  rw [e, hcomp]
  intro a b hab
  exact h hab

/-- **Flat strip charts along the core of a band.**  Let `h` be a family of germs of bands in an
oriented Hausdorff manifold `M`, and `ψ` a smooth injective orientation-preserving map of `ℝ³`
into `M` whose image contains the piece of the core of the band `h i₀` at the parameters of an
interval `[a, b]` shorter than the period.  Then for every small enough width `w` the thinner
bands `(s, t) ↦ h i (s, w t)` are a family of pairwise disjoint embedded annuli of which the
band of index `i₀` runs through an oriented coordinate ball as the flat strip, with the
parameters of `[a, b]` as its window (`Skein.StripSurgery.IsWide`): the ball is the tube map of
the band read in the coordinates of `ψ`, scaled to the window and to the width. -/
theorem exists_isWide_thinBand [T2Space M] (o : Manifold.Orientation I M) {n : ℕ}
    {h : Fin n → ℝ × ℝ → M} (hh : IsBandGerm I h) (i₀ : Fin n)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψinj : Function.Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {a b : ℝ} (hab : a < b) (hlt : b - a < 1) (hmem : ∀ τ ∈ Icc a b, h i₀ (τ, 0) ∈ range ψ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      StripSurgery.IsWide I o (thinBand w h) φ i₀ ((a + b) / 2) ((b - a) / 6) 1 := by
  set m : ℝ := (a + b) / 2 with hm
  set l : ℝ := (b - a) / 6 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have h6l : 6 * l < 1 := by rw [hl]; linarith
  obtain ⟨hsm, hper, hmf, hcore, -⟩ := id hh
  -- the band read from the middle of the window
  set g : ℝ × ℝ → M := fun p => h i₀ (((m, 0) : ℝ × ℝ) + p) with hg
  have hgval : ∀ x y : ℝ, g (x, y) = h i₀ (m + x, y) := fun x y => by
    simp [hg]
  have hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g :=
    (hsm i₀).comp (contDiff_const.add contDiff_id).contMDiff
  obtain ⟨β, η₀, hη₀, hβ, hβψ⟩ := exists_contDiff_lift_strip hgs hψ hψinj hψo (L := 3 * l)
    (by positivity) (fun x hx => by
      rw [hgval]
      have := abs_le.1 hx
      exact hmem _ ⟨by rw [hm, hl] at *; linarith, by rw [hm, hl] at *; linarith⟩)
  set η : ℝ := min (η₀ / 2) ((1 - 6 * l) / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hηη₀ : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηl : 6 * l + 2 * η < 1 := by
    have := min_le_right (η₀ / 2) ((1 - 6 * l) / 4)
    rw [← hη] at this
    linarith
  -- the lifted strip along the window
  have hβg : ∀ x y, |x| ≤ 3 * l + η → |y| ≤ η₀ → ψ (β (x, y)) = h i₀ (m + x, y) :=
    fun x y hx hy => by rw [hβψ x y (by linarith) hy, hgval]
  have hβD : ∀ x ∈ Icc (-(3 * l + η)) (3 * l + η), Function.Injective (fderiv ℝ β (x, 0)) := by
    intro x hx
    have hx' := abs_le.2 hx
    refine injective_fderiv_of_eventuallyEq_comp (g := g) hψ hβ ?_ ?_
    · have hopen : IsOpen ({p : ℝ × ℝ | |p.1| < 3 * l + η₀} ∩ {p : ℝ × ℝ | |p.2| < η₀}) :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hmem0 : ((x, 0) : ℝ × ℝ) ∈
          {p : ℝ × ℝ | |p.1| < 3 * l + η₀} ∩ {p : ℝ × ℝ | |p.2| < η₀} :=
        ⟨by simp only [mem_ofPred_eq]; linarith, by simpa using hη₀⟩
      filter_upwards [hopen.mem_nhds hmem0] with p hp
      exact hβψ p.1 p.2 hp.1.le hp.2.le
    · refine injective_mfderiv_comp_const_add (hsm i₀) _ _ ?_
      have e : ((m, 0) : ℝ × ℝ) + (x, 0) = (m + x, 0) := by simp
      rw [e]
      exact hmf i₀ (m + x)
  have hβinj : ∀ x ∈ Icc (-(3 * l + η)) (3 * l + η), ∀ x' ∈ Icc (-(3 * l + η)) (3 * l + η),
      β (x, 0) = β (x', 0) → x = x' := by
    intro x hx x' hx' hxx'
    have h1 := hβg x 0 (abs_le.2 hx) (by simpa using hη₀.le)
    have h2 := hβg x' 0 (abs_le.2 hx') (by simpa using hη₀.le)
    rw [hxx', h2] at h1
    obtain ⟨-, k, hk⟩ := hcore i₀ i₀ _ _ h1
    have hk' : x = x' + k := by linarith
    have hk0 : (k : ℝ) = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        have e : (k : ℝ) = x - x' := by linarith
        rw [e, abs_lt]
        constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
      have h4 : |k| < 1 := by exact_mod_cast h3
      have h5 : k = 0 := Int.abs_lt_one_iff.1 h4
      rw [h5, Int.cast_zero]
    rw [hk', hk0, add_zero]
  obtain ⟨ρ, hρ, hTinj, hTdet⟩ := exists_pos_stripTube hβ hβD hβinj
  set T := stripTube β with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_stripTube hβ
  -- the thin bands away from the window
  obtain ⟨U, V, hU, hV, hUV, hCU, δ, hδ, hVfar⟩ :=
    hh.exists_separation i₀ m (r := 3 * l) (r' := 3 * l + η) (by linarith)
  obtain ⟨δ₂, hδ₂, hboxU⟩ := exists_pos_tubeBox_subset (a := -(3 * l)) (b := 3 * l)
    (U := (fun q => ψ (T q)) ⁻¹' U) (hU.preimage (hψ.continuous.comp hTs.continuous))
    (fun x hx => by
      have hx' := abs_le.2 hx
      change ψ (T !₂[x, 0, 0]) ∈ U
      rw [hT, stripTube_apply_zero, hβg x 0 (by linarith) (by simpa using hη₀.le)]
      exact hCU x hx')
  obtain ⟨εb, hεb, hband⟩ := exists_pos_forall_isBandFamily_thinBand (I := I) (Φ := fun _ => h)
    (fun i => (hsm i).comp contDiff_snd.contMDiff) (fun _ _ => hh)
  refine ⟨min εb (min (ρ / 16) (min (η₀ / 2) (min (δ₂ / 12) δ))), by positivity,
    fun w hw hww₀ => ?_⟩
  have hw1 : w ≤ εb := hww₀.trans (min_le_left _ _)
  have hw2 : 16 * w ≤ ρ := by
    have := hww₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hw3 : 2 * w ≤ η₀ := by
    have := hww₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hw4 : 12 * w ≤ δ₂ := by
    have := hww₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hw5 : w ≤ δ := hww₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  set ε : ℝ := min 1 (η / l) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hη0 hl0)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεl : ε * l ≤ η := by
    have := min_le_right 1 (η / l)
    rw [← hε] at this
    calc ε * l ≤ η / l * l := mul_le_mul_of_nonneg_right this hl0.le
      _ = η := by field_simp
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun p => ψ (T (tubeScale l w (ballCompress ε p)))
    with hφ
  -- the scaled points lie in the box
  have hbox : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ k, |p k| ≤ 3 + ε) →
      tubeScale l w p ∈ tubeBox (-(3 * l + η)) (3 * l + η) ρ := by
    intro p hp
    rw [tubeScale_apply]
    have hw4' : 4 * w * (3 + ε) ≤ ρ := by
      have : 4 * w * (3 + ε) ≤ 4 * w * 4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine ⟨abs_le.1 ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      rw [abs_mul, abs_of_pos hl0]
      have : l * |p 0| ≤ l * (3 + ε) := mul_le_mul_of_nonneg_left (hp 0) hl0.le
      linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
      exact (mul_le_mul_of_nonneg_left (hp 1) (by positivity)).trans hw4'
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
      exact (mul_le_mul_of_nonneg_left (hp 2) (by positivity)).trans hw4'
  have hboxc : ∀ p : EuclideanSpace ℝ (Fin 3),
      tubeScale l w (ballCompress ε p) ∈ tubeBox (-(3 * l + η)) (3 * l + η) ρ :=
    fun p => hbox _ fun k => (abs_ballCompress_lt hε0 p k).le
  have hboxs : ∀ p ∈ standardBall,
      tubeScale l w p ∈ tubeBox (-(3 * l + η)) (3 * l + η) ρ :=
    fun p hp => hbox _ fun k => (hp k).trans (by linarith)
  have hφs : ∀ p ∈ standardBall, φ p = ψ (T (tubeScale l w p)) := fun p hp => by
    rw [hφ]
    simp only
    rw [ballCompress_of_mem_standardBall hε0 hp]
  -- the flat strip
  have hflat : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-2 : ℝ) 2,
      thinBand w h i₀ (m + l * t, 1 * s) = φ !₂[t, s / 4, 0] := by
    intro t ht s hs
    have hmemB : (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
      intro k
      fin_cases k
      · simpa using abs_le.2 ht
      · have := abs_le.2 hs
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · simp
    have e : tubeScale l w !₂[t, s / 4, 0] = !₂[l * t, w * s, 0] := by
      rw [tubeScale_apply]
      ext k
      fin_cases k
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · simp
    rw [hφs _ hmemB, e, hT, stripTube_apply_zero, thinBand_apply, one_mul]
    have ht' := abs_le.2 ht
    have hs' := abs_le.2 hs
    have h1 : |l * t| ≤ 3 * l + η := by
      rw [abs_mul, abs_of_pos hl0]
      have : l * |t| ≤ l * 3 := mul_le_mul_of_nonneg_left ht' hl0.le
      linarith
    have h2 : |w * s| ≤ η₀ := by
      rw [abs_mul, abs_of_pos hw]
      have : w * |s| ≤ w * 2 := mul_le_mul_of_nonneg_left hs' hw.le
      linarith
    rw [hβg (l * t) (w * s) h1 h2]
  refine ⟨φ, hband 0 (left_mem_Icc.2 zero_le_one) w hw hw1, ⟨?_, ?_, ?_⟩, hl0.ne', by simp,
    fun t ht s hs => hflat t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs,
    fun t ht s hs => hflat t ht s ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  · exact hψ.comp (hTs.comp ((tubeScale l w).contDiff.comp (contDiff_ballCompress ε))).contMDiff
  · intro x
    have hS : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => T (tubeScale l w p) :=
      hTs.comp (tubeScale l w).contDiff
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p => T (tubeScale l w p)) (ballCompress ε x) :=
      preservesAt_comp_tubeScale hTs hl0 hw (hTdet _ (hboxc x))
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p => T (tubeScale l w (ballCompress ε p))) x :=
      Manifold.Orientation.PreservesAt.comp (f := ballCompress ε)
        (g := fun p => T (tubeScale l w p)) (x := x) h1 (preserves_ballCompress hε0 x)
        (hS.contMDiff.mdifferentiableAt (by simp))
        ((contDiff_ballCompress ε).contMDiff.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p => T (tubeScale l w (ballCompress ε p))) (g := ψ) (x := x)
      (hψo _) h2 (hψ.mdifferentiableAt (by simp))
      ((hS.comp (contDiff_ballCompress ε)).contMDiff.mdifferentiableAt (by simp))
  · intro p hp p' hp' hpp'
    rw [hφs p hp, hφs p' hp'] at hpp'
    have heq := hTinj (hboxs p hp) (hboxs p' hp') (hψinj hpp')
    rw [tubeScale_apply, tubeScale_apply] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    ext j
    fin_cases j
    · exact mul_left_cancel₀ hl0.ne' h0
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h1
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h2
  · apply Subset.antisymm
    · rintro x ⟨⟨i, τ, s, hs, rfl⟩, p, hp, hpx⟩
      rw [thinBand_apply] at hpx
      rw [hφs p hp] at hpx
      have hws : |w * s| ≤ w := by
        rw [abs_mul, abs_of_pos hw]
        exact mul_le_of_le_one_right hw.le hs
      -- the parameter lies in the window
      have hq := hboxs p hp
      have hpU : ψ (T (tubeScale l w p)) ∈ U := by
        have h12 : ∀ k, |4 * w * p k| ≤ δ₂ := fun k => by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
          have : 4 * w * |p k| ≤ 4 * w * 3 := mul_le_mul_of_nonneg_left (hp k) (by positivity)
          linarith
        refine hboxU ⟨?_, ?_, ?_⟩
        · rw [tubeScale_apply]
          simp only [Matrix.cons_val_zero]
          have h3 : |l * p 0| ≤ 3 * l := by
            rw [abs_mul, abs_of_pos hl0]
            have : l * |p 0| ≤ l * 3 := mul_le_mul_of_nonneg_left (hp 0) hl0.le
            linarith
          exact abs_le.1 h3
        · rw [tubeScale_apply]
          simpa using h12 1
        · rw [tubeScale_apply]
          simpa using h12 2
      have hnear : i = i₀ ∧ ∃ k : ℤ, |τ - k - m| < 3 * l + η := by
        by_contra hcon
        have hfar : i ≠ i₀ ∨ ∀ k : ℤ, 3 * l + η ≤ |τ - k - m| := by
          by_cases hi : i = i₀
          · right
            intro k
            by_contra hk
            exact hcon ⟨hi, k, not_le.1 hk⟩
          · exact Or.inl hi
        have hxV : h i (τ, w * s) ∈ V := hVfar i τ (w * s) (hws.trans hw5) hfar
        rw [← hpx] at hxV
        exact Set.disjoint_left.1 hUV hpU hxV
      obtain ⟨hi, k, hk⟩ := hnear
      rw [hi] at hpx
      have e1 : h i₀ (τ, w * s) = h i₀ (m + (τ - k - m), w * s) := by
        have := apply_add_int_of_periodic (hper i₀) k (m + (τ - k - m)) (w * s)
        rw [← this]
        congr 2
        ring
      have e2 : h i₀ (m + (τ - k - m), w * s) = ψ (T !₂[τ - k - m, w * s, 0]) := by
        rw [hT, stripTube_apply_zero, hβg (τ - k - m) (w * s) hk.le (by linarith)]
      have hq' : (!₂[τ - k - m, w * s, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          tubeBox (-(3 * l + η)) (3 * l + η) ρ := by
        refine ⟨abs_le.1 (by simpa using hk.le), ?_, ?_⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith
        · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_zero]
          linarith
      rw [e1, e2] at hpx
      have heq := hTinj hq hq' (hψinj hpx)
      rw [tubeScale_apply] at heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at h1 h2
      have hp1 : p 1 = s / 4 := by
        have : 4 * w * p 1 = 4 * w * (s / 4) := by rw [h1]; ring
        exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) this
      have hp2 : p 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (by positivity)
        · exact h
      have hpe : (!₂[p 0, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) = p := by
        ext j
        fin_cases j
        · simp
        · simpa using hp1.symm
        · simpa using hp2.symm
      refine ⟨p, ⟨(p 0, s), ⟨abs_le.1 (hp 0), abs_le.1 hs⟩, hpe⟩, ?_⟩
      rw [hφs p hp, thinBand_apply, hi, e1, e2, hpx]
    · rintro _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      have hmemB : (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
        intro k
        fin_cases k
        · simpa using abs_le.2 ht
        · have := abs_le.2 hs
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · simp
      refine ⟨⟨i₀, m + l * t, s, abs_le.2 hs, ?_⟩, _, hmemB, rfl⟩
      have := hflat t ht s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [one_mul] at this
      exact this

/-- **Flat strip charts about a point of a core.**  In an oriented Hausdorff manifold of
dimension three, about every parameter `s₀` of the core of a band `h i₀` of a family of germs of
bands there is a window such that, for every small enough width, the thinner bands are a family
of pairwise disjoint embedded annuli of which the band of index `i₀` runs through an oriented
coordinate ball as the flat strip on this window. -/
theorem exists_isWide_thinBand_at [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {h : Fin n → ℝ × ℝ → M} (hh : IsBandGerm I h)
    (i₀ : Fin n) (s₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      ∃ φ : EuclideanSpace ℝ (Fin 3) → M, StripSurgery.IsWide I o (thinBand w h) φ i₀ s₀ c 1 := by
  obtain ⟨ψ, hψ, hψinj, hψo, hψ0, -⟩ :=
    exists_contMDiff_injective_preserves o hE (hh.2.2.2.2 i₀ s₀) univ_mem
  have hopen : IsOpen (range ψ) := (isLocalDiffeomorph_of_preserves hψ hψo).isOpen_range
  have hcont : Continuous fun τ : ℝ => h i₀ (τ, 0) :=
    (hh.1 i₀).continuous.comp (continuous_id.prodMk continuous_const)
  have hmem : (fun τ : ℝ => h i₀ (τ, 0)) ⁻¹' range ψ ∈ 𝓝 s₀ :=
    (hopen.preimage hcont).mem_nhds ⟨0, hψ0⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
  set r' : ℝ := min (r / 2) (1 / 3) with hr'
  have hr'0 : 0 < r' := lt_min (by positivity) (by norm_num)
  have hr'1 : r' ≤ 1 / 3 := min_le_right _ _
  have hr'2 : r' ≤ r / 2 := min_le_left _ _
  obtain ⟨w₀, hw₀, hW⟩ := exists_isWide_thinBand o hh i₀ hψ hψinj hψo (a := s₀ - r')
    (b := s₀ + r') (by linarith) (by linarith) (fun τ hτ => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]))
  refine ⟨r' / 3, by positivity, w₀, hw₀, fun w hw hww => ?_⟩
  obtain ⟨φ, hφ⟩ := hW w hw hww
  have e1 : (s₀ - r' + (s₀ + r')) / 2 = s₀ := by ring
  have e2 : (s₀ + r' - (s₀ - r')) / 6 = r' / 3 := by ring
  rw [e1, e2] at hφ
  exact ⟨φ, hφ⟩

/-- **Framing twists exist on every nonempty framed link.**  In an oriented Hausdorff manifold
of dimension three, every nonempty framed link `L` is isotopic to a framed link `L₁`, swept out
by thinner bands, which has a positive twist of the framing `L₂`: a strip of a band of `L₁` is
the flat strip of an oriented coordinate ball, in which it is replaced by the twisted strip. -/
theorem FramedLink.exists_isFramingTwist [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) (hL : (L : Set M).Nonempty) :
    ∃ L₁ L₂ : FramedLink I M, L.IsotopicB L₁ ∧ IsFramingTwist o L₁ L₂ := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  obtain ⟨x, hx⟩ := hL
  rw [hLb'] at hx
  obtain ⟨i₀, -⟩ := hx
  obtain ⟨c, -, w₀, hw₀, hW⟩ := exists_isWide_thinBand_at o hE hb.isBandGerm i₀ 0
  obtain ⟨φ, hφ⟩ := hW (min w₀ 1) (lt_min hw₀ one_pos) (min_le_left _ _)
  have e : StripSurgery.angleStrip (StripSurgery.turnAngle 0) =
      fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
    funext q
    simp [StripSurgery.angleStrip, StripSurgery.turnAngle]
  refine ⟨StripSurgery.surgeryLink hφ (StripSurgery.isStripOn_turnAngle 0 Fin.elim0),
    StripSurgery.surgeryLink hφ (StripSurgery.isStripOn_turnAngleSucc 0 Fin.elim0), ?_,
    StripSurgery.isFramingTwist_turnAngleSucc hφ Fin.elim0 0⟩
  refine (FramedLink.bandIsotopic_thinBand hb (lt_min hw₀ one_pos) (min_le_right _ _) hLb'
    ?_).isotopic
  rw [StripSurgery.surgeryLink_congr hφ (StripSurgery.isStripOn_turnAngle 0 Fin.elim0)
    (StripSurgery.isStripOn_flat Fin.elim0) (by rw [e]), StripSurgery.coe_surgeryLink_flat]

end Skein
