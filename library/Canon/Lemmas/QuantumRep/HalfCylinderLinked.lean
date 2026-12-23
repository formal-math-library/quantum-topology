/-
The operator space of the half-cylinder whose boundary circle has the colour one, at twelfth
roots of unity.
-/
import Canon.Lemmas.QuantumRep.HalfCylinderCap
import Canon.Lemmas.QuantumRep.EmbeddedSurface
import Canon.Lemmas.QuantumRep.ColourOne
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Analysis.GaussLinking.DiagonalReflection
import Canon.Lemmas.Analysis.GaussLinking.Covering

/-!
# The half-cylinder with a boundary circle of colour one

At a twelfth root of unity `A` the scalar `-(A⁴ + A⁻⁴)` of the colour `1` is the product of the
value `-(A² + A⁻²)` of a trivial loop with `A⁶`.  So the relation of a boundary component of
colour `1` holds for the linking functional of `ℝ³` when the band parallel to the boundary,
besides bounding a disc outside the thickened surface, is linked an odd number of times with a
fixed unknot added to every link.

For the half-cylinder `[0, ∞) × S¹`, mapped into `ℝ³` through the thickened torus with the cap
of `QuantumRep.halfCylinderCap` on its boundary circle, that unknot is the closing band: the
image of the flat unknot under an affine map, a circle of radius `6` about the point
`(0, 0, 6)` in the plane where the second coordinate vanishes.  It runs through the cap and
around the tube of the torus, outside the thickened half-cylinder, and its Gauss linking
integral with the boundary circle is `4π`, that of the Hopf link.

## Main results

* `QuantumRep.halfCylinderClosingBand`: the closing band, with
  `QuantumRep.isBandFamily_halfCylinderClosingBand` and
  `QuantumRep.thickTorusEmbedding_halfCylinder_notMem_closingBand`.
* `QuantumRep.linkingIntegral_closingEdge_boundary`: the Gauss linking integral of the edge of
  the closing band with the boundary circle is `4π`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_linked_cap`: when `A ^ 12 = 1`,
  on a surface whose thickening is embedded in `ℝ³`, with boundary components of colour `1`
  that are capped and linked an odd number of times with a band outside the image, the class of
  the empty link is not zero.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_halfCylinder_of_colour_one`: the half-cylinder
  whose boundary circle has the colour `1`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)
open Skein.TorusChart (radius thickTorusEmbedding)

/-! ### The closing band -/

/-- The affine map `y ↦ (4 y₁, y₂ - 1, 6 + 4 y₀)` of `ℝ³`. -/
def closingAffine (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * y 1, y 2 - 1, 6 + 4 * y 0]

/-- The inverse `x ↦ ((x₂ - 6) / 4, x₀ / 4, x₁ + 1)` of `closingAffine`. -/
def closingAffineInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(x 2 - 6) / 4, x 0 / 4, x 1 + 1]

/-- `closingAffineInv` is a left inverse of `closingAffine`. -/
theorem closingAffineInv_closingAffine (y : EuclideanSpace ℝ (Fin 3)) :
    closingAffineInv (closingAffine y) = y := by
  ext i
  fin_cases i
  · change (6 + 4 * y 0 - 6) / 4 = y 0
    ring
  · change 4 * y 1 / 4 = y 1
    ring
  · change y 2 - 1 + 1 = y 2
    ring

/-- The affine map `closingAffine` is smooth. -/
theorem contDiff_closingAffine : ContDiff ℝ ∞ closingAffine := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (contDiff_piLp_apply 2)
  · exact (contDiff_piLp_apply 2).sub contDiff_const
  · exact contDiff_const.add (contDiff_const.mul (contDiff_piLp_apply 2))

/-- The affine map `closingAffineInv` is smooth. -/
theorem contDiff_closingAffineInv : ContDiff ℝ ∞ closingAffineInv := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiff_piLp_apply 2).sub contDiff_const).div_const _
  · exact (contDiff_piLp_apply 2).div_const _
  · exact (contDiff_piLp_apply 2).add contDiff_const

/-- The closing band of the half-cylinder in `ℝ³`: the annulus of the points
`(6 sin θ, h - 1, 6 + 6 cos θ)` with `|h| ≤ 1`, run once as the first parameter runs over an
interval of length `1`.  It is the image of the band of the flat unknot under the affine map
`closingAffine`. -/
def halfCylinderClosingBand : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
  closingAffine (Skein.flatUnknotBand i p)

/-- The coordinates of the closing band. -/
theorem halfCylinderClosingBand_apply (i : Fin 1) (p : ℝ × ℝ) :
    halfCylinderClosingBand i p =
      !₂[6 * Real.sin (2 * Real.pi * p.1), p.2 - 1, 6 + 6 * Real.cos (2 * Real.pi * p.1)] := by
  ext k
  fin_cases k
  · change 4 * (3 / 2 * Real.sin (2 * Real.pi * p.1)) = 6 * Real.sin (2 * Real.pi * p.1)
    ring
  · rfl
  · change 6 + 4 * (3 / 2 * Real.cos (2 * Real.pi * p.1)) = 6 + 6 * Real.cos (2 * Real.pi * p.1)
    ring

/-- The closing band is a family of one band of `ℝ³`. -/
theorem isBandFamily_halfCylinderClosingBand :
    Skein.IsBandFamily (𝓡 3) halfCylinderClosingBand := by
  refine Skein.isBandFamily_flatUnknotBand.comp_of_injOn contDiff_closingAffine.contMDiff
    (fun x _ y _ h => ?_) (fun x _ => ?_) fun x _ => BoundarylessManifold.isInteriorPoint
  · rw [← closingAffineInv_closingAffine x, h, closingAffineInv_closingAffine]
  · exact (bijective_mfderiv_of_leftInverse closingAffineInv_closingAffine rfl
      (contDiff_closingAffine.contMDiff.mdifferentiableAt (by simp))
      (contDiff_closingAffineInv.contMDiff.mdifferentiableAt (by simp))).1

/-- The points of the closing band lie on the cylinder `x₀² + (x₂ - 6)² = 36` at the heights
`-2 ≤ x₁ ≤ 0`. -/
theorem bandSet_halfCylinderClosingBand_subset :
    Skein.bandSet halfCylinderClosingBand ⊆
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + (x 2 - 6) ^ 2 = 36 ∧ |x 1 + 1| ≤ 1} := by
  rintro x ⟨i, s, t, ht, rfl⟩
  rw [halfCylinderClosingBand_apply]
  refine ⟨?_, ?_⟩
  · change (6 * Real.sin (2 * Real.pi * s)) ^ 2 + (6 + 6 * Real.cos (2 * Real.pi * s) - 6) ^ 2 = 36
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · change |t - 1 + 1| ≤ 1
    rwa [sub_add_cancel]

/-- No point of the cylinder `x₀² + (x₂ - 6)² = 36` at the heights `-2 ≤ x₁ ≤ 0` has the form
`(± r s, ± (4 + r c) v, ± (4 + r c) w)` with `0 < r < 4`, `s² + c² = 1`, `c > 0` and
`v² + w² = 1`: these are the points of the thickened half-cylinder in `ℝ³` and their
opposites. -/
private theorem closing_arith {r s cc im re y0 y1 y2 : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (hcc : 0 < cc) (hsc : s ^ 2 + cc ^ 2 = 1) (hζ : im ^ 2 + re ^ 2 = 1)
    (h0 : y0 ^ 2 = (r * s) ^ 2) (h1 : y1 ^ 2 = ((4 + r * cc) * im) ^ 2)
    (h2 : y2 ^ 2 = ((4 + r * cc) * re) ^ 2)
    (hband : y0 ^ 2 + (y2 - 6) ^ 2 = 36) (hy1 : |y1 + 1| ≤ 1) : False := by
  obtain ⟨hy1a, hy1b⟩ := abs_le.1 hy1
  have hR : 4 < 4 + r * cc := by nlinarith [mul_pos hr0 hcc]
  set R := 4 + r * cc with hRdef
  have hy1sq : y1 ^ 2 ≤ 4 := by nlinarith
  have key1 : y1 ^ 2 + y2 ^ 2 = R ^ 2 := by
    rw [h1, h2]
    calc (R * im) ^ 2 + (R * re) ^ 2 = R ^ 2 * (im ^ 2 + re ^ 2) := by ring
      _ = R ^ 2 := by rw [hζ, mul_one]
  have key0 : y0 ^ 2 = r ^ 2 - (R - 4) ^ 2 := by
    have hs : s ^ 2 = 1 - cc ^ 2 := by linarith
    calc y0 ^ 2 = r ^ 2 * s ^ 2 := by rw [h0]; ring
      _ = r ^ 2 - (R - 4) ^ 2 := by rw [hs, hRdef]; ring
  have hr2 : r ^ 2 < 16 := by nlinarith
  have h12 : 12 * y2 = r ^ 2 + 8 * R - 16 - y1 ^ 2 := by nlinarith
  have hup : 12 * y2 < 8 * R := by nlinarith [sq_nonneg y1]
  have hlo : 0 < 12 * y2 := by nlinarith [sq_nonneg r]
  nlinarith [mul_pos (sub_pos.2 hup) (add_pos hlo (by linarith : (0 : ℝ) < 8 * R)),
    mul_pos (sub_pos.2 hR) (sub_pos.2 hR)]

/-- The image of the thickened half-cylinder in `ℝ³` and its point reflection miss the closing
band. -/
theorem thickTorusEmbedding_halfCylinder_notMem_closingBand
    (q : (EuclideanHalfSpace 1 × Circle) × ℝ) :
    (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q ∉
        Skein.bandSet halfCylinderClosingBand ∧
      -(thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q ∉
        Skein.bandSet halfCylinderClosingBand := by
  have hnorm : ∀ ζ : Circle, (ζ : ℂ).im ^ 2 + (ζ : ℂ).re ^ 2 = 1 := fun ζ => by
    have h := Complex.sq_norm (ζ : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    nlinarith
  have hcc : 0 < (Circle.exp (Real.arctan (halfLineCoord q.1.1)) : ℂ).re := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_arctan_pos _
  constructor
  · intro hmem
    obtain ⟨hb, hy1⟩ := bandSet_halfCylinderClosingBand_subset hmem
    exact closing_arith (Skein.TorusChart.radius_pos q.2) (Skein.TorusChart.radius_lt_four q.2)
      hcc (hnorm _) (hnorm q.1.2) rfl rfl rfl hb hy1
  · intro hmem
    obtain ⟨hb, hy1⟩ := bandSet_halfCylinderClosingBand_subset hmem
    refine closing_arith (Skein.TorusChart.radius_pos q.2) (Skein.TorusChart.radius_lt_four q.2)
      hcc (hnorm _) (hnorm q.1.2) ?_ ?_ ?_ hb hy1
    · exact neg_sq _
    · exact neg_sq _
    · exact neg_sq _

/-! ### The linking of the closing band with the boundary circle -/

/-- The edge at height `1` of the closing band, with period `2π`: the circle
`x ↦ (6 sin x, 0, 6 + 6 cos x)`. -/
theorem halfCylinderClosingBand_edge (x : ℝ) :
    halfCylinderClosingBand 0 ((2 * Real.pi)⁻¹ * x, 1) =
      !₂[6 * Real.sin x, 0, 6 + 6 * Real.cos x] := by
  have h : 2 * Real.pi * ((2 * Real.pi)⁻¹ * x) = x := by
    have : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  rw [halfCylinderClosingBand_apply]
  simp only [h, sub_self]

/-- The boundary circle of the thickened half-cylinder in `ℝ³` at the height `0`: the circle
`x ↦ (0, 6 sin x, 6 cos x)`. -/
theorem thickTorusEmbedding_halfCylinder_boundary (x : ℝ) :
    thickTorusEmbedding (halfCylinderTorusMap (halfCylinderCollar (Circle.exp x, 0)), 0) =
      !₂[0, 6 * Real.sin x, 6 * Real.cos x] := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hr : (4 : ℝ) + radius 0 = 6 := by
    unfold radius
    rw [Real.arctan_zero]
    norm_num
  unfold thickTorusEmbedding halfCylinderTorusMap halfCylinderCollar
  simp only [h0, Real.arctan_zero, Circle.exp_zero, Circle.coe_one, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **The closing band links the boundary circle once.**  The edge of the closing band and the
boundary circle of the thickened half-cylinder in `ℝ³`, the latter run from any starting point,
are the images of the two circles of the Hopf link under a reflection and a scaling, so that
their Gauss linking integral is `4π`. -/
theorem linkingIntegral_closingEdge_boundary (a : ℝ) :
    Knot.linkingIntegral
      (fun x : ℝ => (!₂[6 * Real.sin x, 0, 6 + 6 * Real.cos x] : EuclideanSpace ℝ (Fin 3)))
      (fun x : ℝ => (!₂[0, 6 * Real.sin (x + a), 6 * Real.cos (x + a)] :
        EuclideanSpace ℝ (Fin 3))) = 4 * Real.pi := by
  set h₀ : ℝ → ℝ × ℝ × ℝ := fun s => (Real.cos s, Real.sin s, 0) with hh₀
  set h₁ : ℝ → ℝ × ℝ × ℝ := fun t => (1 + Real.cos t, 0, Real.sin t) with hh₁
  have e₁ : (fun s : ℝ => Knot.coords3
      (!₂[6 * Real.sin s, 0, 6 + 6 * Real.cos s] : EuclideanSpace ℝ (Fin 3))) =
      fun s => (6 : ℝ) • GaussLinking.diagonalReflection (h₁ s) := by
    funext s
    simp only [Knot.coords3_apply, GaussLinking.diagonalReflection_apply, hh₁, Prod.smul_mk,
      smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · change (0 : ℝ) = 6 * 0
      ring
    · change 6 + 6 * Real.cos s = 6 * (1 + Real.cos s)
      ring
  have e₀ : (fun t : ℝ => Knot.coords3
      (!₂[0, 6 * Real.sin (t + a), 6 * Real.cos (t + a)] : EuclideanSpace ℝ (Fin 3))) =
      fun t => (6 : ℝ) • GaussLinking.diagonalReflection (h₀ (t + a)) := by
    funext t
    simp only [Knot.coords3_apply, GaussLinking.diagonalReflection_apply, hh₀, Prod.smul_mk,
      smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) = 6 * 0
      ring
    · rfl
    · rfl
  have hc₀ : ContDiff ℝ 1 h₀ :=
    Real.contDiff_cos.prodMk (Real.contDiff_sin.prodMk contDiff_const)
  have hc₁ : ContDiff ℝ 1 h₁ :=
    (contDiff_const.add Real.contDiff_cos).prodMk (contDiff_const.prodMk Real.contDiff_sin)
  have hp₀ : Function.Periodic h₀ (2 * Real.pi) := fun s => by
    simp only [hh₀, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hne : ∀ s t, h₀ s ≠ h₁ t := by
    intro s t h
    simp only [hh₀, hh₁, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    rw [h2, h1] at hs
    rw [← h3] at ht
    nlinarith
  unfold Knot.linkingIntegral
  rw [e₁, e₀, GaussLinking.gaussLinking_const_smul (by norm_num : (0 : ℝ) < 6),
    GaussLinking.gaussLinking_diagonalReflection (2 * Real.pi) h₁ (fun t => h₀ (t + a)),
    GaussLinking.gaussLinking_comp_add_right h₁ hp₀ a,
    ← GaussLinking.gaussLinking_symm (by positivity) hc₀ hc₁ hne,
    GaussLinking.gaussLinking_hopf_eq, neg_neg]

/-! ### Boundary components of colour one -/

section Linked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The operator space at a twelfth root of unity, boundary components of colour `1`.**  Let
`A ^ 12 = 1`, let `S` be a surface whose thickening `S × ℝ` has a smooth injective
orientation-preserving map `j` into `ℝ³`, and let `u` be a band of `ℝ³` outside the image of
`j`.  Let all marked points have the colour `0` and all boundary components the colour `1`, and
suppose that every boundary component is capped in `ℝ³` and linked with the band `u`: it is the
image of the circle under a continuous injective map `g`, there is a solid cylinder `κ`,
continuous and injective on `D × [-1, 1]`, which is `j (g ζ, t)` on the side and lies outside
the image of `j` over the open disc, and the loop `ζ ↦ j (g ζ, 0)` has an odd linking number
with the edge of `u`.  Then the class of the empty link in the operator space is not zero.

The linking functional of `ℝ³`, applied to the image of a link under `j` together with the band
`u`, vanishes on the radical.  The band of the relation of a marked point is on the side of a
solid cylinder in the image of `j`, which adds one component and no linking.  The band of the
relation of a boundary component is on the side of the thickened collar with the cap
(`QuantumRep.exists_cap_of_collar`), a solid cylinder that `u` runs through: its core is
homotopic in the image of `j` to the boundary circle, so it links `u` an odd number of times
and adds one component and `2` to the total self-linking number
(`Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion_of_annulus`), and the
factor `-(A² + A⁻²) A⁶` of the functional is the scalar `-(A⁴ + A⁻⁴)` of the colour `1`. -/
theorem OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_linked_cap [T2Space S]
    {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ} (hA : A ^ 12 = 1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hc : ∀ b, c b = 1)
    (hd : ∀ p ∈ P, d p = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hu : Skein.IsBandFamily (𝓡 3) u)
    (hju : Disjoint (range j) (Skein.bandSet u))
    (hcap : ∀ b : ConnectedComponents (I.boundary S),
      ∃ (g : Circle → S) (κ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)), Continuous g ∧ Injective g ∧
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ⊆ range g ∧
        ContinuousOn κ Skein.solidCylinder ∧ InjOn κ Skein.solidCylinder ∧
        (∀ (ζ : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → κ ((ζ : ℂ), t) = j (g ζ, t)) ∧
        (∀ (z : ℂ) (t : ℝ), ‖z‖ < 1 → t ∈ Icc (-1 : ℝ) 1 → κ (z, t) ∉ range j) ∧
        ∀ ℓ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ),
          (∀ ζ, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = j (g ζ, 0)) →
          Odd (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ)) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  set ι : punctured P × ℝ → S × ℝ := Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)
    with hιdef
  have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ ι :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (o.prod Manifold3.realLine) ι :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured P))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  have hj' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (j ∘ ι) := hj.comp hι
  have hinj' : Injective (j ∘ ι) := hinj.comp (Subtype.val_injective.prodMap injective_id)
  have ho' : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Manifold.Orientation.euclidean 3) (j ∘ ι) := fun q =>
    (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
  -- the closing band, a framed link outside the image of the thickened surface
  set U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Skein.bandSet u, 1, u, hu, rfl⟩ with hU
  have hUcoe : (U : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet u := rfl
  have hdisj : Disjoint (range (j ∘ ι)) (U : Set (EuclideanSpace ℝ (Fin 3))) :=
    hju.mono_left (range_comp_subset_range _ _)
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P)) with ho₃
  set Φ : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] ℂ :=
    (Skein.linkingFunctional ℂ A hA).comp
      (Skein.SkeinModule.unionRight o₃ (Manifold.Orientation.euclidean 3) ℂ A (j ∘ ι) U) with hΦ
  have hΦmk : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      Φ (Skein.SkeinModule.mk o₃ ℂ A L) =
        Skein.linkingValue ℂ A 1 ((L.map (j ∘ ι)).union U) := by
    intro L
    rw [hΦ, LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj,
      Skein.linkingFunctional_mk]
  have hcoe : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj' hinj' ho' L, image_comp]
    rfl
  have hcoeU : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow L ∪ Skein.bandSet u := by
    intro L
    rw [Skein.FramedLink.coe_map_union hj' hinj' ho' L hdisj, ← hcoe L,
      Skein.FramedLink.coe_map hj' hinj' ho' L, hUcoe]
  have hA' : (A : ℂ) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  -- the edge of the closing band
  have hKu : ∀ x : ℝ, u 0 ((2 * Real.pi)⁻¹ * x, 1) ∈ Skein.bandSet u := fun x =>
    ⟨0, (2 * Real.pi)⁻¹ * x, 1, by norm_num, rfl⟩
  have hjK : ∀ q : S × ℝ, j q ∈ (range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ := by
    rintro q ⟨x, hx⟩
    exact disjoint_left.1 hju (mem_range_self q) (hx ▸ hKu x)
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations o₃ A c d ≤ LinearMap.ker Φ := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, hΦ, LinearMap.comp_apply,
        mem_radical_iff.mp hx (j ∘ ι) U hj' hinj' ho' hdisj, map_zero]
    rintro x (⟨L, L', e, he0, hec, hei, -, hL, hL', rfl⟩ |
      ⟨L, L', e, b, hec, hei, heb, -, hL, hL', rfl⟩)
    · -- a marked point: the solid cylinder is the thickened disc, which the band `u` misses
      rw [SetLike.mem_coe, LinearMap.mem_ker, hd _ he0]
      set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => j (e p.1, p.2) with hΨ
      have hΨc : ContinuousOn Ψ Skein.solidCylinder :=
        hj.continuous.comp_continuousOn
          ((hec.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      have hΨi : InjOn Ψ Skein.solidCylinder := by
        rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
        have h' := hinj h
        rw [Prod.mk.injEq] at h'
        exact Prod.ext (hei hz hz' h'.1) h'.2
      have himg : ∀ (V : Set ℂ) (T : Set ℝ), Ψ '' (V ×ˢ T) = j '' ((e '' V) ×ˢ T) := by
        intro V T
        ext x
        constructor
        · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          exact ⟨(e z, t), ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
        · rintro ⟨⟨y, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
          exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
      have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder)
          (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoeU, Skein.solidCylinder, himg, disjoint_union_right]
        refine ⟨?_, hju.mono_left (image_subset_range _ _)⟩
        rw [Set.disjoint_left]
        rintro x ⟨q', hq', rfl⟩ ⟨q, hq, h⟩
        rw [hinj h] at hq
        exact Set.disjoint_left.1 hL hq ⟨hq'.1, mem_univ _⟩
      have hunion :
          (((L'.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) =
          (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (sphere 0 1 ×ˢ Icc (-1) 1) := by
        rw [hcoeU, hcoeU, hL', image_union, himg, union_right_comm]
      obtain ⟨hn, hs⟩ :=
        Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hdisjΨ hunion
      rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_trivialUnion 1 hn hs,
        peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
      ring
    · -- a boundary component: the thickened collar with the cap, which the band `u` runs
      -- through
      rw [SetLike.mem_coe, LinearMap.mem_ker, hc b]
      obtain ⟨g, κ, hg, hgi, hgb, hκc, hκi, hκj, hκo, hodd⟩ := hcap b
      obtain ⟨Ψ, hΨc, hΨi, hside, hsub⟩ := exists_cap_of_collar hj.continuous hinj hg hgi hκc
        hκi hκj hκo hec hei (heb.trans_subset hgb)
      have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder) (j '' shadow L) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨q, hq, rfl⟩
        rcases hsub hx with ⟨q', hq', h⟩ | hx'
        · rw [hinj h] at hq'
          exact Set.disjoint_left.1 hL hq hq'
        · exact hx' ⟨q, rfl⟩
      have hsideS : sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ Skein.solidCylinder :=
        prod_mono sphere_subset_closedBall subset_rfl
      have hballS : ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ Skein.solidCylinder :=
        prod_mono ball_subset_closedBall subset_rfl
      have hsiderange : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range j := by
        rw [hside]
        exact image_subset_range _ _
      -- the level circles of the collar
      have hlevel : ∀ (ζ : Circle) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
          ((ζ, s) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun ζ s hs =>
        ⟨mem_univ ζ, hs⟩
      have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      -- the annulus over the inner circle of the collar
      set β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
        ⟨fun a => j (e (a.1, 1), (a.2 : ℝ)), hj.continuous.comp
          ((hec.comp_continuous (continuous_fst.prodMk continuous_const)
            fun a => hlevel a.1 1 h1I).prodMk (continuous_subtype_val.comp continuous_snd))⟩
        with hβ
      have hβi : Injective β := by
        rintro ⟨ζ, t⟩ ⟨ζ', t'⟩ h
        have h' := hinj h
        rw [Prod.mk.injEq] at h'
        have h1 := hei (hlevel ζ 1 h1I) (hlevel ζ' 1 h1I) h'.1
        rw [Prod.mk.injEq] at h1
        exact Prod.ext h1.1 (Subtype.ext h'.2)
      have hβr : range β = Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        rw [hside]
        ext x
        constructor
        · rintro ⟨⟨ζ, t⟩, rfl⟩
          exact ⟨(e (ζ, 1), (t : ℝ)), ⟨⟨(ζ, 1), ⟨mem_univ _, rfl⟩, rfl⟩, t.2⟩, rfl⟩
        · rintro ⟨⟨y, t⟩, ⟨⟨⟨ζ, s⟩, ⟨-, hs⟩, rfl⟩, ht⟩, rfl⟩
          rw [mem_singleton_iff] at hs
          subst hs
          exact ⟨(ζ, ⟨t, ht⟩), rfl⟩
      -- the loop at height `1` on the annulus, in the complement of the edge of `u`
      set ℓ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨j (e (ζ, 1), 1), hjK _⟩, (hj.continuous.comp
          ((hec.comp_continuous (continuous_id.prodMk continuous_const)
            fun ζ => hlevel ζ 1 h1I).prodMk continuous_const)).subtype_mk _⟩ with hℓ
      -- the circle `g` run by the outer circle of the collar
      have hex : ∀ ζ : Circle, ∃ ζ' : Circle, g ζ' = e (ζ, 0) := fun ζ =>
        hgb (heb ▸ ⟨(ζ, 0), ⟨mem_univ ζ, rfl⟩, rfl⟩)
      choose θ hθ using hex
      have hgemb : Topology.IsEmbedding fun ζ : Circle => j (g ζ, 0) :=
        ((hj.continuous.comp (hg.prodMk continuous_const)).isClosedEmbedding fun ζ ζ' h =>
          hgi (congrArg Prod.fst (hinj h))).isEmbedding
      have hθc : Continuous θ := by
        rw [hgemb.continuous_iff]
        exact (funext fun ζ => by rw [Function.comp_apply, hθ] :
            (fun ζ : Circle => j (g ζ, 0)) ∘ θ = fun ζ => j (e (ζ, 0), 0)) ▸
          hj.continuous.comp ((hec.comp_continuous (continuous_id.prodMk continuous_const)
            fun ζ => hlevel ζ 0 h0I).prodMk continuous_const)
      have hθi : Injective θ := by
        intro ζ ζ' h
        have h1 : e (ζ, 0) = e (ζ', 0) := by rw [← hθ, ← hθ, h]
        have h2 := hei (hlevel ζ 0 h0I) (hlevel ζ' 0 h0I) h1
        rw [Prod.mk.injEq] at h2
        exact h2.1
      set ℓ₀ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨j (g ζ, 0), hjK _⟩,
          (hj.continuous.comp (hg.prodMk continuous_const)).subtype_mk _⟩ with hℓ₀
      have hhom : ℓ.Homotopic (ℓ₀.comp ⟨θ, hθc⟩) := by
        have hmemI : ∀ p : unitInterval × Circle,
            ((p.2, 1 - (p.1 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
          fun p => hlevel p.2 _ ⟨sub_nonneg.2 p.1.2.2, sub_le_self _ p.1.2.1⟩
        have hc1 : Continuous fun p : unitInterval × Circle => 1 - (p.1 : ℝ) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        refine ⟨{ toContinuousMap := ⟨fun p : unitInterval × Circle =>
            ⟨j (e (p.2, 1 - (p.1 : ℝ)), 1 - (p.1 : ℝ)), hjK _⟩, ?_⟩
                  map_zero_left := fun ζ => ?_
                  map_one_left := fun ζ => ?_ }⟩
        · exact (hj.continuous.comp ((hec.comp_continuous (continuous_snd.prodMk hc1)
            hmemI).prodMk hc1)).subtype_mk _
        · apply Subtype.ext
          change j (e (ζ, 1 - ((0 : unitInterval) : ℝ)), 1 - ((0 : unitInterval) : ℝ)) =
            j (e (ζ, 1), 1)
          rw [Set.Icc.coe_zero, sub_zero]
        · apply Subtype.ext
          change j (e (ζ, 1 - ((1 : unitInterval) : ℝ)), 1 - ((1 : unitInterval) : ℝ)) =
            j (g (θ ζ), 0)
          rw [Set.Icc.coe_one, sub_self, hθ]
      have hoddℓ : Odd (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ) := by
        rw [Knot.loopLinking_eq_of_homotopic _ _ hhom, Knot.loopLinking_comp]
        refine (hodd ℓ₀ fun ζ => rfl).mul ?_
        rcases Circle.degree_eq_one_or_neg_one_of_injective ⟨θ, hθc⟩ hθi with h | h <;> rw [h]
        · exact odd_one
        · exact Odd.neg odd_one
      -- the two links of the relation, with the closing band
      have hYu : Disjoint ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) (Skein.bandSet u) := by
        rw [hcoe]
        exact hju.mono_left (image_subset_range _ _)
      have hX₀ : (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) ∪ Skein.bandSet u := by
        rw [hcoeU, hcoe]
      have hin : Disjoint (Ψ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoe]
        exact hdisjΨ.mono_left (image_mono hballS)
      have hsideX : Disjoint (Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoeU, disjoint_union_right]
        exact ⟨hdisjΨ.mono_left (image_mono hsideS), hju.mono_left hsiderange⟩
      have hX₁ : (((L'.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          (((L.map (j ∘ ι)).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        rw [hcoeU, hcoeU, hL', image_union, hside, union_right_comm]
      obtain ⟨hn, hs⟩ :=
        Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion_of_annulus hΨc hΨi hu
          hX₀ hYu hin hsideX hX₁ β hβi hβr ℓ (fun ζ => rfl) hoddℓ
      rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_of_selfLinking_add_two hA hn hs,
        peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
      linear_combination (Skein.linkingValue ℂ A 1 ((L.map (j ∘ ι)).union U)) *
        (-(A : ℂ)⁻¹ ^ 4 * hA' + ((A : ℂ) ^ 8 * ((A : ℂ) ^ 3 * (A : ℂ)⁻¹ ^ 3 +
          (A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + (A : ℂ) * (A : ℂ)⁻¹ + 1) -
            (A : ℂ) ^ 4 * ((A : ℂ) * (A : ℂ)⁻¹ + 1)) * hinv)
  have h1 := hle hmem
  rw [LinearMap.mem_ker, hΦmk, Skein.FramedLink.map_empty, Skein.FramedLink.empty_union,
    Skein.linkingValue] at h1
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    rw [Units.val_inv_eq_inv_val] at h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 + (-(A : ℂ) * (A : ℂ)⁻¹ - 1) * hinv
    rw [show 12 = 4 * 3 from rfl, pow_mul, h4] at hA'
    norm_num at hA'
  exact mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ (Units.ne_zero _)) h1

end Linked

/-- **The half-cylinder whose boundary circle has the colour `1`.**  Let `A ^ 12 = 1`, as at the
primitive twelfth roots of unity of the level `r = 3`, whose colours are `0` and `1`.  On the
half-cylinder whose boundary has the colour `1` the class of the empty link in the operator
space is not zero.  The thickened half-cylinder is mapped into `ℝ³` through the thickened torus,
its boundary circle is capped by a hemisphere, and the closing band runs through the cap and
around the image, linking the boundary circle once as the two circles of the Hopf link do; the
statement is then `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_linked_cap`. -/
theorem OperatorSpace.mk_empty_ne_zero_halfCylinder_of_colour_one
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) {A : ℂˣ}
    (hA : A ^ 12 = 1)
    (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
    (d : EuclideanHalfSpace 1 × Circle → ℕ) (hc : ∀ b, c b = 1) :
    OperatorSpace.mk o (∅ : Set (EuclideanHalfSpace 1 × Circle)) A c d ∅ ≠ 0 := by
  obtain ⟨ε, hε, hj, hinj, ho⟩ := exists_sign_embedding_thickened_halfCylinder o
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hu := isBandFamily_halfCylinderClosingBand
  -- the closing band misses the image of the thickened half-cylinder
  have hju : Disjoint
      (range fun q => ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q)
      (Skein.bandSet halfCylinderClosingBand) := by
    rw [Set.disjoint_left]
    rintro x ⟨q, rfl⟩ hx
    obtain ⟨h1, h2⟩ := thickTorusEmbedding_halfCylinder_notMem_closingBand q
    rcases hε with rfl | rfl
    · exact h1 (by simpa only [one_smul] using hx)
    · exact h2 (by simpa only [neg_one_smul] using hx)
  refine OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_linked_cap hA c d hc
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho hu hju fun b => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cap_thickTorusEmbedding_halfCylinder hε0 b
  refine ⟨fun ζ => halfCylinderCollar (ζ, 0), fun p => ε • halfCylinderCap p, h1, h2, h3, h4,
    h5, h6, h7, fun ℓ hℓ => ?_⟩
  -- the loop is the boundary circle, run from the angle `0` or `π`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ x : ℝ,
      ε • (!₂[0, 6 * Real.sin x, 6 * Real.cos x] : EuclideanSpace ℝ (Fin 3)) =
        !₂[0, 6 * Real.sin (x + a), 6 * Real.cos (x + a)] := by
    rcases hε with rfl | rfl
    · exact ⟨0, fun x => by rw [one_smul, add_zero]⟩
    · refine ⟨Real.pi, fun x => ?_⟩
      rw [neg_one_smul, Real.sin_add_pi, Real.cos_add_pi]
      ext i
      fin_cases i <;> simp
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => !₂[0, 6 * Real.sin (x + a), 6 * Real.cos (x + a)] with hγdef
  have hγ : ContDiff ℝ 1 γ := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.add contDiff_const))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.add contDiff_const))
  have hℓγ : ∀ x : ℝ, (ℓ (Circle.exp x) : EuclideanSpace ℝ (Fin 3)) = γ x := fun x => by
    rw [hℓ]
    change ε • thickTorusEmbedding
      (halfCylinderTorusMap (halfCylinderCollar (Circle.exp x, 0)), 0) = γ x
    rw [thickTorusEmbedding_halfCylinder_boundary, ha]
  have hne : ∀ v t : ℝ, halfCylinderClosingBand 0 ((2 * Real.pi)⁻¹ * v, 1) ≠ γ t := by
    intro v t h
    have hmem : γ t ∈ range fun q =>
        ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q :=
      ⟨(halfCylinderCollar (Circle.exp t, 0), 0), by rw [← hℓγ t, hℓ]⟩
    exact Set.disjoint_left.1 hju hmem (h ▸ ⟨0, (2 * Real.pi)⁻¹ * v, 1, by norm_num, rfl⟩)
  have hint := Knot.loopLinking_mul_eq_linkingIntegral hu.contDiff_edge_two_pi
    hu.periodic_edge_two_pi hγ hne ℓ (fun s => hℓγ _)
  have hval : Knot.linkingIntegral
      (fun x : ℝ => halfCylinderClosingBand 0 ((2 * Real.pi)⁻¹ * x, 1)) γ = 4 * Real.pi := by
    rw [funext halfCylinderClosingBand_edge]
    exact linkingIntegral_closingEdge_boundary a
  rw [hval] at hint
  have hone : Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ = 1 := by
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have h : ((Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ : ℤ) : ℝ) =
        1 := mul_right_cancel₀ hpi (by rw [hint, one_mul])
    exact_mod_cast h
  rw [hone]
  exact odd_one

end QuantumRep
