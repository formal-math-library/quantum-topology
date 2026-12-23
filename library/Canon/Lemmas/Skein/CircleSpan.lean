/-
Framed knots along a small circle of a quotient of `ℝ³` by the lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.CoreSpan
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Kauffman.Unlink

/-!
# Framed knots along a small circle

Let `π : ℝ³ → M` be an orientation-preserving map whose fibres are the cosets of the lattice
`ℤ² × 0`.  The map `p ↦ π ((1/4) • squash p)`, where `squash` squeezes every coordinate into
`(-1, 1)`, is an orientation-preserving embedding of `ℝ³` into `M`.  Every framed knot of `M`
whose core is the image of the unit circle is the image of a framed knot of `ℝ³` along the unit
circle, which is a trivial knot with some full twists of its framing; so its class is a multiple
of the class of the empty link.

## Main definitions and results

* `Skein.squash`: the coordinatewise map `t ↦ t / √(1 + t²)` of `ℝ³`.
* `Skein.squashedCircle`: the image of the unit circle of the plane `z = 0` under
  `p ↦ (1/4) • squash p`.
* `Skein.IsBandFamily.isBandFamilyMod_quarter_smul_squash`: the squeezed copy of a family of
  bands of `ℝ³` is a family of bands modulo the lattice.
* `Skein.IsLatticeCover.mk_mem_span_empty_of_isotopic_unlink`: the class of the image of a
  framed link of `ℝ³` whose cores form a trivial link is a multiple of the class of the empty
  link.
* `Skein.exists_isBandFamily_of_bandMap_squashedCircle`: a band along the squashed circle is,
  up to its width, the image of a band of `ℝ³` along the unit circle.
* `Skein.coreKnotSpan_squashedCircle_le`: the classes of the framed knots along it are multiples of
  the class of the empty link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)

/-! ### The squeezing function -/

/-- The derivative of `t ↦ t / √(1 + t²)` is `1 / √(1 + t²)³`. -/
theorem hasDerivAt_div_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)) (1 / Real.sqrt (1 + t ^ 2) ^ 3) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have h3 := (hasDerivAt_id t).div (h1.sqrt hpos.ne') hs.ne'
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  simp only [id]
  field_simp
  nlinarith [hsq]

/-- The function `t ↦ t / √(1 + t²)` is smooth. -/
theorem contDiff_div_sqrt_one_add_sq : ContDiff ℝ ∞ fun t : ℝ => t / Real.sqrt (1 + t ^ 2) := by
  have hpos : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 1 + t ^ 2 := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_id.div (h1.sqrt hpos) fun t => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The values of `t ↦ t / √(1 + t²)` lie strictly between `-1` and `1`. -/
theorem abs_div_sqrt_one_add_sq_lt_one (t : ℝ) : |t / Real.sqrt (1 + t ^ 2)| < 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 hpos
  rw [abs_div, abs_of_pos hs, div_lt_one hs]
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  linarith

/-- The function `t ↦ t / √(1 + t²)` is injective. -/
theorem div_sqrt_one_add_sq_injective :
    Function.Injective fun t : ℝ => t / Real.sqrt (1 + t ^ 2) := by
  intro a b h
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hb : 0 < 1 + b ^ 2 := by positivity
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.2 hb
  have h' : a * Real.sqrt (1 + b ^ 2) = b * Real.sqrt (1 + a ^ 2) := by
    have := h
    simp only at this
    field_simp at this
    linarith
  have hsq : a ^ 2 = b ^ 2 := by
    have h2 : (a * Real.sqrt (1 + b ^ 2)) ^ 2 = (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by rw [h']
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h2
    linarith
  rw [hsq] at h'
  exact mul_right_cancel₀ hsb.ne' h'

/-! ### The squeezing map of `ℝ³` -/

/-- The map of `ℝ³` which squeezes every coordinate `t` to `t / √(1 + t²)`: a diffeomorphism of
`ℝ³` onto the open cube `(-1, 1)³`. -/
def squash (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / Real.sqrt (1 + p 0 ^ 2), p 1 / Real.sqrt (1 + p 1 ^ 2), p 2 / Real.sqrt (1 + p 2 ^ 2)]

/-- The image of the unit circle of the plane `z = 0` under `p ↦ (1/4) • squash p`, run through
with period `1`. -/
def squashedCircle (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 4 : ℝ) • squash !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0]

/-- The map `squash` is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact contDiff_div_sqrt_one_add_sq.comp (contDiff_piLp_apply 2 (i := (0 : Fin 3)))
  · exact contDiff_div_sqrt_one_add_sq.comp (contDiff_piLp_apply 2 (i := (1 : Fin 3)))
  · exact contDiff_div_sqrt_one_add_sq.comp (contDiff_piLp_apply 2 (i := (2 : Fin 3)))

/-- The coordinates of `squash`. -/
theorem squash_apply (p : E3) (k : Fin 3) : squash p k = p k / Real.sqrt (1 + p k ^ 2) := by
  fin_cases k <;> rfl

/-- The derivative of `squash` at `p` in the direction `v`, coordinate by coordinate. -/
theorem fderiv_squash_apply (p v : E3) (k : Fin 3) :
    fderiv ℝ squash p v k = v k / Real.sqrt (1 + p k ^ 2) ^ 3 := by
  have hd : DifferentiableAt ℝ squash p := contDiff_squash.differentiable (by simp) p
  have hc : HasDerivAt (fun t : ℝ => p k + t * v k) (v k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (p k)
  have h1 := TorusChart.hasDerivAt_line_apply hd v k
  have h2 : HasDerivAt (fun t : ℝ => (p k + t * v k) / Real.sqrt (1 + (p k + t * v k) ^ 2))
      (1 / Real.sqrt (1 + p k ^ 2) ^ 3 * v k) 0 := by
    have h3 := hasDerivAt_div_sqrt_one_add_sq (p k + 0 * v k)
    have h4 := HasDerivAt.comp (𝕜' := ℝ) (0 : ℝ) h3 hc
    simp only [zero_mul, add_zero] at h4
    exact h4
  have e : (fun t : ℝ => squash (p + t • v) k) =
      fun t : ℝ => (p k + t * v k) / Real.sqrt (1 + (p k + t * v k) ^ 2) := by
    funext t
    rw [squash_apply]
    simp
  rw [e] at h1
  rw [h1.unique h2]
  ring

/-- The coordinates of `(1/4) • squash p` lie strictly between `-1/4` and `1/4`. -/
theorem abs_quarter_smul_squash_apply_lt (p : E3) (k : Fin 3) :
    |((1 / 4 : ℝ) • squash p) k| < 1 / 4 := by
  have h := abs_div_sqrt_one_add_sq_lt_one (p k)
  rw [PiLp.smul_apply, smul_eq_mul, squash_apply, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- Two points of `ℝ³` whose images under `p ↦ (1/4) • squash p` differ by an element of the
lattice `ℤ² × 0` are equal: the image lies in an open cube of side `1/2`. -/
theorem eq_of_quarter_smul_squash_sub_mem_gridLattice {p q : E3}
    (h : (1 / 4 : ℝ) • squash p - (1 / 4 : ℝ) • squash q ∈ gridLattice) : p = q := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := h
  have hp := fun k => abs_lt.1 (abs_quarter_smul_squash_apply_lt p k)
  have hq := fun k => abs_lt.1 (abs_quarter_smul_squash_apply_lt q k)
  have hint : ∀ (c : ℤ) (x y : ℝ), x - y = c → -(1 / 4) < x → x < 1 / 4 → -(1 / 4) < y →
      y < 1 / 4 → x = y := by
    intro c x y hc hx1 hx2 hy1 hy2
    have h1 : |(c : ℝ)| < 1 := by
      rw [← hc, abs_lt]
      constructor <;> linarith
    have h3 : c = 0 := by
      have : |c| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 this
    rw [h3, Int.cast_zero] at hc
    linarith
  have hk : ∀ k, squash p k = squash q k := by
    intro k
    have e : ((1 / 4 : ℝ) • squash p) k = ((1 / 4 : ℝ) • squash q) k := by
      fin_cases k
      · exact hint a _ _ ha (hp 0).1 (hp 0).2 (hq 0).1 (hq 0).2
      · exact hint b _ _ hb (hp 1).1 (hp 1).2 (hq 1).1 (hq 1).2
      · exact sub_eq_zero.1 h2
    simpa using e
  ext k
  have e := hk k
  rw [squash_apply, squash_apply] at e
  exact div_sqrt_one_add_sq_injective e

/-- The derivative of `p ↦ (1/4) • squash p` at `p` in the direction `v`, coordinate by
coordinate. -/
theorem fderiv_quarter_smul_squash_apply (p v : E3) (k : Fin 3) :
    fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) p v k =
      v k / (4 * Real.sqrt (1 + p k ^ 2) ^ 3) := by
  have hd : DifferentiableAt ℝ squash p := contDiff_squash.differentiable (by simp) p
  rw [fderiv_fun_const_smul hd, smul_apply, PiLp.smul_apply, smul_eq_mul,
    fderiv_squash_apply]
  ring

/-- The derivative of `p ↦ (1/4) • squash p` is injective at every point. -/
theorem fderiv_quarter_smul_squash_injective (p : E3) :
    Function.Injective (fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext k
  have e : fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) p v k = 0 := by rw [hv]; rfl
  rw [fderiv_quarter_smul_squash_apply] at e
  have hpos : 0 < 4 * Real.sqrt (1 + p k ^ 2) ^ 3 := by positivity
  rcases div_eq_zero_iff.1 e with h | h
  · exact h
  · exact absurd h hpos.ne'

/-- The Jacobian determinant of `p ↦ (1/4) • squash p` is positive. -/
theorem det_fderiv_quarter_smul_squash_pos (p : E3) :
    0 < (fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) p).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_quarter_smul_squash_apply]
  simp
  positivity

/-! ### Framed links of `ℝ³` in the quotient -/

/-- A family of bands of `ℝ³`, squeezed by `p ↦ (1/4) • squash p` into the open cube of side
`1/2`, is a family of bands modulo the lattice `ℤ² × 0`. -/
theorem IsBandFamily.isBandFamilyMod_quarter_smul_squash {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    IsBandFamilyMod gridLattice fun i p => (1 / 4 : ℝ) • squash (b i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := isBandFamily_iff_fderiv.1 hb
  have hψ : ContDiff ℝ ∞ fun p : E3 => (1 / 4 : ℝ) • squash p := contDiff_squash.const_smul _
  refine ⟨fun i => hψ.comp (h1 i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩
  · beta_reduce
    rw [h2 i s t, sub_self]
    exact gridLattice.zero_mem
  · have hc : fderiv ℝ (fun p : ℝ × ℝ => (1 / 4 : ℝ) • squash (b i p)) (s, t) =
        (fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) (b i (s, t))).comp
          (fderiv ℝ (b i) (s, t)) :=
      fderiv_comp (s, t) (hψ.differentiable (by simp) _) ((h1 i).differentiable (by simp) _)
    rw [hc, ContinuousLinearMap.coe_comp]
    exact (fderiv_quarter_smul_squash_injective _).comp (h3 i s t ht)
  · exact h4 i j s t s' t' ht ht' (eq_of_quarter_smul_squash_sub_mem_gridLattice h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
/-- Through a map `π` of `ℝ³` with the cosets of `ℤ² × 0` as fibres, the map
`p ↦ π ((1/4) • squash p)` is smooth. -/
theorem IsLatticeCover.contMDiff_comp_quarter_smul_squash (hπ : IsLatticeCover I π gridLattice) :
    ContMDiff 𝓘(ℝ, E3) I ∞ fun p : E3 => π ((1 / 4 : ℝ) • squash p) :=
  hπ.1.comp (contDiff_squash.const_smul (1 / 4 : ℝ)).contMDiff

omit [IsManifold I ∞ M] in
/-- Through a map `π` of `ℝ³` with the cosets of `ℤ² × 0` as fibres, the map
`p ↦ π ((1/4) • squash p)` is injective. -/
theorem IsLatticeCover.injective_comp_quarter_smul_squash (hπ : IsLatticeCover I π gridLattice) :
    Function.Injective fun p : E3 => π ((1 / 4 : ℝ) • squash p) :=
  fun _ _ h => eq_of_quarter_smul_squash_sub_mem_gridLattice ((hπ.2.2.2 _ _).1 h)

/-- Through an orientation-preserving map `π` of `ℝ³` with the cosets of `ℤ² × 0` as fibres,
the map `p ↦ π ((1/4) • squash p)` preserves orientation. -/
theorem IsLatticeCover.preserves_comp_quarter_smul_squash (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    (Manifold.Orientation.euclidean 3).Preserves o fun p : E3 => π ((1 / 4 : ℝ) • squash p) := by
  intro x
  have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
    (det_fderiv_quarter_smul_squash_pos x)
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun p : E3 => (1 / 4 : ℝ) • squash p) (g := π) (x := x)
    (ho ((1 / 4 : ℝ) • squash x)) h1 (hπ.1.mdifferentiableAt (by simp))
    ((contDiff_squash.const_smul (1 / 4 : ℝ)).contMDiff.mdifferentiableAt (by simp))

/-- **The image of a framed link with trivial cores.**  Through an orientation-preserving map
`π` of `ℝ³` with the cosets of `ℤ² × 0` as fibres, let `L` be the framed link which is the image
under `p ↦ π ((1/4) • squash p)` of a family of bands of `ℝ³` whose cores form a trivial link.
Then the class of `L` is a multiple of the class of the empty link. -/
theorem IsLatticeCover.mk_mem_span_empty_of_isotopic_unlink [T2Space M]
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (h : (KauffmanSphere.coreLink b hb).IsotopicB (Knot.unlink n)) {L : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet fun i p => (1 / 4 : ℝ) • squash (b i p)) :
    SkeinModule.mk o R A L ∈ Submodule.span R {SkeinModule.mk o R A ∅} := by
  have hj := hπ.contMDiff_comp_quarter_smul_squash
  have hinj := hπ.injective_comp_quarter_smul_squash
  have hoj := hπ.preserves_comp_quarter_smul_squash ho
  let L₀ : FramedLink 𝓘(ℝ, E3) E3 := ⟨bandSet b, n, b, hb, rfl⟩
  have h0 : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L₀ ∈
      Submodule.span R {SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅} :=
    KauffmanSphere.mem_span_of_isotopic_unlink
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A) (-A ^ 3)
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))
      (fun _ _ hLL' => SkeinModule.mk_eq_of_isotopic _ R A hLL')
      (fun _ _ hLL' => by
        rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist _ R A hLL']
        simp)
      (fun _ _ hLL' => by rw [SkeinModule.mk_trivialUnion _ R A hLL', neg_smul])
      hb rfl h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h0
  have e1 : SkeinModule.map (Manifold.Orientation.euclidean 3) o R A
      (fun p : E3 => π ((1 / 4 : ℝ) • squash p))
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L₀) = SkeinModule.mk o R A L :=
    SkeinModule.map_mk_of_coe_eq hj hinj hoj (by
      rw [hL, bandSet_comp (fun p : E3 => (1 / 4 : ℝ) • squash p) b, image_image]
      rfl)
  have e2 : SkeinModule.map (Manifold.Orientation.euclidean 3) o R A
      (fun p : E3 => π ((1 / 4 : ℝ) • squash p))
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = SkeinModule.mk o R A ∅ :=
    SkeinModule.map_mk_of_coe_eq hj hinj hoj (by simp)
  rw [← e1, ← hc, map_smul, e2]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### Framed knots along the squashed circle -/

/-- The small closed curve `Skein.squashedCircle` is smooth. -/
theorem contDiff_squashedCircle : ContDiff ℝ ∞ squashedCircle := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
  refine (contDiff_squash.const_smul (1 / 4 : ℝ)).comp (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  · exact Real.contDiff_cos.comp h1
  · exact Real.contDiff_sin.comp h1
  · exact contDiff_const

/-- The small closed curve `Skein.squashedCircle` has period `1`. -/
theorem squashedCircle_add_one (s : ℝ) : squashedCircle (s + 1) = squashedCircle s := by
  rw [squashedCircle, squashedCircle, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- **Pulling a band along the squashed circle back to `ℝ³`.**  Let `w` be a field along the
small closed curve `Skein.squashedCircle` whose band is a band modulo the lattice `ℤ² × 0`.
Then there is a band of `ℝ³` along the unit circle of the plane `z = 0`, so that its core is the
standard trivial knot, whose image under `p ↦ (1/4) • squash p` has the core
`Skein.squashedCircle` and leaves it in the direction of a positive multiple of `w`. -/
theorem exists_isBandFamily_of_bandMap_squashedCircle {w : ℝ → E3} (hw : ContDiff ℝ ∞ w)
    (hwp : ∀ s, w (s + 1) = w s)
    (hb : IsBandFamilyMod gridLattice ![NormalBand.bandMap squashedCircle w]) :
    ∃ (b : Fin 1 → ℝ × ℝ → E3) (hb' : IsBandFamily 𝓘(ℝ, E3) b) (ε : ℝ), 0 < ε ∧
      KauffmanSphere.coreLink b hb' = Knot.unlink 1 ∧
      (∀ s, (1 / 4 : ℝ) • squash (b 0 (s, 0)) = squashedCircle s) ∧
      ∀ s, fderiv ℝ (fun p : ℝ × ℝ => (1 / 4 : ℝ) • squash (b 0 p)) (s, 0) (0, 1) = ε • w s := by
  have hle : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- the unit circle and the field along it which `p ↦ (1/4) • squash p` maps to `w`
  set c : ℝ → E3 := fun s =>
    !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0] with hcdef
  set v : ℝ → E3 := fun s =>
    !₂[4 * Real.sqrt (1 + c s 0 ^ 2) ^ 3 * w s 0, 4 * Real.sqrt (1 + c s 1 ^ 2) ^ 3 * w s 1,
      4 * Real.sqrt (1 + c s 2 ^ 2) ^ 3 * w s 2] with hvdef
  have hvk : ∀ s (k : Fin 3), v s k = 4 * Real.sqrt (1 + c s k ^ 2) ^ 3 * w s k := by
    intro s k
    fin_cases k <;> rfl
  have hc : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact Real.contDiff_cos.comp h1
    · exact Real.contDiff_sin.comp h1
    · exact contDiff_const
  have hcp : ∀ s, c (s + 1) = c s := by
    intro s
    simp only [hcdef]
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hcinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * 1 := by
    intro s t hst
    have h0 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      simpa [hcdef] using congrArg (fun u : E3 => u 0) hst
    have h1 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
      simpa [hcdef] using congrArg (fun u : E3 => u 1) hst
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have e : 2 * Real.pi * (s - t) = 2 * Real.pi * k := by linarith
    rw [mul_one]
    exact mul_left_cancel₀ hpi e
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_euclidean.2 fun k => ?_
    have hck : ContDiff ℝ ∞ fun s => c s k := contDiff_euclidean.1 hc k
    have hwk : ContDiff ℝ ∞ fun s => w s k := contDiff_euclidean.1 hw k
    have h1 : ContDiff ℝ ∞ fun s => Real.sqrt (1 + c s k ^ 2) :=
      (contDiff_const.add (hck.pow 2)).sqrt fun s => by positivity
    have h2 : ContDiff ℝ ∞ fun s => 4 * Real.sqrt (1 + c s k ^ 2) ^ 3 * w s k :=
      (contDiff_const.mul (h1.pow 3)).mul hwk
    have e : (fun s => v s k) = fun s => 4 * Real.sqrt (1 + c s k ^ 2) ^ 3 * w s k :=
      funext fun s => hvk s k
    rw [e]
    exact h2
  have hvp : ∀ s, v (s + 1) = v s := by
    intro s
    ext k
    rw [hvk, hvk, hcp, hwp]
  have hvw : ∀ s, fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) (c s) (v s) = w s := by
    intro s
    ext k
    rw [fderiv_quarter_smul_squash_apply, hvk]
    have hpos : 0 < Real.sqrt (1 + c s k ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  -- the squashed circle and the derivatives of the two bands along the cores
  have hψ : ContDiff ℝ ∞ fun p : E3 => (1 / 4 : ℝ) • squash p := contDiff_squash.const_smul _
  have hψd : ∀ x : E3, HasFDerivAt (fun p : E3 => (1 / 4 : ℝ) • squash p)
      (fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) x) x :=
    fun x => (hψ.differentiable (by simp) x).hasFDerivAt
  have hdsq : ∀ s, deriv squashedCircle s =
      fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) (c s) (deriv c s) := fun s =>
    ((hψd (c s)).comp_hasDerivAt s (hc.differentiable (by simp) s).hasDerivAt).deriv
  have hcomp : ∀ s (q : ℝ × ℝ), NormalBand.bandDeriv squashedCircle w (s, 0) q =
      fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) (c s)
        (NormalBand.bandDeriv c v (s, 0) q) := by
    intro s q
    rw [NormalBand.bandDeriv_apply, NormalBand.bandDeriv_apply]
    simp only [zero_smul, add_zero, map_add, map_smul, hvw, hdsq]
  have hinjw : ∀ s, Function.Injective (NormalBand.bandDeriv squashedCircle w (s, 0)) := by
    intro s
    have h1 := hb.2.2.1 0 s 0 (by simp)
    have h2 : fderiv ℝ (NormalBand.bandMap squashedCircle w) (s, 0) =
        NormalBand.bandDeriv squashedCircle w (s, 0) :=
      (NormalBand.hasStrictFDerivAt_bandMap (contDiff_squashedCircle.of_le hle) (hw.of_le hle)
        (s, 0)).hasFDerivAt.fderiv
    rw [← h2]
    exact h1
  have hind : ∀ s, LinearIndependent ℝ ![deriv c s, v s] := by
    intro s
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h0 : NormalBand.bandDeriv squashedCircle w (s, 0) (x, y) = 0 := by
      rw [hcomp, NormalBand.bandDeriv_apply]
      simp only [zero_smul, add_zero]
      rw [hxy, map_zero]
    have h1 := hinjw s (a₂ := 0) (by rw [h0, map_zero])
    exact Prod.mk_eq_zero.1 h1
  -- a width for which the band along the circle is embedded
  obtain ⟨ε, hε, hinj', hind'⟩ := NormalBand.exists_pos_band (n := 1) (c := fun _ => c)
    (v := fun _ => v) one_pos (fun _ => hc.of_le hle) (fun _ => hv.of_le hle) (fun _ => hcp)
    (fun _ => hvp) (fun i j s t hst => ⟨Subsingleton.elim i j, hcinj s t hst⟩) (fun _ => hind)
  set β : ℝ × ℝ → E3 := fun p => c p.1 + (ε * p.2) • v p.1 with hβdef
  have hβeq : β = NormalBand.bandMap c v ∘ bandScale 1 ε := by
    funext p
    simp [hβdef, NormalBand.bandMap, bandScale_apply]
  have hβd : ∀ p, HasFDerivAt β
      ((NormalBand.bandDeriv c v (bandScale 1 ε p)).comp (bandScale 1 ε)) p := by
    intro p
    rw [hβeq]
    exact ((NormalBand.hasStrictFDerivAt_bandMap (hc.of_le hle) (hv.of_le hle)
      (bandScale 1 ε p)).hasFDerivAt).comp p (bandScale 1 ε).hasFDerivAt
  have hβ : ContDiff ℝ ∞ β :=
    (hc.comp contDiff_fst).add ((contDiff_const.mul contDiff_snd).smul (hv.comp contDiff_fst))
  have hβ0 : ∀ s, β (s, 0) = c s := fun s => by simp [hβdef]
  have habs : ∀ t : ℝ, |t| ≤ 1 → |ε * t| ≤ ε := fun t ht => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ht
  have hband : IsBandFamily 𝓘(ℝ, E3) ![β] := by
    rw [isBandFamily_iff_fderiv]
    refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_⟩
    · rw [Matrix.cons_val_fin_one]
      exact hβ
    · rw [Matrix.cons_val_fin_one]
      simp only [hβdef, hcp, hvp]
    · rw [Matrix.cons_val_fin_one, (hβd (s, t)).fderiv, ContinuousLinearMap.coe_comp]
      refine (NormalBand.bandDeriv_injective ?_).comp (bandScale_injective one_ne_zero hε.ne')
      rw [bandScale_apply]
      exact hind' 0 (1 * s) (ε * t) (habs t ht)
    · rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one] at h
      obtain ⟨-, htt, k, hk⟩ := hinj' 0 0 s s' (ε * t) (ε * t') (habs t ht) (habs t' ht') h
      refine ⟨Subsingleton.elim i j, mul_left_cancel₀ hε.ne' htt, -k, ?_⟩
      push_cast
      linarith
  refine ⟨![β], hband, ε, hε, ?_, fun s => ?_, fun s => ?_⟩
  · ext i θ : 2
    have h1 : KauffmanSphere.coreLink ![β] hband i θ = ![β] i (θ / (2 * Real.pi), 0) := rfl
    have h2 : Knot.unlink 1 i θ = Knot.unlinkCurve i θ := rfl
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    rw [h1, h2, Matrix.cons_val_fin_one, Fin.fin_one_eq_zero i]
    simp [hβdef, hcdef, Knot.unlinkCurve, mul_div_cancel₀ _ hpi]
  · rw [Matrix.cons_val_zero, hβ0]
    rfl
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => (1 / 4 : ℝ) • squash (![β] 0 p))
        ((fderiv ℝ (fun p : E3 => (1 / 4 : ℝ) • squash p) (β (s, 0))).comp
          ((NormalBand.bandDeriv c v (bandScale 1 ε (s, 0))).comp (bandScale 1 ε))) (s, 0) :=
      (hψd (β (s, 0))).comp (s, 0) (hβd (s, 0))
    rw [h1.fderiv, hβ0]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, bandScale_apply,
      NormalBand.bandDeriv_apply, mul_zero, mul_one, zero_smul, add_zero, map_smul, hvw, one_mul,
      zero_add]

/-- **Framed knots along a small circle.**  Through an orientation-preserving map `π` of `ℝ³`
with the cosets of `ℤ² × 0` as fibres, the class of every framed knot whose core is the small
closed curve `Skein.squashedCircle` is a multiple of the class of the empty link. -/
theorem coreKnotSpan_squashedCircle_le [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) :
    coreKnotSpan hπ o R A squashedCircle ≤ Submodule.span R {SkeinModule.mk o R A ∅} := by
  have hle : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, L, hw, hwp, hb, hL, rfl⟩
  obtain ⟨b, hb', ε, hε, hcore, hb0, hder⟩ :=
    exists_isBandFamily_of_bandMap_squashedCircle hw hwp hb
  have hB := hb'.isBandFamilyMod_quarter_smul_squash
  have hper := (isBandFamily_iff_fderiv.1 hb').2.1
  have hiso : L.IsotopicB (hπ.link hB) := by
    refine hπ.isotopic_of_core_eq_of_pos hb hB (fun i s t => ?_) (fun i s => ?_)
      (fun i s => ?_) hL rfl
    · rw [Matrix.cons_val_fin_one]
      beta_reduce
      rw [hper i s t, sub_self]
      simp only [NormalBand.bandMap, squashedCircle_add_one, hwp, sub_self]
    · rw [Matrix.cons_val_fin_one, Fin.fin_one_eq_zero i]
      beta_reduce
      rw [hb0]
      simp [NormalBand.bandMap]
    · refine ⟨ε, hε, 0, ?_⟩
      have h2 : fderiv ℝ (NormalBand.bandMap squashedCircle w) (s, 0) =
          NormalBand.bandDeriv squashedCircle w (s, 0) :=
        (NormalBand.hasStrictFDerivAt_bandMap (contDiff_squashedCircle.of_le hle)
          (hw.of_le hle) (s, 0)).hasFDerivAt.fderiv
      rw [Matrix.cons_val_fin_one, Fin.fin_one_eq_zero i, zero_smul, add_zero, h2,
        NormalBand.bandDeriv_apply, zero_smul, zero_add, one_smul]
      exact hder s
  rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
  exact hπ.mk_mem_span_empty_of_isotopic_unlink ho R A hb' (Knot.Link.IsotopicB.of_eq hcore) rfl

end Skein
