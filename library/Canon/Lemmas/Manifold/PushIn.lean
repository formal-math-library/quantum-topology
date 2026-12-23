/-
Pushing a surface with boundary in the unit sphere of `ℝ⁴` into the closed unit ball.
-/
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.EdgeFunction

/-!
# Pushing a surface of the three-sphere into the four-ball

Let `F` be a smooth compact surface in the unit sphere of `ℝ⁴` with boundary curve `C`.  Moving
each point `x` of `F` towards the origin, to the distance `1 - g x`, for a smooth function `g`
that is positive on `F` off `C`, vanishes on `C` and grows at a positive rate from `C` into `F`,
gives a surface in the closed unit ball that is homeomorphic to `F`, meets the sphere exactly in
`C`, and is properly embedded: it is nowhere tangent to the sphere.

## Main definitions and results

* `Manifold.PushIn.push`: the map `x ↦ (1 - g x) • x` of the sphere into the ambient space.
* `Manifold.PushIn.pushHomeomorph`: the image of `F` under this map is homeomorphic to `F`.
* `Manifold.PushIn.image_push_inter_sphere`: it meets the sphere in the zero set of `g` on `F`.
* `Manifold.PushIn.exists_chart_of_pos`, `Manifold.PushIn.exists_chart_of_edge`: charts of `ℝ⁴`
  adapted to the ball and to the pushed surface, at the points inside the ball and at the points
  of the sphere.
* `Manifold.PushIn.exists_pushed_surface`: the existence of the pushed surface, for a subset `F`
  of the sphere that is flattened by charts of the sphere onto a plane off `C` and onto a
  half-plane with edge `C` along `C`.
-/

open scoped Manifold ContDiff
open Metric Manifold.SphereCone

noncomputable section

namespace Manifold

namespace PushIn

section Push

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : sphere (0 : E) 1 → ℝ} {x : sphere (0 : E) 1}

/-- The point of the unit sphere `x`, moved towards the origin to the distance `1 - g x`. -/
def push (g : sphere (0 : E) 1 → ℝ) (x : sphere (0 : E) 1) : E := (1 - g x) • (x : E)

theorem norm_push (h : g x < 1) : ‖push g x‖ = 1 - g x := by
  rw [push, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

theorem push_ne_zero (h : g x < 1) : push g x ≠ 0 :=
  smul_ne_zero (by linarith) (ne_zero_of_mem_unit_sphere x)

theorem radial_push (v : sphere (0 : E) 1) (h : g x < 1) : radial v (push g x) = x :=
  radial_smul v (by linarith) x

theorem push_radial (v : sphere (0 : E) 1) {z : E} (hz : z ≠ 0)
    (h : ‖z‖ - 1 + g (radial v z) = 0) : push g (radial v z) = z := by
  have h1 : 1 - g (radial v z) = ‖z‖ := by linarith
  rw [push, h1, norm_smul_radial v hz]

theorem push_of_eq_zero (h : g x = 0) : push g x = x := by
  rw [push, h, sub_zero, one_smul]

/-- A point lies on the pushed copy of `F` exactly if its direction lies in `F` and its norm is
the prescribed one. -/
theorem mem_image_push_iff (v : sphere (0 : E) 1) {F : Set (sphere (0 : E) 1)}
    (hg : ∀ x ∈ F, g x < 1) {z : E} :
    z ∈ push g '' F ↔ z ≠ 0 ∧ radial v z ∈ F ∧ ‖z‖ - 1 + g (radial v z) = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hg x hx
    refine ⟨push_ne_zero h, ?_, ?_⟩
    · rw [radial_push v h]
      exact hx
    · rw [radial_push v h, norm_push h]
      ring
  · rintro ⟨hz, hF, h⟩
    exact ⟨radial v z, hF, push_radial v hz h⟩

/-- The pushed copy of `F` is homeomorphic to `F`. -/
def pushHomeomorph (v : sphere (0 : E) 1) (hg : Continuous g) (F : Set (sphere (0 : E) 1))
    (h1 : ∀ x ∈ F, g x < 1) : ↥(push g '' F) ≃ₜ ↥F where
  toFun z := ⟨radial v z, ((mem_image_push_iff v h1).1 z.2).2.1⟩
  invFun x := ⟨push g x, Set.mem_image_of_mem _ x.2⟩
  left_inv z := by
    obtain ⟨hz, -, h⟩ := (mem_image_push_iff v h1).1 z.2
    exact Subtype.ext (push_radial v hz h)
  right_inv x := Subtype.ext (radial_push v (h1 x x.2))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_radial v).comp_continuous continuous_subtype_val
      (fun z => ((mem_image_push_iff v h1).1 z.2).1)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (hg.comp continuous_subtype_val)).smul
      (continuous_subtype_val.comp continuous_subtype_val)

/-- The pushed copy of `F` meets the unit sphere in the zero set of `g` on `F`. -/
theorem image_push_inter_sphere {F C : Set (sphere (0 : E) 1)} (h1 : ∀ x ∈ F, g x < 1)
    (hCF : C ⊆ F) (hC : ∀ x ∈ C, g x = 0) (hF : ∀ x ∈ F, g x = 0 → x ∈ C) :
    push g '' F ∩ sphere 0 1 = Subtype.val '' C := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    rw [mem_sphere_zero_iff_norm, norm_push (h1 x hx)] at hz
    have h0 : g x = 0 := by linarith
    exact ⟨x, hF x hx h0, (push_of_eq_zero h0).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hCF hx, push_of_eq_zero (hC x hx)⟩, x.2⟩

end Push


/-- The map `(y, s) ↦ (y₁ + a s + c, y₂, y₀, s)` from `ℝ³ × ℝ` to `ℝ⁴`. -/
def flipFun (a c : ℝ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q.1 1 + a * q.2 + c, q.1 2, q.1 0, q.2]

/-- The map `y ↦ ((y₂, y₀ - a y₃ - c, y₁), y₃)` from `ℝ⁴` to `ℝ³ × ℝ`. -/
def flipInv (a c : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[y 2, y 0 - a * y 3 - c, y 1], y 3)

theorem contDiff_flipFun (a c : ℝ) : ContDiff ℝ ∞ (flipFun a c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 1 + a * q.2 + c
    fun_prop
  · show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 2
    fun_prop
  · show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 0
    fun_prop
  · show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.2
    fun_prop

theorem contDiff_flipInv (a c : ℝ) : ContDiff ℝ ∞ (flipInv a c) := by
  refine ContDiff.prodMk ?_ (by fun_prop)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 2
    fun_prop
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 0 - a * y 3 - c
    fun_prop
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 1
    fun_prop

/-- The affine homeomorphism `(y, s) ↦ (y₁ + a s + c, y₂, y₀, s)` from `ℝ³ × ℝ` to `ℝ⁴`. -/
def flip (a c : ℝ) : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun := flipFun a c
  invFun := flipInv a c
  left_inv q := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    · rfl
    · show q.1 1 + a * q.2 + c - a * q.2 - c = q.1 1
      ring
    · rfl
  right_inv y := by
    ext i
    fin_cases i
    · show y 0 - a * y 3 - c + a * y 3 + c = y 0
      ring
    · rfl
    · rfl
    · rfl
  continuous_toFun := (contDiff_flipFun a c).continuous
  continuous_invFun := (contDiff_flipInv a c).continuous

theorem flip_apply_zero (a c : ℝ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    flip a c q 0 = q.1 1 + a * q.2 + c := rfl

theorem flip_apply_two (a c : ℝ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) : flip a c q 2 = q.1 0 := rfl

theorem flip_apply_three (a c : ℝ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) : flip a c q 3 = q.2 := rfl

section Charts

variable {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3))}

/-- The chart of `ℝ⁴` made from a chart `χ` of the unit sphere and a function `g` on the sphere:
the cone chart of `χ` and `g`, followed by the affine map `flip a c`. -/
def pushChart (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (hg : Continuous g) (a c : ℝ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  (coneChart v χ g hg).transHomeomorph (flip a c)

theorem pushChart_apply (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : Continuous g)
    (a c : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    pushChart v χ g hg a c z = flip a c (χ (radial v z), ‖z‖ - 1 + g (radial v z)) := rfl

theorem mem_pushChart_source (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : Continuous g)
    (a c : ℝ) {z : EuclideanSpace ℝ (Fin 4)} :
    z ∈ (pushChart v χ g hg a c).source ↔ z ≠ 0 ∧ radial v z ∈ χ.source := Iff.rfl

theorem contDiffOn_pushChart (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ χ.source) (a c : ℝ) :
    ContDiffOn ℝ ∞ (pushChart v χ g hg.continuous a c)
      (pushChart v χ g hg.continuous a c).source := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_flipFun a c).comp_contDiffOn (contDiffOn_coneChart v χ g hg hχ)

theorem contDiffOn_pushChart_symm (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hχ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ χ.symm χ.target) (a c : ℝ) :
    ContDiffOn ℝ ∞ (pushChart v χ g hg.continuous a c).symm
      (pushChart v χ g hg.continuous a c).target := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contDiffOn_coneChart_symm v χ g hg hχ).comp (contDiff_flipInv a c).contDiffOn
    (fun _ hy => hy)

/-- A chart of `ℝ⁴` adapted to the ball and to the pushed copy of `F`, at a point pushed
strictly inside the ball, made from a chart of the sphere that flattens `F` onto a plane. -/
theorem exists_chart_of_pos (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (h1 : ∀ x ∈ F, g x < 1)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ χ.symm χ.target)
    (hF : ∀ x ∈ χ.source, (x ∈ F ↔ (χ x) 0 = 0))
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx₀ : x₀ ∈ χ.source) (hpos : 0 < g x₀)
    (hlt : g x₀ < 1) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      push g x₀ ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      Φ '' (Φ.source ∩ closedBall 0 1) = Φ.target ∩ {y | 0 ≤ y 0} ∧
      Φ '' (Φ.source ∩ push g '' F) = Φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  set Φ₁ := pushChart v χ g hg.continuous 0 (1 - (χ x₀) 1) with hΦ₁
  have hU : IsOpen (Φ₁.source ∩ Φ₁ ⁻¹' {y | 0 < y 0}) :=
    Φ₁.continuousOn.isOpen_inter_preimage Φ₁.open_source
      (isOpen_lt continuous_const (by fun_prop))
  have hs : IsOpen ((Φ₁.source ∩ Φ₁ ⁻¹' {y | 0 < y 0}) ∩ ball 0 1) := hU.inter isOpen_ball
  refine ⟨Φ₁.restrOpen _ hs, ?_, ?_, ?_, OpenPartialHomeomorph.IsImage.image_eq ?_,
    OpenPartialHomeomorph.IsImage.image_eq ?_⟩
  · have hz : push g x₀ ∈ Φ₁.source :=
      ⟨push_ne_zero hlt, by rw [radial_push v hlt]; exact hx₀⟩
    refine ⟨hz, ⟨hz, ?_⟩, ?_⟩
    · show 0 < Φ₁ (push g x₀) 0
      rw [hΦ₁, pushChart_apply, flip_apply_zero, radial_push v hlt]
      simp
    · rw [mem_ball_zero_iff, norm_push hlt]
      linarith
  · exact (contDiffOn_pushChart v hg hχ _ _).mono (fun z hz => hz.1)
  · exact (contDiffOn_pushChart_symm v hg hχ' _ _).mono (fun y hy => hy.1)
  · rintro z ⟨-, ⟨-, hz2⟩, hz3⟩
    have hz2' : 0 < Φ₁ z 0 := hz2
    exact ⟨fun _ => mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz3).le, fun _ => hz2'.le⟩
  · rintro z ⟨hz1, ⟨-, hz2⟩, -⟩
    have hz2' : 0 < Φ₁ z 0 := hz2
    rw [mem_image_push_iff v h1]
    show (0 ≤ Φ₁ z 0 ∧ Φ₁ z 2 = 0 ∧ Φ₁ z 3 = 0) ↔ _
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨hz1.1, (hF _ hz1.2).2 h2, h3⟩
    · rintro ⟨-, hFz, h3⟩
      exact ⟨hz2'.le, (hF _ hz1.2).1 hFz, h3⟩

/-- A chart of `ℝ⁴` adapted to the ball and to the pushed copy of `F`, made from a chart of the
sphere that flattens `F` onto a half-plane and whose middle coordinate is the function `g`. -/
theorem exists_chart_of_edge (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (h1 : ∀ x ∈ F, g x < 1)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ χ.symm χ.target)
    (hF : ∀ x ∈ χ.source, (x ∈ F ↔ (χ x) 0 = 0 ∧ 0 ≤ (χ x) 1))
    (hg1 : ∀ x ∈ χ.source, (χ x) 1 = g x)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx₀ : x₀ ∈ χ.source) (hlt : g x₀ < 1) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      push g x₀ ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      Φ '' (Φ.source ∩ closedBall 0 1) = Φ.target ∩ {y | 0 ≤ y 0} ∧
      Φ '' (Φ.source ∩ push g '' F) = Φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have h0 : ∀ z ∈ (pushChart v χ g hg.continuous (-1) 0).source,
      pushChart v χ g hg.continuous (-1) 0 z 0 = 1 - ‖z‖ := by
    intro z hz
    rw [pushChart_apply, flip_apply_zero, hg1 _ hz.2]
    ring
  refine ⟨pushChart v χ g hg.continuous (-1) 0,
    ⟨push_ne_zero hlt, by rw [radial_push v hlt]; exact hx₀⟩,
    contDiffOn_pushChart v hg hχ _ _, contDiffOn_pushChart_symm v hg hχ' _ _,
    OpenPartialHomeomorph.IsImage.image_eq ?_, OpenPartialHomeomorph.IsImage.image_eq ?_⟩
  · intro z hz
    show 0 ≤ pushChart v χ g hg.continuous (-1) 0 z 0 ↔ z ∈ closedBall 0 1
    rw [h0 z hz, mem_closedBall_zero_iff]
    constructor <;> intro h <;> linarith
  · intro z hz
    rw [mem_image_push_iff v h1]
    show (0 ≤ pushChart v χ g hg.continuous (-1) 0 z 0 ∧
      pushChart v χ g hg.continuous (-1) 0 z 2 = 0 ∧
      pushChart v χ g hg.continuous (-1) 0 z 3 = 0) ↔ _
    rw [h0 z hz, pushChart_apply, flip_apply_two, flip_apply_three]
    constructor
    · rintro ⟨hn, h2, h3⟩
      have h3' : ‖z‖ - 1 + g (radial v z) = 0 := h3
      refine ⟨hz.1, (hF _ hz.2).2 ⟨h2, ?_⟩, h3⟩
      rw [hg1 _ hz.2]
      linarith
    · rintro ⟨-, hFz, h3⟩
      have h4 := (hF _ hz.2).1 hFz
      have h5 := h4.2
      rw [hg1 _ hz.2] at h5
      exact ⟨by linarith, h4.1, h3⟩

end Charts

section Main

/-- **Pushing a surface into the ball.**  Let `F` be a subset of the unit sphere of `ℝ⁴` and `C`
a compact subset such that near the points of `F` off `C` a chart of the sphere flattens `F` onto
a plane, and near the points of `C` a chart flattens `F` onto a half-plane with edge `C`.  Then
there is a subset `S` of `ℝ⁴`, homeomorphic to `F`, that meets the unit sphere exactly in `C`
and is a properly embedded smooth surface in the closed unit ball: every point of `S` has a chart
of `ℝ⁴` that carries the ball onto a half-space and `S` onto a half-plane in it. -/
theorem exists_pushed_surface {F C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsCompact C)
    (hint : ∀ p ∈ F \ C,
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        p ∈ φ.source ∧ φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0})
    (hedge : ∀ p ∈ C, ∃ φ, IsEdgeChart F C φ ∧ p ∈ φ.source) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 4)),
      (∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
        p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
        φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ∧
      S ∩ sphere 0 1 = Subtype.val '' C ∧ Nonempty (↥S ≃ₜ ↥F) := by
  obtain ⟨g, hg, hlt, h0, hC0, hF0, hd⟩ := exists_edgeFunction_lt_one hC hedge
  have hCF : C ⊆ F := by
    intro x hx
    obtain ⟨φ, hφ, hxφ⟩ := hedge x hx
    exact hφ.mem_of_mem_edge hxφ hx
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨push g '' F, ?_, image_push_inter_sphere (fun x _ => hlt x) hCF hC0 hF0,
    ⟨pushHomeomorph v hg.continuous F (fun x _ => hlt x)⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxC : x ∈ C
  · -- a point of the edge: straighten an edge chart so that `g` becomes its middle coordinate
    obtain ⟨ψ, hψ, hxψ⟩ := hedge x hxC
    have hy : ψ x ∈ ψ.target := ψ.map_source hxψ
    have hH : ContDiffOn ℝ ∞ (g ∘ ψ.symm) ψ.target :=
      contMDiffOn_iff_contDiffOn.1
        (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hψ.1))
    obtain ⟨θ, η, hη, hsrc, hball, hθ, hθs, hθt, hpos⟩ :=
      StraightenCoordinate.exists_straighten ψ.open_target hy hH (hd x hxC ψ hψ hxψ)
    have hχs : ∀ x' ∈ (ψ.trans θ).source, x' ∈ ψ.source ∧ ψ x' ∈ ball (ψ x) η := by
      intro x' hx'
      rw [OpenPartialHomeomorph.trans_source, hsrc] at hx'
      exact hx'
    have hχval : ∀ x' ∈ (ψ.trans θ).source,
        (ψ.trans θ) x' = StraightenCoordinate.shear (g ∘ ψ.symm) (ψ x') :=
      fun x' hx' => hθ _ (hχs x' hx').2
    have hχ1 : ∀ x' ∈ (ψ.trans θ).source, ((ψ.trans θ) x') 1 = g x' := by
      intro x' hx'
      rw [hχval x' hx', StraightenCoordinate.shear_apply_one, Function.comp_apply,
        ψ.left_inv (hχs x' hx').1]
    have hχ0 : ∀ x' ∈ (ψ.trans θ).source, ((ψ.trans θ) x') 0 = (ψ x') 0 := by
      intro x' hx'
      rw [hχval x' hx', StraightenCoordinate.shear_apply_zero]
    have hFχ : ∀ x' ∈ (ψ.trans θ).source,
        (x' ∈ F ↔ ((ψ.trans θ) x') 0 = 0 ∧ 0 ≤ ((ψ.trans θ) x') 1) := by
      intro x' hx'
      rw [hχ0 x' hx', hχ1 x' hx']
      constructor
      · intro hF'
        exact ⟨(hψ.apply_of_mem (hχs x' hx').1 hF').1, h0 x' hF'⟩
      · rintro ⟨e0, e1⟩
        refine hψ.mem_of_apply (hχs x' hx').1 e0 ?_
        refine StraightenCoordinate.nonneg_of_nonneg_of_fderiv_pos
          (hψ.apply_of_mem_edge hxψ hxC).1 (hψ.apply_of_mem_edge hxψ hxC).2 ?_ hpos ?_
          (hχs x' hx').2 e0 ?_
        · intro y hy'
          exact (hH.contDiffAt (ψ.open_target.mem_nhds (hball hy'))).differentiableAt (by simp)
        · intro y hy' e0' e1'
          exact hC0 _ (hψ.symm_mem_edge (hball hy') e0' e1')
        · show 0 ≤ g (ψ.symm (ψ x'))
          rw [ψ.left_inv (hχs x' hx').1]
          exact e1
    have hsm : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (ψ.trans θ)
        (ψ.trans θ).source := by
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          θ θ.source := hθs.contMDiffOn
      exact h1.comp ((contMDiffOn_of_mem_maximalAtlas hψ.1).mono (fun x' hx' => hx'.1))
        (fun x' hx' => hx'.2)
    have hsm' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (ψ.trans θ).symm
        (ψ.trans θ).target := by
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          θ.symm θ.target := hθt.contMDiffOn
      exact (contMDiffOn_symm_of_mem_maximalAtlas hψ.1).comp (h1.mono (fun y hy' => hy'.1))
        (fun y hy' => hy'.2)
    have hx₀ : x ∈ (ψ.trans θ).source := by
      rw [OpenPartialHomeomorph.trans_source, hsrc]
      exact ⟨hxψ, show ψ x ∈ ball (ψ x) η from mem_ball_self hη⟩
    exact exists_chart_of_edge v hg (fun x _ => hlt x) hsm hsm' hFχ hχ1 hx₀ (hlt x)
  · -- a point off the edge: it is pushed strictly inside the ball
    obtain ⟨χ, hχ, hxχ, himg⟩ := hint x ⟨hx, hxC⟩
    have hpos : 0 < g x := lt_of_le_of_ne (h0 x hx) (fun h => hxC (hF0 x hx h.symm))
    have hFχ : ∀ x' ∈ χ.source, (x' ∈ F ↔ (χ x') 0 = 0) :=
      fun x' hx' => ((OpenPartialHomeomorph.IsImage.of_image_eq himg) hx').symm
    exact exists_chart_of_pos v hg (fun x _ => hlt x) (contMDiffOn_of_mem_maximalAtlas hχ)
      (contMDiffOn_symm_of_mem_maximalAtlas hχ) hFχ hxχ hpos (hlt x)

end Main


end PushIn

end Manifold
