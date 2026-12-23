/-
Fillings of the thickened torus `annulus × S¹` along a curve on each of its two boundary tori.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.TopManifold.PlanarDomain
import Canon.Lemmas.Manifold3.RevolutionTorus
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.Torus.CircleCurve

/-!
# Fillings of the thickened torus

The product of the round annulus `1/4 ≤ ‖x‖ ≤ 2` of the complex plane and the circle is a
thickened torus, with the outer boundary torus `‖x‖ = 2` and the inner one `‖x‖ = 1/4`. This file
determines its Dehn fillings along the curves `t ↦ (2 t ^ β₁, t ^ α₁)` of the outer torus and
`t ↦ (t ^ β₂ / 4, t ^ α₂)` of the inner torus. The thickened torus is any space `N` with a
homeomorphism `e : N ≃ₜ annulus × S¹`, and the tori and curves are given through `e`.

* `Manifold3.AnnulusFilling.isTopologicalManifold_annulus_prod_circle`,
  `Manifold3.AnnulusFilling.boundary_annulus_prod_circle`: the thickened torus is a 3-manifold
  whose boundary consists of the two tori.
* `Manifold3.AnnulusFilling.isDehnFilling_iff_solidTorus`: with `a β₂ + b α₂ = 1`, these fillings
  are the fillings of the solid torus `D² × S¹` along the curve
  `u ↦ (u ^ (a β₁ + b α₁), u ^ (α₁ β₂ - α₂ β₁))` of its boundary torus.
* `Manifold3.isDehnFilling_annulus_pair_sphere_iff`: the 3-sphere is such a filling exactly when
  `α₁ β₂ - α₂ β₁ = ± 1`.
* `Manifold3.IsDehnFilling.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_annulus`:
  the fundamental group of such a filling is cyclic of order `|α₁ β₂ - α₂ β₁|`, infinite cyclic
  if this number is zero.

The solid torus attached to the inner torus and the thickened torus together form a solid torus:
`Manifold3.AnnulusFilling.coreMap` maps `D² × S¹` onto the core `‖z‖ ≤ 1/2` of `D² × S¹`, and
`Manifold3.AnnulusFilling.shellMap` maps the thickened torus onto the shell `1/2 ≤ ‖z‖`, by a
unimodular change of the angles that takes the inner curve to the meridian of the core. One
direction of the equivalence is then read off from the gluing maps, and the other follows from
the existence and the uniqueness of Dehn fillings.
-/

open Set Metric Topology

namespace Manifold3.AnnulusFilling

open RevolutionTorus (direction coe_direction)

/-- The round annulus `1/4 ≤ ‖x‖ ≤ 2` of the complex plane. -/
abbrev annulus : Set ℂ := closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)

/-- The points of the annulus have norm at least `1/4`. -/
theorem quarter_le_norm (x : annulus) : 1 / 4 ≤ ‖(x : ℂ)‖ := by
  have h := x.2.2
  rw [mem_ball_zero_iff, not_lt] at h
  exact h

/-- The points of the annulus have norm at most `2`. -/
theorem norm_le_two (x : annulus) : ‖(x : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 x.2.1

/-- The origin is not a point of the annulus. -/
theorem ne_zero (x : annulus) : (x : ℂ) ≠ 0 := by
  intro h
  have := quarter_le_norm x
  rw [h, norm_zero] at this
  norm_num at this

/-- The point `r u`, for `r ≥ 0` and `u` on the unit circle, has norm `r`. -/
theorem norm_real_mul_circle {r : ℝ} (hr : 0 ≤ r) (u : Circle) : ‖(r : ℂ) * (u : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

/-- The point `r u`, for `r > 0` and `u` on the unit circle, has direction `u`. -/
theorem direction_real_mul_circle {r : ℝ} (hr : 0 < r) (u : Circle)
    (h : (r : ℂ) * (u : ℂ) ≠ 0) : direction ((r : ℂ) * (u : ℂ)) h = u := by
  apply Circle.ext
  rw [coe_direction, norm_real_mul_circle hr.le]
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  field_simp

/-- Polar form: a non-zero complex number is its norm times its direction. -/
theorem norm_mul_direction (z : ℂ) (hz : z ≠ 0) : (‖z‖ : ℂ) * (direction z hz : ℂ) = z := by
  rw [coe_direction]
  have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  field_simp

/-- Equal non-zero complex numbers have the same direction. -/
theorem direction_eq_of_eq {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : z = z') :
    direction z hz = direction z' hz' := by
  subst h
  rfl

/-- The direction is continuous on the annulus. -/
theorem continuous_direction_annulus :
    Continuous fun x : annulus => direction (x : ℂ) (ne_zero x) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero x))

/-- The point of radius `(2 ‖x‖ + 3) / 7` in a direction `v` lies in the unit disc, for `x` in the
annulus. -/
theorem shell_mem (x : annulus) (v : Circle) :
    (((2 * ‖(x : ℂ)‖ + 3) / 7 : ℝ) : ℂ) * (v : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_real_mul_circle (by positivity)]
  have := norm_le_two x
  linarith

/-- The map of the thickened torus `annulus × S¹` onto the shell `1/2 ≤ ‖z‖` of the solid torus
`D² × S¹`: the radius `r` becomes `(2 r + 3) / 7`, so that the outer torus `r = 2` goes to the
boundary torus and the inner torus `r = 1/4` to the torus `‖z‖ = 1/2`, and the angles `(u, w)`
become `(u ^ a * w ^ b, u ^ (-α) * w ^ β)`. -/
noncomputable def shellMap (a b α β : ℤ) (y : annulus × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨(((2 * ‖(y.1 : ℂ)‖ + 3) / 7 : ℝ) : ℂ) *
      ((direction (y.1 : ℂ) (ne_zero y.1) ^ a * y.2 ^ b : Circle) : ℂ), shell_mem _ _⟩,
    direction (y.1 : ℂ) (ne_zero y.1) ^ (-α) * y.2 ^ β)

/-- The radius of the image of a point of radius `r` under `shellMap` is `(2 r + 3) / 7`. -/
theorem norm_shellMap_fst (a b α β : ℤ) (y : annulus × Circle) :
    ‖((shellMap a b α β y).1 : ℂ)‖ = (2 * ‖(y.1 : ℂ)‖ + 3) / 7 :=
  norm_real_mul_circle (by positivity) _

/-- `shellMap` is continuous. -/
theorem continuous_shellMap (a b α β : ℤ) : Continuous (shellMap a b α β) := by
  have hd : Continuous fun y : annulus × Circle => direction (y.1 : ℂ) (ne_zero y.1) :=
    continuous_direction_annulus.comp continuous_fst
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
  · refine (Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtype_val.comp ((hd.zpow a).mul (continuous_snd.zpow b)))
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_fst).norm).add
      continuous_const).div_const 7
  · exact (hd.zpow (-α)).mul (continuous_snd.zpow β)

/-- The value of `shellMap` at a point `(r u, w)` given in polar form. -/
theorem shellMap_of_eq (a b α β : ℤ) (y : annulus × Circle) {r : ℝ} (hr : 0 < r) (u : Circle)
    (h : (y.1 : ℂ) = (r : ℂ) * (u : ℂ)) :
    ((shellMap a b α β y).1 : ℂ) =
        (((2 * r + 3) / 7 : ℝ) : ℂ) * ((u ^ a * y.2 ^ b : Circle) : ℂ) ∧
      (shellMap a b α β y).2 = u ^ (-α) * y.2 ^ β := by
  have hne : (r : ℂ) * (u : ℂ) ≠ 0 := h ▸ ne_zero y.1
  have hd : direction (y.1 : ℂ) (ne_zero y.1) = u :=
    (direction_eq_of_eq (ne_zero y.1) hne h).trans (direction_real_mul_circle hr u hne)
  have hn : ‖(y.1 : ℂ)‖ = r := by rw [h, norm_real_mul_circle hr.le]
  constructor
  · show (((2 * ‖(y.1 : ℂ)‖ + 3) / 7 : ℝ) : ℂ) *
      ((direction (y.1 : ℂ) (ne_zero y.1) ^ a * y.2 ^ b : Circle) : ℂ) = _
    rw [hd, hn]
  · show direction (y.1 : ℂ) (ne_zero y.1) ^ (-α) * y.2 ^ β = _
    rw [hd]

/-- `shellMap` is injective when the change of angles is unimodular, `a β + b α = 1`. -/
theorem shellMap_injective {a b α β : ℤ} (hab : a * β + b * α = 1) :
    Function.Injective (shellMap a b α β) := by
  rintro ⟨x, w⟩ ⟨x', w'⟩ h
  have hn : ‖(x : ℂ)‖ = ‖(x' : ℂ)‖ := by
    have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => ‖(z.1 : ℂ)‖) h
    simp only [norm_shellMap_fst] at h1
    linarith
  have h1 : direction (x : ℂ) (ne_zero x) ^ a * w ^ b =
      direction (x' : ℂ) (ne_zero x') ^ a * w' ^ b := by
    have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h
    simp only [shellMap, hn] at h1
    have h0 : ((((2 * ‖(x' : ℂ)‖ + 3) / 7 : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity)
    exact Circle.ext (mul_left_cancel₀ h0 h1)
  have h2 : direction (x : ℂ) (ne_zero x) ^ (-α) * w ^ β =
      direction (x' : ℂ) (ne_zero x') ^ (-α) * w' ^ β := congrArg Prod.snd h
  have hu : direction (x : ℂ) (ne_zero x) = direction (x' : ℂ) (ne_zero x') := by
    rw [← Torus.unimodular_fst hab (direction (x : ℂ) (ne_zero x)) w, h1, h2,
      Torus.unimodular_fst hab]
  have hw : w = w' := by
    rw [← Torus.unimodular_snd hab (direction (x : ℂ) (ne_zero x)) w, h1, h2,
      Torus.unimodular_snd hab]
  have hx : x = x' := by
    apply Subtype.ext
    rw [← norm_mul_direction (x : ℂ) (ne_zero x), ← norm_mul_direction (x' : ℂ) (ne_zero x'), hn,
      hu]
  rw [hx, hw]

/-- The image of `shellMap` is the shell `1/2 ≤ ‖z‖` of the solid torus, when `a β + b α = 1`. -/
theorem range_shellMap {a b α β : ℤ} (hab : a * β + b * α = 1) :
    range (shellMap a b α β) = {z | 1 / 2 ≤ ‖(z.1 : ℂ)‖} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    show 1 / 2 ≤ ‖((shellMap a b α β y).1 : ℂ)‖
    rw [norm_shellMap_fst]
    have := quarter_le_norm y.1
    linarith
  · intro hz
    have hz : 1 / 2 ≤ ‖(z.1 : ℂ)‖ := hz
    have hz1 : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.2
    have hz0 : (z.1 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      norm_num at hz
    set d := direction (z.1 : ℂ) hz0 with hd
    set r : ℝ := (7 * ‖(z.1 : ℂ)‖ - 3) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    have hmem : (r : ℂ) * ((d ^ β * z.2 ^ (-b) : Circle) : ℂ) ∈ annulus := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_real_mul_circle hr0.le, hr]
        linarith
      · rw [mem_ball_zero_iff, norm_real_mul_circle hr0.le, hr]
        linarith
    refine ⟨(⟨_, hmem⟩, d ^ α * z.2 ^ a), ?_⟩
    obtain ⟨h1, h2⟩ := shellMap_of_eq a b α β (⟨_, hmem⟩, d ^ α * z.2 ^ a) hr0
      (d ^ β * z.2 ^ (-b)) rfl
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [h1]
      show _ * (((d ^ β * z.2 ^ (-b)) ^ a * (d ^ α * z.2 ^ a) ^ b : Circle) : ℂ) = _
      rw [Torus.unimodular_inv_fst hab, hr, hd]
      have : (2 * ((7 * ‖(z.1 : ℂ)‖ - 3) / 2) + 3) / 7 = ‖(z.1 : ℂ)‖ := by ring
      rw [this, norm_mul_direction]
    · rw [h2]
      show (d ^ β * z.2 ^ (-b)) ^ (-α) * (d ^ α * z.2 ^ a) ^ β = _
      rw [Torus.unimodular_inv_snd hab]

/-- The annulus is compact. -/
theorem compactSpace_annulus : CompactSpace annulus :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall 0 2).diff isOpen_ball)

/-- `shellMap` is a closed embedding when `a β + b α = 1`. -/
theorem isClosedEmbedding_shellMap {a b α β : ℤ} (hab : a * β + b * α = 1) :
    IsClosedEmbedding (shellMap a b α β) :=
  have := compactSpace_annulus
  (continuous_shellMap a b α β).isClosedEmbedding (shellMap_injective hab)

/-- `shellMap` takes the torus of radius `r ≥ 1/4` of the thickened torus onto the torus of radius
`(2 r + 3) / 7` of the solid torus, when `a β + b α = 1`. -/
theorem image_shellMap_norm_eq {a b α β : ℤ} (hab : a * β + b * α = 1) {r : ℝ}
    (hr : 1 / 4 ≤ r) :
    shellMap a b α β '' {x | ‖(x.1 : ℂ)‖ = r} = {z | ‖(z.1 : ℂ)‖ = (2 * r + 3) / 7} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy : ‖(y.1 : ℂ)‖ = r := hy
    show ‖((shellMap a b α β y).1 : ℂ)‖ = _
    rw [norm_shellMap_fst, hy]
  · intro hz
    have hz : ‖(z.1 : ℂ)‖ = (2 * r + 3) / 7 := hz
    have hz' : z ∈ range (shellMap a b α β) := by
      rw [range_shellMap hab]
      show 1 / 2 ≤ ‖(z.1 : ℂ)‖
      rw [hz]
      linarith
    obtain ⟨y, rfl⟩ := hz'
    refine ⟨y, ?_, rfl⟩
    rw [norm_shellMap_fst] at hz
    show ‖(y.1 : ℂ)‖ = r
    linarith

/-- Half of a point of the unit disc lies in the unit disc. -/
theorem core_mem (z : closedBall (0 : ℂ) 1) : (z : ℂ) / 2 ∈ closedBall (0 : ℂ) 1 := by
  have h := mem_closedBall_zero_iff.1 z.2
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
  linarith

/-- The map of the solid torus `D² × S¹` onto its core `‖z‖ ≤ 1/2`, halving the radius. -/
noncomputable def coreMap (y : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(y.1 : ℂ) / 2, core_mem y.1⟩, y.2)

/-- `coreMap` halves the radius. -/
theorem norm_coreMap_fst (y : closedBall (0 : ℂ) 1 × Circle) :
    ‖((coreMap y).1 : ℂ)‖ = ‖(y.1 : ℂ)‖ / 2 := by
  show ‖(y.1 : ℂ) / 2‖ = _
  rw [norm_div, Complex.norm_ofNat]

/-- `coreMap` is continuous. -/
theorem continuous_coreMap : Continuous coreMap :=
  ((continuous_subtype_val.comp continuous_fst).div_const 2 |>.subtype_mk _).prodMk continuous_snd

/-- `coreMap` is injective. -/
theorem coreMap_injective : Function.Injective coreMap := by
  rintro ⟨x, w⟩ ⟨x', w'⟩ h
  have h1 : (x : ℂ) / 2 = (x' : ℂ) / 2 :=
    congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h
  have h2 : w = w' := congrArg Prod.snd h
  have h3 : x = x' := Subtype.ext (by linear_combination 2 * h1)
  rw [h2, h3]

/-- `coreMap` is a closed embedding. -/
theorem isClosedEmbedding_coreMap : IsClosedEmbedding coreMap :=
  continuous_coreMap.isClosedEmbedding coreMap_injective

/-- The image of `coreMap` is the core `‖z‖ ≤ 1/2` of the solid torus. -/
theorem range_coreMap : range coreMap = {z | ‖(z.1 : ℂ)‖ ≤ 1 / 2} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    show ‖((coreMap y).1 : ℂ)‖ ≤ 1 / 2
    rw [norm_coreMap_fst]
    have := mem_closedBall_zero_iff.1 y.1.2
    linarith
  · intro hz
    have hz : ‖(z.1 : ℂ)‖ ≤ 1 / 2 := hz
    have hmem : 2 * (z.1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    refine ⟨(⟨_, hmem⟩, z.2), Prod.ext (Subtype.ext ?_) rfl⟩
    show 2 * (z.1 : ℂ) / 2 = _
    ring

/-- `coreMap` takes the boundary torus of the solid torus onto the torus `‖z‖ = 1/2`. -/
theorem image_coreMap_norm_eq_one :
    coreMap '' {x | ‖(x.1 : ℂ)‖ = 1} = {z | ‖(z.1 : ℂ)‖ = 1 / 2} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy : ‖(y.1 : ℂ)‖ = 1 := hy
    show ‖((coreMap y).1 : ℂ)‖ = _
    rw [norm_coreMap_fst, hy]
  · intro hz
    have hz : ‖(z.1 : ℂ)‖ = 1 / 2 := hz
    have hz' : z ∈ range coreMap := by
      rw [range_coreMap]
      exact hz.le
    obtain ⟨y, rfl⟩ := hz'
    refine ⟨y, ?_, rfl⟩
    rw [norm_coreMap_fst] at hz
    show ‖(y.1 : ℂ)‖ = 1
    linarith

/-- The value of `shellMap` at the point `(r t ^ β', t ^ α')` of a curve of the thickened torus. -/
theorem shellMap_curve (a b α β : ℤ) (y : annulus × Circle) {r : ℝ} (hr : 0 < r) (t : Circle)
    (α' β' : ℤ) (h₁ : (y.1 : ℂ) = (r : ℂ) * ((t ^ β' : Circle) : ℂ)) (h₂ : y.2 = t ^ α') :
    ((shellMap a b α β y).1 : ℂ) =
        (((2 * r + 3) / 7 : ℝ) : ℂ) * ((t ^ (a * β' + b * α') : Circle) : ℂ) ∧
      (shellMap a b α β y).2 = t ^ (α' * β - α * β') := by
  obtain ⟨h3, h4⟩ := shellMap_of_eq a b α β y hr (t ^ β') h₁
  rw [h₂] at h3 h4
  constructor
  · rw [h3, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm β' a, mul_comm α' b]
  · rw [h4, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring

/-- The thickened torus `annulus × S¹` is a 3-manifold with boundary. -/
theorem isTopologicalManifold_annulus_prod_circle :
    TopManifold.IsTopologicalManifold 3 (annulus × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles (a₀ := 0) (R := 2)
    (b := fun _ : Unit => 0) (r := fun _ => 1 / 4) two_pos (fun _ => by norm_num)
    (fun z => by
      simp only [annulus, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, sub_zero,
        forall_const])
    (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk

/-- The boundary of the thickened torus `annulus × S¹` consists of the outer torus `‖x‖ = 2` and
the inner torus `‖x‖ = 1/4`. -/
theorem boundary_annulus_prod_circle :
    TopManifold.boundary 3 (annulus × Circle) =
      {p | ‖(p.1 : ℂ)‖ = 2 ∨ ‖(p.1 : ℂ)‖ = 1 / 4} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles (a₀ := 0) (R := 2)
    (b := fun _ : Unit => 0) (r := fun _ => 1 / 4) two_pos (fun _ => by norm_num)
    (fun z => by
      simp only [annulus, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, sub_zero,
        forall_const])
    (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk]
  simp only [sub_zero, exists_const]

variable {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]

/-- Filling the inner torus of the thickened torus `annulus × S¹` along the curve
`t ↦ (t ^ β₂ / 4, t ^ α₂)` gives a solid torus, in which the curve `t ↦ (2 t ^ β₁, t ^ α₁)` of the
outer torus becomes the curve `u ↦ (u ^ (a β₁ + b α₁), u ^ (α₁ β₂ - α₂ β₁))`, where
`a β₂ + b α₂ = 1`. Hence a filling of the solid torus along the latter curve is a filling of the
thickened torus along the two curves. -/
theorem isDehnFilling_of_solidTorus (e : N ≃ₜ annulus × Circle) {T : Fin 2 → Set N}
    {c : Fin 2 → Circle → N} {α₁ β₁ α₂ β₂ a b : ℤ} (hab : a * β₂ + b * α₂ = 1)
    (hT₀ : T 0 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle,
      ((e (c 0 t)).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (e (c 0 t)).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((e (c 1 t)).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (e (c 1 t)).2 = t ^ α₂)
    (h : IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (a * β₁ + b * α₁) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (a * β₁ + b * α₁)).norm_coe.le⟩,
        u ^ (α₁ * β₂ - α₂ * β₁))) X) :
    IsDehnFilling N T c X := by
  obtain ⟨-, -, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩ := h
  have hN : TopManifold.IsTopologicalManifold 3 N :=
    isTopologicalManifold_annulus_prod_circle.of_homeomorph e.symm
  have hT : ∀ i, T i ⊆ TopManifold.boundary 3 N := by
    rw [← TopManifold.preimage_boundary e, boundary_annulus_prod_circle, Fin.forall_fin_two,
      hT₀, hT₁]
    exact ⟨preimage_mono fun p hp => Or.inl hp, preimage_mono fun p hp => Or.inr hp⟩
  have hjinj := hj.injective
  set S := shellMap a b α₂ β₂ with hS
  have hSrange : range S = {z | 1 / 2 ≤ ‖(z.1 : ℂ)‖} := range_shellMap hab
  -- the images of the two tori
  have hJT₀ : (j ∘ S ∘ e) '' T 0 = j '' {z | ‖(z.1 : ℂ)‖ = 1} := by
    rw [hT₀, image_comp, image_comp, e.image_preimage, hS,
      image_shellMap_norm_eq hab (by norm_num)]
    norm_num
  have hJT₁ : (j ∘ S ∘ e) '' T 1 = j '' {z | ‖(z.1 : ℂ)‖ = 1 / 2} := by
    rw [hT₁, image_comp, image_comp, e.image_preimage, hS, image_shellMap_norm_eq hab le_rfl]
    norm_num
  have hJrange : range (j ∘ S ∘ e) = j '' {z | 1 / 2 ≤ ‖(z.1 : ℂ)‖} := by
    rw [range_comp, range_comp, e.surjective.range_eq, image_univ, hSrange]
  have hCrange : range (j ∘ coreMap) = j '' {z | ‖(z.1 : ℂ)‖ ≤ 1 / 2} := by
    rw [range_comp, range_coreMap]
  have hint0 : range j ∩ range (g 0) = j '' {z | ‖(z.1 : ℂ)‖ = 1} := hint 0
  refine IsDehnFillingGluing.isDehnFilling_of_subset_boundary (j := j ∘ S ∘ e)
    (g := ![g 0, j ∘ coreMap]) ⟨hj.comp ((isClosedEmbedding_shellMap hab).comp e.isClosedEmbedding),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ hN hT
  · rw [Fin.forall_fin_two]
    exact ⟨hg 0, hj.comp isClosedEmbedding_coreMap⟩
  · -- the two solid tori are disjoint
    have key : Disjoint (range (g 0)) (range (j ∘ coreMap)) := by
      rw [hCrange, Set.disjoint_left]
      rintro m hm ⟨z, hz, rfl⟩
      have hz : ‖(z.1 : ℂ)‖ ≤ 1 / 2 := hz
      have h1 : j z ∈ j '' {z | ‖(z.1 : ℂ)‖ = 1} := hint0 ▸ ⟨mem_range_self z, hm⟩
      obtain ⟨z', hz', hzz'⟩ := h1
      have hz' : ‖(z'.1 : ℂ)‖ = 1 := hz'
      rw [hjinj hzz'] at hz'
      linarith
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact key
    · exact key.symm
    · exact absurd rfl hik
  · -- the pieces cover
    rw [eq_univ_iff_forall]
    intro m
    have hm : m ∈ range j ∪ ⋃ i, range (g i) := hcov ▸ mem_univ m
    rcases hm with ⟨z, rfl⟩ | hm
    · rcases le_total (1 / 2) ‖(z.1 : ℂ)‖ with hz | hz
      · exact Or.inl (hJrange ▸ mem_image_of_mem j hz)
      · refine Or.inr (mem_iUnion.2 ⟨1, ?_⟩)
        show j z ∈ range (j ∘ coreMap)
        exact hCrange ▸ mem_image_of_mem j hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      have hi0 : i = 0 := Subsingleton.elim _ _
      rw [hi0] at hi
      exact Or.inr (mem_iUnion.2 ⟨0, hi⟩)
  · rw [Fin.forall_fin_two]
    constructor
    · show range (j ∘ S ∘ e) ∩ range (g 0) = (j ∘ S ∘ e) '' T 0
      rw [hJT₀, hJrange]
      apply Subset.antisymm
      · rintro m ⟨⟨z, -, rfl⟩, hm⟩
        exact hint0 ▸ ⟨mem_range_self z, hm⟩
      · rintro m ⟨z, hz, rfl⟩
        have hz : ‖(z.1 : ℂ)‖ = 1 := hz
        refine ⟨mem_image_of_mem j ?_, ?_⟩
        · show 1 / 2 ≤ ‖(z.1 : ℂ)‖
          rw [hz]
          norm_num
        · have h1 : j z ∈ range j ∩ range (g 0) := hint0 ▸ mem_image_of_mem j hz
          exact h1.2
    · show range (j ∘ S ∘ e) ∩ range (j ∘ coreMap) = (j ∘ S ∘ e) '' T 1
      rw [hJT₁, hJrange, hCrange, ← image_inter hjinj]
      congr 1
      ext z
      exact ⟨fun hz => le_antisymm hz.2 hz.1, fun hz => ⟨(Eq.ge hz), (Eq.le hz)⟩⟩
  · rw [Fin.forall_fin_two]
    constructor
    · show g 0 '' {x | ‖(x.1 : ℂ)‖ = 1} = (j ∘ S ∘ e) '' T 0
      rw [hJT₀]
      exact hbd 0
    · show (j ∘ coreMap) '' {x | ‖(x.1 : ℂ)‖ = 1} = (j ∘ S ∘ e) '' T 1
      rw [hJT₁, image_comp, image_coreMap_norm_eq_one]
  · rw [Fin.forall_fin_two]
    constructor
    · intro u
      show g 0 (solidTorusMeridian u) = j (S (e (c 0 u)))
      rw [hmer 0 u]
      congr 1
      obtain ⟨h1, h2⟩ := hc₀ u
      have h1' : ((e (c 0 u)).1 : ℂ) = ((2 : ℝ) : ℂ) * ((u ^ β₁ : Circle) : ℂ) := by
        rw [h1]; norm_num
      obtain ⟨h3, h4⟩ := shellMap_curve a b α₂ β₂ (e (c 0 u)) two_pos u α₁ β₁ h1' h2
      refine Prod.ext (Subtype.ext ?_) h4.symm
      rw [hS, h3]
      norm_num
    · intro u
      show j (coreMap (solidTorusMeridian u)) = j (S (e (c 1 u)))
      congr 1
      obtain ⟨h1, h2⟩ := hc₁ u
      have h1' : ((e (c 1 u)).1 : ℂ) = ((1 / 4 : ℝ) : ℂ) * ((u ^ β₂ : Circle) : ℂ) := by
        rw [h1]; norm_num
      obtain ⟨h3, h4⟩ := shellMap_curve a b α₂ β₂ (e (c 1 u)) (by norm_num) u α₂ β₂ h1' h2
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [hS, h3, hab, zpow_one]
        show (u : ℂ) / 2 = _
        norm_num
        ring
      · rw [hS, h4]
        show (1 : Circle) = _
        rw [mul_comm α₂ β₂, sub_self, zpow_zero]

/-- For coprime integers `q` and `p`, the solid torus `D² × S¹` has a filling along the curve
`u ↦ (u ^ q, u ^ p)` of its boundary torus. -/
theorem exists_isDehnFilling_solidTorus {q p : ℤ} (h : IsCoprime q p) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩,
        u ^ p)) Y := by
  obtain ⟨a, b, hab⟩ := h
  let ψ : Circle × Circle → Circle × Circle := fun x => (x.1 ^ q * x.2 ^ (-b), x.1 ^ p * x.2 ^ a)
  have hψc : Continuous ψ := ((continuous_fst.zpow q).mul (continuous_snd.zpow (-b))).prodMk
    ((continuous_fst.zpow p).mul (continuous_snd.zpow a))
  have hψi : Function.Injective ψ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have h1 : x ^ q * y ^ (-b) = x' ^ q * y' ^ (-b) := congrArg Prod.fst hxy
    have h2 : x ^ p * y ^ a = x' ^ p * y' ^ a := congrArg Prod.snd hxy
    have hx : x = x' := by
      rw [← Torus.unimodular_inv_fst hab x y, h1, h2, Torus.unimodular_inv_fst hab]
    have hy : y = y' := by
      rw [← Torus.unimodular_inv_snd hab x y, h1, h2, Torus.unimodular_inv_snd hab]
    rw [hx, hy]
  have hψs : Function.Surjective ψ := by
    rintro ⟨z, v⟩
    exact ⟨(z ^ a * v ^ b, z ^ (-p) * v ^ q),
      Prod.ext (Torus.unimodular_fst hab z v) (Torus.unimodular_snd hab z v)⟩
  let φ : Fin 1 → Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun _ =>
    torusToSolidTorus ∘ ψ
  have hφ : ∀ i, IsClosedEmbedding (φ i) := fun _ =>
    (isEmbedding_torusToSolidTorus.continuous.comp hψc).isClosedEmbedding
      (isEmbedding_torusToSolidTorus.injective.comp hψi)
  have hr : (fun i => range (φ i)) =
      fun _ : Fin 1 => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
    funext i
    show range (torusToSolidTorus ∘ ψ) = _
    rw [range_comp, hψs.range_eq, image_univ, range_torusToSolidTorus]
  obtain ⟨Y, tY, hY⟩ :=
    exists_isDehnFilling φ hφ (fun i k hik => absurd (Subsingleton.elim i k) hik)
      TopManifold.isTopologicalManifold_solidTorus fun i => by
        rw [congrFun hr i, TopManifold.boundary_solidTorus]
  refine ⟨Y, tY, ?_⟩
  have hc : (fun i u => φ i (u, 1)) = fun (_ : Fin 1) (u : Circle) =>
      ((⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩ :
        closedBall (0 : ℂ) 1), u ^ p) := by
    funext i u
    show torusToSolidTorus (u ^ q * 1 ^ (-b), u ^ p * 1 ^ a) = _
    rw [one_zpow, one_zpow, mul_one, mul_one]
    rfl
  rw [hr, hc] at hY
  exact hY

/-- A curve `t ↦ (r t ^ β, t ^ α)` of the thickened torus that is one of the slope curves of a
Dehn filling is simple: `α` and `β` are coprime. -/
theorem isCoprime_of_isDehnFilling {ι : Type*} [Finite ι] (e : N ≃ₜ annulus × Circle)
    {T : ι → Set N} {c : ι → Circle → N} (i : ι) {r : ℂ} {α β : ℤ}
    (hc : ∀ t : Circle, ((e (c i t)).1 : ℂ) = r * ((t ^ β : Circle) : ℂ) ∧ (e (c i t)).2 = t ^ α)
    (h : IsDehnFilling N T c X) : IsCoprime β α := by
  obtain ⟨-, -, j, g, hj, hg, -, -, -, -, hmer⟩ := h
  refine Surgery.Unknot.isCoprime_of_injective_zpow fun u v huv => ?_
  have h1 : u ^ β = v ^ β := congrArg Prod.fst huv
  have h2 : u ^ α = v ^ α := congrArg Prod.snd huv
  have h3 : e (c i u) = e (c i v) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [(hc u).1, (hc v).1, h1]
    · rw [(hc u).2, (hc v).2, h2]
  have h4 : g i (solidTorusMeridian u) = g i (solidTorusMeridian v) := by
    rw [hmer, hmer, e.injective h3]
  exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ))
    ((hg i).injective h4))

/-- The fillings of the thickened torus `annulus × S¹` along the curves `t ↦ (2 t ^ β₁, t ^ α₁)`
of the outer torus and `t ↦ (t ^ β₂ / 4, t ^ α₂)` of the inner torus are the fillings of the solid
torus `D² × S¹` along the curve `u ↦ (u ^ (a β₁ + b α₁), u ^ (α₁ β₂ - α₂ β₁))`, where
`a β₂ + b α₂ = 1`. -/
theorem isDehnFilling_iff_solidTorus (e : N ≃ₜ annulus × Circle) {T : Fin 2 → Set N}
    {c : Fin 2 → Circle → N} {α₁ β₁ α₂ β₂ a b : ℤ} (hab : a * β₂ + b * α₂ = 1)
    (hT₀ : T 0 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle,
      ((e (c 0 t)).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (e (c 0 t)).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((e (c 1 t)).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (e (c 1 t)).2 = t ^ α₂) :
    IsDehnFilling N T c X ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ (a * β₁ + b * α₁) : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ (a * β₁ + b * α₁)).norm_coe.le⟩,
          u ^ (α₁ * β₂ - α₂ * β₁))) X := by
  refine ⟨fun h => ?_, isDehnFilling_of_solidTorus e hab hT₀ hT₁ hc₀ hc₁⟩
  obtain ⟨x, y, hxy⟩ := isCoprime_of_isDehnFilling e 0 hc₀ h
  have hqp : IsCoprime (a * β₁ + b * α₁) (α₁ * β₂ - α₂ * β₁) :=
    ⟨x * β₂ + y * α₂, y * a - x * b, by linear_combination hxy + (x * β₁ + y * α₁) * hab⟩
  obtain ⟨Y, tY, hY⟩ := exists_isDehnFilling_solidTorus hqp
  obtain ⟨f⟩ := h.nonempty_homeomorph (isDehnFilling_of_solidTorus e hab hT₀ hT₁ hc₀ hc₁ hY)
  exact hY.of_homeomorph_right f.symm

end Manifold3.AnnulusFilling

namespace Manifold3

open AnnulusFilling

variable {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]

/-- A filling of the thickened torus `annulus × S¹`, the annulus being `1/4 ≤ ‖x‖ ≤ 2`, along the
curves `t ↦ (2 t ^ β₁, t ^ α₁)` of the outer torus and `t ↦ (t ^ β₂ / 4, t ^ α₂)` of the inner
torus is path connected, and its fundamental group is cyclic of order `|α₁ β₂ - α₂ β₁|`, infinite
cyclic if this number is zero. -/
theorem IsDehnFilling.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_annulus
    (e : N ≃ₜ ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) {T : Fin 2 → Set N}
    {c : Fin 2 → Circle → N} {α₁ β₁ α₂ β₂ : ℤ}
    (hT₀ : T 0 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle,
      ((e (c 0 t)).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (e (c 0 t)).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((e (c 1 t)).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (e (c 1 t)).2 = t ^ α₂)
    (h : IsDehnFilling N T c X) :
    PathConnectedSpace X ∧ ∀ x : X,
      Nonempty (FundamentalGroup X x ≃* Multiplicative (ZMod (α₁ * β₂ - α₂ * β₁).natAbs)) := by
  obtain ⟨a, b, hab⟩ := isCoprime_of_isDehnFilling e 1 hc₁ h
  exact Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isDehnFilling_iff_solidTorus e hab hT₀ hT₁ hc₀ hc₁).1 h)

/-- The thickened torus `annulus × S¹`, the annulus being `1/4 ≤ ‖x‖ ≤ 2`, filled along the curves
`t ↦ (2 t ^ β₁, t ^ α₁)` of the outer torus and `t ↦ (t ^ β₂ / 4, t ^ α₂)` of the inner torus, is
the 3-sphere exactly when `α₁ β₂ - α₂ β₁ = ± 1`. -/
theorem isDehnFilling_annulus_pair_sphere_iff
    (e : N ≃ₜ ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) {T : Fin 2 → Set N}
    {c : Fin 2 → Circle → N} (α₁ β₁ α₂ β₂ : ℤ)
    (hT₀ : T 0 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = e ⁻¹' {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle,
      ((e (c 0 t)).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (e (c 0 t)).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((e (c 1 t)).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (e (c 1 t)).2 = t ^ α₂) :
    IsDehnFilling N T c (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      α₁ * β₂ - α₂ * β₁ = 1 ∨ α₁ * β₂ - α₂ * β₁ = -1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := isCoprime_of_isDehnFilling e 1 hc₁ h
    exact (Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff _ _).1
      ((isDehnFilling_iff_solidTorus e hab hT₀ hT₁ hc₀ hc₁).1 h)
  · intro h
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * β₂ + b * α₂ = 1 := by
      rcases h with h | h
      · exact ⟨α₁, -β₁, by linear_combination h⟩
      · exact ⟨-α₁, β₁, by linear_combination -h⟩
    exact (isDehnFilling_iff_solidTorus e hab hT₀ hT₁ hc₀ hc₁).2
      ((Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff _ _).2 h)

end Manifold3
