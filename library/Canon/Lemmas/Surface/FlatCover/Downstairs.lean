/-
The flat structure of a pair of measured foliations, with polar coordinates at its special points.
-/
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Flat models of punctured surfaces

A transverse pair of measured foliations gives an atlas into `ℂ` with changes `z ↦ ± z + c` away
from finitely many special points, the singular points and the punctures.  Around each of them a
star is parametrised by the distance and the angle in the flat metric: the whole turn around a
point with `p` prongs is `p π`, and the quarter of index `k` is the range of angles
`[k π / 2, (k + 1) π / 2]`.  This is the structure on the surface from which the structure
`Surface.FlatCover` on its universal cover is lifted.

* `Surface.FlatModel`: the structure on the surface.
* `Surface.FlatModel.quarter`: the quarters of the stars.
* `Surface.FlatModel.IsStretch`: a map stretching the two measures by `c` and `c⁻¹`.
* `Surface.FlatModel.NoSaddle`, `NoClosedLeaf`: what a stretch map forces.
* `Surface.FlatModel.rotate`: the model with the two foliations exchanged.
-/

open Complex Filter Topology Set
open scoped Real

namespace Surface

/-- An atlas with changes `z ↦ ± z + c` on a surface of finite type, with polar coordinates on the
stars of its finitely many special points. -/
structure FlatModel (S : Type*) [TopologicalSpace S] where
  /-- The natural charts. -/
  charts : Set (OpenPartialHomeomorph S ℂ)
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c
  /-- The special points: singular points and punctures. -/
  Special : Type
  finite_special : Finite Special
  /-- A singular point is a point of `S`, a puncture is none. -/
  point : Special → Option S
  /-- The number of prongs. -/
  prongs : Special → ℕ
  prongs_pos : ∀ q, 0 < prongs q
  three_le_prongs : ∀ q x, point q = some x → 3 ≤ prongs q
  /-- The radius of the stars. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The point of a star at a given distance and angle. -/
  star : Special → ℝ → ℝ → S
  continuousOn_star : ∀ q,
    ContinuousOn (Function.uncurry (star q)) (Ioo 0 radius ×ˢ univ)
  star_eq_iff : ∀ q q', ∀ s ∈ Ioo 0 radius, ∀ s' ∈ Ioo 0 radius, ∀ θ θ' : ℝ,
    star q s θ = star q' s' θ' ↔ q = q' ∧ s = s' ∧ ∃ m : ℤ, θ' = θ + m * (prongs q * π)
  star_natural : ∀ q (k : ℤ),
    IsNatural charts (fun w => star q ‖w / I ^ k‖ (k * (π / 2) + arg (w / I ^ k)))
      ((fun z => I ^ k * z) '' quarterDisc radius)
  mem_nhds_point : ∀ q x, point q = some x → ∀ s ∈ Ioo 0 radius,
    insert x (Function.uncurry (star q) '' (Ioo 0 s ×ˢ univ)) ∈ 𝓝 x
  tendsto_point : ∀ q x, point q = some x →
    Tendsto (Function.uncurry (star q)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 x)
  eventually_notMem_compact : ∀ q, point q = none → ∀ K : Set S, IsCompact K →
    ∃ s > 0, ∀ t ∈ Ioo 0 s, ∀ θ, star q t θ ∉ K
  /-- Each point is singular or has a natural chart. -/
  exists_chart : ∀ x, (∀ q, point q ≠ some x) → ∃ e ∈ charts, x ∈ e.source
  notMem_source : ∀ q x, point q = some x → ∀ e ∈ charts, x ∉ e.source
  /-- Away from the stars of radius `2 ρ` there are embedded squares of size `ρ`. -/
  exists_square : ∃ ρ₀ > 0, 2 * ρ₀ ≤ radius ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∀ x, (∀ q, point q ≠ some x) →
    (∀ q, ∀ s ∈ Ioo 0 (2 * ρ), ∀ θ, star q s θ ≠ x) →
      ∃ f : ℂ → S, f 0 = x ∧ IsNatural charts f {z | |z.re| < ρ ∧ |z.im| < ρ} ∧
        InjOn f {z | |z.re| < ρ ∧ |z.im| < ρ}
  /-- The surface is compact away from its punctures. -/
  exists_compact : ∀ s > 0, ∃ K : Set S, IsCompact K ∧ ∀ x, x ∈ K ∨
    ∃ q, point q = none ∧ ∃ t ∈ Ioo 0 s, ∃ θ, t < radius ∧ star q t θ = x

namespace FlatModel

variable {S : Type*} [TopologicalSpace S] (M : FlatModel S)

/-- The quarters of the stars. -/
noncomputable def quarter (q : M.Special) (k : ℤ) (z : ℂ) : S :=
  M.star q ‖z‖ (k * (π / 2) + arg z)

/-- The map `φ` is `(x, y) ↦ (c x, y / c)` in natural coordinates. -/
def IsStretch (φ : S ≃ₜ S) (c : ℝ) : Prop :=
  ∀ f U, IsNatural M.charts f U →
    IsNatural M.charts (fun z => φ (f ⟨z.re / c, z.im * c⟩))
      ((fun z : ℂ => (⟨c * z.re, z.im / c⟩ : ℂ)) '' U)

/-- No horizontal segment joins two special points. -/
def NoSaddle : Prop :=
  ∀ (g : ℝ → S) (a : ℝ) (q q' : M.Special) (k k' : ℤ), 0 < a →
    IsNatural M.charts (fun z => g z.re) (Complex.ofReal '' Ioo 0 a) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), g t = M.quarter q k t) →
      ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a - t) = M.quarter q' k' t

/-- No complete horizontal leaf closes up. -/
def NoClosedLeaf : Prop :=
  ∀ g : ℝ → S, IsNatural M.charts (fun z => g z.re) (Complex.ofReal '' univ) → Function.Injective g

/-- The model with the two foliations exchanged. -/
noncomputable def rotate : FlatModel S where
  charts := FlatCover.turnChart '' M.charts
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    rw [FlatCover.turnChart_source, FlatCover.turnChart_source] at hx
    obtain ⟨σ, c, h⟩ := M.compatible e he e' he' x hx
    refine ⟨σ, I * c, h.mono fun w hw => ?_⟩
    rw [FlatCover.turnChart_apply, FlatCover.turnChart_apply, hw]
    ring
  Special := M.Special
  finite_special := M.finite_special
  point := M.point
  prongs := M.prongs
  prongs_pos := M.prongs_pos
  three_le_prongs := M.three_le_prongs
  radius := M.radius
  radius_pos := M.radius_pos
  star q s θ := M.star q s (θ - π / 2)
  continuousOn_star q := (M.continuousOn_star q).comp
    (f := fun x : ℝ × ℝ => (x.1, x.2 - π / 2)) (by fun_prop) fun x hx => ⟨hx.1, mem_univ _⟩
  star_eq_iff q q' s hs s' hs' θ θ' := by
    rw [M.star_eq_iff q q' s hs s' hs']
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m => ?_
    constructor <;> intro h <;> linarith
  star_natural q k := by
    rw [FlatCover.isNatural_turnChart]
    have hk : (I : ℂ) ^ k = I * I ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by ring, zpow_add₀ I_ne_zero, zpow_one]
    have h1 : (fun z => M.star q ‖I * z / I ^ k‖ (k * (π / 2) + arg (I * z / I ^ k) - π / 2)) =
        fun w => M.star q ‖w / I ^ (k - 1)‖
          ((k - 1 : ℤ) * (π / 2) + arg (w / I ^ (k - 1))) := funext fun w => by
      rw [hk, mul_div_mul_left _ _ I_ne_zero]
      push_cast
      ring_nf
    have h2 : (-I * ·) '' ((fun z => I ^ k * z) '' quarterDisc M.radius) =
        (fun z => I ^ (k - 1) * z) '' quarterDisc M.radius := by
      rw [image_image]
      refine image_congr fun z _ => ?_
      rw [hk]
      linear_combination (-(I ^ (k - 1) * z)) * I_mul_I
    rw [h1, h2]
    exact M.star_natural q (k - 1)
  mem_nhds_point q x hx s hs := by
    refine mem_of_superset (M.mem_nhds_point q x hx s hs) (insert_subset_insert ?_)
    rintro _ ⟨⟨t, θ⟩, ht, rfl⟩
    exact ⟨(t, θ + π / 2), ⟨ht.1, mem_univ _⟩, by simp [Function.uncurry]⟩
  tendsto_point q x hx := (M.tendsto_point q x hx).comp
    (tendsto_id.prodMap (tendsto_top : Tendsto (fun θ : ℝ => θ - π / 2) ⊤ ⊤))
  eventually_notMem_compact q hq K hK := by
    obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact q hq K hK
    exact ⟨s, hs, fun t ht θ => h t ht _⟩
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := M.exists_chart x hx
    exact ⟨FlatCover.turnChart e, mem_image_of_mem _ he, by rwa [FlatCover.turnChart_source]⟩
  notMem_source := by
    rintro q x hx _ ⟨e, he, rfl⟩
    rw [FlatCover.turnChart_source]
    exact M.notMem_source q x hx e he
  exists_square := by
    obtain ⟨ρ₀, hρ₀, hle, h⟩ := M.exists_square
    refine ⟨ρ₀, hρ₀, hle, fun ρ hρ x hx hstar => ?_⟩
    obtain ⟨f, hf0, hf, hinj⟩ := h ρ hρ x hx fun q s hs θ => by
      simpa using hstar q s hs (θ + π / 2)
    have him : (-I * ·) '' {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} =
        {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz' => ?_) fun z hz' =>
        ⟨I * z, ?_, by linear_combination (-z) * I_mul_I⟩
      · simpa [and_comm] using hz'
      · simpa [and_comm] using hz'
    refine ⟨fun z => f (-I * z), by simpa using hf0, ?_, fun z hz1 w hw1 e => ?_⟩
    · rw [FlatCover.isNatural_turnChart, him]
      have : (fun z => f (-I * (I * z))) = f := funext fun z => by
        congr 1; linear_combination (-z) * I_mul_I
      rw [this]
      exact hf
    · have := hinj (him ▸ mem_image_of_mem _ hz1) (him ▸ mem_image_of_mem _ hw1) e
      exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) this
  exists_compact s hs := by
    obtain ⟨K, hK, h⟩ := M.exists_compact s hs
    refine ⟨K, hK, fun x => (h x).imp_right ?_⟩
    rintro ⟨q, hq, t, ht, θ, htr, e⟩
    exact ⟨q, hq, t, ht, θ + π / 2, htr, by simpa using e⟩

end FlatModel

end Surface
