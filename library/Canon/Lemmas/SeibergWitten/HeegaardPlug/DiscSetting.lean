/-
Moving fields that follow a disc, with all choices that are made for them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaisedHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvablePart

/-!
# The surface of a disc with a normal section

The linearised equation along the surface of a holomorphic disc can be solved if the handles are
small and their rays have high barriers. We collect what is given, and the choices that are made for
this: the handles, the field, its surface, and a normal section.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsDiscPlan`: what is given.
* `SeibergWitten.HeegaardPlug.DiscSetting`: the choices.
* `SeibergWitten.HeegaardPlug.DiscSetting.HasPages`: the section is normal near the pages.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsSolvableOn`: parts of the surface on which the
  linearised equation can be solved.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsSheetField`: right sides that are given in one sheet.
* `SeibergWitten.HeegaardPlug.HasDenseValues`: discs whose linearised equation has dense range.
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set SymmetricProductSpace
open Topology
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- The ray of the handle `H` is long: from `a₀` on the field has length one, and up to `b₁ + l` the
lines leave the ray at the rate one. There is room for a barrier between `a₁` and `b₁`. -/
structure Handle.HasLongRay (H : Handle w d) (l a₀ a₁ b₁ : ℝ) : Prop where
  one_le : 1 ≤ a₀
  nine_le : 9 ≤ l
  add_le : a₀ + 2 * l ≤ a₁
  lt : a₁ < b₁
  add_le_tubeLength : b₁ + l + 1 ≤ H.tubeLength
  speed_eq (t : ℝ) (ht : a₀ ≤ t) : H.speed t = 1
  rate_eq_of_le (t : ℝ) (ht : t ≤ b₁ + l) : H.rate t = 1

/-- The lines leave the ray at the rate one where the field has length one. -/
theorem Handle.HasLongRay.rate_eq {H : Handle w d} {l a₀ a₁ b₁ : ℝ} (h : H.HasLongRay l a₀ a₁ b₁)
    (t : ℝ) (ht : t ∈ Icc a₀ (b₁ + l)) : H.rate t = 1 :=
  h.rate_eq_of_le t ht.2

/-- The disc `q` in the symmetric product of `S` is holomorphic and has limits at its ends. Near the
edges of the strip its tuples have one point in each collar `P`, with the coordinate `X`. The
collars are squeezed by `ν`. The plug `F` is a product at the times between `1 + ε` and `2 - ε`, and
the ray of the handle `H` is long. -/
structure IsDiscPlan [RiemannSurface S] [Nonempty S] (F : PlugField o ι a b c thin T L)
    (H : Handle w d) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
    (ε δ K κ ℓ l a₀ a₁ b₁ : ℝ) (q : ℂ → SymmetricProductSpace S g)
    (X : Fin g ⊕ Fin g → ℂ → ℂ) : Prop extends H.HasLongRay l a₀ a₁ b₁ where
  circumference_pos : 0 < w
  two_lt : 2 < d
  mem_Ioc : ε ∈ Ioc 0 (1 / 4)
  isProductAt (x : S × ℝ) (hx : x ∈ F.page.source) (ht : x.2 ∈ Ioo (1 + ε) (2 - ε)) :
    F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1
  one_le_bound : 1 ≤ K
  exponent_pos : 0 < κ
  edge_mem_Ioc : ℓ ∈ Ioc 0 1
  edge_le : ℓ ≤ δ
  collar (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) ∧ P j z ∉ c.symm '' closedBall 0 1
  isSqueeze (j : Fin g ⊕ Fin g) : IsSqueeze w δ (P j) (ν j)
  linearIndependent (i j : Fin g) (x y : ℝ) (h : P (.inl i) x = P (.inr j) y) :
    LinearIndependent ℝ ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) x (1 : ℂ)),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) y (1 : ℂ))]
  contDiffOn (j : Fin g ⊕ Fin g) : ContDiffOn ℝ ∞ (X j) {z | z.re ∈ Ioo 0 ℓ}
  norm_le (j : Fin g ⊕ Fin g) (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
    |(X j z).im| ≤ δ / 2 ∧ |(X j z).im| ≤ K * z.re ∧
      ‖fderiv ℝ (X j) z‖ ≤ K * Real.exp (-κ * |z.im|)
  mem_points_iff (j : Fin g ⊕ Fin g) (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) (x : S) :
    x ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩) ↔
      ∃ i, zeroSign i = zeroSign j ∧ P i (X i z) = x
  nodup (j : Fin g ⊕ Fin g) (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
    (points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩)).Nodup
  contMDiffAt (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ
  isCleanAt (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) : IsCleanAt (c.symm 0) q ζ
  finite : {ζ ∈ verticalStrip 0 1 | ¬((points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ))}.Finite
  exists_limit (ς : ℝ) (hς : ς = 1 ∨ ς = -1) : ∃ x : SymmetricProductSpace S g, (points x).Nodup ∧
    c.symm 0 ∉ points x ∧ ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ ζ ∈ verticalStrip 0 1, R < ς * ζ.im → q ζ ∈ U

/-- A moving field that follows the disc `q` of the plug `F`, with a normal section of its surface.
The handles have the scale `μ ≤ t`, and the barriers between `a₁` and `b₁` on their rays have the
height `t⁻¹`. The section is normal in a neighbourhood of the set `region`. Except for a small tube
about the short orbit, this set contains the surface off the balls of radius `a₀` about the
zeros. -/
structure DiscSetting (F : PlugField o ι a b c thin T L) (H : Handle w d)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ K κ ℓ a₀ a₁ b₁ : ℝ)
    (q : ℂ → SymmetricProductSpace S g) (X : Fin g ⊕ Fin g → ℂ → ℂ) (t : ℝ) where
  /-- The set where the field is not the one of the plug. -/
  support : Set M
  /-- The handle with its barrier. -/
  handle : Handle w d
  /-- The scale of the handles. -/
  μ : ℝ
  /-- The size of the coordinates at the zeros. -/
  size : ℝ
  /-- The width of the strips in which the field moves. -/
  width : ℝ
  /-- The field that does not move. -/
  field : AlignedField F support handle P ν ε δ μ size
  /-- The moving field. -/
  moving : ℝ → ExactField o
  /-- The surface behind the pages. -/
  curve : Fin g ⊕ Fin g → ℝ × ℝ → ℂ
  /-- The moving field behind the pages. -/
  guide : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ
  /-- A field without zeros. -/
  u : (y : M) → TangentSpace (𝓡 3) y
  /-- The direction of the moving field near the surface. -/
  v : ℝ → M → Fin 3 → ℝ
  /-- The set where the section is normal. -/
  domain : Set (ℝ × M)
  /-- The normal section. -/
  σ : ℝ → M → ℍ[ℝ]
  /-- The one-form of the normal section. -/
  form : ℝ → M → ℍ[ℝ]
  /-- The spinor of the normal section. -/
  spinor : ℝ → M → ℍ[ℝ]
  /-- The radius of the normal discs. -/
  radius : ℝ
  /-- The retraction to the surface. -/
  foot : ℝ × M → ℝ × M
  /-- The differential of the retraction. -/
  footDeriv : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]
  /-- The region in which the linearised equation is solved. -/
  region : Set (ℝ × M)
  isRaised : H.IsRaised handle a₁ b₁
  inv_le_integral : t⁻¹ ≤ ∫ x in a₁..b₁, handle.rate x
  pos : 0 < μ
  le : μ ≤ t
  width_pos : 0 < width
  radius_le : H.radius (d + 1) + 1 ≤ size
  page_notMem (x : S × ℝ) (hx : x ∈ F.page.source) (ht : x.2 ∈ Ioo (1 + ε) (2 - ε)) :
    F.page x ∉ support
  frame_eq (y : M) (hy : y ∈ F.short.image F.short.radius) (k : Fin 3) :
    field.frame k y = F.frame k y
  direction_eq (p : ℝ × M) (hp : p ∈ region) (h0 : σ p.1 p.2 = 0)
    (hF : p.2 ∈ F.short.image F.short.radius) : ∀ᶠ x in 𝓝 p, v x.1 x.2 = ![1, 0, 0]
  isDiscSection : field.IsDiscSection K κ ℓ width a₀ q X moving curve guide u v domain σ form spinor
    radius foot footDeriv
  isClosed_region : IsClosed region
  region_subset : region ⊆ interior domain
  mem_region (p : ℝ × M) (hp : p ∈ field.surface q curve)
    (hi : ∀ i, p.2 ∉ field.handle i '' closedBall 0 a₀) (ht : t ≤ ‖F.winding p.2‖) : p ∈ region

namespace DiscSetting

variable {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)

/-- The surface of the disc. -/
def surface : Set (ℝ × M) := D.field.surface q D.curve

/-- The same choices, for a larger number `t`. -/
def ofLE {t' : ℝ} (h : t ≤ t') : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t' :=
  { D with
    inv_le_integral := (inv_anti₀ (D.pos.trans_le D.le) h).trans D.inv_le_integral
    le := D.le.trans h
    mem_region := fun p hp hi ht => D.mem_region p hp hi (h.trans ht) }

/-- Except for a small tube about the short orbit, the region contains the pages at the times from
`-t⁻¹` to `t⁻¹`. -/
def HasPages : Prop :=
  ∀ s : ℝ, ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → |s| ≤ t⁻¹ →
    t ≤ ‖F.winding (F.page x)‖ → (s, F.page x) ∈ D.region

variable {D} in
theorem HasPages.ofLE (hD : D.HasPages) {t' : ℝ} (h : t ≤ t') : (D.ofLE h).HasPages :=
  fun s x hx hε hs ht => hD s x hx hε (hs.trans (inv_anti₀ (D.pos.trans_le D.le) h)) (h.trans ht)

variable [MeasurableSpace M] [BorelSpace M]

/-- On the open part `E` of the surface the linearised equation can be solved, with the bound `K'`
and an error with the factor `δ'`. -/
def IsSolvableOn (E : Set (ℝ × M)) (K' δ' : ℝ) : Prop :=
  IsSolvablePart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot E D.region K' δ'

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field `s` along the surface is zero except in the sheet with the coordinates `G₀`. There it
is given by the function `f`, which is a velocity across the sheet. -/
structure IsSheetField (G₀ : ℂ × ℂ → ℂ × S) (f : ℂ → ℂ) (s : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ s
  exists_eq (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hs : s t y ≠ 0) :
    ∃ z ∈ tsupport f, F.pageMap (narrowPoint ε D.μ (G₀ (z, 0))) = (t, y)
  mul_eq (z : ℂ) (hz : z ∈ tsupport f) (h h' : ℍ[ℝ]) :
    let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (G₀ x))
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => G₁ (z, 0)) z (1 : ℂ) =
      tangentVector D.field.frame (G₁ (z, 0)) h →
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), f z) =
      tangentVector D.field.frame (G₁ (z, 0)) h' →
    h * s (G₁ (z, 0)).1 (G₁ (z, 0)).2 = imQ (D.v (G₁ (z, 0)).1 (G₁ (z, 0)).2) *
      derivMap D.field.frame D.σ (G₁ (z, 0)) h'

end DiscSetting

/-- Fields along the surface of the disc `q` which are given in one sheet are nearly values of its
linearised equation, if the handles are small and the barriers are high. -/
def HasDenseValues [MeasurableSpace M] [BorelSpace M] (F : PlugField o ι a b c thin T L)
    (H : Handle w d) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
    (ε δ K κ ℓ a₀ a₁ b₁ : ℝ) (q : ℂ → SymmetricProductSpace S g) (X : Fin g ⊕ Fin g → ℂ → ℂ) :
    Prop :=
  ∀ (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (f : ℂ → ℂ),
    IsSheetChart q N₀ G₀ J₀ → IsPlaneTest {z | (z, 0) ∈ N₀} f →
    (∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (points (q (G₀ (z, 0)).1)).Nodup ∧
      c.symm 0 ∉ points (q (G₀ (z, 0)).1)) →
    ∀ δ' > 0, ∃ K' : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
      (s : ℝ → M → ℍ[ℝ]), D.IsSheetField G₀ f s → IsNearlyValue D.field.isFrame D.u D.v D.σ D.form
        D.spinor D.radius D.foot (curveRegion D.σ D.radius D.foot D.region) K' δ' s

end SeibergWitten.HeegaardPlug
