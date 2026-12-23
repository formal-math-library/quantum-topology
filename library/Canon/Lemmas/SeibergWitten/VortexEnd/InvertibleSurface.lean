/-
Surfaces along which the linearised equation can be solved.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockNormal
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableWith

/-!
# Surfaces along which the linearised equation can be solved

A surface runs between the zeros of a field and the multiple orbits at its ends. On the part between
them it has a normal section. There the linearised equation of the surface can be solved up to small
errors, with given products with finitely many clocks. So can its adjoint, up to the clocks.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.HasParts`: the parts of the surface.
* `SeibergWitten.VortexEnd.StillSet.HasInverse`: this property of a normal section.
* `SeibergWitten.VortexEnd.StillSet.IsInvertibleWith`: surfaces all of whose normal sections have
  it with one bound.
* `SeibergWitten.VortexEnd.StillSet.IsInvertible`: the same with any bound.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} (N : StillSet he u J) (χ : J → Y → ℝ)
  (v : ℝ → Y → Fin 3 → ℝ) (T : ι → LinearTube e) (k m m' : ι → ℕ)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The part `Z` contains all zeros of the normal section `σ` at which the field is not cut off by
the functions `χ j`, and in the tubes about the multiple orbits those up to the time `S + l`. The
part `Z'` ends there before `S + L`. It contains the zeros that the clocks with the weights `b i`
and the one-forms `η i` see. -/
structure StillSet.HasParts {n : ℕ} (b : Fin n → ℝ → ℝ) (η : Fin n → Y → Fin 3 → ℝ)
    (S l L r : ℝ) (σ : ℝ → Y → ℍ[ℝ]) (W : Set Y) (Z Z' : Set (ℝ × Y)) : Prop where
  isOpen : IsOpen W
  carrier_subset : N.carrier ⊆ W
  isClosed : IsClosed Z'
  subset : Z ⊆ Z'
  subset_interior : Z' ⊆
    interior (simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier})
  mem_simpleRegion (p : ℝ × Y) (hp : p ∈ Z') :
    p ∈ simpleRegion T k m m' (S + L - 1) (3 / 2 * r) (3 / 5) ∧ p.2 ∉ W
  mem (p : ℝ × Y) (h0 : σ p.1 p.2 = 0) (hp : p ∈ simpleRegion T k m m' (S + l) r (1 / 2))
    (hN : p.2 ∉ N.carrier) (hχ : ∀ j, ¬∀ᶠ y in 𝓝 p.2, χ j y = 1) : p ∈ Z
  mem_of_clockNormal_ne_zero (p : ℝ × Y) (h0 : σ p.1 p.2 = 0) (i : Fin n)
    (hi : clockNormal he u v σ (b i) (η i) p.1 p.2 ≠ 0) :
    p ∈ Z' ∩ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ ∀ j, χ j p.2 = 0

/-- On the part `Z` of the zeros of the normal section `σ` the linearised equation can be solved, up
to small errors, with solutions on the part `Z'` that have given products with the clocks. These
have the weights `b i` and the one-forms `η i`. Up to the clocks, the adjoint of the equation can be
solved, too. -/
structure StillSet.HasInverse {n : ℕ} (b : Fin n → ℝ → ℝ) (η : Fin n → Y → Fin 3 → ℝ)
    (S l L r : ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (W : Set Y)
    (Z Z' : Set (ℝ × Y)) (K : ℝ) : Prop extends N.HasParts χ v T k m m' b η S l L r σ W Z Z' where
  nonneg : 0 ≤ K
  isSolvableWith : IsSolvableWith he u v σ P B d foot (fun i => clockNormal he u v σ (b i) (η i))
    (curveRegion σ d foot Z) (curveRegion σ d foot Z') K (1 / 8)
  isDualSolvable : IsDualSolvable he u v σ P B d foot
    (fun i => clockNormal he u v σ (b i) (η i)) (curveRegion σ d foot Z') (curveRegion σ d foot Z)
    (curveRegion σ d foot Z') K (1 / 4)

variable {N χ v T k m m'} in
/-- The linearised equation can be solved. -/
theorem StillSet.HasInverse.isSolvable {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
    {S l L r : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {W : Set Y}
    {Z Z' : Set (ℝ × Y)} {K : ℝ}
    (h : N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K) :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K (1 / 8) :=
  h.isSolvableWith.isSolvable

variable {N χ v T k m m'} in
/-- The bound may grow. -/
theorem StillSet.HasInverse.mono [T2Space Y] [CompactSpace Y] {n : ℕ} {b : Fin n → ℝ → ℝ}
    {η : Fin n → Y → Fin 3 → ℝ} {S l L r : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {W : Set Y} {Z Z' : Set (ℝ × Y)} {K K' : ℝ}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K) (hK : K ≤ K')
    (hS : IsCurveSetting he u v
      (simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B d foot R) :
    N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K' := by
  have h1 {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
      (hws : IsTestField (curveRegion σ d foot Z) (spread σ d foot w)) :
      0 ≤ curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 :=
    hS.curveIntegral_norm_sq_nonneg h.isClosed h.subset_interior hw
      ⟨hws.1, hws.2.1, hws.2.2.trans fun p hp hpd => h.subset (hp hpd)⟩
  have h2 : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ h.nonneg hK 2
  refine ⟨h.toHasParts, h.nonneg.trans hK, fun w c hw hws hwc => ?_, fun g hg hgs hgv => ?_⟩
  · obtain ⟨x, w', e1, e2, e3, e4, e5, e6, e7⟩ := h.isSolvableWith w c hw hws hwc
    exact ⟨x, w', e1, e2, e3, e4, e5, e6.trans (mul_le_mul_of_nonneg_right h2
      (add_nonneg (h1 hw hws) (Finset.sum_nonneg fun i _ => sq_nonneg _))), e7⟩
  · obtain ⟨w, c, e1, e2, e3, e4, e5⟩ := h.isDualSolvable g hg hgs hgv
    exact ⟨w, c, e1, e2, e3, e4.trans (mul_le_mul_of_nonneg_right h2 (h1 hg hgs)), e5⟩

/-- Along the surface of the zeros of `σ₀` the linearised equation can be solved, and its adjoint up
to the clocks with the weights `b i` and the one-forms `η i`. This is true for all normal sections
of the surface with the bound `K`, if there is enough room between `l` and `L`. -/
def StillSet.IsInvertibleWith (σ₀ : ℝ → Y → ℍ[ℝ]) {n : ℕ} (b : Fin n → ℝ → ℝ)
    (η : Fin n → Y → Fin 3 → ℝ) (K : ℝ) : Prop :=
  ∃ l₁ : ℝ, ∀ l L : ℝ, 0 ≤ l → l + l₁ ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
    (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), 0 < r → r ≤ r₀ →
    let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
    IsCurveSetting he u v Ω σ P B d foot R → IsPositiveMultiple Ω c σ₀ σ →
      ∃ W Z Z', N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K

/-- Along the surface of the zeros of `σ₀` the linearised equation can be solved, and its adjoint up
to the clocks with the weights `b i` and the one-forms `η i`, with some bound. -/
def StillSet.IsInvertible (σ₀ : ℝ → Y → ℍ[ℝ]) {n : ℕ} (b : Fin n → ℝ → ℝ)
    (η : Fin n → Y → Fin 3 → ℝ) : Prop :=
  ∃ K, N.IsInvertibleWith χ v T k m m' σ₀ b η K

variable {N χ v T k m m'} in
theorem StillSet.IsInvertibleWith.isInvertible {σ₀ : ℝ → Y → ℍ[ℝ]} {n : ℕ} {b : Fin n → ℝ → ℝ}
    {η : Fin n → Y → Fin 3 → ℝ} {K : ℝ} (h : N.IsInvertibleWith χ v T k m m' σ₀ b η K) :
    N.IsInvertible χ v T k m m' σ₀ b η :=
  ⟨K, h⟩

variable {N χ v T k m m'} in
/-- The bound may grow. -/
theorem StillSet.IsInvertibleWith.mono [T2Space Y] [CompactSpace Y] {σ₀ : ℝ → Y → ℍ[ℝ]} {n : ℕ}
    {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} {K K' : ℝ}
    (h : N.IsInvertibleWith χ v T k m m' σ₀ b η K) (hK : K ≤ K') :
    N.IsInvertibleWith χ v T k m m' σ₀ b η K' := by
  obtain ⟨l₁, h⟩ := h
  refine ⟨l₁, fun l L hl hL => ?_⟩
  obtain ⟨S₀, h⟩ := h l L hl hL
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := h S hS
  refine ⟨r₀, hr₀, fun r c d σ P B foot R hr hr' => ?_⟩
  intro Ω hσ hσ₀
  obtain ⟨W, Z, Z', h⟩ := h r c d σ P B foot R hr hr' hσ hσ₀
  have hK2 : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ h.nonneg hK 2
  have h0 {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
      (hxs : IsTestField (curveRegion σ d foot Z) (spread σ d foot x)) :
      0 ≤ curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2 :=
    hσ.curveIntegral_norm_sq_nonneg h.isClosed h.subset_interior hx
      ⟨hxs.1, hxs.2.1, hxs.2.2.trans fun _ h' hp => h.subset (h' hp)⟩
  refine ⟨W, Z, Z', h.toHasParts, h.nonneg.trans hK, fun w c' hw hws hwc => ?_,
    fun g hg hgs hgv => ?_⟩
  · obtain ⟨η', w', h1, h2, h3, h4, h5, h6, h7⟩ := h.isSolvableWith w c' hw hws hwc
    exact ⟨η', w', h1, h2, h3, h4, h5, h6.trans (mul_le_mul_of_nonneg_right hK2 (add_nonneg
      (h0 hw hws) (Finset.sum_nonneg fun i _ => sq_nonneg _))), h7⟩
  · obtain ⟨w, c', h1, h2, h3, h4, h5⟩ := h.isDualSolvable g hg hgs hgv
    exact ⟨w, c', h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hK2 (h0 hg hgs)), h5⟩

end SeibergWitten.VortexEnd
