/-
Extension of sections of the spinor line bundle with zeros along a current.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CocycleExtension
import Canon.Lemmas.SeibergWitten.VortexSurface.PrescribedZeros

/-!
# Extension of sections with given zeros

Local sections with prescribed zeros have continuous quotients without zeros, which are the
transition functions of a line bundle over `ℝ × Y`. So a continuous section with these zeros extends
from `s ≤ a` to all times.

## Main definition

* `SeibergWitten.VortexSurface.sectionQuotient`: the quotient of two sections.

## Main result

* `SeibergWitten.VortexSurface.PrescribesZeros.exists_isComparableAt`: the extension.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ τ ρ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

open Classical in
/-- The quotient of two comparable sections. -/
def sectionQuotient (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (σ τ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : ℂ :=
  if h : IsComparableAt he u σ τ p then h.choose p else 0

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn1

/-- The quotient is continuous without zeros. -/
theorem IsComparableAt.sectionQuotient_spec (h : IsComparableAt he u σ τ p)
    (h0 : ∀ᶠ q in 𝓝 p, ∃ᶠ q' in 𝓝 q, τ q'.1 q'.2 ≠ 0) : ∀ᶠ q in 𝓝 p,
      ContinuousAt (sectionQuotient he u σ τ) q ∧ sectionQuotient he u σ τ q ≠ 0 ∧
        σ q.1 q.2 = spinorSMul (direction he u q.2) (sectionQuotient he u σ τ q) (τ q.1 q.2) := by
  obtain ⟨g, hg⟩ := h
  have h1 : sectionQuotient he u σ τ =ᶠ[𝓝 p] g := by
    filter_upwards [eventually_eventually_nhds.2 hg, h0] with q h1 h2
    have h3 : IsComparableAt he u σ τ q := ⟨g, h1⟩
    rw [sectionQuotient, dif_pos h3]
    have h4 := h3.choose_spec
    exact eq_of_spinorSMul_eq hn1 h4.self_of_nhds.1 h1.self_of_nhds.1
      ((h4.and h1).mono fun q hq => hq.1.2.2.symm.trans hq.2.2.2) h2
  filter_upwards [eventually_eventually_nhds.2 h1, hg] with q h2 h3
  rw [h2.self_of_nhds]
  exact ⟨h3.1.congr (h2.mono fun q hq => hq.symm), h3.2⟩

/-- Products of quotients. -/
theorem IsComparableAt.sectionQuotient_mul (h : IsComparableAt he u σ τ p)
    (h' : IsComparableAt he u τ ρ p) (h0 : ∀ᶠ q in 𝓝 p, ∃ᶠ q' in 𝓝 q, τ q'.1 q'.2 ≠ 0)
    (h0' : ∀ᶠ q in 𝓝 p, ∃ᶠ q' in 𝓝 q, ρ q'.1 q'.2 ≠ 0) :
    sectionQuotient he u σ τ p * sectionQuotient he u τ ρ p = sectionQuotient he u σ ρ p := by
  have h1 := h.sectionQuotient_spec hn1 h0
  have h2 := h'.sectionQuotient_spec hn1 h0'
  have h3 := (h.trans hn1 h').sectionQuotient_spec hn1 h0'
  refine eq_of_spinorSMul_eq (g := fun q => sectionQuotient he u σ τ q * sectionQuotient he u τ ρ q)
    hn1 (h1.self_of_nhds.1.mul h2.self_of_nhds.1) h3.self_of_nhds.1 ?_ h0'.self_of_nhds
  filter_upwards [h1, h2, h3] with q h1 h2 h3
  rw [← h3.2.2, h1.2.2, mul_comm, ← spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), ← h2.2.2]

variable {G : (ℝ → Y → ℍ[ℝ]) → ℝ × Y → Prop} (hG : PrescribesZeros he u G)
include hG

/-- Quotients by a section with prescribed zeros. -/
theorem PrescribesZeros.sectionQuotient_spec (h : IsComparableAt he u σ τ p) (hτ : G τ p) :
    ∀ᶠ q in 𝓝 p, ContinuousAt (sectionQuotient he u σ τ) q ∧ sectionQuotient he u σ τ q ≠ 0 ∧
      σ q.1 q.2 = spinorSMul (direction he u q.2) (sectionQuotient he u σ τ q) (τ q.1 q.2) :=
  h.sectionQuotient_spec hn1 ((hG.eventually hτ).mono fun _ hq => hG.frequently_ne_zero hq)

/-- **Continuous sections extend to larger times.** -/
theorem PrescribesZeros.exists_isComparableAt [T2Space Y] [CompactSpace Y] {a : ℝ}
    (hσ : ∀ p : ℝ × Y, p.1 ≤ a → ∃ τ, G τ p ∧ IsComparableAt he u σ τ p) :
    ∃ σ' : ℝ → Y → ℍ[ℝ], (∀ p, ∃ τ, G τ p ∧ IsComparableAt he u σ' τ p) ∧ ∀ s ≤ a, σ' s = σ s := by
  have h0 {τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : G τ p) :
      ∀ᶠ q in 𝓝 p, ∃ᶠ q' in 𝓝 q, τ q'.1 q'.2 ≠ 0 :=
    (hG.eventually h).mono fun q hq => hG.frequently_ne_zero hq
  have hQ {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : IsComparableAt he u σ τ p) (hτ : G τ p) :=
    (hG.sectionQuotient_spec hn1 h hτ).self_of_nhds
  choose τ hτ using hG.exists_section
  set U : ℝ × Y → Set (ℝ × Y) := fun p => {q | G (τ p) q}
  have hσ' {p q : ℝ × Y} (hp : p ∈ U q) (ha : p.1 ≤ a) : IsComparableAt he u σ (τ q) p := by
    obtain ⟨τ', h1, h2⟩ := hσ p ha
    exact h2.trans hn1 (hG.isComparableAt h1 hp)
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_cocycle_extension (U := U)
    (fun p => isOpen_iff_eventually.2 fun q hq => hG.eventually hq)
    (iUnion_eq_univ_iff.2 fun p => ⟨p, hτ p⟩)
    (g := fun p q => sectionQuotient he u (τ p) (τ q)) (f := fun p => sectionQuotient he u σ (τ p))
    (a := a) (fun p q x hx => (hQ (hG.isComparableAt hx.1 hx.2) hx.2).1.continuousWithinAt)
    (fun p q x hx => (hQ (hG.isComparableAt hx.1 hx.2) hx.2).2.1)
    (fun p q r x hx => (hG.isComparableAt hx.1.1 hx.1.2).sectionQuotient_mul hn1
      (hG.isComparableAt hx.1.2 hx.2) (h0 hx.1.2) (h0 hx.2))
    (fun p x hx => (hQ (hσ' hx.1 hx.2) hx.1).1.continuousWithinAt)
    (fun p x hx ha => (hQ (hσ' hx ha) hx).2.1)
    (fun p q x hx ha => (hσ' hx.1 ha).sectionQuotient_mul hn1 (hG.isComparableAt hx.1 hx.2)
      (h0 hx.1) (h0 hx.2))
  have h5 (p x : ℝ × Y) (hx : x ∈ U p) : spinorSMul (direction he u x.2) (F x x) (τ x x.1 x.2) =
      spinorSMul (direction he u x.2) (F p x) (τ p x.1 x.2) := by
    rw [(hQ (hG.isComparableAt (hτ x) hx) hx).2.2, spinorSMul_spinorSMul (sum_sq_direction hn1 x.2),
      mul_comm, h3 x p x ⟨hτ x, hx⟩]
  refine ⟨fun t y => spinorSMul (direction he u y) (F (t, y) (t, y)) (τ (t, y) t y), fun p =>
    ⟨τ p, hτ p, F p, (hG.eventually (hτ p)).mono fun q hq => ⟨?_, h2 p q hq, h5 p q hq⟩⟩,
    fun s hs => ?_⟩
  · exact (h1 p).continuousAt ((isOpen_iff_eventually.2 fun q hq => hG.eventually hq).mem_nhds hq)
  · funext y
    have h6 := (hQ (hσ' (hτ (s, y)) hs) (hτ (s, y))).2.2
    exact (congrArg (fun z => spinorSMul (direction he u y) z (τ (s, y) s y))
      (h4 (s, y) (s, y) (hτ (s, y)) hs)).trans h6.symm

end SeibergWitten.VortexSurface
