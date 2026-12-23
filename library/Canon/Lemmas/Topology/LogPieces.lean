/-
Continuous logarithms on star-shaped sets and their comparison on connected pieces.
-/
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Clopen

/-!
# Continuous logarithms on pieces

A continuous function without zeros on a star-shaped subset of a real topological vector space
has a continuous logarithm there.  Two continuous logarithms of one function on a preconnected
set differ by a constant, so that the difference of the values of a logarithm at two points of a
preconnected piece can be computed from any other logarithm on this piece, also after a change
of parameter.  A continuous function on a compact set can be carried over to the image of the set
under a continuous injective map into a Hausdorff space.

## Main statements

* `IsCompact.exists_continuousOn_comp_eq`: a continuous function on a compact set factors
  through an injective continuous map into a Hausdorff space.
* `Complex.exists_continuousOn_log_of_starConvex`: logarithms on star-shaped sets.
* `Complex.log_sub_log_eq_of_isPreconnected`, `Complex.log_comp_sub_eq_of_isPreconnected`:
  comparison of logarithms on a preconnected set.
-/

open Set
open scoped Real

/-- A continuous function on a compact set `A` factors through every continuous map which is
injective on `A` and takes its values in a Hausdorff space: there is a function on the image of
`A`, continuous there, whose composite with the map is the given function. -/
theorem IsCompact.exists_continuousOn_comp_eq {V Y Z : Type*} [TopologicalSpace V]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [Nonempty Z] {A : Set V}
    (hA : IsCompact A) {ψ : V → Y} (hψ : ContinuousOn ψ A) (hinj : InjOn ψ A) {f : V → Z}
    (hf : ContinuousOn f A) :
    ∃ F : Y → Z, ContinuousOn F (ψ '' A) ∧ ∀ a ∈ A, F (ψ a) = f a := by
  classical
  let F : Y → Z := fun y =>
    if hy : ∃ a, a ∈ A ∧ ψ a = y then f hy.choose else Classical.arbitrary Z
  have hF : ∀ a ∈ A, F (ψ a) = f a := by
    intro a ha
    have hy : ∃ a', a' ∈ A ∧ ψ a' = ψ a := ⟨a, ha, rfl⟩
    simp only [F, dif_pos hy]
    exact congrArg f (hinj hy.choose_spec.1 ha hy.choose_spec.2)
  refine ⟨F, ?_, hF⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let pr : A → ψ '' A := fun a => ⟨ψ a, a, a.2, rfl⟩
  have hprc : Continuous pr := (continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _
  have hprs : Function.Surjective pr := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hq : Topology.IsQuotientMap pr := hprc.isClosedMap.isQuotientMap hprc hprs
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have hcomp : (ψ '' A).domRestrict F ∘ pr = A.domRestrict f := by
    funext a
    exact hF a a.2
  rw [hcomp]
  exact continuousOn_iff_continuous_domRestrict.1 hf

namespace Complex

/-- A continuous complex function without zeros on a star-shaped subset of a real topological
vector space has a continuous logarithm on this subset. -/
theorem exists_continuousOn_log_of_starConvex {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {A : Set V} {a₀ : V}
    (hA : StarConvex ℝ a₀ A) (ha₀ : a₀ ∈ A) {F : V → ℂ} (hF : ContinuousOn F A)
    (h0 : ∀ a ∈ A, F a ≠ 0) :
    ∃ ℓ : V → ℂ, ContinuousOn ℓ A ∧ ∀ a ∈ A, Complex.exp (ℓ a) = F a := by
  classical
  let c : unitInterval × A → V := fun p => (1 - (p.1 : ℝ)) • a₀ + (p.1 : ℝ) • (p.2 : V)
  have hc : Continuous c := by
    have h1 : Continuous fun p : unitInterval × A => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × A => (p.2 : V) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)
  have hcA : ∀ p, c p ∈ A := fun p =>
    hA p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  let G : unitInterval × A → ℂ := fun p => F (c p)
  have hG : Continuous G := hF.comp_continuous hc hcA
  have hG0 : ∀ p, G p ≠ 0 := fun p => h0 _ (hcA p)
  obtain ⟨U, hU, hexp, -⟩ := exists_continuous_log_homotopy hG hG0
    (u := fun _ => Complex.log (F a₀)) continuous_const (fun a => by
      rw [Complex.exp_log (h0 a₀ ha₀)]
      simp [G, c])
  refine ⟨fun v => if hv : v ∈ A then U (1, ⟨v, hv⟩) else 0, ?_, fun a ha => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hres : A.domRestrict (fun v => if hv : v ∈ A then U (1, ⟨v, hv⟩) else 0) =
        fun a : A => U (1, a) := by
      funext a
      simp [Set.domRestrict, a.2]
    rw [hres]
    exact hU.comp (continuous_const.prodMk continuous_id)
  · simp only [dif_pos ha]
    rw [hexp]
    simp [G, c]

/-- Two continuous functions on a preconnected set with the same exponential differ by a
constant: their differences between two points of the set are equal. -/
theorem log_sub_log_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) {ℓ₁ ℓ₂ : X → ℂ} (h₁ : ContinuousOn ℓ₁ A) (h₂ : ContinuousOn ℓ₂ A)
    (he : ∀ a ∈ A, Complex.exp (ℓ₁ a) = Complex.exp (ℓ₂ a)) {a b : X} (ha : a ∈ A)
    (hb : b ∈ A) : ℓ₁ b - ℓ₁ a = ℓ₂ b - ℓ₂ a := by
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range
  have hc : ContinuousOn (fun t => (ℓ₁ t - ℓ₂ t) / (2 * π * Complex.I)) A :=
    (h₁.sub h₂).div_const _
  have hm : MapsTo (fun t => (ℓ₁ t - ℓ₂ t) / (2 * π * Complex.I)) A
      (Set.range ((↑) : ℤ → ℂ)) := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he t ht)
    refine ⟨n, ?_⟩
    show (n : ℂ) = (ℓ₁ t - ℓ₂ t) / (2 * π * Complex.I)
    rw [hn]
    field_simp
    ring
  have h' := hA.constant_of_mapsTo hd hc hm ha hb
  field_simp at h'
  linear_combination -h'

/-- Let `ℓ` be continuous on a set `K`, and let `ψ` map a preconnected set `A` continuously into
`K`.  If `l` is continuous on `A` with the same exponential as `ℓ ∘ ψ`, then between two points
of `A` the function `ℓ ∘ ψ` changes as much as `l`. -/
theorem log_comp_sub_eq_of_isPreconnected {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} {ℓ : Y → ℂ} (hℓ : ContinuousOn ℓ K) {ψ : X → Y} {A : Set X}
    (hA : IsPreconnected A) (hψ : ContinuousOn ψ A) (hsub : MapsTo ψ A K) {l : X → ℂ}
    (hl : ContinuousOn l A) (he : ∀ a ∈ A, Complex.exp (l a) = Complex.exp (ℓ (ψ a)))
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) : ℓ (ψ b) - ℓ (ψ a) = l b - l a :=
  log_sub_log_eq_of_isPreconnected hA (hℓ.comp hψ hsub) hl (fun t ht => (he t ht).symm) ha hb

end Complex
