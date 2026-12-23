/-
Families of functions on the model curves normalised by their values at test points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.CoverFamily
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Normalised families of functions on the model curves

In a normalised family the values at test points of the core are coordinates on the functions
with simple poles at the moved points, and the member at a parameter is the function with the
prescribed values.

## Main definitions

* `CoverDiscs.IsNormalisedFamily`
* `CoverDiscs.regularSet`: parameters and coordinates of core points off the poles.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- For the parameters in `O` the values at the points `y` are coordinates on the functions with at
most simple poles at the points `pole p q.2`, and `G q` is the one with the values `c q.2`; it is
the cover of the model curve for `q.2 = 0`, and the poles and values separate the directions in
`V` at the origin. -/
structure IsNormalisedFamily {τ : Type} (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ)
    (pole : P → V → C.carrier) (y : τ → F.core) (c : V → τ → ℂ)
    (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (O : Set (Param F.crit C.nodes n × V)) : Prop where
  isOpen : IsOpen O
  zero_mem : (0 : Param F.crit C.nodes n × V) ∈ O
  norm_lt : ∀ q ∈ O, ‖q.1‖ < 1 / 8
  /-- The poles start at `P`, stay apart, off all discs, and move holomorphically. -/
  pole_zero : ∀ p, pole p 0 = p
  pole_injective : ∀ q ∈ O, Injective fun p => pole p q.2
  pole_notMem : ∀ q ∈ O, ∀ p s, pole p q.2 ∉ (F.coord s).symm '' closedBall 0 2
  mdifferentiableAt_pole : ∀ q ∈ O, ∀ p, MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ) (pole p) q.2
  /-- No pole reaches a test point. -/
  pole_ne : ∀ q ∈ O, ∀ p i, pole p q.2 ≠ y i
  differentiableAt_values : ∀ q ∈ O, ∀ i, DifferentiableAt ℂ (fun v => c v i) q.2
  mem_polar : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) (hp : ∀ p, pole p q.2 ∈ F.core),
    G q hq ∈ polarFunctions (F.node q.1 hq)
      fun p => F.ofCore q.1 hq ⟨pole p q.2, hp p⟩
  apply_testPoint : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) i,
    G q hq (F.ofCore q.1 hq (y i)) = c q.2 i
  /-- The values at the test points are coordinates on the functions. -/
  bijective : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) (hp : ∀ p, pole p q.2 ∈ F.core),
    Bijective fun (Φ : polarFunctions (F.node q.1 hq)
      fun p => F.ofCore q.1 hq ⟨pole p q.2, hp p⟩) i =>
        (Φ : F.Carrier q.1 hq → ℂ) (F.ofCore q.1 hq (y i))
  apply_zero : ∀ w, (w, (0 : V)) ∈ O → ∀ hw, G (w, 0) hw = F.coverFun f r w hw
  separate : ∀ v, (∀ p : P, fderiv ℂ (fun v => chartAt ℂ (p : C.carrier) (pole p v)) 0 v = 0) →
    (∀ i, fderiv ℂ (fun v => c v i) 0 v = 0) → v = 0

/-- A point off the closed discs of radius `2` is in the core. -/
theorem mem_core_of_notMem {x : C.carrier}
    (h : ∀ s, x ∉ (F.coord s).symm '' closedBall 0 2) : x ∈ F.core := by
  by_contra hx
  obtain ⟨s, z, hz, he⟩ := mem_iUnion.1 (not_not.1 hx)
  exact h (.inl s) ⟨z, closedBall_subset_closedBall one_le_two hz, he⟩

/-- The parameters in `O` and the coordinates, in the chart at `x`, of the points of the core
that are no poles. -/
def regularSet {P : Finset C.carrier} (pole : P → V → C.carrier)
    (O : Set (Param F.crit C.nodes n × V)) (x : C.carrier) :
    Set ((Param F.crit C.nodes n × V) × ℂ) :=
  {a | a.1 ∈ O ∧ a.2 ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm a.2 ∈ F.core ∧
    ∀ p, pole p a.1.2 ≠ (chartAt ℂ x).symm a.2}

variable {F} {τ : Type} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
  {pole : P → V → C.carrier} {y : τ → F.core} {c : V → τ → ℂ}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} (N : F.IsNormalisedFamily f P r pole y c G O)

include N

/-- The poles are in the core. -/
theorem IsNormalisedFamily.pole_mem_core {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (p : P) :
    pole p q.2 ∈ F.core :=
  F.mem_core_of_notMem (N.pole_notMem q hq p)

/-- The regular parameters and coordinates form an open set. -/
theorem IsNormalisedFamily.isOpen_regularSet (x : C.carrier) :
    IsOpen (F.regularSet pole O x) := by
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  obtain ⟨hO, ht, hc, hne⟩ := ha
  have hs : ContinuousAt (fun b : (Param F.crit C.nodes n × V) × ℂ =>
      (chartAt ℂ x).symm b.2) a :=
    ((chartAt ℂ x).continuousAt_symm ht).comp continuousAt_snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (N.isOpen.mem_nhds hO),
    continuousAt_snd.preimage_mem_nhds ((chartAt ℂ x).open_target.mem_nhds ht),
    hs.preimage_mem_nhds (F.core.2.mem_nhds hc),
    eventually_all.2 fun p => ((N.mdifferentiableAt_pole _ hO p).continuousAt.comp
      (f := fun b : (Param F.crit C.nodes n × V) × ℂ => b.1.2) (by fun_prop)).prodMk hs
        |>.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds (hne p))]
    with b h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- A function with simple poles at the moved points is determined by its values at the test
points. -/
theorem IsNormalisedFamily.eq_of_testPoint {q : Param F.crit C.nodes n × V} (hq : q ∈ O)
    (hw : ‖q.1‖ < 1 / 8) {Φ : F.Carrier q.1 hw → ℂ}
    (hΦ : Φ ∈ polarFunctions (F.node q.1 hw)
      fun p => F.ofCore q.1 hw ⟨pole p q.2, N.pole_mem_core hq p⟩)
    (hv : ∀ i, Φ (F.ofCore q.1 hw (y i)) = c q.2 i) : G q hw = Φ :=
  congrArg Subtype.val ((N.bijective q hq hw fun p => N.pole_mem_core hq p).1
    (a₁ := ⟨_, N.mem_polar q hq hw fun p => N.pole_mem_core hq p⟩) (a₂ := ⟨Φ, hΦ⟩)
    (funext fun i => (N.apply_testPoint q hq hw i).trans (hv i).symm))

/-- The functions with simple poles at the moved points form a space of dimension the number of
test points. -/
theorem IsNormalisedFamily.finrank_polarFunctions [Fintype τ]
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (hw : ‖q.1‖ < 1 / 8) :
    Module.finrank ℂ (polarFunctions (F.node q.1 hw)
      fun p => F.ofCore q.1 hw ⟨pole p q.2, N.pole_mem_core hq p⟩) = Fintype.card τ :=
  ((LinearEquiv.ofBijective ((LinearMap.funLeft ℂ ℂ fun i => F.ofCore q.1 hw (y i)).comp
    (Submodule.subtype _)) (N.bijective q hq hw fun p => N.pole_mem_core hq p)).finrank_eq).trans
      (Module.finrank_fintype_fun_eq_card ℂ)

end StableMappingClass.Moduli.CoverDiscs
