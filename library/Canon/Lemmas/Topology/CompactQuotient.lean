/-
Quotients of compact Hausdorff spaces by closed equivalence relations.
-/
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Quotients of compact Hausdorff spaces

* `Topology.IsQuotientMap.isClosedMap_of_isClosed_ker`: a quotient map out of a compact space
  whose kernel relation is a closed subset of the square is a closed map.
* `Topology.IsQuotientMap.t2Space_of_isClosed_ker`: its target is then Hausdorff, if the source is.
* `Topology.IsQuotientMap.of_compact_t2`: continuous surjections from compact to Hausdorff spaces
  are quotient maps.
* `Topology.IsQuotientMap.homeomorphOfKerEq`: two quotient maps with the same fibres have
  homeomorphic targets.
-/

open Set Topology

namespace Topology.IsQuotientMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A quotient map out of a compact space whose kernel relation `{(x, x') | π x = π x'}` is closed
in the square is a closed map. -/
theorem isClosedMap_of_isClosed_ker [CompactSpace X] {π : X → Y} (hπ : IsQuotientMap π)
    (hker : IsClosed {p : X × X | π p.1 = π p.2}) : IsClosedMap π := by
  intro A hA
  rw [← hπ.isClosed_preimage]
  have h : π ⁻¹' (π '' A) = Prod.snd '' ({p : X × X | π p.1 = π p.2} ∩ Prod.fst ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      exact ⟨(a, x), ⟨hax, ha⟩, rfl⟩
    · rintro ⟨⟨a, x'⟩, ⟨hax, ha⟩, rfl⟩
      exact ⟨a, ha, hax⟩
  rw [h]
  exact isClosedMap_snd_of_compactSpace _ (hker.inter (hA.preimage continuous_fst))

/-- The target of a quotient map out of a compact Hausdorff space whose kernel relation
`{(x, x') | π x = π x'}` is closed in the square is a Hausdorff space. -/
theorem t2Space_of_isClosed_ker [CompactSpace X] [T2Space X] {π : X → Y} (hπ : IsQuotientMap π)
    (hker : IsClosed {p : X × X | π p.1 = π p.2}) : T2Space Y := by
  have hcl : IsClosedMap π := hπ.isClosedMap_of_isClosed_ker hker
  refine ⟨fun y y' hyy' => ?_⟩
  obtain ⟨x, rfl⟩ := hπ.surjective y
  obtain ⟨x', rfl⟩ := hπ.surjective y'
  have hF : IsClosed (π ⁻¹' {π x}) := by
    have : IsClosed ({π x} : Set Y) := by
      simpa using hcl _ (isClosed_singleton (x := x))
    exact this.preimage hπ.continuous
  have hF' : IsClosed (π ⁻¹' {π x'}) := by
    have : IsClosed ({π x'} : Set Y) := by
      simpa using hcl _ (isClosed_singleton (x := x'))
    exact this.preimage hπ.continuous
  have hdisj : Disjoint (π ⁻¹' {π x}) (π ⁻¹' {π x'}) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    exact hyy' (hw.symm.trans hw')
  obtain ⟨U, U', hU, hU', hFU, hFU', hUU'⟩ := normal_separation hF hF' hdisj
  refine ⟨(π '' Uᶜ)ᶜ, (π '' U'ᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
    (hcl _ hU'.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨w, hw, hwx⟩
    exact hw (hFU hwx)
  · rintro ⟨w, hw, hwx⟩
    exact hw (hFU' hwx)
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨w, rfl⟩ := hπ.surjective z
    have hwU : w ∈ U := by
      by_contra h
      exact hz ⟨w, h, rfl⟩
    have hwU' : w ∈ U' := by
      by_contra h
      exact hz' ⟨w, h, rfl⟩
    exact Set.disjoint_left.1 hUU' hwU hwU'

/-- A continuous surjection from a compact space onto a Hausdorff space is a quotient map. -/
theorem of_compact_t2 [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : IsQuotientMap f :=
  hf.isClosedMap.isQuotientMap hf hs

variable {Z : Type*} [TopologicalSpace Z]

/-- Two quotient maps out of the same space with the same fibres have homeomorphic targets. -/
noncomputable def homeomorphOfKerEq {f : X → Y} {g : X → Z} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x x', f x = f x' ↔ g x = g x') : Y ≃ₜ Z where
  toFun y := g (Function.surjInv hf.surjective y)
  invFun z := f (Function.surjInv hg.surjective z)
  left_inv y := by
    have h1 : g (Function.surjInv hg.surjective (g (Function.surjInv hf.surjective y))) =
        g (Function.surjInv hf.surjective y) := Function.surjInv_eq hg.surjective _
    exact ((h _ _).2 h1).trans (Function.surjInv_eq hf.surjective y)
  right_inv z := by
    have h1 : f (Function.surjInv hf.surjective (f (Function.surjInv hg.surjective z))) =
        f (Function.surjInv hg.surjective z) := Function.surjInv_eq hf.surjective _
    exact ((h _ _).1 h1).trans (Function.surjInv_eq hg.surjective z)
  continuous_toFun := by
    rw [hf.continuous_iff]
    have : (fun y => g (Function.surjInv hf.surjective y)) ∘ f = g := by
      funext x
      exact (h _ _).1 (Function.surjInv_eq hf.surjective (f x))
    rw [this]
    exact hg.continuous
  continuous_invFun := by
    rw [hg.continuous_iff]
    have : (fun z => f (Function.surjInv hg.surjective z)) ∘ g = f := by
      funext x
      exact (h _ _).2 (Function.surjInv_eq hg.surjective (g x))
    rw [this]
    exact hf.continuous

/-- The homeomorphism `homeomorphOfKerEq` sends `f x` to `g x`. -/
theorem homeomorphOfKerEq_apply {f : X → Y} {g : X → Z} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x x', f x = f x' ↔ g x = g x') (x : X) :
    homeomorphOfKerEq hf hg h (f x) = g x :=
  (h _ _).1 (Function.surjInv_eq hf.surjective (f x))

end Topology.IsQuotientMap
