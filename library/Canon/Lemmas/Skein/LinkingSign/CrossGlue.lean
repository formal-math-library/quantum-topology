/-
The implant of a model cocycle in the box of a crossing of an oriented three-manifold.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.Skein.Bridge.Ribbon
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Kauffman.SlideStandard

/-!
# The implant of a model cocycle in a coordinate ball

Let `φ` be an oriented coordinate ball of a three-manifold `M`.  The three links of a skein
triple at `φ` agree off the image of the box `Skein.KauffmanSphere.crossBox` of half-side `5/2`,
and so do the cores of their bands; inside the image of the open cube of half-side `3` the cores
are the images of the cores of the standard pictures.  This file replaces, in a cocycle with
values `±1` on the paths of `M` which avoid a closed set `S`, the part inside the cube by a model
cocycle on the paths of the cube which avoid a model set `K`: the result is a cocycle on the
paths which avoid any set `S'` that is `S` off the image of the box and the image of `K` inside
the cube.  The two cocycles need only have the same values on a family of loops in the region
between the box and the cube, provided that every cocycle of that region which is trivial on
these loops is a coboundary.

## Main results

* `Skein.IsOrientedBall.exists_isCocycleOn_implant`: the implant of a model cocycle.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

open KauffmanSphere VanKampen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The open cube of half-side `3` of `ℝ³`, the interior of the standard ball, is open. -/
theorem isOpen_setOf_forall_abs_lt_three : IsOpen {q : E3 | ∀ k, |q k| < 3} := by
  have h : {q : E3 | ∀ k, |q k| < 3} = ⋂ k, {q : E3 | |q k| < 3} := by
    ext q
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-- **The implant of a model cocycle in a coordinate ball.**  Let `φ` be an oriented coordinate
ball of a Hausdorff three-manifold `M`, `S` a closed subset of `M`, `K` a closed subset of `ℝ³`
and `S'` a subset of `M` which agrees with `S` off the image of the box of half-side `5/2` and
which is the image of `K` inside the image of the open cube of half-side `3`.  Let `Φ` be a
cocycle with values `±1` on the paths of `M` which avoid `S` and the image of the box, and `μ`
one on the paths of the open cube which avoid `K`.  Let `m d` be loops in the open cube on which
`Φ`, through `φ`, and `μ` take the same value, and suppose that every cocycle on the paths of
the cube off the box and `K` which is trivial on the loops `m d` is a coboundary `p ↦ u a * u b`.
Then there are a cocycle `Ψ` on the paths of `M` which avoid `S'` and a function `u` such that
`Ψ` agrees with `Φ` on the paths which avoid `S` and the image of the box, and takes the value
`u a * μ p * u b` on the image of every path `p` from `a` to `b` of the open cube which avoids
`K`; on the image of a loop it takes the value of `μ`. -/
theorem IsOrientedBall.exists_isCocycleOn_implant [T2Space M] {o : Manifold.Orientation I M}
    {φ : E3 → M} (hφ : IsOrientedBall o φ) {K : Set E3} {S S' : Set M} (hK : IsClosed K)
    (hS : IsClosed S) (hS' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ S' ↔ q ∈ K))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ S ↔ x ∈ S'))
    {Φ : ∀ a b : M, Path a b → ℤˣ} (hΦ : IsCocycleOn (S ∪ φ '' crossBox)ᶜ Φ)
    {μ : ∀ a b : E3, Path a b → ℤˣ} (hμ : IsCocycleOn ({q : E3 | ∀ k, |q k| < 3} \ K) μ)
    {ι : Type*} {x : ι → E3} (m : ∀ d, Path (x d) (x d)) (hmO : ∀ d t k, |m d t k| < 3)
    (hgen : ∀ Θ : ∀ a b : E3, Path a b → ℤˣ,
      IsCocycleOn (({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K) Θ → (∀ d, Θ _ _ (m d) = 1) →
      ∃ u : E3 → ℤˣ, ∀ {a b : E3} (p : Path a b),
        (∀ t, p t ∈ ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K) → Θ _ _ p = u a * u b)
    (hm : ∀ d, Φ _ _ ((m d).map hφ.1.continuous) = μ _ _ (m d)) :
    ∃ (Ψ : ∀ a b : M, Path a b → ℤˣ) (u : E3 → ℤˣ), IsCocycleOn S'ᶜ Ψ ∧
      (∀ {a b : M} (p : Path a b), (∀ t, p t ∈ (S ∪ φ '' crossBox)ᶜ) → Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K) →
        Ψ _ _ (p.map hφ.1.continuous) = u a * μ _ _ p * u b) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K) →
        Ψ _ _ (p.map hφ.1.continuous) = μ _ _ p := by
  -- an injective chart with the same values on the standard ball
  obtain ⟨φ', hφ', hinj, heq⟩ := hφ.exists_injective
  have hemb : IsOpenEmbedding φ' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hφ'.1.continuous hinj
      (isLocalDiffeomorph_of_preserves hφ'.1 hφ'.2.1).isOpenMap
  have hOball : {q : E3 | ∀ k, |q k| < 3} ⊆ standardBall := fun q hq k => (hq k).le
  have hBO : crossBox ⊆ {q : E3 | ∀ k, |q k| < 3} := fun q hq k =>
    (hq k).trans_lt (by norm_num)
  have himg : φ' '' crossBox = φ '' crossBox :=
    image_congr fun q hq => heq q (crossBox_subset_standardBall hq)
  have hB : IsClosed (φ' '' crossBox) :=
    (Bridge.isCompact_crossBox.image hφ'.1.continuous).isClosed
  have hpath : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3}) →
      ∀ Θ : ∀ a b : M, Path a b → ℤˣ,
        Θ _ _ (p.map hemb.continuous) = Θ _ _ (p.map hφ.1.continuous) := fun p hp Θ =>
    congr_of_forall_eq Θ _ _ fun t => heq _ (hOball (hp t))
  obtain ⟨Ψ, u, hΨ, hΨU, hΨV, hΨl⟩ := exists_isCocycleOn_implant_of_loops hemb
    isOpen_setOf_forall_abs_lt_three hBO hK hS hB
    (fun q hq => by rw [heq q (hOball hq)]; exact hS' q hq)
    (fun x hx => hout x (himg ▸ hx)) (himg.symm ▸ hΦ) hμ m hgen
    (fun d => (hpath (m d) (fun t k => hmO d t k) Φ).trans (hm d))
  refine ⟨Ψ, u, hΨ, fun p hp => hΨU p (himg.symm ▸ hp), fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hpath p (fun t => (hp t).1) Ψ, hΨV p hp]
  · rw [← hpath p (fun t => (hp t).1) Ψ, hΨl p hp]

end Skein
