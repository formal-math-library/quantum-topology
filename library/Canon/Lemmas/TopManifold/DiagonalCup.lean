/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.CupI.Singular
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.TopologicalFour.LTwoSignature.NeighbourhoodRetraction
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Cup products with a class supported on a graph

Let `W` be a compact topological manifold, possibly with boundary, `f : M → W` a continuous map,
and `u` a relative cocycle modulo 2 of `M × W` which vanishes off the graph of `f`.  Near the
graph the maps `(x, z) ↦ f x` and `(x, z) ↦ z` are homotopic, so a class `y` of `W` can be moved
from one factor to the other: `f^* y × 1` and `1 × y` have the same product with `u`.  For the
inclusion of the interior of `W` this is the identity `(y × 1) ∪ u = (1 × y) ∪ u` for a class `u`
of the diagonal.

## Main results

* `TopManifold.exists_isOpen_homotopic_fst_snd`: the two projections are homotopic near the
  diagonal.
* `AlgebraicTopology.cochainCupI_zero_mem_relativeCoboundaries`: a cocycle which is a coboundary
  near the support of `u` has product zero with `u`.
* `TopManifold.cup_graph_mem_relativeCoboundaries`: the identity, for cochains;
  `TopManifold.cup_diagonal_mem_relativeCoboundaries`: the case of an inclusion.
-/

open Set Topology AlgebraicTopology ENNReal

universe u

namespace AlgebraicTopology

/-- Let `V` and `S` be open and cover `X`.  The cup product modulo 2 of a cocycle which becomes a
coboundary on `V` and of a relative cocycle of `(X, S)` is a relative coboundary of `(X, S)`. -/
theorem cochainCupI_zero_mem_relativeCoboundaries {X : Type u} [TopologicalSpace X]
    {V S : Set X} (hV : IsOpen V) (hS : IsOpen S) (hVS : V ∪ S = univ) {p q : ℕ} (N : ℕ)
    {a : singularCochain X (ZMod 2) (p + 1)} {u : singularCochain X (ZMod 2) q}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) (p + 1))
    (haV : singularCochainMap (ZMod 2) (ZMod 2) (p + 1) (subsetInclusion V) a ∈
      singularCoboundariesB (ZMod 2) V (ZMod 2) (p + 1))
    (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S q) :
    cochainCupI 0 (p + 1) q (N + 1) a u ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S (N + 1) := by
  obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1 haV
  have hres : singularCochainMap (ZMod 2) (ZMod 2) p (subsetInclusion V) (extendByZero V θ) = θ :=
    funext fun τ => extendByZero_singularSimplexMap θ τ
  -- the cocycle is changed by a coboundary into one which vanishes on `V`
  obtain ⟨b, hb⟩ : ∃ b, b = a - singularCoboundary (ZMod 2) X (ZMod 2) p (extendByZero V θ) :=
    ⟨_, rfl⟩
  have hbV : IsVanishingOn b V := by
    refine (isVanishingOn_iff_comp_singularSimplexMap _).2 (congrFun (?_ :
      singularCochainMap (ZMod 2) (ZMod 2) (p + 1) (subsetInclusion V) b = 0))
    rw [hb, map_sub, singularCochainMap_singularCoboundary, hres, hθ, sub_self]
  have hdb : singularCoboundary (ZMod 2) X (ZMod 2) (p + 1) b = 0 := by
    rw [hb, map_sub, mem_singularCocycles_iff.1 ha, singularCoboundary_sq_apply, sub_zero]
  have hdu : singularCoboundary (ZMod 2) X (ZMod 2) q u = 0 := hu.2
  have hbu : singularCoboundary (ZMod 2) X (ZMod 2) (N + 1)
      (cochainCupI 0 (p + 1) q (N + 1) b u) = 0 := by
    rw [singularCoboundary_cochainCupI_zero, hdb, hdu, map_zero, map_zero, LinearMap.zero_apply,
      add_zero]
  have hbuV := cochainCupI_mem_relativeCochains_left 0 q (N + 1)
    (mem_relativeCochains_iff_isVanishingOn.2 hbV) u
  have hbuS := cochainCupI_mem_relativeCochains_right 0 (p + 1) (N + 1) b hu.1
  -- small simplices
  obtain ⟨ζ, -, hζS, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ZMod 2) hV hS
    (cochainCupI 0 (p + 1) q (N + 1) b u) (mem_relativeCochains_iff_isVanishingOn.1 hbuV)
    (mem_relativeCochains_iff_isVanishingOn.1 hbuS) (by rw [hbu]; exact isVanishingOn_zero _ _)
  rw [hVS, isVanishingOn_univ_iff, sub_eq_zero] at hζ
  refine ⟨ζ + cochainCupI 0 p q N (extendByZero V θ) u, Submodule.add_mem _
    (mem_relativeCochains_iff_isVanishingOn.2 hζS)
    (cochainCupI_mem_relativeCochains_right 0 p N _ hu.1), ?_⟩
  rw [map_add, ← hζ, singularCoboundary_cochainCupI_zero, hdu, map_zero, add_zero, hb, map_sub,
    LinearMap.sub_apply, sub_add_cancel]

end AlgebraicTopology

namespace TopManifold

variable {n : ℕ} {W : Type} [TopologicalSpace W] [CompactSpace W]

/-- On a neighbourhood of the diagonal of a compact manifold the two projections are
homotopic. -/
theorem exists_isOpen_homotopic_fst_snd (hW : IsTopologicalManifold n W) :
    ∃ V : Set (W × W), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧
      (ContinuousMap.fst.restrict V).Homotopic (ContinuousMap.snd.restrict V) := by
  have := hW.1
  have := hW.2.1
  cases isEmpty_or_nonempty W with
  | inl h => exact ⟨univ, isOpen_univ, fun x => mem_univ _,
      ⟨⟨⟨fun p => p.2.1.1, by fun_prop⟩, fun _ => rfl, fun p => h.elim p.1.1⟩⟩⟩
  | inr h =>
    let _ : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
    obtain ⟨N, r, hN, hιN, hr, hrι⟩ := TopologicalFour.exists_isOpen_retraction hW
    have hι : Continuous (kuratowskiEmbedding W) := (kuratowskiEmbedding.isometry W).continuous
    -- the segment between two points of the image
    let g : (W × W) × unitInterval → lp (fun _ : ℕ => ℝ) ∞ := fun p =>
      (1 - (p.2 : ℝ)) • kuratowskiEmbedding W p.1.1 + (p.2 : ℝ) • kuratowskiEmbedding W p.1.2
    have hg : Continuous g := by fun_prop
    refine ⟨{p | ∀ t, g (p, t) ∈ N}, ?_, fun x t => ?_,
      ⟨⟨⟨fun p => r (g (p.2, p.1)), ?_⟩, fun p => ?_, fun p => ?_⟩⟩⟩
    · have h := isClosedMap_fst_of_compactSpace (X := W × W) (Y := unitInterval) _
        (hN.preimage hg).isClosed_compl
      convert h.isOpen_compl using 1
      ext p
      refine ⟨?_, fun hp t => not_not.1 fun hx => hp ⟨(p, t), hx, rfl⟩⟩
      rintro hp ⟨⟨_, t⟩, hx, rfl⟩
      exact hx (hp t)
    · have e : g ((x, x), t) = kuratowskiEmbedding W x := by
        simp only [g, ← add_smul, sub_add_cancel, one_smul]
      rw [e]
      exact hιN ⟨x, rfl⟩
    · exact hr.comp_continuous (by fun_prop) fun p => p.2.2 p.1
    · change r (g (p, 0)) = p.1.1
      simp [g, hrι]
    · change r (g (p, 1)) = p.1.2
      simp [g, hrι]

variable {M : Type} [TopologicalSpace M]

/-- **Cup products with a class supported on a graph.**  Let `W` be a compact manifold, `f` a
continuous map from `M` to `W`, and `u` a relative cocycle modulo 2 of `M × W` which vanishes off
the graph of `f`.  For a cocycle `y` of `W` the pull-backs of `y` along `(x, z) ↦ f x` and along
`(x, z) ↦ z` have the same product with `u`, up to a relative coboundary. -/
theorem cup_graph_mem_relativeCoboundaries (hW : IsTopologicalManifold n W) (f : C(M, W))
    {p q : ℕ} (N : ℕ) {y : singularCochain W (ZMod 2) (p + 1)}
    (hy : y ∈ singularCocyclesB (ZMod 2) W (ZMod 2) (p + 1))
    {u : singularCochain (M × W) (ZMod 2) q}
    (hu : u ∈ relativeCocycles (ZMod 2) (M × W) (ZMod 2) {x | f x.1 ≠ x.2} q) :
    cochainCupI 0 (p + 1) q (N + 1)
          (singularCochainMap (ZMod 2) (ZMod 2) (p + 1) (f.comp ContinuousMap.fst) y) u +
        cochainCupI 0 q (p + 1) (N + 1) u
          (singularCochainMap (ZMod 2) (ZMod 2) (p + 1) ContinuousMap.snd y) ∈
      relativeCoboundaries (ZMod 2) (M × W) (ZMod 2) {x | f x.1 ≠ x.2} (N + 1) := by
  have := hW.2.1
  have hS : IsOpen {x : M × W | f x.1 ≠ x.2} := isOpen_ne_fun (by fun_prop) continuous_snd
  obtain ⟨V, hV, hdiag, hVh⟩ := exists_isOpen_homotopic_fst_snd hW
  let e : C(M × W, W × W) := f.prodMap (ContinuousMap.id W)
  have hcover : e ⁻¹' V ∪ {x : M × W | f x.1 ≠ x.2} = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : f x.1 = x.2
    · exact Or.inl (show (f x.1, x.2) ∈ V from hx ▸ hdiag _)
    · exact Or.inr hx
  -- the two pull-backs of `y` differ by a coboundary near the graph
  let e' : C(↥(e ⁻¹' V), ↥V) := e.restrictPreimage V
  obtain ⟨H⟩ := hVh.comp (ContinuousMap.Homotopic.refl e')
  have hyV := singularCochainMap_sub_mem_singularCoboundaries (ZMod 2) (ZMod 2) (p + 1) H ⟨y, hy⟩
  have hy₁ : singularCochainMap (ZMod 2) (ZMod 2) (p + 1) (f.comp ContinuousMap.fst) y ∈
      singularCocyclesB (ZMod 2) (M × W) (ZMod 2) (p + 1) :=
    (singularCocycleMap (ZMod 2) (ZMod 2) (p + 1) (f.comp ContinuousMap.fst) ⟨y, hy⟩).2
  have hy₂ : singularCochainMap (ZMod 2) (ZMod 2) (p + 1) ContinuousMap.snd y ∈
      singularCocyclesB (ZMod 2) (M × W) (ZMod 2) (p + 1) :=
    (singularCocycleMap (ZMod 2) (ZMod 2) (p + 1) ContinuousMap.snd ⟨y, hy⟩).2
  have h₁ := cochainCupI_zero_mem_relativeCoboundaries (hV.preimage e.continuous) hS hcover N
    (Submodule.sub_mem _ hy₁ hy₂) hyV hu
  -- the product with `u` is commutative
  have h₂ := Submodule.mem_map_of_mem (f := singularCoboundary (ZMod 2) (M × W) (ZMod 2) N)
    (cochainCupI_mem_relativeCochains_right 1 (p + 1) N
      (singularCochainMap (ZMod 2) (ZMod 2) (p + 1) ContinuousMap.snd y) hu.1)
  rw [singularCoboundary_cochainCupI_succ, mem_singularCocycles_iff.1 hy₂,
    mem_singularCocycles_iff.1 hu.2, map_zero, map_zero, LinearMap.zero_apply, zero_add,
    zero_add] at h₂
  have h := Submodule.add_mem _ h₁ h₂
  rwa [map_sub, LinearMap.sub_apply, ← add_assoc, sub_add_cancel] at h

/-- **Cup products with a class of the diagonal.**  Let `M` be a subspace of the compact manifold
`W`, and `u` a relative cocycle modulo 2 of degree 4 of `M × W` which vanishes off the diagonal.
For a cocycle `y` of `W` of degree 2 the products `(y × 1) ∪ u` and `u ∪ (1 × y)` are equal up to
a relative coboundary. -/
theorem cup_diagonal_mem_relativeCoboundaries (hW : IsTopologicalManifold n W) {M : Set W}
    {y : singularCochain W (ZMod 2) 2} (hy : y ∈ singularCocyclesB (ZMod 2) W (ZMod 2) 2)
    {u : singularCochain (↥M × W) (ZMod 2) 4}
    (hu : u ∈ relativeCocycles (ZMod 2) (↥M × W) (ZMod 2) {x | (x.1 : W) ≠ x.2} 4) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 4
          (singularCochainMap (ZMod 2) (ZMod 2) 2 ContinuousMap.fst
            (singularCochainMap (ZMod 2) (ZMod 2) 2 ⟨Subtype.val, continuous_subtype_val⟩ y)) u +
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 2 u
          (singularCochainMap (ZMod 2) (ZMod 2) 2 ContinuousMap.snd y) ∈
      relativeCoboundaries (ZMod 2) (↥M × W) (ZMod 2) {x | (x.1 : W) ≠ x.2} 6 := by
  rw [← cochainCupI_zero_eq_cochainCup, ← cochainCupI_zero_eq_cochainCup]
  exact cup_graph_mem_relativeCoboundaries hW ⟨Subtype.val, continuous_subtype_val⟩ 5 hy hu

end TopManifold
