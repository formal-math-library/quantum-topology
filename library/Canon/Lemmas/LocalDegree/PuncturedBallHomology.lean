/-
From the homology of a ball modulo its centre to the homology of the punctured ball.
-/
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairExcision
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# From the homology of a ball modulo its centre to the homology of the punctured ball

Let `g` be a continuous map of a neighbourhood `W` of a point `p` of a real normed space `E` to `E`
which takes the value `q = g p` only at `p`.  If `g` and the translation `y ↦ y + (q - p)` induce
the same map of `H_{k+1}(W, W ∖ p)` to `H_{k+1}(E, E ∖ q)`, `k > 0`, then on a punctured ball around
`p` the maps `y ↦ g y - q` and `y ↦ y - p` to `E ∖ 0` induce the same map on `H_k`: the classes of
the punctured ball vanish in the ball, so they are boundaries of relative classes, and the
connecting map is natural.

## Main results

* `ComparisonTheorems.LocalDegree.homologyMap_restrictPair_eq_of_map_eq`,
  `ComparisonTheorems.LocalDegree.homologyMap_comp_restrictPair_eq`: the general fact on maps of pairs.
* `ComparisonTheorems.LocalDegree.homologyMap_sub_eq_of_map_eq`: the case of a punctured ball.
-/

open CategoryTheory Set Metric AlgebraicTopology

universe u v

namespace ComparisonTheorems.LocalDegree

variable (R : Type v) [CommRing R]

section Pair

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} {B : Set X}
  {B' : Set Y}

/-- Two maps of pairs `(X, B) → (Y, B')` that induce the same map on `H_{k+1}(X, B)` agree on the
classes of `H_k(B)` that vanish in `H_k(X)`, because these are boundaries of relative classes. -/
theorem homologyMap_restrictPair_eq_of_map_eq (hf : MapsTo f B B') (hg : MapsTo g B B') {k : ℕ}
    (h : relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf (k + 1) =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg (k + 1))
    {α : (singularChainComplexB R B).homology k}
    (hα : (inclusionHomologyMap R univ B (subset_univ B) k).hom α = 0) :
    (HomologicalComplex.homologyMap (singularChainMap R (restrictPair f hf)) k).hom α =
      (HomologicalComplex.homologyMap (singularChainMap R (restrictPair g hg)) k).hom α := by
  obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ _ k α).1 hα
  have h1 := congrArg (fun m => m.hom z) (relativeHomology.boundary_naturality R f (subset_univ B)
    (subset_univ B') (mapsTo_univ _ _) hf k)
  have h2 := congrArg (fun m => m.hom z) (relativeHomology.boundary_naturality R g (subset_univ B)
    (subset_univ B') (mapsTo_univ _ _) hg k)
  rw [h] at h1
  exact h1.trans h2.symm

/-- Two maps of pairs `(X, B) → (Y, B')` that induce the same map on `H_{k+1}(X, B)`, `k > 0`,
induce the same map on `H_k` after composition with a map to `B` that factors, in `X`, through a
contractible space. -/
theorem homologyMap_comp_restrictPair_eq (hf : MapsTo f B B') (hg : MapsTo g B B') {k : ℕ}
    (hk : k ≠ 0)
    (h : relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf (k + 1) =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg (k + 1))
    {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] [ContractibleSpace D] (c : C(S, B))
    (i : C(S, D)) (j : C(D, X)) (hij : ∀ s, j (i s) = c s) :
    HomologicalComplex.homologyMap (singularChainMap R ((restrictPair f hf).comp c)) k =
      HomologicalComplex.homologyMap (singularChainMap R ((restrictPair g hg).comp c)) k := by
  have hD : Limits.IsZero ((singularChainComplexB R D).homology k) :=
    isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat.{max u v} R)
      (ModuleCat.of R (ULift.{u} R)) hk D
  let j' : C(D, (univ : Set X)) := ⟨fun d => ⟨j d, mem_univ _⟩, j.continuous.subtype_mk _⟩
  have e : singularChainMap R c ≫ inclusionChainMap R univ B (subset_univ B) =
      singularChainMap R i ≫ singularChainMap R j' := by
    unfold inclusionChainMap
    rw [← singularChainMap_comp, ← singularChainMap_comp]
    exact congrArg (fun m => singularChainMap R m)
      (ContinuousMap.ext fun s => Subtype.ext (hij s).symm)
  have e' : HomologicalComplex.homologyMap (singularChainMap R c) k ≫
      inclusionHomologyMap R univ B (subset_univ B) k = 0 := by
    unfold inclusionHomologyMap
    rw [← HomologicalComplex.homologyMap_comp, e, HomologicalComplex.homologyMap_comp,
      hD.eq_of_tgt (HomologicalComplex.homologyMap (singularChainMap R i) k) 0, Limits.zero_comp]
  rw [singularChainMap_comp, singularChainMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  exact ModuleCat.hom_ext (LinearMap.ext fun α =>
    homologyMap_restrictPair_eq_of_map_eq R hf hg h (congrArg (fun m => m.hom α) e'))

end Pair

section Ball

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `g : W → E` take a value `q` at no point but `p` and induce the same map as the translation
`t : y ↦ y + (q - p)` of `H_{k+1}(W, W ∖ p)` to `H_{k+1}(E, E ∖ q)`, `k > 0`.  Then on every
punctured ball in `W` around `p` the maps `y ↦ g y - q` and `y ↦ y - p` to `E ∖ 0` induce the same
map on `H_k`. -/
theorem homologyMap_sub_eq_of_map_eq {W : Set E} {p : W} {q : E} {g t : C(W, E)}
    (hg : MapsTo g {p}ᶜ {q}ᶜ) (ht : MapsTo t {p}ᶜ {q}ᶜ) (htp : ∀ y, t y = y + (q - p)) {k : ℕ}
    (hk : k ≠ 0)
    (h : relativeHomology.map R g (subset_univ {p}ᶜ) (subset_univ {q}ᶜ) (mapsTo_univ _ _) hg
        (k + 1) =
      relativeHomology.map R t (subset_univ {p}ᶜ) (subset_univ {q}ᶜ) (mapsTo_univ _ _) ht (k + 1))
    {ε : ℝ} (hε : 0 < ε) (hW : ball (p : E) ε ⊆ W)
    {φ ψ : C({y : E // y ∈ ball (p : E) ε \ {(p : E)}}, {z : E // z ≠ 0})}
    (hφ : ∀ y, (φ y : E) = g ⟨y, hW y.2.1⟩ - q) (hψ : ∀ y, (ψ y : E) = y - p) :
    HomologicalComplex.homologyMap (singularChainMap R φ) k =
      HomologicalComplex.homologyMap (singularChainMap R ψ) k := by
  have hB : ContractibleSpace (ball (p : E) ε) :=
    (convex_ball (p : E) ε).contractibleSpace ⟨p, mem_ball_self hε⟩
  let c : C({y : E // y ∈ ball (p : E) ε \ {(p : E)}}, ({p}ᶜ : Set W)) :=
    ⟨fun y => ⟨⟨y, hW y.2.1⟩, fun e => y.2.2 (congrArg Subtype.val e)⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let s : C(({q}ᶜ : Set E), {z : E // z ≠ 0}) :=
    ⟨fun z => ⟨z - q, sub_ne_zero.2 z.2⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have key := homologyMap_comp_restrictPair_eq R hg ht hk h c
    (D := ball (p : E) ε) ⟨fun y => ⟨y, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    ⟨fun y => ⟨y, hW y.2⟩, continuous_subtype_val.subtype_mk _⟩ fun _ => rfl
  have eφ : φ = s.comp ((restrictPair g hg).comp c) :=
    ContinuousMap.ext fun y => Subtype.ext (hφ y)
  have eψ : ψ = s.comp ((restrictPair t ht).comp c) := by
    refine ContinuousMap.ext fun y => Subtype.ext ((hψ y).trans ?_)
    change (y : E) - p = t ⟨y, hW y.2.1⟩ - q
    rw [htp, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
  rw [eφ, eψ, singularChainMap_comp R _ s, singularChainMap_comp R _ s,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, key]

end Ball

end ComparisonTheorems.LocalDegree
