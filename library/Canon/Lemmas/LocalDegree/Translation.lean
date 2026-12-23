/-
Translations of a real normed space on its local homology.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Mathlib.Analysis.Convex.Contractible

/-!
# Translations and local homology

In a real normed space `E` the translation by `z` carries the pair `(E, E ∖ {0})` to the pair
`(E, E ∖ {z})`, so it induces a map `H_i(E | 0; R) → H_i(E | z; R)` of local homology.  The images
of one class under these maps form a locally consistent family.

## Main definitions

* `ComparisonTheorems.LocalDegree.translationMap R z i`: the map `H_i(E | 0; R) → H_i(E | z; R)` induced
  by the translation by `z`.

## Main results

* `ComparisonTheorems.LocalDegree.map_eq_of_contractible`: the maps of pairs of a family with
  contractible parameter space induce the same map of relative homology.
* `ComparisonTheorems.LocalDegree.bijective_translationMap`: translations act bijectively.
* `ComparisonTheorems.LocalDegree.span_translationMap_eq_top`,
  `ComparisonTheorems.LocalDegree.isLocallyConsistent_translationMap`: the translates of a generator are
  generators, and the translates of a class form a locally consistent family.
-/

open AlgebraicTopology CategoryTheory Metric Set

universe u v

namespace ComparisonTheorems.LocalDegree

variable (R : Type v) [CommRing R]

section Family

variable {X Y I : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace I]
  [ContractibleSpace I]

/-- **Homotopy invariance.**  Let `H` be a family of maps `X → Y` which depends continuously on a
parameter in a contractible space `I`.  If all its members carry `B` into `B'`, they induce the same
map of the relative homology of `(X, B)` to that of `(Y, B')`. -/
theorem map_eq_of_contractible {B : Set X} {B' : Set Y} (H : C(X × I, Y))
    (hH : ∀ t, MapsTo (fun x => H (x, t)) B B') (f g : C(X, Y)) {s t : I}
    (hf : ∀ x, f x = H (x, s)) (hg : ∀ x, g x = H (x, t)) (hfB : MapsTo f B B')
    (hgB : MapsTo g B B') (n : ℕ) :
    relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hfB n =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hgB n := by
  let P : Set (X × I) := B ×ˢ univ
  let c (r : I) : C(X, X × I) := ⟨fun x => (x, r), continuous_id.prodMk continuous_const⟩
  have hc (r : I) : MapsTo (c r) B P := fun x hx => ⟨hx, mem_univ _⟩
  have hfst : MapsTo (ContinuousMap.fst : C(X × I, X)) P B := fun _ hp => hp.1
  have hHP : MapsTo H P B' := fun p hp => hH p.2 hp.1
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit I
  -- the projection of the cylinder is an isomorphism, with the slices as sections
  have hiso : IsIso (relativeHomology.map R (ContinuousMap.fst : C(X × I, X)) (subset_univ P)
      (subset_univ B) (mapsTo_univ _ _) hfst n) := by
    refine relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _ ?_ ?_ n
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        (((Homeomorph.Set.univ (X × I)).toHomotopyEquiv.trans
          (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
            (Homeomorph.prodPUnit X).toHomotopyEquiv)).trans
          (Homeomorph.Set.univ X).symm.toHomotopyEquiv) fun _ => rfl
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        ((((Homeomorph.Set.prod B (univ : Set I)).toHomotopyEquiv).trans
          ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
            ((Homeomorph.Set.univ I).toHomotopyEquiv.trans e))).trans
          (Homeomorph.prodPUnit B).toHomotopyEquiv) fun _ => rfl
  have hsec (r : I) :
      relativeHomology.map R (c r) (subset_univ B) (subset_univ P) (mapsTo_univ _ _) (hc r) n ≫
        relativeHomology.map R ContinuousMap.fst (subset_univ P) (subset_univ B)
          (mapsTo_univ _ _) hfst n = 𝟙 _ := by
    rw [← relativeHomology.map_comp]
    exact (relativeHomology.map_congr R (g := ContinuousMap.id X) rfl _ _ _ _ _ _ n).trans
      (relativeHomology.map_id R _ (mapsTo_id _) (mapsTo_id _) n)
  have key (k : C(X, Y)) (hk : MapsTo k B B') (r : I) (hr : ∀ x, k x = H (x, r)) :
      relativeHomology.map R k (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hk n =
        relativeHomology.map R (c r) (subset_univ B) (subset_univ P) (mapsTo_univ _ _) (hc r) n ≫
          relativeHomology.map R H (subset_univ P) (subset_univ B') (mapsTo_univ _ _) hHP n := by
    rw [← relativeHomology.map_comp]
    exact relativeHomology.map_congr R (ContinuousMap.ext hr) _ _ _ _ _ _ n
  rw [key f hfB s hf, key g hgB t hg, (cancel_mono (relativeHomology.map R ContinuousMap.fst
    (subset_univ P) (subset_univ B) (mapsTo_univ _ _) hfst n)).1 ((hsec s).trans (hsec t).symm)]

end Family

variable {E : Type u} [NormedAddCommGroup E]

/-- The map `H_i(E | 0; R) → H_i(E | z; R)` of local homology induced by the translation by `z`,
which carries the pair `(E, E ∖ {0})` to the pair `(E, E ∖ {z})`. -/
noncomputable def translationMap (z : E) (i : ℕ) :
    homologyAlong R ({0} : Set E) i ⟶ homologyAlong R ({z} : Set E) i :=
  relativeHomology.map R (⟨fun y => y + z, continuous_id.add continuous_const⟩ : C(E, E))
    (subset_univ {0}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) (fun _ hy h => hy (add_eq_right.1 h)) i

variable [NormedSpace ℝ E]

/-- A class of `H_i(E | K; R)` for a convex set `K` that contains the origin restricts at the points
of `K` to the translates of its restriction at the origin. -/
theorem translationMap_restrict {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) {z : E}
    (hz : z ∈ K) (i : ℕ) (ζ : homologyAlong R K i) :
    (translationMap R z i).hom ((homologyAlong.restrict R (singleton_subset_iff.2 h0) i).hom ζ) =
      (homologyAlong.restrict R (singleton_subset_iff.2 hz) i).hom ζ := by
  have : ContractibleSpace (segment ℝ 0 z) :=
    (convex_segment 0 z).contractibleSpace ⟨0, left_mem_segment ℝ 0 z⟩
  -- the translations by the points of the segment from the origin to `z`
  have hH (t : segment ℝ 0 z) : MapsTo (fun y => y + (t : E)) Kᶜ {z}ᶜ := by
    intro y hy h
    obtain ⟨a, b, ha, hb, hab, hbt⟩ := t.2
    have hyz : a • z + b • (0 : E) = y := by
      rw [eq_sub_of_add_eq (show y + (t : E) = z from h), ← hbt, smul_zero, smul_zero, zero_add,
        add_zero, eq_sub_iff_add_eq, ← add_smul, hab, one_smul]
    exact hy (hyz ▸ hK hz h0 ha hb hab)
  have h1 := map_eq_of_contractible R (B := Kᶜ) (B' := {z}ᶜ)
    (⟨fun p => p.1 + (p.2 : E), by fun_prop⟩ : C(E × segment ℝ 0 z, E)) hH (ContinuousMap.id E)
    ⟨fun y => y + z, continuous_id.add continuous_const⟩ (s := ⟨0, left_mem_segment ℝ 0 z⟩)
    (t := ⟨z, right_mem_segment ℝ 0 z⟩) (fun x => (add_zero x).symm) (fun _ => rfl)
    (fun y hy h => hy ((show y = z from h) ▸ hz))
    (fun y hy h => hy ((show y = 0 from add_eq_right.1 h) ▸ h0)) i
  have h2 := relativeHomology.map_comp R (ContinuousMap.id E)
    (⟨fun y => y + z, continuous_id.add continuous_const⟩ : C(E, E)) (subset_univ Kᶜ)
    (subset_univ {0}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _)
    (fun y hy h => hy ((show y = 0 from h) ▸ h0)) (mapsTo_univ _ _)
    (fun _ hy h => hy (add_eq_right.1 h)) i
  exact (congrArg (fun φ => φ.hom ζ) (h1.trans h2)).symm

/-- Translations act on local homology by bijections. -/
theorem bijective_translationMap (z : E) (i : ℕ) :
    Function.Bijective (translationMap R z i).hom := by
  have h0 : (0 : E) ∈ closedBall (0 : E) ‖z‖ := mem_closedBall_self (norm_nonneg z)
  have hz : z ∈ closedBall (0 : E) ‖z‖ := mem_closedBall_zero_iff.2 le_rfl
  have i0 := homologyAlong.isIso_restrict_closedBall_singleton R 0 h0 i
  have iz := homologyAlong.isIso_restrict_closedBall_singleton R 0 hz i
  have h : (translationMap R z i).hom ∘
      (homologyAlong.restrict R (singleton_subset_iff.2 h0) i).hom =
        (homologyAlong.restrict R (singleton_subset_iff.2 hz) i).hom :=
    funext (translationMap_restrict R (convex_closedBall 0 _) h0 hz i)
  exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso _)).1
    (h ▸ ConcreteCategory.bijective_of_isIso _)

/-- The translates of a generator are generators. -/
theorem span_translationMap_eq_top (z : E) (i : ℕ) {μ : homologyAlong R ({0} : Set E) i}
    (hμ : Submodule.span R {μ} = ⊤) : Submodule.span R {(translationMap R z i).hom μ} = ⊤ := by
  rw [← image_singleton, ← Submodule.map_span, hμ, Submodule.map_top, LinearMap.range_eq_top]
  exact (bijective_translationMap R z i).2

/-- The translates of a class of `H_i(E | 0; R)` form a locally consistent family. -/
theorem isLocallyConsistent_translationMap (i : ℕ) (μ : homologyAlong R ({0} : Set E) i) :
    IsLocallyConsistent R i fun z : E => (translationMap R z i).hom μ := by
  intro x
  have h0 : (0 : E) ∈ closedBall (0 : E) (‖x‖ + 1) := mem_closedBall_self (by positivity)
  have i0 := homologyAlong.isIso_restrict_closedBall_singleton R 0 h0 i
  obtain ⟨ζ, hζ⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyAlong.restrict R (singleton_subset_iff.2 h0) i)).2 μ
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball, mem_ball_zero_iff.2 (lt_add_one _),
    (homologyAlong.restrict R ball_subset_closedBall i).hom ζ, fun y hy => ?_⟩
  rw [homologyAlong.restrict_restrict, ← hζ]
  exact (translationMap_restrict R (convex_closedBall 0 _) h0 (ball_subset_closedBall hy) i ζ).symm

end ComparisonTheorems.LocalDegree
