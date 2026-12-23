/-
Homotopy invariance of relative singular homology.
-/
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy invariance of relative singular homology

* `AlgebraicTopology.relativeHomology.map_eq_of_homotopy`: two maps of pairs `(X, B) → (Y, B')`
  which are joined by a homotopy through maps of pairs induce the same map of relative homology.

The projection `(X × [0, 1], B × [0, 1]) → (X, B)` induces isomorphisms by the five lemma, and
both ends of the cylinder are sections of it, so they induce the same map.
-/

open CategoryTheory Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of a cylinder induces a quasi-isomorphism of singular chains. -/
theorem quasiIso_singularChainMap_fst_prod_unitInterval :
    QuasiIso (singularChainMap R (ContinuousMap.fst : C(X × unitInterval, X))) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit unitInterval
  exact quasiIso_singularChainMap_of_homotopyEquiv R _
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv) fun _ => rfl

/-- The projection of the cylinder of a pair induces an isomorphism of relative homology. -/
theorem relativeHomology.isIso_map_fst_prod_unitInterval (B : Set X) (n : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.fst : C(X × unitInterval, X))
      (subset_univ (B ×ˢ (univ : Set unitInterval))) (subset_univ B) (mapsTo_univ _ _)
      (fun _ hp => hp.1) n) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit unitInterval
  refine relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _ ?_ ?_ n
  · exact quasiIso_singularChainMap_of_homotopyEquiv R _
      (((Homeomorph.Set.univ (X × unitInterval)).toHomotopyEquiv.trans
        (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
          (Homeomorph.prodPUnit X).toHomotopyEquiv)).trans
        (Homeomorph.Set.univ X).symm.toHomotopyEquiv) fun _ => rfl
  · exact quasiIso_singularChainMap_of_homotopyEquiv R _
      ((((Homeomorph.Set.prod B (univ : Set unitInterval)).toHomotopyEquiv).trans
        ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
          ((Homeomorph.Set.univ unitInterval).toHomotopyEquiv.trans e))).trans
        (Homeomorph.prodPUnit B).toHomotopyEquiv) fun _ => rfl

/-- Two maps of pairs `(X, B) → (Y, B')` joined by a homotopy `H` which maps `B` into `B'` at
every time induce the same map of relative homology. -/
theorem relativeHomology.map_eq_of_homotopy {f g : C(X, Y)} {B : Set X} {B' : Set Y}
    (hf : MapsTo f B B') (hg : MapsTo g B B') (H : C(X × unitInterval, Y))
    (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x)
    (hH : ∀ x ∈ B, ∀ t, H (x, t) ∈ B') (n : ℕ) :
    relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf n =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg n := by
  set P : Set (X × unitInterval) := B ×ˢ (univ : Set unitInterval) with hP
  let i : unitInterval → C(X, X × unitInterval) := fun t =>
    ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩
  have hi : ∀ t, MapsTo (i t) B P := fun t x hx => ⟨hx, mem_univ _⟩
  have hfst : MapsTo (ContinuousMap.fst : C(X × unitInterval, X)) P B := fun _ hp => hp.1
  have hHP : MapsTo H P B' := fun p hp => hH p.1 hp.1 p.2
  have hsec : ∀ t,
      relativeHomology.map R (i t) (subset_univ B) (subset_univ P) (mapsTo_univ _ _) (hi t) n ≫
        relativeHomology.map R ContinuousMap.fst (subset_univ P) (subset_univ B)
          (mapsTo_univ _ _) hfst n = 𝟙 _ := by
    intro t
    rw [← relativeHomology.map_comp]
    exact (relativeHomology.map_congr R (g := ContinuousMap.id X) rfl _ _ _ _ _ _ n).trans
      (relativeHomology.map_id R _ (mapsTo_id _) (mapsTo_id _) n)
  have := relativeHomology.isIso_map_fst_prod_unitInterval R B n
  have hi01 : relativeHomology.map R (i 0) (subset_univ B) (subset_univ P) (mapsTo_univ _ _)
      (hi 0) n = relativeHomology.map R (i 1) (subset_univ B) (subset_univ P) (mapsTo_univ _ _)
      (hi 1) n :=
    (cancel_mono (relativeHomology.map R ContinuousMap.fst (subset_univ P) (subset_univ B)
      (mapsTo_univ _ _) hfst n)).1 ((hsec 0).trans (hsec 1).symm)
  calc relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf n
      = relativeHomology.map R (i 0) (subset_univ B) (subset_univ P) (mapsTo_univ _ _) (hi 0) n ≫
          relativeHomology.map R H (subset_univ P) (subset_univ B') (mapsTo_univ _ _) hHP n := by
        rw [← relativeHomology.map_comp]
        exact relativeHomology.map_congr R (ContinuousMap.ext fun x => (h0 x).symm) _ _ _ _ _ _ n
    _ = relativeHomology.map R (i 1) (subset_univ B) (subset_univ P) (mapsTo_univ _ _) (hi 1) n ≫
          relativeHomology.map R H (subset_univ P) (subset_univ B') (mapsTo_univ _ _) hHP n := by
        rw [hi01]
    _ = relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg n := by
        rw [← relativeHomology.map_comp]
        exact relativeHomology.map_congr R (ContinuousMap.ext fun x => h1 x) _ _ _ _ _ _ n

end AlgebraicTopology
