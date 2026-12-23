/-
Homotopy invariance of relative homology in every universe.
-/
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy invariance of relative homology in every universe

`AlgebraicTopology.relativeHomology.map_eq_of_homotopy` is stated for spaces in `Type`; compact
manifolds here live in any universe.

## Main results

* `Manifold3.GromovThurston.map_eq_of_pairHomotopy`: homotopic maps of pairs agree in homology.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set
open scoped unitInterval

universe u v

namespace Manifold3.GromovThurston

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Maps of pairs joined by a homotopy through maps of pairs induce the same map. -/
theorem map_eq_of_pairHomotopy (R : Type v) [CommRing R] {f g : C(X, Y)} {B : Set X} {B' : Set Y}
    (hf : MapsTo f B B') (hg : MapsTo g B B') (H : C(X × I, Y)) (h0 : ∀ x, H (x, 0) = f x)
    (h1 : ∀ x, H (x, 1) = g x) (hH : ∀ x ∈ B, ∀ t, H (x, t) ∈ B') (n : ℕ) :
    relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf n =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg n := by
  obtain ⟨e⟩ : Nonempty (ContinuousMap.HomotopyEquiv I Unit) :=
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ContractibleSpace.hequiv_unit I
  let P : Set (X × I) := B ×ˢ (univ : Set I)
  let p : C(X × I, X) := ContinuousMap.fst
  have hp : MapsTo p P B := fun _ h => h.1
  let ej : ContinuousMap.HomotopyEquiv (X × I) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  let eP : ContinuousMap.HomotopyEquiv P B :=
    ((Homeomorph.Set.prod B (univ : Set I)).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
        ((Homeomorph.Set.univ I).toHomotopyEquiv.trans e))).trans
      (Homeomorph.prodPUnit B).toHomotopyEquiv
  have hiso : IsIso (relativeHomology.map R p (subset_univ P) (subset_univ B) (mapsTo_univ _ _)
      hp n) :=
    relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
      (quasiIso_singularChainMap_of_homotopyEquiv R _
        (((Homeomorph.Set.univ (X × I)).toHomotopyEquiv.trans ej).trans
          (Homeomorph.Set.univ X).symm.toHomotopyEquiv) fun _ => rfl)
      (quasiIso_singularChainMap_of_homotopyEquiv R _ eP fun _ => rfl) n
  let s : I → C(X, X × I) := fun t => ⟨fun x => (x, t), by fun_prop⟩
  have hs : ∀ t, MapsTo (s t) B P := fun t x hx => ⟨hx, mem_univ _⟩
  have hHP : MapsTo H P B' := fun q hq => hH q.1 hq.1 q.2
  have hsec : ∀ t, relativeHomology.map R (s t) (subset_univ B) (subset_univ P) (mapsTo_univ _ _)
      (hs t) n = inv (relativeHomology.map R p (subset_univ P) (subset_univ B) (mapsTo_univ _ _)
        hp n) := fun t => by
    refine IsIso.eq_inv_of_inv_hom_id ?_
    rw [← relativeHomology.map_comp,
      relativeHomology.map_congr R (show p.comp (s t) = ContinuousMap.id X from rfl) _ _ _ _
        (mapsTo_univ _ _) (mapsTo_id B)]
    exact relativeHomology.map_id R _ _ _ _
  have key : ∀ (F : C(X, Y)) (hF : MapsTo F B B') (t : I), H.comp (s t) = F →
      relativeHomology.map R F (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hF n =
        inv (relativeHomology.map R p (subset_univ P) (subset_univ B) (mapsTo_univ _ _) hp n) ≫
          relativeHomology.map R H (subset_univ P) (subset_univ B') (mapsTo_univ _ _) hHP n :=
    fun F hF t hFt => by
      rw [← hsec t, ← relativeHomology.map_comp]
      exact relativeHomology.map_congr R hFt.symm _ _ _ _ _ _ n
  rw [key f hf 0 (ContinuousMap.ext h0), key g hg 1 (ContinuousMap.ext h1)]

end Manifold3.GromovThurston
