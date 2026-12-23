/-
The chamber of small perturbations of a spin-c structure with a given half Chern class.
-/
import Canon.Lemmas.SeibergWitten.Chambers.SmallPerturbation
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SingularHomology.Betti

/-!
# The chamber of small perturbations and the half Chern class

When `c₁(det S) / 2` is `d t` modulo torsion with `d > 0`, the zero perturbation lies in the
negative chamber of `t`: the chamber of small perturbations is the positive chamber of `-t`.

## Main results

* `SeibergWitten.Chambers.bettiNumber_one_of_generator`: an infinite cyclic first homology group.
* `SeibergWitten.Chambers.smallPerturbations_eq_positiveChamber_neg`: the chamber.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.Chambers

/-- A space with infinite cyclic first homology group has first Betti number one. -/
theorem bettiNumber_one_of_generator {X : Type u} [TopologicalSpace X]
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) :
    bettiNumber 1 X = 1 ∧ ¬ IsOfFinAddOrder t := by
  have htor : ¬ IsOfFinAddOrder t := fun h => by
    obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 h
    exact hn (ht' n hnt)
  refine ⟨?_, htor⟩
  set f := LinearMap.toSpanSingleton ℤ _ t
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun j hj => by
    refine ht' j (Eq.trans ?_ hj)
    exact (int_smul_eq_zsmul _ j t).symm
  have hsurj : Function.Surjective f := fun h => by
    obtain ⟨j, hj⟩ := ht h
    exact ⟨j, (int_smul_eq_zsmul _ j t).trans hj.symm⟩
  have h1 := LinearEquiv.lift_rank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [bettiNumber_eq_rank]
  simpa using h1.symm

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The chamber of small perturbations is the positive chamber of `-t`** when the half Chern
class is `d t` with `d > 0`. -/
theorem smallPerturbations_eq_positiveChamber_neg (o : Manifold.Orientation (𝓡∂ 3) M)
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t) {d : ℤ} (hd : 0 < d)
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    (hS : IsHalfChernClass o S (QuotientAddGroup.mk (d • t)))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡∂ 3) x}
    {hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u}
    (hu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))) (hu0 : ∀ x, u x ≠ 0)
    (huS : SmoothEulerStructure.mk u hu' = S) (k : ℕ) :
    smallPerturbations he u k = IsChamberInvariant.positiveChamber o he u k (-t) := by
  obtain ⟨e₀, he₀, u₀, hu₀, g, hS₀, hg, hgc⟩ := hS
  have : LocallyConnectedSpace M := CircleLattice.locallyConnectedSpace_of_boundaryless (I := 𝓡∂ 3)
  have hgt : IsOfFinAddOrder (g - d • t) := by
    have h := (AddCommGroup.mem_torsion _).1 (QuotientAddGroup.eq.1 hgc.symm)
    rwa [neg_add_eq_sub] at h
  have hd' := isPeriodDual_halfChernForm_of_isTuraevClass o he₀ hg hgt he ho hu hu0
    (Quotient.exact (hS₀.trans huS.symm))
  obtain ⟨L⟩ := nonempty_chamberLine he hb (t := -t) (fun h => ht (by simpa using h.neg))
  refine smallPerturbations_eq_positiveChamber hu hu0 L o ho (r := -(d : ℝ)) ?_
    ((isPeriodDual_neg_neg_iff o _ _ _).2 hd') k
  exact neg_neg_iff_pos.2 (by exact_mod_cast hd)

end SeibergWitten.Chambers
