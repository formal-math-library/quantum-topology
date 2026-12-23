import Canon.Other.Proofs.AlgebraicGroup.Points
import Canon.Other.Proofs.FactorizationHomology.DiscOpens
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Greatest unions of discs

Euclidean space is its own greatest union of discs, the empty union is the greatest one in an empty
space, and in a space without isolated points no union of points is open but the empty one.
-/

open CategoryTheory TopologicalSpace

namespace Canon

universe u

/-- The empty union of discs. -/
def DiscOpens.empty (n : ℕ) (M : Type u) [TopologicalSpace M] : DiscOpens n M :=
  haveI : IsEmpty ((⊥ : Opens M) : Set M) := ⟨fun x => x.2⟩
  ⟨⊥, 0, ⟨Homeomorph.empty⟩⟩

theorem DiscOpens.le_empty {n : ℕ} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (U : DiscOpens n M) : U ≤ DiscOpens.empty n M :=
  fun x _ => isEmptyElim x

/-- Euclidean space as one disc. -/
def DiscOpens.univ (n : ℕ) : DiscOpens n (EuclideanSpace ℝ (Fin n)) :=
  ⟨⊤, 1, ⟨(Homeomorph.Set.univ _).trans
    ((Homeomorph.uniqueProd (Fin 1) (EuclideanSpace ℝ (Fin n))).symm)⟩⟩

theorem DiscOpens.le_univ {n : ℕ} (U : DiscOpens n (EuclideanSpace ℝ (Fin n))) :
    U ≤ DiscOpens.univ n :=
  fun _ _ => trivial

theorem DiscOpens.zero_le_empty {n : ℕ} (U : DiscOpens 0 (EuclideanSpace ℝ (Fin (n + 1)))) :
    U ≤ DiscOpens.empty 0 _ := by
  intro x hx
  obtain ⟨r, ⟨e⟩⟩ := U.2
  have : Finite (U.toOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Finite.of_equiv _ e.symm.toEquiv
  exact ((infinite_of_mem_nhds x (U.toOpens.2.mem_nhds hx)) (Set.toFinite _)).elim

theorem DiscOpens.componentsEquiv {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ}
    (U : DiscOpens n M) (e : (U.toOpens : Set M) ≃ₜ Fin r × EuclideanSpace ℝ (Fin n)) :
    Nonempty (ConnectedComponents (U.toOpens : Set M) ≃ Fin r) := by
  refine ⟨Equiv.ofBijective ?_ ⟨?_, ?_⟩⟩
  · exact (continuous_fst.comp e.continuous).connectedComponentsLift
  · intro a b h
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    simp only [Continuous.connectedComponentsLift_apply_coe, Function.comp_apply] at h
    rw [ConnectedComponents.coe_eq_coe']
    have hc : IsPreconnected (e.symm '' ({(e b).1} ×ˢ Set.univ)) :=
      (isPreconnected_singleton.prod isPreconnected_univ).image _ e.symm.continuous.continuousOn
    exact hc.subset_connectedComponent ⟨e b, ⟨rfl, trivial⟩, e.symm_apply_apply b⟩
      ⟨e a, ⟨h, trivial⟩, e.symm_apply_apply a⟩
  · intro i
    exact ⟨ConnectedComponents.mk (e.symm (i, 0)), by simp⟩

instance DiscOpens.finite_connectedComponents {n : ℕ} {M : Type u} [TopologicalSpace M]
    (U : DiscOpens n M) : Finite (ConnectedComponents (U.toOpens : Set M)) := by
  obtain ⟨r, ⟨e⟩⟩ := U.2
  obtain ⟨f⟩ := DiscOpens.componentsEquiv U e
  exact Finite.of_equiv _ f.symm

instance {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [∀ R, Subsingleton (G.obj R)] (ι : Type u) (R : CommAlgCat.{u} k) :
    Subsingleton ((groupFunctorPi k G ι).obj R) :=
  inferInstanceAs (Subsingleton (ι → G.obj R))

instance {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (ι : Type u) [IsEmpty ι]
    (R : CommAlgCat.{u} k) : Subsingleton ((groupFunctorPi k G ι).obj R) :=
  inferInstanceAs (Subsingleton (ι → G.obj R))

instance {X : Type u} [TopologicalSpace X] [IsEmpty X] : IsEmpty (ConnectedComponents X) :=
  ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim x⟩

end Canon
