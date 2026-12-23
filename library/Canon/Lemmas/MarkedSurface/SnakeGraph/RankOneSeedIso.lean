/-
The seeds of rank one against two incompatible tagged arcs.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# The two seeds of rank one

The seed pattern of rank one has two seeds, with the clusters `{x}` and `{2 / x}`. When its two
cluster variables are sent to two tagged arcs that form a tagged triangulation each, the clusters
go to those two triangulations, which differ by a flip.

## Main results

* `MarkedSurface.rankOne_exists_seedIso`: the seeds and these triangulations are isomorphic
  graphs.
-/

noncomputable section

namespace MarkedSurface

open Set Cluster ClusterAlgebra SemifieldSeed

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S}

/-- A map of the two cluster variables of rank one onto two different tagged arcs, each a tagged
triangulation by itself, carries the exchange graph to the flips among these two triangulations. -/
theorem rankOne_exists_seedIso
    (φ : {z : RankOneExample.F // z ∈ RankOneExample.seed.clusterVariables} → TaggedArc I M)
    (hne : φ RankOneExample.vx ≠ φ RankOneExample.vx')
    (hx : IsTaggedTriangulation {φ RankOneExample.vx})
    (hx' : IsTaggedTriangulation {φ RankOneExample.vx'}) :
    ∃ ψ : RankOneExample.seed.exchangeGraph ≃g
        (taggedFlipGraph I M).induce {X | X.1 ⊆ range φ},
      ∀ C, (ψ C).1.1 = φ '' SeedClass.cluster C := by
  classical
  let a : Fin 2 → TaggedArc I M := ![φ RankOneExample.vx, φ RankOneExample.vx']
  have htri : ∀ k, IsTaggedTriangulation ({a k} : Set _) := fun k => by
    fin_cases k
    exacts [hx, hx']
  have hd : ∀ k l : Fin 2, k ≠ l → a k ≠ a l := fun k l hkl e => by
    fin_cases k <;> fin_cases l <;>
      first | exact hkl rfl | exact hne e | exact hne e.symm
  -- the two seeds and their clusters
  let U : Fin 2 → {U : SemifieldSeed RankOneExample.P RankOneExample.F (Fin 1) //
      RankOneExample.seed.Reachable U} :=
    ![⟨_, Relation.ReflTransGen.refl⟩, ⟨_, Relation.ReflTransGen.refl.tail ⟨0, rfl⟩⟩]
  let C : Fin 2 → RankOneExample.seed.SeedClass := fun k => SeedClass.mk _ _ (U k).2
  have hC : ∀ D, ∃ k, D = C k := fun D => by
    obtain ⟨⟨V, hV⟩, rfl⟩ := Quot.exists_rep D
    rcases RankOneExample.reachable_cases hV with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have himg : ∀ k, φ '' (C k).cluster = {a k} := fun k => by
    have hz : ∀ z, z ∈ (C k).cluster ↔ z.1 = (U k).1.x 0 := fun z =>
      ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i 0], fun h => ⟨0, h.symm⟩⟩
    ext α
    constructor
    · rintro ⟨z, hzC, rfl⟩
      fin_cases k
      · rw [show z = RankOneExample.vx from Subtype.ext ((hz z).1 hzC)]; rfl
      · rw [show z = RankOneExample.vx' from
          Subtype.ext (((hz z).1 hzC).trans RankOneExample.mutate_x)]; rfl
    · rintro rfl
      fin_cases k
      exacts [⟨_, (hz _).2 rfl, rfl⟩, ⟨_, (hz _).2 RankOneExample.mutate_x.symm, rfl⟩]
  have hrange : ∀ α ∈ range φ, ∃ k, α = a k := by
    rintro _ ⟨z, rfl⟩
    rcases (Set.ext_iff.1 RankOneExample.clusterVariables_eq z.1).1 z.2 with h | h
    · exact ⟨0, by rw [show z = RankOneExample.vx from Subtype.ext h]; rfl⟩
    · exact ⟨1, by rw [show z = RankOneExample.vx' from Subtype.ext h]; rfl⟩
  let f : RankOneExample.seed.SeedClass →
      {X // X ∈ {X : {X : Set (TaggedArc I M) // IsTaggedTriangulation X} | X.1 ⊆ range φ}} :=
    fun D => ⟨⟨φ '' D.cluster, by obtain ⟨k, rfl⟩ := hC D; exact himg k ▸ htri k⟩,
      image_subset_range _ _⟩
  have hf : Function.Bijective f := by
    refine ⟨fun D D' h => ?_, fun X => ?_⟩
    · obtain ⟨k, rfl⟩ := hC D
      obtain ⟨l, rfl⟩ := hC D'
      by_contra hne'
      have h' : φ '' (C k).cluster = φ '' (C l).cluster := congrArg (fun X => X.1.1) h
      rw [himg, himg, singleton_eq_singleton_iff] at h'
      exact hd k l (fun e => hne' (congrArg C e)) h'
    · obtain ⟨⟨X, hX⟩, hXsub⟩ := X
      obtain ⟨k, hk⟩ : ∃ k, a k ∈ X := by
        by_contra! h
        have hemp : ∀ β, β ∉ X := fun β hβ => by
          obtain ⟨k, rfl⟩ := hrange β (hXsub hβ)
          exact h k hβ
        exact h 0 (hX.2 _ fun β hβ => absurd hβ (hemp β))
      have hXk : X = {a k} := Subset.antisymm (fun β hβ => by
        by_contra hne'
        exact hne' ((htri k).2 β fun γ hγ => by
          rw [mem_singleton_iff.1 hγ]
          exact hX.1 hβ hk hne')) (singleton_subset_iff.2 hk)
      exact ⟨C k, Subtype.ext (Subtype.ext ((himg k).trans hXk.symm))⟩
  refine ⟨⟨Equiv.ofBijective f hf, fun {D D'} => ⟨fun h => ?_, fun h => ?_⟩⟩, fun _ => rfl⟩
  · obtain ⟨k, rfl⟩ := hC D
    obtain ⟨l, rfl⟩ := hC D'
    have hkl : k ≠ l := fun e => (h.ne (by rw [e])).elim
    refine ⟨fun e => (h.ne (by rw [e])).elim, ?_⟩
    fin_cases k <;> fin_cases l
    exacts [absurd rfl hkl, Or.inl ⟨_, (U 0).2, 0, rfl, rfl⟩, Or.inr ⟨_, (U 0).2, 0, rfl, rfl⟩,
      absurd rfl hkl]
  · obtain ⟨k, rfl⟩ := hC D
    obtain ⟨l, rfl⟩ := hC D'
    have hkl : k ≠ l := fun e => h.ne (congrArg C e)
    show (φ '' (C k).cluster \ φ '' (C l).cluster).ncard = 1 ∧
      (φ '' (C l).cluster \ φ '' (C k).cluster).ncard = 1
    rw [himg, himg]
    simp [hd k l hkl, (hd k l hkl).symm]

end MarkedSurface

end
