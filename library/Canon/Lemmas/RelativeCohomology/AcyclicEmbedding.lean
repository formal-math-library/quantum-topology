/-
Relative cohomology of a space modulo a subspace with the same integral homology.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Cohomology relative to an embedding which is bijective on homology

Let `j : T → X` be an embedding which is bijective on integral homology.  Every relative cycle
of `(X, j T)` is then a boundary plus a chain in the image, and, the chains modulo the cycles
being free, the relative cohomology with any coefficients vanishes in the degrees above one.

## Main results

* `AlgebraicTopology.exists_boundary_eq_sub_push_of_bijective`: relative cycles bound.
* `AlgebraicTopology.mem_relativeCoboundaries_of_bijective`: relative cocycles are coboundaries.
-/

open CategoryTheory Simplicial Opposite Topology

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {X T : Type u} [TopologicalSpace X] [TopologicalSpace T]

/-- Along an embedding which is bijective on integral homology, every relative cycle is a
boundary plus a chain in the image. -/
theorem exists_boundary_eq_sub_push_of_bijective {j : C(T, X)} (hj : IsEmbedding j)
    (hH : ∀ k, Function.Bijective (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom j)))
    {k : ℕ} {z : singularChain X (k + 1)} (hz : z ∈ relativeCycles X (Set.range j) (k + 1)) :
    ∃ (u : singularChain X (k + 2)) (t : singularChain T (k + 1)),
      singularChainBoundary X (k + 2) u = z - singularChainPush (k + 1) j t := by
  obtain ⟨b, hb⟩ : ∃ b : singularChain T k,
      singularChainPush k j b = singularChainBoundary X (k + 1) z :=
    exists_singularChainPush_eq_of_isEmbedding hj hz
  have hb0 : singularChainBoundary T k b = 0 := singularChainPush_injective _ hj.injective (by
    rw [← singularChainBoundary_singularChainPush, hb, map_zero]
    exact singularChainBoundary_singularChainBoundary_succ k z)
  obtain ⟨a, ha⟩ : ∃ a : singularChain T (k + 1), singularChainBoundary T (k + 1) a = b := by
    obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff b 0 hb0 (map_zero _)).1 ((hH k).1 (by
      refine (homologyMap_cycleClass_symm j b hb0).trans ?_
      refine Eq.trans ?_ (homologyMap_cycleClass_symm j 0 (map_zero _)).symm
      rw [map_zero (singularChainPush k j)]
      exact (cycleClass_symm_eq_iff _ 0 (by
        rw [singularChainBoundary_singularChainPush, hb0, map_zero]) (map_zero _)).2
          ⟨z, by rw [sub_zero, hb]⟩))
    exact ⟨a, by rw [ha, sub_zero]⟩
  set y := z - singularChainPush (k + 1) j a with hy
  have hy0 : singularChainBoundary X (k + 1) y = 0 := by
    have h1 : singularChainBoundary X (k + 1) (singularChainPush (k + 1) j a) =
        singularChainBoundary X (k + 1) z :=
      (singularChainBoundary_singularChainPush _ j a).trans
        ((congrArg (singularChainPush k j) ha).trans hb)
    rw [hy, map_sub, h1, sub_self]
  obtain ⟨c, hc⟩ := (hH (k + 1)).2 (cycleClass ℤ (singularChainComplexB ℤ X) (k + 1)
    ((singularChainLinearEquivFinsupp ℤ X (k + 1)).symm y))
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (k + 1) c
  set s := singularChainLinearEquivFinsupp ℤ T (k + 1) x with hs
  have hs0 : singularChainBoundary T (k + 1) s = 0 := singularChainBoundary_eq_zero_of_isCycle x hx
  have hxs : x = (singularChainLinearEquivFinsupp ℤ T (k + 1)).symm s :=
    ((singularChainLinearEquivFinsupp ℤ T (k + 1)).symm_apply_apply x).symm
  rw [hxs] at hc
  obtain ⟨u, hu⟩ := (cycleClass_symm_eq_iff y (singularChainPush (k + 1) j s) hy0 (by
    rw [singularChainBoundary_singularChainPush, hs0, map_zero])).1
    (hc.symm.trans (homologyMap_cycleClass_symm j s hs0))
  refine ⟨u, s + a, ?_⟩
  rw [hu, hy, map_add]
  abel

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- **Relative cocycles of degree at least two modulo an embedding which is bijective on
integral homology are relative coboundaries**, with any coefficients. -/
theorem mem_relativeCoboundaries_of_bijective {j : C(T, X)} (hj : IsEmbedding j)
    (hH : ∀ k, Function.Bijective (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom j)))
    {k : ℕ} {φ : singularCochain X A (k + 2)}
    (hφ : φ ∈ relativeCocycles R X A (Set.range j) (k + 2)) :
    φ ∈ relativeCoboundaries R X A (Set.range j) (k + 2) := by
  classical
  set S := Set.range j
  set ev := Finsupp.linearCombination ℤ φ
  have hev : ∀ d : singularChain X (k + 2), d ∈ relativeCycles X S (k + 2) → ev d = 0 := by
    intro d hd
    obtain ⟨u, t, hu⟩ := exists_boundary_eq_sub_push_of_bijective hj hH hd
    have hd' : ev d = ev (singularChainBoundary X (k + 3) u) +
        ev (singularChainPush (k + 2) j t) := by
      rw [← map_add]
      exact congrArg ev (eq_add_of_sub_eq hu.symm)
    rw [hd', linearCombination_eq_zero_of_mem_relativeCochains hφ.1
      (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => Set.mem_range_self x) t),
      add_zero]
    refine (linearCombination_singularCoboundary_eq (R := R) (k + 2) φ u).symm.trans ?_
    rw [show singularCoboundary R X A (k + 2) φ = 0 from hφ.2]
    simp
  let bd : singularChain X (k + 2) →ₗ[ℤ] singularChain X (k + 1) :=
    singularChainBoundary X (k + 2)
  have hex : ∀ z : relativeCycles X S (k + 1), ∃ w : singularChain X (k + 2),
      (z : singularChain X (k + 1)) - bd w ∈
        singularChainsIn X S (k + 1) := fun z => by
    obtain ⟨u, t, hu⟩ := exists_boundary_eq_sub_push_of_bijective hj hH z.2
    exact ⟨u, by
      rw [show bd u = _ from hu, sub_sub_cancel]
      exact singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => Set.mem_range_self x) t⟩
  choose f hf using hex
  have key : ∀ (z : relativeCycles X S (k + 1)) (w : singularChain X (k + 2)),
      (z : singularChain X (k + 1)) - bd w ∈
        singularChainsIn X S (k + 1) → ev (f z) = ev w := by
    intro z w hw
    rw [← sub_eq_zero, ← map_sub]
    refine hev _ (mem_relativeCycles.2 ?_)
    show bd (f z - w) ∈ singularChainsIn X S (k + 1)
    rw [map_sub]
    have := Submodule.sub_mem _ hw (hf z)
    rwa [sub_sub_sub_cancel_left] at this
  let l : relativeCycles X S (k + 1) →+ A := AddMonoidHom.mk' (fun z => ev (f z)) fun z z' =>
    (key (z + z') (f z + f z') (by
      rw [map_add, Submodule.coe_add, add_sub_add_comm]
      exact Submodule.add_mem _ (hf z) (hf z'))).trans (map_add _ _ _)
  let g : singularChain X (k + 1) →ₗ[ℤ]
      ({σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ // ¬∀ t, SingularSimplex.toMap σ t ∈ S}
        →₀ ℤ) :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ singularChainBoundary X (k + 1)
  have hker : LinearMap.ker g = relativeCycles X S (k + 1) := by
    ext z
    rw [LinearMap.mem_ker, mem_relativeCycles, mem_singularChainsIn_iff]
    refine ⟨fun h σ hσ => ?_, fun h => ?_⟩
    · by_contra hne
      exact Finsupp.mem_support_iff.1 hσ (DFunLike.congr_fun h ⟨σ, hne⟩)
    · ext σ
      by_contra hne
      exact σ.2 (h σ.1 (Finsupp.mem_support_iff.2 hne))
  obtain ⟨e, he⟩ := g.exists_comp_subtype_eq_of_free
    (l.toIntLinearMap ∘ₗ (LinearEquiv.ofEq _ _ hker).toLinearMap)
  have he' : ∀ z : relativeCycles X S (k + 1), e (z : singularChain X (k + 1)) = ev (f z) :=
    fun z => LinearMap.congr_fun he ⟨z, hker.symm ▸ z.2⟩
  refine mem_relativeCoboundaries_succ_iff.2
    ⟨cochainOfLinearMap e, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun τ => ?_⟩
  · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    refine (he' ⟨_, singularChainsIn_le_relativeCycles S (k + 1) hmem⟩).trans ?_
    rw [key _ 0 (by simpa using hmem), map_zero]
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    refine (he' ⟨_, singularChainBoundary_mem_relativeCycles S (k + 1) _⟩).trans ?_
    rw [key _ (Finsupp.single τ 1) (by
      show bd (Finsupp.single τ 1) - bd (Finsupp.single τ 1) ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _)]
    simp [ev]

end AlgebraicTopology
