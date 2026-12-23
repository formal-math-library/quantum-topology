import Canon.Lemmas.FurtherTheory.StolzTeichner.CocycleClasses
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.TopManifold.ModTwoClass

/-!
# Closed manifolds have cocycles that are not constant

A class of singular homology with coefficients in a field that is not zero takes the value one on
some cocycle. Applied to the mod 2 class of a closed manifold of positive dimension, this gives a
map to the simplicial set of mod 2 cocycles that is not homotopic to a constant map.

## Main results

* `TopManifold.exists_cocycle_of_ne_zero`: a cocycle that detects a class.
* `TopManifold.exists_map_cocycleSpace`: closed manifolds have maps to the cocycles that are not
  homotopic to constant maps.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set HigherCat

namespace SSet

/-- A constant cocycle of positive degree is a coboundary. -/
theorem exists_coboundary_eq_const {A : Type} [AddCommGroup A] {X : SSet.{0}} {n : ℕ} {a : A}
    (h : coboundary (fun _ : X _⦋n + 1⦌ => a) = 0) :
    ∃ b : X _⦋n⦌ → A, coboundary b = fun _ => a := by
  have e (m : ℕ) : coboundary (fun _ : X _⦋m⦌ => a) = fun _ => if Even m then 0 else a := by
    funext x
    rw [coboundary, ← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i),
      neg_one_geom_sum]
    simp [Nat.even_add, ite_smul]
  rcases Nat.even_or_odd n with hn | hn
  · refine ⟨0, coboundary_zero.trans (funext fun x => ?_)⟩
    have := congrFun ((e (n + 1)).symm.trans h) (X.σ 0 x)
    rw [if_neg (by simpa [Nat.even_add_one] using hn)] at this
    exact this.symm
  · exact ⟨fun _ => a, (e n).trans (funext fun _ => if_neg (Nat.not_even_iff_odd.2 hn))⟩

end SSet

namespace TopManifold

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A class in homology that is not zero is detected by a cocycle. -/
theorem exists_cocycle_of_ne_zero {k : Type} [Field k]
    (z : ((((singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k (ULift.{0} k))).obj (TopCat.of X)).homology (n + 1))) (hz : z ≠ 0) :
    ∃ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → k, SSet.coboundary c = 0 ∧
      ∀ b : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → k, SSet.coboundary b ≠ c := by
  let C := ((singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k (ULift.{0} k))).obj (TopCat.of X)
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass k (K := C) (n + 1) z
  have hx' : x ∉ LinearMap.range (C.d (n + 2) (n + 1)).hom := by
    rintro ⟨y, rfl⟩
    exact hz (cycleClass_d k (n + 1) y)
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hx'
  refine ⟨fun σ => φ (singularSimplexChain k σ), funext fun τ => ?_, fun b hb => hφx ?_⟩
  · have h : φ ((C.d (n + 2) (n + 1)).hom (singularSimplexChain k τ)) = 0 :=
      hφ ⟨_, rfl⟩
    rw [d_singularSimplexChain, map_sum] at h
    simpa [SSet.coboundary] using h
  · have h := llift_singularChainLinearEquivFinsupp_d k b x
    rw [(isCycle_succ_iff k n x).1 hx, map_zero, map_zero] at h
    have e : φ = (Finsupp.llift k k k _ fun σ => ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) •
        b ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)).comp
          (singularChainLinearEquivFinsupp k X (n + 1)).toLinearMap :=
      singularChain_linearMap_ext k fun σ => by
        simpa [singularChainLinearEquivFinsupp_singularSimplexChain, SSet.coboundary]
          using (congrFun hb σ).symm
    rw [e]
    exact h.symm

/-- A class in homology that is not zero is detected by a map to the cocycles. -/
theorem exists_map_cocycleSpace_of_ne_zero {k : Type} [Field k]
    (z : ((((singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k (ULift.{0} k))).obj (TopCat.of X)).homology (n + 1))) (hz : z ≠ 0) :
    ∃ f : TopCat.toSSet.obj (TopCat.of X) ⟶ SSet.cocycleSpace k (n + 1),
      ∀ y, HomotopyClass.mk f ≠ HomotopyClass.mk (SSet.const y) := by
  obtain ⟨c, hc, h⟩ := exists_cocycle_of_ne_zero z hz
  refine ⟨SSet.cocycleSpace.lift c hc, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := StableMappingClass.isCoboundary_pull_sub_of_mk_eq hy
    SSet.cocycleSpace.coboundary_gen
  rw [SSet.cocycleSpace.pullCochain_lift] at ha
  obtain ⟨b, hb⟩ := SSet.exists_coboundary_eq_const
    (SSet.cocycleSpace.coboundary_pullCochain_gen
      (SSet.const y : TopCat.toSSet.obj (TopCat.of X) ⟶ _))
  refine h (b - a) ((map_sub (SSet.coboundaryHom _ _) b a).trans ?_)
  exact (congrArg₂ (· - ·) hb ha).trans (sub_sub_cancel _ _)

/-- A map that is not homotopic to a constant map stays so after a retraction. -/
theorem mk_retraction_comp_ne {X Y K : SSet.{0}} {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    {f : X ⟶ K} (hf : ∀ y, HomotopyClass.mk f ≠ HomotopyClass.mk (SSet.const y)) (y : K _⦋0⦌) :
    HomotopyClass.mk (r ≫ f) ≠ HomotopyClass.mk (SSet.const y) := fun e => hf y <| by
  have := congrArg (HomotopyClass.precomp i K) e
  rwa [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, reassoc_of% h, SSet.comp_const] at this

/-- A closed manifold of positive dimension has a map to mod 2 cocycles that is not homotopic to a
constant map. -/
theorem exists_map_cocycleSpace [Nonempty X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source) :
    ∃ f : TopCat.toSSet.obj (TopCat.of X) ⟶ SSet.cocycleSpace (ZMod 2) (n + 1),
      ∀ y, HomotopyClass.mk f ≠ HomotopyClass.mk (SSet.const y) := by
  obtain ⟨z, hz⟩ := exists_modTwo_class_ne_zero
    (isTopologicalManifold_of_forall_exists_euclidean_chart h)
  have hb : manifoldBoundary (n + 1) X = ∅ := boundary_eq_empty_of_forall_exists_chart h
  have : IsEmpty (manifoldBoundary (n + 1) X) := by
    rw [hb]
    infer_instance
  obtain ⟨w, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty (ZMod 2)
    (subset_univ (manifoldBoundary (n + 1) X)) (n + 1)).2 z
  obtain ⟨x⟩ := ‹Nonempty X›
  have hw : w ≠ 0 := by
    rintro rfl
    refine hz x (by simp [hb]) (by simp [hb, MapsTo]) ?_
    rw [map_zero, map_zero]
  obtain ⟨f, hf⟩ := exists_map_cocycleSpace_of_ne_zero w hw
  refine ⟨_, mk_retraction_comp_ne
    (i := TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, by fun_prop⟩))
    (r := TopCat.toSSet.map (TopCat.ofHom ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩)) ?_ hf⟩
  rw [← Functor.map_comp, ← TopCat.ofHom_comp]
  exact TopCat.toSSet.map_id _

end TopManifold
