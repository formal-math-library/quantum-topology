/-
The fundamental class of an oriented triangulation at an interior point of a simplex.
-/
import Canon.Triangulation.FundamentalClass
import Canon.Lemmas.Triangulation.SimplexLocalHomology

/-!
# The local class of the fundamental class of an oriented triangulation

Let `T` be a triangulation of a space `X`, oriented in dimension `d + 1` by `o`, let `s` be a
`(d + 1)`-simplex of `T` and `p` a point of `s` none of whose barycentric coordinates vanishes.
No other `(d + 1)`-simplex of `T` contains `p`, so in the relative homology of `X` modulo
`X \ {p}` the fundamental class of `o` becomes `sign s` times the class of the singular simplex
`s`.  When `s` is a face of no other simplex, this class generates the local homology group at
`p`, which is infinite cyclic (`TriangulationB.Simplex.exists_bijective_smul_ofSimplex`).  For a
triangulated closed oriented manifold these are the local orientations that characterise its
fundamental class.

## Main results

* `TriangulationB.fundamentalClass_eq_cycleClass`: the fundamental class is the class of the cycle
  `∑ sign Δ • Δ`, as an element of the module of singular chains.
* `TriangulationB.fromAbsolute_fundamentalClass`: the fundamental class modulo the complement of
  an interior point of a simplex `s` is `sign s` times the class of `s`.
-/

universe u

open CategoryTheory AlgebraicTopology Topology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-! ### The fundamental class as the class of a cycle -/

/-- The fundamental chain of an oriented triangulation is the morphism that picks the sum of the
chains of the simplices with their signs. -/
theorem Orientation.chain_eq_gen (o : T.Orientation d) :
    @Eq (ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (singularChainComplexB ℤ X).X d) o.chain
      (Hurewicz.gen (coeffEquiv.{u} ℤ)
        (∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
          singularChainComplexB.ofSimplex ℤ d s.toSingular)) := by
  classical
  have h : o.chain.hom (ULift.up 1) =
      ∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular := by
    rw [Orientation.chain, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => rfl
  exact Hurewicz.gen_ext (coeffEquiv.{u} ℤ)
    (h.trans (Hurewicz.gen_apply (coeffEquiv.{u} ℤ) _).symm)

/-- The sum of the simplices of an oriented triangulation with their signs is a cycle. -/
theorem Orientation.isCycle_chain (o : T.Orientation d) :
    IsCycle ℤ (singularChainComplexB ℤ X) d
      (∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular) :=
  (isCycle_iff_gen ℤ d _).2 ((congrArg
    (fun f => f ≫ (singularChainComplexB ℤ X).d d ((ComplexShape.down ℕ).next d))
    o.chain_eq_gen).symm.trans (o.chain_comp_d _))

/-- The fundamental class of an oriented triangulation is the homology class of the cycle
`∑ sign Δ • Δ`. -/
theorem fundamentalClass_eq_cycleClass (o : T.Orientation d) :
    @Eq ((singularChainComplexB ℤ X).homology d) (T.fundamentalClass o)
      (cycleClass ℤ (singularChainComplexB ℤ X) d
        (∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
          singularChainComplexB.ofSimplex ℤ d s.toSingular)) := by
  have key : ∀ (f : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (singularChainComplexB ℤ X).X d)
      (x : (singularChainComplexB ℤ X).X d) (_ : f = Hurewicz.gen (coeffEquiv.{u} ℤ) x)
      (h1 : f ≫ (singularChainComplexB ℤ X).d d ((ComplexShape.down ℕ).next d) = 0),
      ((singularChainComplexB ℤ X).liftCycles f _ rfl h1 ≫
        (singularChainComplexB ℤ X).homologyπ d).hom (ULift.up 1) =
      cycleClass ℤ (singularChainComplexB ℤ X) d x := by
    intro f x hf h1
    subst hf
    rw [← gen_cycleClass ℤ d x _ rfl h1]
    exact Hurewicz.gen_apply (coeffEquiv.{u} ℤ) _
  exact key _ _ o.chain_eq_gen _

/-! ### The local class -/

/-- **The local class of the fundamental class.**  Let `p` be a point of a simplex `s` of an
oriented triangulation none of whose barycentric coordinates vanishes.  In the relative homology
of the space modulo the complement of `p`, the fundamental class is `sign s` times the class of
the singular simplex `s`. -/
theorem fromAbsolute_fundamentalClass (o : T.Orientation (d + 1)) (s : T.Simplex (d + 1))
    (b : stdSimplex ℝ (Fin (d + 2))) (hb : ∀ i, b i ≠ 0) :
    (relativeHomology.fromAbsolute ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) (d + 1)).hom
            (T.fundamentalClass o)) =
      ((o.sign s : ℤˣ) : ℤ) •
        relativeHomology.ofSimplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)
          s.toSingular := by
  classical
  have hc := o.isCycle_chain
  have hcyc := isCycle_toRelativeChainComplex_ofSimplex ℤ Set.univ {s.toSingular b}ᶜ
    (Set.subset_univ _) d s.toSingular (fun _ => Set.mem_univ _)
    fun i x => s.toSingular_stdFace_ne hb i x
  rw [fundamentalClass_eq_cycleClass o, homologyMap_cycleClass ℤ _ _ _ hc,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hc),
    relativeHomology.ofSimplex_of_mem ℤ _ _ _ _ s.toSingular (fun _ => Set.mem_univ _)]
  refine Eq.trans ?_ ((cycleClass_smul ℤ _ _ _ hcyc).trans (int_smul_eq_zsmul _ _ _))
  congr 1
  rw [finsum_eq_sum_of_fintype, map_sum, map_sum, Finset.sum_eq_single s]
  · rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    exact (int_smul_eq_zsmul _ _ _).symm
  · intro s' _ hs'
    have hmem : ∀ y, s'.toSingular y ∈ ({s.toSingular b}ᶜ : Set X) := fun y hy =>
      hs' (Simplex.eq_of_toSingular_eq hb hy)
    rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    have h2 := toRelativeChainComplex_inclusionChainMap_apply ℤ Set.univ {s.toSingular b}ᶜ
      (Set.subset_univ _) (d + 1)
      (singularChainComplexB.ofSimplex ℤ (d + 1) (corestrict s'.toSingular _ hmem))
    rw [inclusionChainMap_ofSimplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _)
      (d + 1) s'.toSingular hmem] at h2
    have h3 : ((toRelativeChainComplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _)).f
        (d + 1)).hom (singularChainComplexB.ofSimplex ℤ (d + 1)
          ((corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _).comp
            s'.toSingular)) = 0 := h2
    rw [h3, zsmul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TriangulationB
