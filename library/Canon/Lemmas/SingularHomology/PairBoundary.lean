import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.Pair

/-!
# Classes of chains and simplices in relative homology

Computation rules for the relative homology of a pair of subsets on explicit chains: the maps of
the long exact sequence of a pair and the maps induced by continuous maps are evaluated on
classes of cycles, and in particular on the class `relativeHomology.ofSimplex` of a singular
simplex whose faces lie in the smaller subset. The connecting map sends the class of a
`1`-simplex to the difference of the classes of its end points.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map with values in a subset `A`, as a map into the subspace `A`. -/
def corestrict {Z : Type*} [TopologicalSpace Z] (s : C(Z, X)) (A : Set X)
    (hs : ∀ z, s z ∈ A) : C(Z, A) :=
  ⟨fun z => ⟨s z, hs z⟩, s.continuous.subtype_mk hs⟩

variable (A B : Set X) (h : B ⊆ A) (n : ℕ)

/-- The class of a simplex with image in `A` is the class of its chain modulo `B`. -/
theorem relativeHomology.ofSimplex_of_mem (s : C(stdSimplex ℝ (Fin (n + 1)), X))
    (hs : ∀ x, s x ∈ A) :
    relativeHomology.ofSimplex R A B h n s =
      cycleClass R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict s A hs))) :=
  dif_pos hs

/-- The class of a simplex whose image is not contained in `A` is zero. -/
theorem relativeHomology.ofSimplex_of_not_mem (s : C(stdSimplex ℝ (Fin (n + 1)), X))
    (hs : ¬ ∀ x, s x ∈ A) : relativeHomology.ofSimplex R A B h n s = 0 :=
  dif_neg hs

/-- The chain map of the inclusion of `B` into `A` followed by the quotient map to the relative
chains vanishes on every chain. -/
theorem toRelativeChainComplex_inclusionChainMap_apply (x : (singularChainComplexB R B).X n) :
    ((toRelativeChainComplex R A B h).f n).hom (((inclusionChainMap R A B h).f n).hom x) = 0 :=
  congrArg (fun f => (f.f n).hom x) (pairShortComplex R A B h).zero

/-- The chain map of the inclusion of `B` into `A` sends the chain of a simplex of `B` to the
chain of the same simplex, seen in `A`. -/
theorem inclusionChainMap_ofSimplex (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (hs : ∀ x, s x ∈ B) :
    ((inclusionChainMap R A B h).f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict s B hs)) =
      singularChainComplexB.ofSimplex R n (corestrict s A (fun x => h (hs x))) :=
  singularChainComplexB.map_ofSimplex R _ _

/-- The boundary of the chain of a simplex of `A` all of whose faces lie in `B` is the image of
the alternating sum of the chains of the faces, as simplices of `B`. -/
theorem inclusionChainMap_sum_faces (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (hσ : ∀ x, σ x ∈ A)
    (hface : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))), σ (stdFace i x) ∈ B) :
    ((inclusionChainMap R A B h).f n).hom
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          singularChainComplexB.ofSimplex R n (corestrict (σ.comp (stdFace i)) B (hface i))) =
      ((singularChainComplexB R A).d (n + 1) n).hom
        (singularChainComplexB.ofSimplex R (n + 1) (corestrict σ A hσ)) := by
  rw [singularChainComplexB.d_ofSimplex, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, inclusionChainMap_ofSimplex]
  rfl

/-- The connecting map of a pair sends the class of a simplex of `A` all of whose faces lie in
`B` to the class of the alternating sum of its faces. -/
theorem relativeHomology.boundary_ofSimplex (σ : C(stdSimplex ℝ (Fin (n + 2)), X))
    (hσ : ∀ x, σ x ∈ A)
    (hface : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))), σ (stdFace i x) ∈ B) :
    (relativeHomology.boundary R A B h n).hom (relativeHomology.ofSimplex R A B h (n + 1) σ) =
      cycleClass R (singularChainComplexB R B) n
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          singularChainComplexB.ofSimplex R n (corestrict (σ.comp (stdFace i)) B (hface i))) := by
  rw [relativeHomology.ofSimplex_of_mem R A B h (n + 1) σ hσ]
  exact relativeHomology.boundary_cycleClass R A B h n _ _
    (inclusionChainMap_sum_faces R A B h n σ hσ hface)

/-- The connecting map of a pair sends the class of a singular `1`-simplex of `A` with end
points in `B` to the class of its end point minus the class of its starting point. -/
theorem relativeHomology.boundary_ofSimplex_one (σ : C(stdSimplex ℝ (Fin 2), X))
    (hσ : ∀ x, σ x ∈ A) (h₀ : σ (stdSimplex.vertex 0) ∈ B) (h₁ : σ (stdSimplex.vertex 1) ∈ B) :
    (relativeHomology.boundary R A B h 0).hom (relativeHomology.ofSimplex R A B h 1 σ) =
      cycleClass R (singularChainComplexB R B) 0 (singularChainComplexB.ofSimplex R 0
          (ContinuousMap.const _ (⟨σ (stdSimplex.vertex 1), h₁⟩ : B))) -
        cycleClass R (singularChainComplexB R B) 0 (singularChainComplexB.ofSimplex R 0
          (ContinuousMap.const _ (⟨σ (stdSimplex.vertex 0), h₀⟩ : B))) := by
  have hface : ∀ (i : Fin 2) (x : stdSimplex ℝ (Fin 1)), σ (stdFace i x) ∈ B := by
    intro i x
    rw [stdFace_zero_apply]
    fin_cases i
    · exact h₁
    · exact h₀
  rw [relativeHomology.boundary_ofSimplex R A B h 0 σ hσ hface, Fin.sum_univ_two,
    ← cycleClass_sub R 0 _ _ (isCycle_zero R _) (isCycle_zero R _)]
  congr 1
  have e0 : corestrict (σ.comp (stdFace 0)) B (hface 0) =
      ContinuousMap.const _ (⟨σ (stdSimplex.vertex 1), h₁⟩ : B) := by
    ext x
    exact congrArg σ (stdFace_zero_apply 0 x)
  have e1 : corestrict (σ.comp (stdFace 1)) B (hface 1) =
      ContinuousMap.const _ (⟨σ (stdSimplex.vertex 0), h₀⟩ : B) := by
    ext x
    exact congrArg σ (stdFace_zero_apply 1 x)
  rw [e0, e1]
  simp [sub_eq_add_neg]

/-- The chain of a simplex of `A` all of whose faces lie in `B` is a cycle modulo `B`. -/
theorem isCycle_toRelativeChainComplex_ofSimplex (σ : C(stdSimplex ℝ (Fin (n + 2)), X))
    (hσ : ∀ x, σ x ∈ A)
    (hface : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))), σ (stdFace i x) ∈ B) :
    IsCycle R (relativeChainComplex R A B h) (n + 1)
      (((toRelativeChainComplex R A B h).f (n + 1)).hom
        (singularChainComplexB.ofSimplex R (n + 1) (corestrict σ A hσ))) :=
  isCycle_map_of_map_eq_d R (S := pairShortComplex R A B h) n _ _
    (inclusionChainMap_sum_faces R A B h n σ hσ hface)

variable {A B} {A' B' : Set Y}

/-- The map induced by a continuous map of pairs sends the class modulo `B` of a relative cycle
to the class of its image chain. -/
theorem relativeHomology.map_cycleClass (f : C(X, Y)) (h' : B' ⊆ A') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : (singularChainComplexB R A).X n)
    (hx : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom x)) :
    (relativeHomology.map R f h h' hA hB n).hom
        (cycleClass R (relativeChainComplex R A B h) n
          (((toRelativeChainComplex R A B h).f n).hom x)) =
      cycleClass R (relativeChainComplex R A' B' h') n
        (((toRelativeChainComplex R A' B' h').f n).hom
          (((singularChainMap R (restrictPair f hA)).f n).hom x)) := by
  refine (homologyMap_cycleClass R (relativeChainMap R f h h' hA hB) n _ hx).trans ?_
  congr 1
  exact congrArg (fun g => (g.f n).hom x) (toRelativeChainComplex_relativeChainMap R f h h' hA hB)

/-- The map induced by a continuous map `f` of pairs sends the class of a singular simplex `s`
of `A`, a cycle modulo `B`, to the class of `f ∘ s`. -/
theorem relativeHomology.map_ofSimplex (f : C(X, Y)) (h' : B' ⊆ A') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (hs : ∀ x, s x ∈ A)
    (hx : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict s A hs)))) :
    (relativeHomology.map R f h h' hA hB n).hom (relativeHomology.ofSimplex R A B h n s) =
      relativeHomology.ofSimplex R A' B' h' n (f.comp s) := by
  rw [relativeHomology.ofSimplex_of_mem R A B h n s hs,
    relativeHomology.ofSimplex_of_mem R A' B' h' n (f.comp s) (fun x => hA (hs x)),
    relativeHomology.map_cycleClass R h n f h' hA hB _ hx,
    singularChainComplexB.map_ofSimplex]
  rfl

end AlgebraicTopology
