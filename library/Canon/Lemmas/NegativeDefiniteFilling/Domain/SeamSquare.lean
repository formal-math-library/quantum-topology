/-
Squares of rational classes that vanish on the ends and on the seam of a gluing.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Square

/-!
# Squares of classes that vanish on the boundary

A rational class of degree two of a compact oriented four-manifold has at most one square, as two
relative lifts differ by the coboundary of a cochain of the manifold.  In a gluing of bordisms a
class that vanishes on the two ends and on the seam has a lift relative to all three, so its square
is the sum of the squares of its restrictions to the two pieces.

## Main results

* `FloerAnalysis.IsCupSquare.eq`: the square is unique.
* `FloerAnalysis.exists_isCupSquare_of_ends`: it exists for classes that vanish on the ends.
* `FloerAnalysis.exists_isCupSquare_of_isGluing`: squares add along a gluing.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

/-- The cup squares of two relative cocycles of degree two that differ by the coboundary of any
cochain of the space have one relative class. -/
theorem mk_cochainCup_self_eq {X : Type} [TopologicalSpace X] {S : Set X}
    (φ φ' : relativeCocycles ℚ X ℚ S 2) (χ : singularCochain X ℚ 1)
    (h : φ.1 - φ'.1 = singularCoboundary ℚ X ℚ 1 χ) :
    (Submodule.Quotient.mk ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ.2 φ.2⟩ :
        relativeCohomology ℚ X ℚ S (2 + 2)) =
      Submodule.Quotient.mk
        ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ'.2 φ'.2⟩ := by
  rw [Submodule.Quotient.eq]
  refine ⟨cochainCupAux (LinearMap.mul ℚ ℚ) 2 1 3 φ.1 χ +
    cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 χ φ'.1, add_mem
      (cochainCupAux_mem_relativeCochains_left _ φ.2.1 1 3 χ)
      (cochainCupAux_mem_relativeCochains_right _ φ'.2.1 1 3 χ), ?_⟩
  have h1 := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 2 1 φ.1 χ
  have h2 := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 1 2 χ φ'.1
  rw [mem_singularCocycles.1 φ.2.2, ← h] at h1
  rw [mem_singularCocycles.1 φ'.2.2, ← h] at h2
  rw [map_add]
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  simp
  rfl

end AlgebraicTopology

namespace FloerAnalysis

/-- **The square of a class is unique**: two relative lifts of a class have the same square. -/
theorem IsCupSquare.eq {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} [T2Space X] [CompactSpace X]
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q q' : ℚ} (h : IsCupSquare oX c q)
    (h' : IsCupSquare oX c q') : q = q' := by
  obtain ⟨z, φ, hz, hφ, rfl⟩ := h
  obtain ⟨z', φ', hz', hφ', rfl⟩ := h'
  have hc := hφ.trans hφ'.symm
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk, Submodule.Quotient.eq] at hc
  obtain ⟨χ, -, hχ⟩ := hc
  have hd : φ.1 - φ'.1 = singularCoboundary ℚ X ℚ 1 χ := by
    rw [hχ]
    show _ = singularCochainMap ℚ ℚ 2 (ContinuousMap.id X) φ.1 -
      singularCochainMap ℚ ℚ 2 (ContinuousMap.id X) φ'.1
    rw [singularCochainMap_id, LinearMap.id_apply, LinearMap.id_apply]
  rw [hz.linearCombination_eq_of_boundary (R := ℚ) (A := ℚ) hz'
    ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ.2 φ.2⟩]
  exact congrArg (relativeCohomology.evalChain ℚ ℚ z' hz'.2.1) (mk_cochainCup_self_eq φ φ' χ hd)

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- A rational class of a bordism that vanishes on the ends has a square. -/
theorem exists_isCupSquare_of_ends (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2)
    (hA : relativeCohomology.map ℚ ℚ 2 W.inEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ A.carrier ℚ ∅ 2))
    (hC : relativeCohomology.map ℚ ℚ 2 W.outEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ C.carrier ℚ ∅ 2)) : ∃ q, IsCupSquare W.orientation c q := by
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2 W.inEnd W.outEnd
    W.isClosedEmbedding_inCollar_zero W.isClosedEmbedding_outCollar_zero
    (W.disjoint_range.mono (range_comp_subset_range (fun x => (Manifold.halfLineMk 0, x)) _)
      (range_comp_subset_range (fun x => (Manifold.halfLineMk 0, x)) _)) c hA hC
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  exact ⟨_, z, relativeCocycleMap ℚ ℚ 2 (ContinuousMap.id _)
    (fun _ hx => (boundary_eq_range_ends W).subset hx) φ, hz, rfl, rfl⟩

/-- **Squares add**: a rational class of a gluing that vanishes on the ends and on the seam has a
square, the sum of squares of its restrictions. -/
theorem exists_isCupSquare_of_isGluing (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2)
    (hA : relativeCohomology.map ℚ ℚ 2 W.inEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ A.carrier ℚ ∅ 2))
    (hB : relativeCohomology.map ℚ ℚ 2 ((⟨j₁, h.continuous_left⟩ : C(_, W.carrier)).comp W₁.outEnd)
      (mapsTo_empty _ _) c = (0 : relativeCohomology ℚ B.carrier ℚ ∅ 2))
    (hC : relativeCohomology.map ℚ ℚ 2 W.outEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ C.carrier ℚ ∅ 2)) :
    ∃ q₁ q₂, IsCupSquare W.orientation c (q₁ + q₂) ∧
      IsCupSquare W₁.orientation (relativeCohomology.map ℚ ℚ 2
        (⟨j₁, h.continuous_left⟩ : C(_, W.carrier)) (mapsTo_empty _ (∅ : Set W.carrier)) c) q₁ ∧
      IsCupSquare W₂.orientation (relativeCohomology.map ℚ ℚ 2
        (⟨j₂, h.continuous_right⟩ : C(_, W.carrier)) (mapsTo_empty _ (∅ : Set W.carrier)) c)
          q₂ := by
  let f₁ : C(W₁.carrier, W.carrier) := ⟨j₁, h.continuous_left⟩
  let f₂ : C(W₂.carrier, W.carrier) := ⟨j₂, h.continuous_right⟩
  let seam : C(B.carrier, W.carrier) := f₁.comp W₁.outEnd
  let ends : C(A.carrier ⊕ C.carrier, W.carrier) := ⟨W.boundaryMap, W.continuous_boundaryMap⟩
  have hbd : (range ends) = (𝓡∂ 4).boundary W.carrier := W.range_boundaryMap
  have hd : Disjoint (range ends) (range seam) := by
    rw [hbd, disjoint_right]
    rintro _ ⟨y, rfl⟩
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint_seam y)
  have hends : relativeCohomology.map ℚ ℚ 2 ends (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ (A.carrier ⊕ C.carrier) ℚ ∅ 2) := by
    refine relativeCohomology.eq_of_map_eq_of_map_eq (S₁ := ∅) (S₂ := ∅) 2
      ⟨Sum.inl, continuous_inl⟩ ⟨Sum.inr, continuous_inr⟩ .inl isClopen_range_inl .inr
      isClopen_range_inr ?_ (fun y => ?_) (mapsTo_empty _ _) (fun _ hy => hy.elim)
      (mapsTo_empty _ _) (fun _ hy => hy.elim) ?_ ?_
    · exact isCompl_range_inl_range_inr.disjoint
    · rcases y with y | y
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
    · rw [map_zero, ← hA, ← LinearMap.comp_apply, ← relativeCohomology.map_comp]
      rfl
    · rw [map_zero, ← hC, ← LinearMap.comp_apply, ← relativeCohomology.map_comp]
      rfl
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2 ends seam
    (W.continuous_boundaryMap.isClosedEmbedding W.injective_boundaryMap)
    ((h.continuous_left.isClosedEmbedding h.injective_left).comp
      W₁.isClosedEmbedding_outCollar_zero) hd c hends hB
  have hm₁ : MapsTo f₁ ((𝓡∂ 4).boundary W₁.carrier) (range ends ∪ range seam) := by
    rw [boundary_eq_range_ends]
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨.inl x, (DFunLike.congr_fun h.comp_inEnd_eq x).symm⟩
    · exact Or.inr ⟨y, rfl⟩
  have hm₂ : MapsTo f₂ ((𝓡∂ 4).boundary W₂.carrier) (range ends ∪ range seam) := by
    rw [boundary_eq_range_ends]
    rintro _ (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact Or.inr ⟨y, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩
    · exact Or.inl ⟨.inr z, (DFunLike.congr_fun h.comp_outEnd_eq z).symm⟩
  have hid : MapsTo (ContinuousMap.id W.carrier) ((𝓡∂ 4).boundary W.carrier)
      (range ends ∪ range seam) := fun _ hx => Or.inl (hbd.ge hx)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  obtain ⟨w₁, w₂, hw₁, hw₂, hz⟩ := exists_isFundamentalCycle_pieces h
  refine ⟨_, _, ⟨_, relativeCocycleMap ℚ ℚ 2 (ContinuousMap.id _) hid φ, hz, ?_, ?_⟩,
    ⟨w₁, relativeCocycleMap ℚ ℚ 2 f₁ hm₁ φ, hw₁, ?_, rfl⟩,
    ⟨w₂, relativeCocycleMap ℚ ℚ 2 f₂ hm₂ φ, hw₂, ?_, rfl⟩⟩
  · rfl
  · show _ = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
      (singularCochainMap ℚ ℚ 2 (ContinuousMap.id _) φ.1)
      (singularCochainMap ℚ ℚ 2 (ContinuousMap.id _) φ.1))
      (singularChainPush (2 + 2) f₁ w₁ + singularChainPush (2 + 2) f₂ w₂)
    rw [singularCochainMap_id, LinearMap.id_apply, map_add,
      ← linearCombination_singularCochainMap_eq (R := ℚ),
      ← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCup,
      singularCochainMap_cochainCup]
    rfl
  · rfl
  · rfl

end FloerAnalysis

end
