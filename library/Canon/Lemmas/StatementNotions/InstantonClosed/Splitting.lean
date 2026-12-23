/-
The canonical splitting of instanton homology into its parts of the eight degrees.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology

/-!
# The splitting of instanton homology

The homology of a complex graded modulo eight is the direct sum of its parts, by the maps that send
the class of a cycle of one degree to its class among all cycles.

* `StatementNotions.InstantonClosed.bijective_sum_endomorphismHomology`: for an endomorphism of a
  free abelian group that lowers the degree of the generators.
* `StatementNotions.InstantonClosed.bijective_sum_homology`: for Floer's complex.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.InstantonClosed

open InstantonFloer.Closed FarTopology.InstantonClosed

section Algebra

variable {α : Type*} {D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)} {dg : α → ZMod 8}

/-- The homomorphisms from the parts that send the class of a cycle to its class add up to an
isomorphism. -/
theorem bijective_sum_endomorphismHomology
    (hD : ∀ j, (gradedPart dg (j + 1)).map D ≤ gradedPart dg j)
    (g : ∀ j, degreeHomology D (gradedPart dg) j →+ endomorphismHomology D)
    (hg : ∀ (j : ZMod 8) (x : (gradedPart dg j ⊓ D.ker : Submodule ℤ (α →₀ ℤ)).toAddSubgroup),
      g j (QuotientAddGroup.mk x) =
        QuotientAddGroup.mk (⟨x.1, x.2.2⟩ : D.ker.toAddSubgroup)) :
    Function.Bijective fun y : (j : ZMod 8) → degreeHomology D (gradedPart dg) j =>
      ∑ j, g j (y j) := by
  let Z := fun j : ZMod 8 => (gradedPart dg j ⊓ D.ker : Submodule ℤ (α →₀ ℤ))
  let B := fun j : ZMod 8 => ((gradedPart dg (j + 1)).map D).toAddSubgroup.addSubgroupOf
    (Z j).toAddSubgroup
  let R := D.range.toAddSubgroup.addSubgroupOf D.ker.toAddSubgroup
  have hsum : ∀ z : ∀ j, (Z j).toAddSubgroup,
      ∑ j, g j (QuotientAddGroup.mk (z j)) =
        (QuotientAddGroup.mk (∑ j, (⟨(z j).1, (z j).2.2⟩ : D.ker.toAddSubgroup)) :
          endomorphismHomology D) := fun z => by
    rw [Finset.sum_congr rfl fun j _ => hg j (z j)]
    exact (map_sum (QuotientAddGroup.mk' R) _ _).symm
  constructor
  · have hzero : ∀ y : (j : ZMod 8) → degreeHomology D (gradedPart dg) j,
        ∑ j, g j (y j) = 0 → y = 0 := by
      intro y hy
      choose z hz using fun j => QuotientAddGroup.mk'_surjective (B j) (y j)
      have h0 := hy
      rw [show y = fun j => (QuotientAddGroup.mk (z j) : degreeHomology D (gradedPart dg) j) from
        funext fun j => (hz j).symm, hsum z] at h0
      obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff (N := R) _).1 h0
      funext j
      refine (hz j).symm.trans ((QuotientAddGroup.eq_zero_iff (N := B j) _).2
        ⟨component dg (j + 1) u, component_mem dg _ u, ?_⟩)
      change D (component dg (j + 1) u) = (z j).1
      rw [← component_map hD j u]
      refine (congrArg (component dg j) hu).trans ?_
      simp only [AddSubgroup.subtype_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · rw [component_of_mem dg (z j).2.1, if_pos rfl]
      · exact fun i _ hi => by rw [component_of_mem dg (z i).2.1, if_neg hi]
      · simp
    intro y y' h
    refine sub_eq_zero.1 (hzero (y - y') ?_)
    have h' : ∑ j, g j (y j) = ∑ j, g j (y' j) := h
    simp [map_sub, h']
  · intro w
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective R w
    refine ⟨fun j => QuotientAddGroup.mk ⟨component dg j x.1, component_mem dg j x.1,
      map_component_eq_zero hD x.2 j⟩, ?_⟩
    refine (hsum _).trans (congrArg (QuotientAddGroup.mk' R) (Subtype.ext ?_))
    simp only [AddSubgroup.val_finsetSum]
    exact sum_component dg x.1

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **Instanton homology is the direct sum of its parts in the eight degrees**, by the inclusions
of the cycles of each degree, when every class has a degree and the differential lowers it by
one. -/
theorem bijective_sum_homology (d : OrientationData P π)
    (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j)
    (g : ∀ j, gradedHomology d j →+ homology d)
    (hg : ∀ (j : ZMod 8) (x : (degreePart d j ⊓ (differential d).ker :
        Submodule ℤ (IrreducibleCriticalClass P π →₀ ℤ)).toAddSubgroup),
      g j (QuotientAddGroup.mk x) =
        QuotientAddGroup.mk (⟨x.1, x.2.2⟩ : (differential d).ker.toAddSubgroup)) :
    Function.Bijective fun y : (j : ZMod 8) → gradedHomology d j => ∑ j, g j (y j) := by
  obtain ⟨dg, -, hdg⟩ := exists_degreePart_eq h
  have key : ∀ (deg : ZMod 8 → Submodule ℤ (IrreducibleCriticalClass P π →₀ ℤ)),
      deg = gradedPart dg → (∀ j, (deg (j + 1)).map (differential d) ≤ deg j) →
      ∀ g : ∀ j, degreeHomology (differential d) deg j →+ endomorphismHomology (differential d),
      (∀ (j : ZMod 8) (x : (deg j ⊓ (differential d).ker :
          Submodule ℤ (IrreducibleCriticalClass P π →₀ ℤ)).toAddSubgroup),
        g j (QuotientAddGroup.mk x) =
          QuotientAddGroup.mk (⟨x.1, x.2.2⟩ : (differential d).ker.toAddSubgroup)) →
      Function.Bijective fun y : (j : ZMod 8) → degreeHomology (differential d) deg j =>
        ∑ j, g j (y j) := by
    rintro _ rfl hd g hg
    exact bijective_sum_endomorphismHomology hd g hg
  exact key (degreePart d) (hdg d) hd g hg

end StatementNotions.InstantonClosed

end
