/-
A diagram with spots at which periodic domains are detected on the pieces of two families.
-/
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.SeparatedAdmissible

/-!
# Diagrams with spots

Let some lower circles `Pl` and some upper ones `Pu` of a balanced diagram be disjoint, together
more than the circles of one kind.  An isotopy of the upper circles gives a diagram on the same
surface with two such families and with finitely many spots: a periodic domain that is
non-negative at the spots is constant on every piece left by the two families, and zero on the
pieces that reach the boundary.

## Main results

* `Sutured.BalancedDiagram.exists_spotted`: the diagram and its spots.
-/

open Set
open Manifold3 (circleSet IsPeriodicDomain)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- **Spots.**  Some diagram has two disjoint families, together more than the circles of one
kind, and finitely many spots off its circles, such that a periodic domain that is non-negative at
the spots is constant on each piece off the circles and zero on the pieces that reach the
boundary. -/
theorem exists_spotted {Pl Pu : Finset (Fin D.size)} (hcard : D.size < Pl.card + Pu.card)
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j))) :
    ∃ (E : BalancedDiagram γ) (Pl' Pu' : Finset (Fin E.size)),
      E.size < Pl'.card + Pu'.card ∧
      (∀ i ∈ Pl', ∀ j ∈ Pu', Disjoint (range (E.lower i)) (range (E.upper j))) ∧
      ∃ spots : Finset E.Surface, (∀ s ∈ spots, s ∉ circleSet E.lower ∪ circleSet E.upper) ∧
        ∀ ψ : E.Surface → ℤ, IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper)
            (E.reachingPoints (circleSet E.lower ∪ circleSet E.upper)) ψ →
          (∀ s ∈ spots, 0 ≤ ψ s) →
          ∀ x ∉ circleSet E.lower ∪ circleSet E.upper,
            (∀ y ∉ circleSet E.lower ∪ circleSet E.upper,
              y ∈ connectedComponentIn
                ((⋃ i ∈ Pl', range (E.lower i)) ∪ ⋃ j ∈ Pu', range (E.upper j))ᶜ x → ψ y = ψ x) ∧
            ((closure (E.inclusion '' connectedComponentIn
                ((⋃ i ∈ Pl', range (E.lower i)) ∪ ⋃ j ∈ Pu', range (E.upper j))ᶜ x) ∩
              (𝓡∂ 3).boundary M).Nonempty → ψ x = 0) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨L, hL, Φ, hcr, hdis, e, he, heX, Q, hQ, hQd, hconst⟩ :=
    D.exists_isotopy_constant_on_pieces (P := (Pl : Set (Fin D.size)))
      (R := ((Pu : Set (Fin D.size)))ᶜ) fun i hi j hj => hsep i hi j (not_not.1 hj)
  simp only [compl_compl, Finset.mem_coe] at heX hconst
  set X := (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j)
  set X' := (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (Φ.map 1 ∘ D.upper j)
  -- the isotopy does not move the surface near the boundary
  have hreach : ∀ x : D.Surface, x ∈ X'ᶜ →
      (closure (D.inclusion '' connectedComponentIn X'ᶜ x) ∩ (𝓡∂ 3).boundary M).Nonempty →
      (closure (D.inclusion '' connectedComponentIn Xᶜ (e.symm x)) ∩
        (𝓡∂ 3).boundary M).Nonempty := by
    rintro x hxX ⟨q, hq, hqb⟩
    have hxe : e.symm x ∈ Xᶜ := fun hmem => by
      have := heX.subset (mem_image_of_mem e hmem)
      rw [e.apply_symm_apply] at this
      exact hxX this
    have himg : e '' connectedComponentIn Xᶜ (e.symm x) = connectedComponentIn X'ᶜ x := by
      rw [e.image_connectedComponentIn hxe, e.apply_symm_apply, image_compl_eq e.bijective, heX]
    have hqL : q ∉ D.inclusion '' L := fun ⟨z, _, hz⟩ =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (hz ▸ (D.range_inclusion.subset (mem_range_self z)).1) hqb
    refine ⟨q, mem_closure_iff.2 fun U hU hqU => ?_, hqb⟩
    obtain ⟨_, ⟨hyU, hyL⟩, y, hy, rfl⟩ := mem_closure_iff.1 hq _
      (hU.inter (hL.image D.isEmbedding.continuous).isClosed.isOpen_compl) ⟨hqU, hqL⟩
    obtain ⟨z, hz, hzy⟩ := himg.symm.subset hy
    have hzy' : z = y := e.injective (hzy.trans (he fun h => hyL (mem_image_of_mem _ h)).symm)
    exact ⟨_, hyU, y, hzy' ▸ hz, rfl⟩
  obtain ⟨w', hgl, hlow, hA, hB⟩ := D.isGradientLike.exists_push D.tori_eq_empty
    (fun _ hq => D.isGradientLike.abs_lt_one_of_zero hq) D.contMDiff D.isEmbedding
    D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  refine ⟨D.pushedDiagram hL Φ hcr hgl hlow hA hB, Pl, Pu, hcard,
    fun i hi j hj => hdis i hi j (not_not.2 hj), hQ.toFinset,
    fun s hs => disjoint_left.1 hQd (hQ.mem_toFinset.1 hs), fun ψ hψ hpos x hx => ?_⟩
  have h := fun y hy => hconst ψ hψ (fun q hq => hpos q (hQ.mem_toFinset.2 hq)) x hx y hy
  refine ⟨fun y hy hyx => (h y hy).1 (heX ▸ hyx), fun hne => (h x hx).2 (hreach x ?_ hne)⟩
  rintro (hl | hu)
  · exact hx (Or.inl (iUnion₂_subset (fun i _ => subset_iUnion (fun i => range (D.lower i)) i) hl))
  · exact hx (Or.inr (iUnion₂_subset
      (fun j _ => subset_iUnion (fun j => range (Φ.map 1 ∘ D.upper j)) j) hu))

end Sutured.BalancedDiagram

end
