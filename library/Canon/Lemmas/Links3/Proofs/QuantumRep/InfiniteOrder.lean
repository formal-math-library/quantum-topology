/-
Mapping classes of infinite order in the quantum representations.
-/
import Canon.Lemmas.Links3.Proofs.QuantumRep.QuantumRepresentation
import Canon.Lemmas.Links3.Proofs.Surface.SmoothIsotopicToOne
import Canon.Lemmas.QuantumRep.BoundaryTwist
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.AMU
import Canon.Published3.QuantumRep.InfiniteOrder

/-!
# Mapping classes of infinite order in the quantum representations

For a connected closed surface with marked points, a mapping class has infinite order in the
quantum SU(2) theory for some colours in the proofs exactly if it does officially, at every root
of unity of order `2p`, `p ≥ 3`.  So the two properties of having infinite order at all large
levels are the same.

## Main definitions

* `Published3.Links.InfiniteOrder.modEquiv`: the mapping class groups of a closed surface with
  marked points.

## Main results

* `Published3.Links.InfiniteOrder.hasInfiniteOrderColouring_iff`: at one root of unity.
* `Published3.Links.InfiniteOrder.hasInfiniteOrderAtLargeLevels_iff`: at all large levels.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.InfiniteOrder

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The mapping class groups of a closed surface with finitely many marked points. -/
def modEquiv (S : BordismB.ClosedOrientedManifold 2) (P : Finset S.carrier) :
    Surface.Mod S.orientation (P : Set S.carrier) ≃*
      Canon.MappingClassGroup S.orientation.toOther (P : Set S.carrier) :=
  QuotientGroup.congr _ (Canon.isotopicToIdSubgroup S.orientation.toOther (P : Set S.carrier))
    (Surface.diffeoGroupEquivOther S.orientation _) (by
      have h : ∀ f : Surface.diffeoGroup S.orientation (P : Set S.carrier),
          f ∈ Surface.smoothIsotopicToOne S.orientation (P : Set S.carrier) ↔
            Surface.diffeoGroupEquivOther S.orientation _ f ∈
              Canon.isotopicToIdSubgroup S.orientation.toOther (P : Set S.carrier) := fun f => by
        have h := smoothIsotopicToOne_iff S.orientation
          P.finite_toSet.isTotallyDisconnected (f : S.carrier ≃ₜ S.carrier)
        rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty] at h
      ext g
      obtain ⟨f, rfl⟩ := (Surface.diffeoGroupEquivOther S.orientation _).surjective g
      exact (Subgroup.mem_map_equiv).trans (h f))

/-- Automorphisms of two modules that correspond under an isomorphism have finite order together. -/
theorem isOfFinOrder_iff {k V B : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Ring B]
    [Algebra k B] (Ψ : V ≃ₗ[k] B) {T : V ≃ₗ[k] V} {U : B ≃ₐ[k] B} (h : ∀ x, Ψ (T x) = U (Ψ x)) :
    IsOfFinOrder T ↔ IsOfFinOrder U := by
  have hn : ∀ (n : ℕ) x, Ψ ((T ^ n) x) = (U ^ n) (Ψ x) := fun n => by
    induction n with
    | zero => exact fun x => rfl
    | succ n ih => exact fun x => (ih (T x)).trans (congrArg (U ^ n) (h x))
  simp only [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n => and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine AlgEquiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    rw [← hn, h1]
    rfl
  · refine LinearEquiv.ext fun x => Ψ.injective ?_
    rw [hn, h1]
    rfl

variable (S : BordismB.ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (P : Finset S.carrier)
  (φ : Surface.Mod S.orientation (P : Set S.carrier))

/-- **Infinite order for some colours.**  At a root of unity `A` of order `2p`, `p ≥ 3`, a mapping
class has infinite order for some colours from `Q` in the proofs exactly if it does officially. -/
theorem hasInfiniteOrderColouring_iff {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {Q : Finset ℕ} (hQ : Q ⊆ Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) :
    Canon.QuantumRep.HasInfiniteOrderColouring A Q (modEquiv S P φ) ↔
      Published3.QuantumRep.HasInfiniteOrderColouring S.orientation (P : Set S.carrier) φ A Q := by
  classical
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : IsEmpty ((𝓡 2).boundary S.carrier) := by
    rw [isEmpty_coe_sort]
    exact ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  constructor
  · rintro ⟨c, hc, hφ, h⟩
    obtain ⟨d, hd, rfl⟩ : ∃ (d : S.carrier → ℕ) (hd : ∀ x : ↥(P : Set S.carrier),
        d x ∈ Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))), (fun x => ⟨d x, hd x⟩) = c := by
      have h1 : ∀ x : ↥(P : Set S.carrier),
          (if hx : (x : S.carrier) ∈ (P : Set S.carrier) then (c ⟨x, hx⟩ : ℕ) else 0) = c x :=
        fun x => dif_pos x.2
      exact ⟨fun x => if hx : x ∈ (P : Set S.carrier) then (c ⟨x, hx⟩ : ℕ) else 0,
        fun x => mem_of_eq_of_mem (h1 x) (c x).2, funext fun x => Subtype.ext (h1 x)⟩
    have hφ' : QuantumRep.PreservesColours d (QuotientGroup.mk f) := fun f' hf' x hx => by
      have h1 := hφ
      rw [show modEquiv S P (QuotientGroup.mk f) = modEquiv S P (QuotientGroup.mk f') from
        congrArg _ hf'.symm] at h1
      exact h1 ⟨x, hx⟩
    obtain ⟨Ψ, -, hΨ⟩ := QuantumRepresentation.exists_equiv_colouredOperatorAlgebra hp hA S P
      (fun _ => 0) hd
    obtain ⟨_, hΨ'⟩ := hΨ f hφ'
    refine ⟨fun _ => 0, d, hφ', fun b => ?_, fun x hx => hc ⟨x, hx⟩,
      fun h' => h ((isOfFinOrder_iff Ψ hΨ').1 h')⟩
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe b
    exact isEmptyElim x
  · rintro ⟨c, d, hφ, -, hd, h⟩
    obtain ⟨Ψ, -, hΨ⟩ := QuantumRepresentation.exists_equiv_colouredOperatorAlgebra hp hA S P c
      fun x => hQ (hd x x.2)
    obtain ⟨hφ', hΨ'⟩ := hΨ f hφ
    exact ⟨_, fun x => hd x x.2, hφ', fun h' => h ((isOfFinOrder_iff Ψ hΨ').2 h')⟩

/-- **Infinite order at all large levels.**  The two properties of a mapping class agree. -/
theorem hasInfiniteOrderAtLargeLevels_iff :
    Canon.QuantumRep.HasInfiniteOrderAtLargeSUTwoLevels (modEquiv S P φ) ↔
      Published3.QuantumRep.HasInfiniteOrderAtLargeLevels S.orientation (P : Set S.carrier) φ := by
  have key : ∀ r ≥ 2, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      (Canon.QuantumRep.HasInfiniteOrderColouring A (Canon.QuantumRep.suTwoColours r)
        (modEquiv S P φ) ↔ Published3.QuantumRep.HasInfiniteOrderColouring S.orientation
          (P : Set S.carrier) φ A (QuantumRep.colours r)) := fun r hr A hA => by
    refine hasInfiniteOrderColouring_iff S P φ (p := 2 * r) (by omega)
      (hA.eq_orderOf.symm.trans (by ring)) ?_
    rw [← (hA.pow (by omega) rfl).eq_orderOf]
  constructor
  · rintro ⟨r₀, h⟩
    exact ⟨max r₀ 2, fun r hr A hA => (key r (le_of_max_le_right hr) A hA).1
      (h r (le_of_max_le_left hr) A hA)⟩
  · rintro ⟨r₀, h⟩
    exact ⟨max r₀ 2, fun r hr A hA => (key r (le_of_max_le_right hr) A hA).2
      (h r (le_of_max_le_left hr) A hA)⟩

end Published3.Links.InfiniteOrder
