/-
The values of quantum traces on single arcs in an ideal triangle.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.ReturnOrder
import Canon.Lemmas.Links5.Proofs.QuantumTrace.StateSumProperty
import Canon.Lemmas.Links5.Proofs.StatedTrace.VerticalArc
import Canon.Lemmas.QuantumTrace.CornerGenerators
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues

/-!
# The Elementary Cases for connected marked surfaces

An assignment with the values of a family of homomorphisms that takes the values of the Elementary
Cases takes these values on every ideal triangle.

## Main results

* `Links5.TakesValuesOf.hasElementaryValues`: if the family takes the values of the Elementary
  Cases, so does the assignment.
-/

open Set Canon Skein MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {w : ℂˣ}

/-- In an ideal triangle the values of the Elementary Cases on corner arcs are Weyl ordered
monomials. -/
theorem cornerArcValue_eq_cornerValue {F E : Type*} [Fintype F] [Subsingleton F]
    {side : F → Fin 3 → E} {f : F} (hside : Function.Injective (side f)) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    HasStateSumAndElementaryCases.cornerArcValue w side f k ε₁ ε₂ =
      IsQuantumTrace.cornerValue w side f k ε₁ ε₂ := by
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · rw [HasStateSumAndElementaryCases.cornerArcValue, IsQuantumTrace.cornerValue, if_pos h,
      if_pos h]
  · rw [HasStateSumAndElementaryCases.cornerArcValue, if_neg h,
      IsQuantumTrace.cornerValue_eq_smul_gen_zpow w side f hside k ε₁ ε₂ h]

/-- The identification of the bases of monomials keeps the unit. -/
theorem torusEquiv_one {E F : Type*} [Fintype E] [Fintype F] {R : Type*} [CommRing R] (q : Rˣ)
    (L : Matrix E E ℤ) (side : F → Fin 3 → E) : torusEquiv q L side 1 = 1 := by
  rw [← BasedQuantumTorus.monomial_zero, torusEquiv_monomial, ChekhovFock.monomial_zero]

/-- **The Elementary Cases.**  An assignment with the values of a family of homomorphisms that takes
the values of the Elementary Cases takes them on every ideal triangle. -/
theorem TakesValuesOf.hasElementaryValues {τ : TraceAssignment w} {Tr : SurfaceTraces w}
    (hτ : TakesValuesOf τ Tr) (hTr : HasStateSumAndElementaryCases.ElementaryCases w Tr) :
    HasElementaryValues w τ := by
  intro S T hS hST
  obtain ⟨lam, hlam, hside, hedge⟩ := exists_isSmooth_idealTriangulation T
  obtain ⟨hF, hinj⟩ := hST.numFaces_eq_one_and_side_injective T
  have hsub : Subsingleton (Fin T.numFaces) := Fin.subsingleton_iff_le_one.2 hF.le
  have hside' : ∀ f k, lam.side f k = T.gluing.side f k := fun f k => congrFun₂ hside f k
  have hmem : ∀ {α : Canon.Skein.StatedTangle S.punctured} {p : α.End} {i},
      T.EndOnEdge α.toTangle p i → (α.endPoint p).proj.1 ∈ lam.edgeSet i := fun {α p i} h => by
    rw [IdealTriangulation.EndOnEdge, ← hedge] at h
    exact (Subtype.val_injective.mem_set_image).1 h
  refine ⟨fun α p q hα hpq t n hp hq => ?_, fun α p q hα hpq i hp hq hh hb => ?_⟩
  · obtain ⟨K, hK, hv⟩ := exists_isVerticalArc hα hpq
    refine (torusEquiv w T.gluing.skewAdjacency lam.side).injective ?_
    have hs : Function.Injective (lam.side t) := hside ▸ hinj t
    rw [hτ S T hS lam hlam hedge α K hK, hTr _ _ _ _ lam hlam t hs K _ ⟨_, _, _, _, n, hv,
      .inl ⟨hside ▸ hmem hp, hside ▸ hmem hq, rfl⟩⟩, cornerArcValue_eq_cornerValue hs,
      IsQuantumTrace.cornerValue]
    split_ifs with h
    · rw [map_zero]
    · rw [torusEquiv_monomial, hside' t (n + 1), hside' t n]
      congr!
  · obtain ⟨K, hK, hv⟩ := exists_isVerticalArc hα hpq
    obtain ⟨⟨t, k⟩, rfl⟩ := T.exists_side_eq i
    have hs : Function.Injective (lam.side t) := hside ▸ hinj t
    have ht := exists_isSidePoint_lt (hST.isPuncturedBordered T) hlam (f := t) (k := k)
      (hside' t k ▸ hmem hp) (hside' t k ▸ hmem hq) hb
    refine (torusEquiv w T.gluing.skewAdjacency lam.side).injective ?_
    rw [hτ S T hS lam hlam hedge α K hK, hTr _ _ _ _ lam hlam t hs K _ ⟨_, _, _, _, k, hv,
      .inr ⟨hh, ht, rfl⟩⟩, HasStateSumAndElementaryCases.returnArcValue]
    split_ifs
    · rw [map_zero, map_zero]
    all_goals
      rw [map_smul, torusEquiv_one, Algebra.algebraMap_eq_smul_one]
      simp

end Links5
