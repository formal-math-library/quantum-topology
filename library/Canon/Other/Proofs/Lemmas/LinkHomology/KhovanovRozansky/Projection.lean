import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeDegree

/-!
# Projection to one parity and degree

The projection of the chains of a resolution to the part of one parity and degree commutes with
the differential, which is homogeneous; so homogeneous boundaries have homogeneous preimages.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D : LinkDiagram} {n : ℕ} {s : Finset (Fin D.numCrossings)}

variable (D n s) in
/-- The component of a chain of parity `p` and degree `j`. -/
def partProjection (p : ZMod 2) (j : ℤ) : ResolutionChain D →ₗ[ℚ] ResolutionChain D :=
  columnProjection (rowDegree D n s) (-(s.card : ℤ)) p j

lemma coeff_partProjection (p : ZMod 2) (j : ℤ) (f : ResolutionChain D)
    (S : Finset (Fin (numRows D))) (m : Mark D →₀ ℕ) :
    (partProjection D n s p j f S).coeff m =
      if (S.card : ZMod 2) = p ∧ 2 * (m.degree : ℤ) + basisDegree D n s S = j then (f S).coeff m
      else 0 :=
  coeff_columnProjection p j f S m

lemma partProjection_mem (p : ZMod 2) (j : ℤ) (f : ResolutionChain D) :
    partProjection D n s p j f ∈ resolutionPart D n s p j :=
  columnProjection_mem p j f

lemma partProjection_of_mem {p q : ZMod 2} {i j : ℤ} {f : ResolutionChain D}
    (hf : f ∈ resolutionPart D n s q i) :
    partProjection D n s p j f = if q = p ∧ i = j then f else 0 :=
  columnProjection_of_mem hf

/-- The differential commutes with the projections. -/
theorem resolutionDifferential_partProjection (p : ZMod 2) (j : ℤ) (f : ResolutionChain D) :
    resolutionDifferential D n s (partProjection D n s p j f) =
      partProjection D n s (p + 1) (j + (n + 1)) (resolutionDifferential D n s f) :=
  koszulDifferential_columnProjection (fun i => (hasDegree_rows s i).1)
    (fun i => (hasDegree_rows s i).2) p j f

/-- A homogeneous boundary has a homogeneous preimage. -/
theorem mem_resolutionBoundaries_of_mem_range {j : ℤ} {f : ResolutionChain D}
    (hf : f ∈ resolutionPart D n s (resolutionParity D) j)
    (h : f ∈ LinearMap.range (resolutionDifferential D n s)) :
    f ∈ resolutionBoundaries D n s j := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨_, partProjection_mem (resolutionParity D + 1) (j - (n + 1)) g, ?_⟩
  rw [resolutionDifferential_partProjection, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    sub_add_cancel, partProjection_of_mem hf, if_pos ⟨rfl, rfl⟩]

end Canon.LinkHomology.KhovanovRozansky
