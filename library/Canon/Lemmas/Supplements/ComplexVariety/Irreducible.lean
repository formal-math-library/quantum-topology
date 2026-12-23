/-
Irreducible and reducible projective varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective
import Canon.Lemmas.FurtherNotions.WeightFiltration.ProjectiveIrreducible

/-!
# Irreducible and reducible projective varieties

In the Zariski topology a projective space is irreducible, and the union of two coordinate
hyperplanes is not.

## Main results

* `Supplements.irreducibleSpace_ofPair`: projective spaces are irreducible.
* `Supplements.not_preirreducibleSpace_ofPair`: the union of two coordinate hyperplanes is not.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial FurtherNotions Set Topology WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

variable {n : ℕ} {Z : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}

/-- A Zariski closed set meets a projective variety in a Zariski closed subset. -/
theorem isClosed_preimage (hZ : IsZariskiClosedPair Z)
    {A : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hA : IsZariskiClosedPair A) :
    IsClosed[(ComplexVariety.ofPair hZ).regular.1] (Subtype.val ⁻¹' A : Set Z) :=
  (@isOpen_compl_iff _ _ (ComplexVariety.ofPair hZ).regular.1).1
    ⟨Aᶜ, show IsZariskiClosedPair Aᶜᶜ by rwa [compl_compl], rfl⟩

/-- **A projective space is irreducible**: it is not empty, and no union of two proper Zariski
closed subsets. -/
theorem irreducibleSpace_ofPair [NeZero n] (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) :
    @IrreducibleSpace Z (ComplexVariety.ofPair hZ).regular.1 := by
  subst h1
  let := (ComplexVariety.ofPair hZ).regular.1
  obtain ⟨W, -⟩ := exists_homogeneousCoord_eq (x := (1 : Fin n → ℂ)) one_ne_zero
  refine @IrreducibleSpace.mk _ _ ⟨isPreirreducible_iff_isClosed_union_isClosed.2 ?_⟩
    ⟨⟨W, mem_univ W⟩⟩
  intro A B hA hB hAB
  obtain ⟨A', hA', hAA'⟩ := hA.isOpen_compl
  obtain ⟨B', hB', hBB'⟩ := hB.isOpen_compl
  by_contra! h
  obtain ⟨x, -, hx⟩ := not_subset.1 h.1
  obtain ⟨y, -, hy⟩ := not_subset.1 h.2
  obtain ⟨W, hWA, hWB⟩ := exists_notMem_of_isZariskiClosedPair (A := A'ᶜ) (B := B'ᶜ) hA' hB'
    ((ne_univ_iff_exists_notMem _).2 ⟨x, not_not.2 (hAA'.ge hx)⟩)
    ((ne_univ_iff_exists_notMem _).2 ⟨y, not_not.2 (hBB'.ge hy)⟩)
  rcases hAB (mem_univ ⟨W, mem_univ W⟩) with h | h
  · exact hAA'.le (by simpa using hWA) h
  · exact hBB'.le (by simpa using hWB) h

/-- **The union of two coordinate hyperplanes is reducible**, as `x_i x_k = 0` is. -/
theorem not_preirreducibleSpace_ofPair {i k : Fin n} (hik : i ≠ k)
    (hZ : IsZariskiClosedPair Z) (h : Z = hypersurface (X i * X k)) :
    ¬ @PreirreducibleSpace Z (ComplexVariety.ofPair hZ).regular.1 := by
  subst h
  intro h
  let := (ComplexVariety.ofPair hZ).regular.1
  have hF : (X i * X k : MvPolynomial (Fin n) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ k)
  have hc (j) := isClosed_preimage hZ (isZariskiClosedPair_hypersurface (isHomogeneous_X ℂ j))
  -- the point where only the coordinate `j` is not zero
  have hp {j j' : Fin n} (hj : j ≠ j') (hF' : (X i * X k : MvPolynomial (Fin n) ℂ) = X j * X j') :
      ∃ W : hypersurface (X i * X k : MvPolynomial (Fin n) ℂ), W.1 ∉ hypersurface (X j) := by
    obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq (x := Pi.single j (1 : ℂ)) (by simp)
    refine ⟨⟨W, (mem_hypersurface_iff hF hW).2 ?_⟩, fun h0 => ?_⟩
    · simp [hF', homogeneousCoord_rowForm, hj.symm]
    · simpa [homogeneousCoord_rowForm] using h0 _ hW
  obtain ⟨x, hx⟩ := hp hik rfl
  obtain ⟨y, hy⟩ := hp hik.symm (mul_comm _ _)
  have hu (W : hypersurface (X i * X k : MvPolynomial (Fin n) ℂ)) :
      W.1 ∈ hypersurface (X i) ∨ W.1 ∈ hypersurface (X k) := by
    obtain ⟨φ, hφ⟩ := exists_isCoframe W.1.1
    have := (mem_hypersurface_iff hF hφ).1 W.2
    rw [map_mul, mul_eq_zero] at this
    exact this.imp (mem_hypersurface_iff (isHomogeneous_X ℂ i) hφ).2
      (mem_hypersurface_iff (isHomogeneous_X ℂ k) hφ).2
  rcases isPreirreducible_iff_isClosed_union_isClosed.1 h.isPreirreducible_univ _ _ (hc i) (hc k)
    (fun W _ => hu W) with h | h
  · exact hx (h (mem_univ x))
  · exact hy (h (mem_univ y))

end Supplements
