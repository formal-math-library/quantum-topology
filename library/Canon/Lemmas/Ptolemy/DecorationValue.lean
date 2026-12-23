/-
The element of the coordinates of a decoration as a sum over the tuples of its cosets.
-/
import Canon.Lemmas.Ptolemy.BlochCycle
import Canon.Lemmas.Ptolemy.DecorationCoordinates
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm
import Canon.Lemmas.Ptolemy.SignPairing

/-!
# The element of a decoration

The element of the coordinates of a decorated representation is the signed sum of the elements of
the tuples of cosets of one lift of each tetrahedron, whatever lifts and logarithms are taken.

## Main results

* `Ptolemy.DecoratedRepresentation.sum_zsmul_simplexElement`: the sum of the elements of the
  tetrahedra, with the coefficients of a cycle, as that sum.
-/

noncomputable section

open Set Topology Matrix

universe u v

namespace Ptolemy.DecoratedRepresentation

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} [Fintype τ] {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ} {d : DecoratedRepresentation g ι y₀ n}
  {c ℓ : τ → Index n → ℂ}

/-- **The element of a decoration.** For integers that make the tetrahedra a cycle, such as the signs
of an orientation, the sum of the elements of the tetrahedra is that of the classes of the tuples of
cosets of a decoration. -/
theorem sum_zsmul_simplexElement (hn : 2 ≤ n) (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hc : c ∈ variety g n) (h : d.HasCoordinates c) (hℓ : IsLogarithm g c ℓ)
    (ξ : ∀ t, Path.Homotopic.Quotient y₀ (ι (g.centre t))) :
    ∑ t, ε t • simplexElement g hc hℓ t = ∑ t, ε t • cosetClass (d.coset t (ξ t)) := by
  have h0 : IsLogarithm g c fun t p => Complex.log (c t p) :=
    ⟨fun t p => Complex.exp_log (hc.2.1 t p),
      fun f p q hp hq => congrArg Complex.log (hc.2.2.1 f p q hp hq)⟩
  rw [sum_simplexElement_eq_of_isLogarithm g ε hord hsign hc hℓ h0]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  refine Finset.sum_bij (fun α _ k => (α.1 k : ℕ)) (fun α _ => ?_) (fun α _ β _ hαβ => ?_)
    (fun β hβ => ?_) fun α _ => ?_
  · rw [Finset.Nat.mem_antidiagonalTuple]
    have := α.2
    omega
  · exact Subtype.ext (funext fun k => Fin.ext (congrFun hαβ k))
  · rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    refine ⟨⟨fun k => ⟨β k, ?_⟩, by simp only; omega⟩, Finset.mem_univ _, rfl⟩
    have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  · have hv : ∀ i j (hij : i ≠ j), Complex.log (c t (α.point i j hij)) =
        pairValue (fun p => Complex.log (cosetDet (d.coset t (ξ t)) p))
          (fun k => (α.1 k : ℕ)) i j := fun i j hij => by
      rw [hasCoordinates_iff.1 h t (ξ t), pairValue]
      congr 2
      funext k
      simp [SubsimplexIndex.point, Pi.single_apply]
    have hw : pointFlattening (fun p => Complex.log (cosetDet (d.coset t (ξ t)) p)) id
        (fun k => (α.1 k : ℕ)) = (flattening g hc h0 t α).1 := by
      simp only [pointFlattening, pairFlattening, flattening, id_eq, hv]
    have hflat : IsFlat (flattening g hc h0 t α).1 := (flattening g hc h0 t α).2
    rw [hw, flatClass_eq hflat]

end Ptolemy.DecoratedRepresentation

end
