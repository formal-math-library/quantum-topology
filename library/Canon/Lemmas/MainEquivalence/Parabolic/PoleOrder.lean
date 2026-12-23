import Canon.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.MainEquivalence.Parabolic.LeviModification
import Canon.Lemmas.MainEquivalence.Parabolic.InducedRows

/-!
# Poles of modifications

Let `d` be the matrix of a representation. The poles of a modification of a torsor along a tuple of
points are measured by the sections of the bundle of `d` near the graphs.

## Main definitions and results

* `MainEquivalence.HasPolesLE`: modifications with poles of bounded order at each point.
* `MainEquivalence.hasPolesLE_zero_iff`: modifications without poles.
* `MainEquivalence.HasPolesLE.of_inducedOff`: the poles of an induced modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A} {n : ℕ}
  {d : Fin n → Fin n → L}

section Poles

variable {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

/-- **Poles of order at most `a i` at the points `i`**: the sections of the bundle of `d` near the
graphs, times the functions that vanish to order `a i` on the graph of `i`, are sections for the
modification. -/
def HasPolesLE (a : I → ℤ) (d : Fin n → Fin n → L)
    (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N) : Prop :=
  ∃ (v : AffineRestriction N (discι (paramTuple x f))) (ψ : _), IsAffineModel off v ψ ∧
    ∀ m l : I → ℕ, (∀ i, (m i : ℤ) = a i + l i) →
      (∏ i, pointDiscIdeal (paramTuple x f) i ^ m i) • (discToPunctured x Q f).rowsImage d ≤
        (∏ i, pointDiscIdeal (paramTuple x f) i ^ l i) • ψ.rowsImage d

theorem hasPolesLE_zero_iff
    {off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N} :
    HasPolesLE 0 d off ↔ ContainsLattice d off := by
  have h₀ : ∏ i, pointDiscIdeal (paramTuple x f) i ^ (0 : I → ℕ) i = ⊤ :=
    (Finset.prod_eq_one fun i _ ↦ pow_zero _).trans Ideal.one_eq_top
  refine exists_congr fun v ↦ exists_congr fun ψ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by simpa only [h₀, Submodule.top_smul] using h 0 0 fun _ ↦ rfl, fun h m l hm ↦ ?_⟩
  obtain rfl : m = l := funext fun i ↦ by simpa using hm i
  exact Submodule.smul_mono le_rfl h

end Poles

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {r : L →ₐc[k] H}
  [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

/-- **The poles of an induced modification** in a representation are those of the modification. -/
theorem HasPolesLE.of_inducedOff (hd : FDComod.IsComatrix (k := k) d) {a : I → ℤ}
    (h : HasPolesLE a d (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off)) :
    HasPolesLE a (fun p q ↦ r (d p q)) off := by
  obtain ⟨v, ψ, hψ, hle⟩ := h
  obtain ⟨e⟩ := exists_affineRestriction N (discι (paramTuple x f))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel off e
  obtain ⟨p, hp⟩ := exists_homAlong_point (alongInduced r N) v e
  obtain ⟨Q, hQ⟩ := exists_map_rowsImage_eq (S := discRing (paramTuple x f))
    (puncturedAlong r x P f) hd
  refine ⟨e, φ, hφ, fun m l h ↦ ?_⟩
  rw [← hQ _ (puncturedAlong_comp r x P f), ← hQ p (comp_eq_of_isAffineModel r hφ hψ hp).symm,
    ← Submodule.map_smul'', ← Submodule.map_smul'']
  exact Submodule.map_mono (hle m l h)

end MainEquivalence
