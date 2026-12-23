import Canon.Lemmas.WebsterWilliamson.Resolution.Unimodular
import Mathlib.RingTheory.Smooth.Basic

/-!
# The universal unimodular family

The families of matrices with coefficients in the algebras over a ring are the images of a universal
one with coefficients in a polynomial ring, and the unimodular families are the images of a
universal one with coefficients in a quotient of this ring. Both rings are smooth.
-/

noncomputable section

namespace WebsterWilliamson.Resolution

variable (n : Type) (M : ℕ) (A : Type) [CommRing A]

/-- The polynomials in the entries and the coefficients of a family of matrices. -/
abbrev MatrixRing := MvPolynomial (Fin M × (n × n ⊕ Unit)) A

/-- The universal family of matrices with coefficients. -/
def universalMatrices : Fin M → WeightedMatrix n (MatrixRing n M A) := fun j ↦
  (.of fun a b ↦ .X (j, .inl (a, b)), .X (j, .inr ()))

instance [Finite n] : Algebra.Smooth A (MatrixRing n M A) := ⟨inferInstance, inferInstance⟩

variable {n M A}

/-- Families of matrices with coefficients are the images of the universal one. -/
theorem existsUnique_map_universalMatrices {D : Type} [CommRing D] (f : A →+* D)
    (x : Fin M → WeightedMatrix n D) : ∃! ψ : MatrixRing n M A →+* D,
      ψ.comp (algebraMap A _) = f ∧ (fun j ↦ (universalMatrices n M A j).map ψ) = x := by
  refine ⟨MvPolynomial.eval₂Hom f fun s ↦ s.2.elim (fun a ↦ (x s.1).1 a.1 a.2) fun _ ↦ (x s.1).2,
    ⟨RingHom.ext (MvPolynomial.eval₂Hom_C _ _), funext fun j ↦
      Prod.ext (Matrix.ext fun a b ↦ ?_) ?_⟩, fun ψ ⟨h, h'⟩ ↦ ?_⟩
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_
    · rw [MvPolynomial.eval₂Hom_C]
      exact congr($h a)
    · rw [MvPolynomial.eval₂Hom_X']
      obtain ⟨j, ⟨a, b⟩ | ⟨⟩⟩ := s
      · exact congr(($h' j).1 a b)
      · exact congr(($h' j).2)

variable [Fintype n] [DecidableEq n]

open WeightedMatrix

variable (n M A) in
/-- The functions on the scheme of unimodular families. -/
abbrev UnimodularRing := MatrixRing n M A ⧸ Ideal.span {total (universalMatrices n M A) - 1}

variable (n M A) in
/-- The universal unimodular family. -/
def universalFamily : Unimodular n M (UnimodularRing n M A) :=
  ⟨fun j ↦ (universalMatrices n M A j).map (Ideal.Quotient.mk _), by
    rw [total_map, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.subset_span rfl⟩

/-- Unimodular families are the images of the universal one. -/
theorem existsUnique_map_universalFamily {D : Type} [CommRing D] (f : A →+* D)
    (x : Unimodular n M D) : ∃! ψ : UnimodularRing n M A →+* D,
      ψ.comp (algebraMap A _) = f ∧ (universalFamily n M A).map ψ = x := by
  obtain ⟨ψ, ⟨rfl, hx⟩, h⟩ := existsUnique_map_universalMatrices f x.1
  have hψ : ∀ a ∈ Ideal.span {total (universalMatrices n M A) - 1}, ψ a = 0 :=
    (Ideal.span_singleton_le_iff_mem (RingHom.ker ψ)).2 (by
      rw [RingHom.mem_ker, map_sub, map_one, ← total_map, hx, x.2, sub_self])
  refine ⟨Ideal.Quotient.lift _ ψ hψ, ⟨rfl, Subtype.ext hx⟩, fun φ ⟨h₁, h₂⟩ ↦
    Ideal.Quotient.ringHom_ext ?_⟩
  exact h (φ.comp (Ideal.Quotient.mk _)) ⟨h₁, congrArg Subtype.val h₂⟩

instance : Algebra.Smooth A (UnimodularRing n M A) where
  formallySmooth := .of_comp_surjective fun D _ _ I hI g ↦ by
    let x : Unimodular n M (D ⧸ I) := (universalFamily n M A).map g.toRingHom
    let q := Ideal.Quotient.mk I
    choose s hs using Ideal.Quotient.mk_surjective (I := I)
    let y (j : Fin M) : WeightedMatrix n D := ((x.1 j).1.map s, s (x.1 j).2)
    have hy (j : Fin M) : (y j).map q = x.1 j := Prod.ext (Matrix.ext fun _ _ ↦ hs _) (hs _)
    have hy' : q (total y) = 1 := by rw [← total_map, funext hy, x.2]
    have hu : IsUnit (total y) :=
      (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (hy' ▸ isUnit_one)
    let z : Unimodular n M D := ⟨fun j ↦ (y j).scale (Ring.inverse (total y)), by
      rw [total_scale, Ring.inverse_mul_cancel _ hu]⟩
    have hz : z.map q = x := Subtype.ext (funext fun j ↦ (hy j).symm ▸ Prod.ext rfl (by
      change q (_ * _) = q _
      rw [map_mul, map_inverse_of_isUnit q hu, hy', Ring.inverse_one, one_mul]))
    obtain ⟨ψ, ⟨h₁, h₂⟩, -⟩ := existsUnique_map_universalFamily (algebraMap A D) z
    refine ⟨⟨ψ, fun a ↦ congr($h₁ a)⟩, ?_⟩
    have h := (existsUnique_map_universalFamily (algebraMap A (D ⧸ I)) x).unique
      (y₁ := q.comp ψ) (y₂ := g.toRingHom) ⟨congrArg q.comp h₁, (congrArg (·.map q) h₂).trans hz⟩
      ⟨RingHom.ext g.commutes, rfl⟩
    exact AlgHom.ext fun b ↦ congr($h b)
  finitePresentation := .quotient ⟨{_}, by rw [Finset.coe_singleton]⟩

end WebsterWilliamson.Resolution
