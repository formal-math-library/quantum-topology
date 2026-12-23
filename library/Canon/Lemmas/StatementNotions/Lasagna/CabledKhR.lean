/-
The two lists of relators of cabled Khovanov–Rozansky homology.
-/
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value

/-!
# Cabled Khovanov–Rozansky homology over a field

The homology of the round unknot vanishes outside the bidegrees `(0, 2 n + 1 - N)` with `n < N`, so
its classes of quantum degree below `N - 1` are those of fewer than `N - 1` dots, and the cabled
Khovanov–Rozansky homology is the cabled homology of the lasagna algebra.

## Main results

* `StatementNotions.CabledKhR.subsingleton_space_roundUnknot`: the bidegrees without classes.
* `StatementNotions.CabledKhR.span_cablingRelators`: the two lists of relators.
* `StatementNotions.CabledKhR.equivCabledHomology`: the two quotients.
-/

open scoped Manifold ContDiff DirectSum
open Metric FurtherTheory FoamCat Lasagna

noncomputable section

namespace StatementNotions.CabledKhR

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Ring

variable {R : Type*} [CommRing R] {N : ℕ} {A : Theory R N} {T : Knot.Tube L}

/-- An annulus whose ball has the label `0` sends all classes to `0`. -/
theorem annulusImage_eq_zero {α : Fin m → ℤ} {k : Multiplicity α} {i : Fin m}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (k.1.1 + Pi.single i 1, k.1.2 + Pi.single i 1)))
    {j : ℤ} {y : A.space roundUnknot (0, j)} {d : ℤ × ℤ} (v : A.space (cable T k.1) d)
    (hy : y = 0) : annulusImage A E y v = 0 :=
  letI := optionOrder Unit
  (congrArg _ (MultilinearMap.map_coord_zero _ (none : Option Unit) hy)).trans (map_zero _)

end Ring

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}

/-- The round unknot has classes in the bidegrees `(0, 2 n + 1 - N)` with `n < N` only. -/
theorem subsingleton_space_roundUnknot (hA : IsFoamKhRAlgebra A) {p : ℤ × ℤ}
    (hp : p.1 = 0 → ∀ n < N, p.2 ≠ 2 * (n : ℤ) + 1 - N) :
    Subsingleton (A.space roundUnknot p) := by
  obtain ⟨e, -, -⟩ := Theory.exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.target)
    (Y := RoundCircle.target) rfl rfl isVerticalLink_roundUnknot isVerticalLink_roundUnknot
  have h : ∀ y, e p y = 0 := fun y => Subtype.ext <|
    Crossingless.eq_zero_of_mem_part (D := RoundCircle.target.diagram) rfl
      (fun h0 => Crossingless.specialPart_diamond_eq_bot N k (hp h0)) (e p y).2
  exact ⟨fun x y => (e p).injective ((h x).trans (h y).symm)⟩

/-- The relators with fewer dots and those with classes of lower degree span one submodule. -/
theorem span_cablingRelators (hN : 0 < N) (hA : IsFoamKhRAlgebra A) (T : Knot.Tube L)
    (α : Fin m → ℤ) :
    Submodule.span k (cablingRelators A T α) = Submodule.span k (cabledRelators A T α) := by
  obtain ⟨x₀, hx₀⟩ := Theory.exists_isDot_of_isFoamKhRAlgebra hN hA
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro r (hr | ⟨q, i, E, x, d, v, hE, rfl | ⟨n, y, hn, rfl⟩⟩)
    · exact Submodule.subset_span (Or.inl hr)
    · exact Submodule.subset_span (Or.inr (Or.inl ⟨q, i, E, x, d, v, hE.1, hE.2, rfl⟩))
    · exact Submodule.subset_span (Or.inr (Or.inr ⟨q, i, E, _, y, d, v, by omega, hE.2, rfl⟩))
  · rintro r (hr | ⟨q, i, E, x, d, v, hx, hE, rfl⟩ | ⟨q, i, E, j, y, d, v, hj, hE, rfl⟩)
    · exact Submodule.subset_span (Or.inl hr)
    · exact Submodule.subset_span (Or.inr ⟨q, i, E, x, d, v, ⟨hx, hE⟩, Or.inl rfl⟩)
    · by_cases h : ∃ n < N, j = 2 * (n : ℤ) + 1 - N
      · obtain ⟨n, -, rfl⟩ := h
        exact Submodule.subset_span (Or.inr ⟨q, i, E, x₀, d, v, ⟨hx₀, hE⟩,
          Or.inr ⟨n, y, by omega, rfl⟩⟩)
      · have := subsingleton_space_roundUnknot hA (p := ((0 : ℤ), j))
          fun _ n hn hj' => h ⟨n, hn, hj'⟩
        exact (SetLike.mem_coe (p := Submodule.span k (cablingRelators A T α))).2
          (show annulusImage A E y v ∈ _ from
            annulusImage_eq_zero E v (Subsingleton.elim y 0) ▸ Submodule.zero_mem _)

/-- Over a field the cabled Khovanov–Rozansky homology is the cabled homology of the algebra. -/
def equivCabledHomology (hN : 0 < N) (K : {A : Theory.{0} k N // IsFoamKhRAlgebra A})
    (T : Knot.Tube L) (α : Fin m → ℤ) : CabledKhR K T α ≃ₗ[k] CabledHomology K.1 T α :=
  Submodule.quotEquivOfEq _ _ (span_cablingRelators hN K.2 T α)

theorem equivCabledHomology_mk (hN : 0 < N) {K : {A : Theory.{0} k N // IsFoamKhRAlgebra A}}
    {T : Knot.Tube L} {α : Fin m → ℤ} (q : (Fin m → ℕ) × (Fin m → ℕ))
    (hq : ∀ i, (q.1 i : ℤ) - q.2 i = α i) (d : ℤ × ℤ) (v : K.1.space (cable T q) d) :
    equivCabledHomology hN K T α (CabledKhR.mk q hq d v) = CabledHomology.mk q hq d v :=
  rfl

end StatementNotions.CabledKhR

end
