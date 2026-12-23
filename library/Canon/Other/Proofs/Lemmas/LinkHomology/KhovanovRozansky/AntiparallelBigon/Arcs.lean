import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.States

/-!
# Two arcs on the four ends of an antiparallel bigon

Between the ends `a`, `d`, `b`, `c` of an antiparallel bigon there are the two arcs `d → a`,
`c → b` at the crossings and the two arcs `c → a`, `d → b` of the two strands pulled apart.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

variable (ρ : Bool) (n : ℕ)

/-- The polynomials in the four ends, as those in no internal variable over them. -/
abbrev EndRing := MvPolynomial PEmpty.{1} (MvPolynomial (Fin 4) ℚ)

/-- The end with one of the places `a`, `d`, `b`, `c`, as a polynomial. -/
def endPoint (i : Fin 4) : EndRing := C (X (ends ρ i))

lemma hasTotalDegree_endPoint (i : Fin 4) : HasTotalDegree (endPoint ρ i) 2 := fun a b hab => by
  classical
  rw [endPoint, coeff_C] at hab
  split at hab
  · next ha => simpa [← ha] using HasDegree.var (σ := Fin 4) (ends ρ i) b hab
  · exact absurd (MvPolynomial.coeff_zero b) hab

/-- Two pairings of the leaving ends `a`, `b` with the entering ones. -/
def tails (apart : Bool) : Fin 2 → Fin 4 := if apart then ![3, 1] else ![1, 3]

/-- The leaving ends. -/
def heads : Fin 2 → Fin 4 := ![0, 2]

/-- The factorization of two arcs: at the crossings, or pulled apart. -/
def arcs (apart : Bool) : MatrixFactorization n (boundaryPotential n (inward ρ)) :=
  koszulFactorization (ι := PEmpty)
    (fun r : Fin 2 => arcPolynomial n (endPoint ρ (heads r)) (endPoint ρ (tails apart r)))
    (fun r => endPoint ρ (heads r) - endPoint ρ (tails apart r)) (fun _ => 1 - (n : ℤ)) 0
    (by
      simp only [Fin.sum_univ_two, mul_comm (arcPolynomial n _ _), sub_mul_arcPolynomial]
      cases ρ <;> cases apart <;>
        simp [endPoint, ends, heads, tails, boundaryPotential, inward, Fin.sum_univ_four,
          map_pow] <;>
        ring)
    (fun r => (hasTotalDegree_arcPolynomial
      (x := ![endPoint ρ (heads r), 0, 0, endPoint ρ (tails apart r)])
      (fun i => by
        fin_cases i
        exacts [hasTotalDegree_endPoint ρ _, hasTotalDegree_zero _, hasTotalDegree_zero _,
          hasTotalDegree_endPoint ρ _]) n 0 3).congr (by ring))
    (fun r => ((hasTotalDegree_endPoint ρ _).sub (hasTotalDegree_endPoint ρ _)).congr (by ring))

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
