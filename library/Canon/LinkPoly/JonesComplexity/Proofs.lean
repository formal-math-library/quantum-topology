import Canon.LinkPoly.JonesComplexity.Statements
import Canon.Lemmas.Complexity.SharpPHardSubtype
import Canon.Lemmas.Diagram.MarkedCode
import Canon.Lemmas.JonesCounting.PlatQuestion
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesCounting.RecordCode
import Canon.Lemmas.JonesCounting.Reduction
import Canon.Lemmas.JonesCounting.ReductionRoot
import Canon.Lemmas.JonesCounting.RootsFP
import Canon.Lemmas.JonesDichotomy.ReductionGeneric

/-!
# The complexity of evaluating the Jones polynomial

The proofs of the two statements of `Canon/LinkPoly/JonesComplexity/Statements.lean`.

* `LinkPoly.jones_evaluation_sharpP_hard_proved`, from the lemmas of
  `Canon/Lemmas/JonesCounting`: for `r` other than `1, 2, 3, 4, 6`, every function in #P is
  computed in polynomial time with one question to an oracle for the exact value of the Jones
  polynomial at `t ^ (1 / 2) = e^{πi/r}`.
* `LinkPoly.jones_evaluation_dichotomy_proved`: at a second, third, fourth or sixth root of
  unity the value is computed in polynomial time (`Canon/Lemmas/JonesCounting/RootsFP.lean`);
  at every other nonzero algebraic number the evaluation is #P-hard already on alternating
  diagrams, at the roots of unity by `Canon/Lemmas/JonesCounting/ReductionRoot.lean` and at
  the other points by `Canon/Lemmas/JonesDichotomy/ReductionGeneric.lean`.
-/

/- The statement is read with the complex numbers as a normed field, as in the file of the
statements: the lemmas below import C⋆-algebras, whose structure would be found first. -/
attribute [local instance 50] CStarAlgebra.toNormedRing CommCStarAlgebra.toNormedCommRing

namespace LinkPoly

open IntermediateField

/-- Rowell and Wang, §1: for every positive integer `r` other than `1`, `2`, `3`, `4`, `6`,
evaluating the Jones polynomial of an oriented link diagram at `t = e ^ (2 π i / r)`, with
`t ^ (1 / 2) = e ^ (π i / r)` and the value written in the basis of the powers of
`e ^ (π i / r)`, is #P-hard.

Route: the source gives no proof: it cites Vertigan, Jaeger, Vertigan and Welsh, and Welsh, whose
proof reduces from the Tutte polynomial of planar graphs. The proof here does not go through the
Tutte polynomial: it is the relation between the Jones polynomial at `e^{πi/r}` and quantum circuits
of Freedman, Larsen and Wang and of Aharonov, Jones and Landau, used with exponential accuracy, so
that the exact value counts. Let `g` count the certificates that a verifier accepts. First,
`JonesCounting.exists_counting_circuit`: circuits over the five gates `JonesCounting.countGate`,
written in polynomial time, whose first qubit shows `1` with probability exactly `g x / 2 ^ e`:
Hadamard gates on `e` certificate wires, then the run of the verifier as controlled negations (the
machine as a window machine, `Complexity.exists_windowMachine`; its steps as a straight-line
program, `Complexity.WindowMachine.runOps_tableauOps`; the probability,
`JonesCounting.measureProb_countCircuit`). Second,
`JonesCounting.polyTimeTuringReducible_jones_of_counting_circuit`: the reduction asks one question,
the plat closure of the braid word `P⁻¹ L P` of the circuit, where `L` is a block word of the gate
`diag(1, -1)` whose strands come back to their positions
(`JonesApproximation.exists_polyTime_blockWord_phaseGate_pure_exp`), oriented by
`Braid.platOrientation`. The block words are within `2 ^ (-m)` of the gates and are found in time
polynomial in `m` (`JonesApproximation.exists_polyTime_blockWords_exp`, by a greedy descent along
commutators of halved levels, `UnitaryApprox.famH` and
`UnitaryApprox.exists_halving_scheme_of_base`, on the density theorem `JonesRep.jointDense`). The
value of the polynomial is `d ^ N (-1) ^ N ζ ^ E`, with `d = 2 cos(π/r)`, `ζ = e^{πi/(2r)}` and an
exponent `E` read off the word, times a number within `2 ^ (-(e + 2))` of `1 - 2 g x / 2 ^ e`
(`JonesApproximation.eval₂_jones_platClosure_exp` and
`JonesApproximation.norm_star_wordMatrix_zigzag_sub_le`, together
`JonesCounting.norm_eval₂_jones_platClosure_sub_le`). The record word of the plat closure is
computed in polynomial time (`JonesApproximation.recordCode_platClosure_eq`,
`JonesApproximation.polyTime_platRecordNumbers`); two diagrams with one record word have the same
polynomial (`JonesCounting.jones_eq_of_recordCode_eq`); the answer has polynomial length
(`LinkPoly.exists_polynomial_length_coordinateCode_eval₂_jones_le`) and gives `g x` by arithmetic on
its coordinates (`JonesCounting.exists_polyTime_decode`, `JonesCounting.exists_polyFun_post`); one
question followed by a computation is a polynomial-time Turing reduction
(`Complexity.polyTimeTuringReducible_of_query_kept_post`). Departures: no Tutte polynomial and no
graph; the Solovay–Kitaev theorem is not used; the questions are plat closures of braid words only.
-/
theorem jones_evaluation_sharpP_hard_proved (r : ℕ) (hr : 0 < r)
    (hr' : r ∉ ({1, 2, 3, 4, 6} : Finset ℕ))
    (s : (ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)ˣ)
    (hs : ((s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      Complex.exp (Real.pi * Complex.I / r))
    {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)
    (hb : ∀ i, b i = (s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) ^ (i : ℕ)) :
    Complexity.SharpPHard
      (fun x : Σ D : Diagram.PD, D.Orientation => x.1.recordCode x.2)
      (Complexity.coordinateCode b)
      (fun x : Σ D : Diagram.PD, D.Orientation =>
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) s
          (jones x.1 x.2)) := by
  intro g hg
  have h5 : 5 ≤ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    omega
  have h6 : r ≠ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    omega
  obtain ⟨c, Q, e, hc, hQ, he, hspec⟩ := JonesCounting.exists_counting_circuit hg
  exact JonesCounting.polyTimeTuringReducible_jones_of_counting_circuit h5 h6 s hs b hb
    JonesApproximation.polyTime_platRecordNumbers
    (fun w h => JonesApproximation.recordCode_platClosure_eq w h) hc hQ he hspec

/-- Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, remark on p. 383
(Jaeger, Vertigan and Welsh): let `ω` be a nonzero algebraic number, `z` a square root of it,
and let values be written in a basis of `ℚ(z)`. If `ω` is a second, third, fourth or sixth root
of unity, the value at `t = ω`, `t ^ (1 / 2) = z`, of the Jones polynomial of a nonempty
oriented link diagram is computed in time polynomial in the number of crossings plus the number
of components. For every other `ω` the evaluation is #P-hard, and stays so on alternating
diagrams.

Route: the source gives no proof. For the second, third, fourth and sixth roots of unity it points
to interpretations of the values: `V(1) = (-2) ^ (#L - 1)` and `V(e^{2πi/3}) = 1` from the skein
relation, the order of the first homology of the double branched cover at `-1`, the Arf invariant at
`i` (its reference [290], Murakami) and the homology modulo three of that cover at `e^{πi/3}` (its
reference [257], Lickorish and Millett). For hardness it cites Jaeger, Vertigan and Welsh [183] and
Welsh [399], who derive it from the hardness of the Tutte polynomial of planar graphs along the
curve `x y = 1` (Vertigan) by the theorem of Thistlethwaite on alternating links. Departures:
neither the double cover, the Arf invariant nor the Tutte polynomial is used. Polynomial time is
`JonesDichotomy.inFP_jones_of_pow_eq_one`: a square root `z` of such an `ω` has `z ^ 6 = 1`,
`z ^ 2 = -1`, `z ^ 4 = -1` or `z ^ 4 - z ^ 2 + 1 = 0` (`JonesCounting.pow_six_eq_one_or_of_sq_eq`).
If `z ^ 6 = 1`, the value is a signed power of two, by `LinkPoly.jonesAt_one`,
`LinkPoly.jonesAt_eq_one_of_cube_root` and the parity of the exponents `LinkPoly.jonesSum_neg`
(`JonesCounting.exists_polyTime_eval₂_jones_of_isRecordOf`). In the other cases the state sum is a
sum over the colourings of the circles of the checkerboard state with `q = (z + z⁻¹) ^ 2 = 0, 2, 3`
colours (`LinkPoly.pow_mul_jonesAt_eq_sum_colouring`, by the expansion of Fortuin and Kasteleyn,
`FortuinKasteleyn.sum_prod_add_eq_sum_finset`). For `q = 0` it is the determinant of the signed
Laplacian of the checkerboard graph with one row and column removed
(`LinkPoly.jonesAt_of_sq_eq_neg_one`, by the matrix-tree theorem
`MatrixTree.det_submatrix_laplacian`), computed over the integers by `Complexity.polyTime_intDet`:
this replaces the order of the homology of the double cover. For `q = 2` it is a Gauss sum of a
quadratic form modulo four (`LinkPoly.jonesAt_of_eighth_root`,
`JonesCounting.sum_pow_dotProduct_eq_gaussFour`, `JonesCounting.polyTime_gaussFour`), which replaces
the Arf invariant, and for `q = 3` a Gauss sum modulo three (`LinkPoly.jonesAt_of_twelfth_root`,
`JonesCounting.quadGaussSum_eq_gaussThree`, `JonesCounting.polyTime_gaussThree`), which replaces the
formula of Lickorish and Millett. The graph is read off the word of the diagram by programs on
lists, and such a program gives a machine (`JonesCounting.inFP_eval₂_jones_of_polyTime`,
`Complexity.inFP_of_polyTime_word`, the code being injective by `Diagram.PD.markedCode_injective`);
the word is short by `Diagram.PD.exists_polynomial_length_markedCode_le`. Hardness is proved on
alternating diagrams, as a reduction by a list of questions (`Complexity.QueryReducible`,
`Complexity.sharpPHard_of_queryReducible`), and passes to all diagrams because the word of a diagram
determines its polynomial (`Complexity.SharpPHard.of_subtype`,
`JonesCounting.jones_eq_of_markedCode_eq`). At a root of unity it is
`JonesCounting.queryReducible_jones_alternating_of_root`: the chain of the first theorem of this
file (`JonesCounting.exists_counting_circuit`, block words within `2 ^ (-m)` of the gates, one plat
closure), with the field `ℚ(z)` carried to `ℚ(e^{πi/r})`
(`JonesCounting.exists_algEquiv_adjoin_exp_pi`, `JonesCounting.map_eval₂_jones_of_map_eq`,
`JonesCounting.numComponentsB_platClosure_mod_two`), the coordinates decoded in any basis
(`JonesCounting.exists_polyTime_decode_of_mem_adjoin`), and every letter of the wrong sign replaced
by `4 r - 1` letters of the other sign, which changes neither the matrix of the word nor the
permutation of the strands and makes the plat closure alternating
(`JonesCounting.wordMatrix_altWord`, `JonesCounting.platPerm_altWord`,
`Braid.isAlternating_platClosure`). At the other points it is
`JonesDichotomy.queryReducible_jones_alternating_of_not_root`, an instance of
`JonesDichotomy.queryReducible_jones_of_not_root`. A function in #P is the number of satisfying
assignments of formulas in conjunctive normal form written in polynomial time
(`JonesDichotomy.exists_cnf_of_sharpP`), and this number is, up to a known factor, an entry of a
product of operators on bits, a bit being coded by a block of four strands
(`JonesDichotomy.netMatrix_cnfNet`). In the path model of the Temperley–Lieb algebra at
`δ = -z - z⁻¹` (`JonesRep.Generic.exists_algHom_tl`; all its weights are nonzero since `z` is no
root of unity) the product is the value at a fixed point of a matrix of polynomials in four
variables (`JonesRep.Generic.siteWordPoly_netSites_apply_codeWalk`, with the equality and the
disjunction of two blocks `JonesRep.Generic.gadget_apply_codeWalk` and their exchange
`JonesRep.Generic.normWordNat_swapNat_codeWalk`), and at the powers `(z ^ 4) ^ k` the matrix of
polynomials is the matrix of a braid word made of twist regions and full twists
(`JonesRep.Generic.normWordNat_realNat`, `JonesRep.Generic.wordMatrix_fullTwistWord`). A second
interpolation, in one variable, makes the word alternating: a letter of the wrong sign is replaced
by `4 j + 3` letters of the other sign (`JonesRep.Generic.normWordMatrix_altWord`,
`JonesRep.Generic.altPoly_map_eval_inv`). With the formula for the plat closure in this model
(`JonesRep.Generic.eval₂_jones_platClosure`, `JonesRep.Generic.map_eval₂_jones_platClosure_eq`) the
values of the Jones polynomial of the plat closures of these words are, up to factors computed in
polynomial time, the values of polynomials on a grid
(`JonesRep.Generic.exists_interpolation_polynomials`, `JonesDichotomy.exists_network_polynomials`),
and the number of assignments is their value at a point off the grid, found by Lagrange
interpolation in the arithmetic of the number field (`Complexity.exists_polyTime_post_of_nested`).
The words are braid words whose strands come back and whose letters have the signs of the parities
(`JonesRep.Generic.lt_of_mem_realNat_netSites`, `JonesRep.Generic.platPerm_realNat_netSites`,
`JonesCounting.exists_natWord_eq_altWordNat`), and they and the factors are written in polynomial
time (`JonesDichotomy.polyTime_queryList`, `JonesDichotomy.fieldPolyTime_queryFactor`). Departures
on this side: no graph and no tensor product of graphs; the interpolation of Jaeger, Vertigan and
Welsh over thickened and stretched graphs becomes one over twist regions and full twists of braid
words, and the hardness on alternating diagrams comes from the second interpolation, not from the
identity of Thistlethwaite. -/
theorem jones_evaluation_dichotomy_proved (ω z : ℂ) (_hω : ω ≠ 0) (_halg : IsAlgebraic ℚ ω)
    (hz : z ^ 2 = ω) (s : (ℚ⟮z⟯)ˣ) (hs : ((s : ℚ⟮z⟯) : ℂ) = z)
    {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮z⟯) :
    let Input : Type := {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB}
    let enc : Input → List Computability.Γ' := fun x =>
      x.1.1.recordCode x.1.2 ++
        ((List.ofFn fun c => x.1.1.isOver ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => x.1.2.out ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
          List.ofFn x.1.2.loopDir).map Computability.Γ'.bit
    ((∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) →
      (∃ q : Polynomial ℕ, ∀ x : Input,
        (enc x).length ≤ q.eval (x.1.1.numCrossings + x.1.1.numComponentsB)) ∧
      Complexity.InFP enc (Complexity.coordinateCode b)
        (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1 x.1.2))) ∧
    ((¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) →
      Complexity.SharpPHard enc (Complexity.coordinateCode b)
        (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1 x.1.2)) ∧
      Complexity.SharpPHard (fun x : {x : Input // x.1.1.IsAlternating} => enc x.1)
        (Complexity.coordinateCode b)
        (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s
          (jones x.1.1.1 x.1.1.2))) := by
  intro Input enc
  refine ⟨fun hk => ⟨let ⟨q, h⟩ := Diagram.PD.exists_polynomial_length_markedCode_le
      ⟨q, fun x => h x.1.1 x.1.2⟩,
    JonesDichotomy.inFP_jones_of_pow_eq_one hz hk s hs b⟩, fun hk => ?_⟩
  have halt : Complexity.SharpPHard (fun x : {x : Input // x.1.1.IsAlternating} => enc x.1)
      (Complexity.coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1.1 x.1.1.2)) :=
    Complexity.sharpPHard_of_queryReducible fun g hg => by
      by_cases hroot : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1
      · exact JonesCounting.queryReducible_jones_alternating_of_root hz hroot hk s hs b hg
      · exact JonesDichotomy.queryReducible_jones_alternating_of_not_root hz hroot s hs b hg
  exact ⟨Complexity.SharpPHard.of_subtype (p := fun x : Input => x.1.1.IsAlternating)
    (fun a a' h => congrArg _ (congrArg _ (JonesCounting.jones_eq_of_markedCode_eq h))) halt,
    halt⟩

end LinkPoly
