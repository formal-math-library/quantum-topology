import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.KirbyValue
import Canon.Models.UnknotCable
import Canon.Models.UnknotFraming
import Canon.Models.EmptyCable
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Set LaurentPolynomial QuadraticMap
open scoped TensorProduct

namespace SurgeryPresentationModel

open RoundUnknotModel ConcentricCirclesModel UnknotCableModel

/-- The zero quadratic form on a finite-dimensional `ℚ`-space has no positive-definite subspace
but `0`: `sigPos 0 = 0`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem sigPos_zero {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    sigPos (0 : QuadraticForm ℚ V) = 0 := by
  obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (0 : QuadraticForm ℚ V)
  rw [← hW, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro x hx
  by_contra hne
  have h := hpos ⟨x, hx⟩ fun h0 => hne (congrArg Subtype.val h0)
  simp at h

/-- The zero quadratic form has `sigNeg 0 = 0`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem sigNeg_zero {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    sigNeg (0 : QuadraticForm ℚ V) = 0 := by
  rw [← sigPos_neg, neg_zero, sigPos_zero]

/-- The zero integer matrix, read over `ℚ`, has the zero quadratic form.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem toQuadraticForm'_map_zero {n : Type*} [Fintype n] [DecidableEq n] :
    ((0 : Matrix n n ℤ).map (Int.cast : ℤ → ℚ)).toQuadraticForm' = 0 := by
  rw [Matrix.map_zero _ Int.cast_zero]
  ext x
  simp [Matrix.toQuadraticForm']

/-- The linking matrix `0 × 0` of the empty presentation of `S³`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
def emptyLinkingMatrix :
    {Λ // ((FramedLink.empty (ℝ × ℝ × ℝ)).sublink ∅).IsLinkingMatrix Λ} :=
  ⟨0, fun k => k.1.elim, fun j => j.1.elim⟩

/-- The linking matrix `(0)` of the presentation of `S¹ × S²` by the `0`-framed round unknot, all
of it surgered: its one entry is the framing number `0` of the unknot.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
def unknotLinkingMatrix :
    {Λ // (FramedLink.unknot.sublink univ).IsLinkingMatrix Λ} :=
  ⟨0, fun k => UnknotFramingModel.isFramingNumber_unknot k.1,
    fun j k hjk => (hjk (Subtype.ext (Subsingleton.elim (α := Unit) j.1 k.1))).elim⟩

/-- Every colour `P` of the standing `0`-framed round unknot has the bracket value
`P(-A² - A⁻²)`: its cables are `n` flat round annuli, whose blackboard diagrams are `n` concentric
circles.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem isUnknotBracketValue_eval (P : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue P (P.eval (-T 2 - T (-2))) := by
  have : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)
  have key := FramedLink.isMultiBracketValue_tprod_of_unique (L := FramedLink.unknot) P
    (fun n => (-T 2 - T (-2)) ^ n) fun n _ => ⟨_, ⟨_, ⟨ContinuousMap.id _,
      ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, image_id _⟩,
      unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩
  rwa [← Polynomial.eval_eq_sum] at key

/-- The colour of the empty presentation of `S³`: on the link with no component every colouring
is the colouring `1`, whose only value is `1`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem empty_isMultiBracketValue_iff (f : (FramedLink.empty (ℝ × ℝ × ℝ)).ι →
    Polynomial ℤ[T;T⁻¹]) (c : ℤ[T;T⁻¹]) :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] k, f k) c ↔ c = 1 := by
  have hf : f = fun _ => 1 := funext fun k => k.elim
  rw [hf]
  exact EmptyCableModel.isMultiBracketValue_one_iff _ c

/-- The root of unity `ζ₃ = e^{2πi/3}`, as a unit of `ℂ`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
def zeta3 : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ))) (Complex.exp_ne_zero _)

/-- `ζ₃²` has order three: `N = ord(ζ₃²) = 3`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
-/
theorem orderOf_zeta3_sq : orderOf ((zeta3 : ℂ) ^ 2) = 3 := by
  have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hp2 := hp.pow_of_coprime 2 (by norm_num)
  exact hp2.eq_orderOf.symm

end SurgeryPresentationModel
