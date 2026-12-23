/-
The right trefoil as a framed closure, and its state sum for quantum `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.Sl2Braiding

/-!
# The right trefoil and its state sum

The right trefoil, seen in the 3-sphere with the framing `3`, is the framed closure of the word
`σ₀ σ₀ σ₀` on two strands (`Braid.isFramedClosure_rightTrefoil`), and the state sum of this word
for the module of dimension `2` of quantum `sl₂` is `s⁷ + s³ + s⁻¹ - s⁻⁹`
(`QuantumInvariant.braidValue_typeA_one_pos_cube`): the state sum of the left trefoil with `s`
replaced by `s⁻¹`.
-/

open scoped Manifold

namespace Braid

/-- The right trefoil, seen in the 3-sphere with the framing `3`, is the framed closure of the
word `σ₀ σ₀ σ₀` on two strands: the closed braid of the word is the mirror image of a closed
braid of `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹`, which is isotopic to the left trefoil, and its three crossings are
positive crossings of the knot with itself. -/
theorem isFramedClosure_rightTrefoil :
    IsFramedClosure ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.rightTrefoil.toSphere, fun _ => 3⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk _ 0) := by
  obtain ⟨L, hL, hiso⟩ := ClosedBraid.exists_isClosedBraid_isotopic_leftTrefoil
  obtain ⟨f, hf⟩ := hL.mirror
  refine ⟨f, L.mirror, hf, (Knot.Link.IsotopicB.toSphere (hiso.map _ _ _ _)).symm, fun c => ?_,
    fun c => ?_⟩
  · have h : ∀ k : Fin 2, ReshetikhinTuraev.Component.mk
        ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) k =
        ReshetikhinTuraev.Component.mk _ 0 := by decide
    exact (h (f c)).symm
  · have hl : ReshetikhinTuraev.linkingMatrix
        ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
        Matrix.of fun _ _ => 3 := by decide
    rw [hl]
    rfl

end Braid

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

variable {K : Type*} [Field K] {s : Kˣ}
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K}

/-- The state sum of the word `σ₀ σ₀ σ₀` on two strands, whose closure is the right trefoil
with the framing `3`, for the module of dimension `2` of quantum `sl₂` and its braiding:
`s⁷ + s³ + s⁻¹ - s⁻⁹`, the state sum of the left trefoil with `s` replaced by `s⁻¹`. -/
theorem braidValue_typeA_one_pos_cube
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component
      ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) → (Fin 1 → ℤ) → K)
    (hω : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) = 1) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (braiding (typeA 1) s ρ ρ [0])
        ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ((s ^ (7 : ℤ) : Kˣ) : K) + ((s ^ (3 : ℤ) : Kˣ) : K) + ((s ^ (-1 : ℤ) : Kˣ) : K) -
        ((s ^ (-9 : ℤ) : Kˣ) : K) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_eq _ _ _ _ _ _ (by decide), hω]
  simp only [twoStrandOp, if_true, Matrix.one_mul]
  rw [braiding_typeA_one_singleton hE hF hK hq, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, Matrix.mul_apply, Fintype.sum_prod_type, zpow_neg]
  field_simp
  ring

end QuantumInvariant
