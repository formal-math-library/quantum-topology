import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Basic
import Canon.Published3.QuantumGroup.PositiveHalfDerivation
import Canon.QuantumGroup.RootLattice

/-!
# Symmetries, skew derivations and weight spaces of the positive half

The isomorphism `positiveHalfEquiv` from the positive half of the proofs to the official one carries
the structure that the proofs use to the official notions.

## Main results

* `positiveHalfEquiv_twist`: the twists are the adjoint action of the torus.
* `sigma_positiveHalfEquiv`, `positiveHalfEquiv_rev`: the antiautomorphism that fixes the
  generators.
* `positiveHalfEquiv_leftDeriv`, `positiveHalfEquiv_rightDeriv`: the two skew derivations.
* `map_degreePart`, `degreePart_eq_bot_of_forall_ne`: the weight spaces.
-/

noncomputable section

namespace Published3.Links

open _root_.QuantumGroup Canon.RootDatum Published3.QuantumGroup TriangularModel MulOpposite

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- **The torus action.**  The twist by `γ`, which multiplies `θ_l` by `q ^ (γ, α_l)`, is the
adjoint action of the torus element `K_γ` of the root lattice. -/
theorem positiveHalfEquiv_twist (γ : I →₀ ℤ) (x : Pos D q) :
    positiveHalfEquiv D q (Pos.twist D q γ x) =
      PositiveHalf.torusAct k q (RootDatum.rootLattice (RootDatum.cartanDatum D)) γ
        (positiveHalfEquiv D q x) := by
  have hform (l : I) : (RootDatum.rootLattice (RootDatum.cartanDatum D)).pairing l γ =
      D.form γ (Finsupp.single l 1) := by
    induction γ using Finsupp.induction_linear with
    | zero => simp
    | add γ δ hγ hδ => rw [map_add, map_add, LinearMap.add_apply, hγ, hδ]
    | single i n => simp [RootDatum.rootLattice, Canon.CartanDatum.dot]
  refine DFunLike.congr_fun (f := (positiveHalfEquiv D q).toAlgHom.comp (Pos.twist D q γ))
    (g := (PositiveHalf.torusAct k q _ γ).toAlgHom.comp (positiveHalfEquiv D q).toAlgHom)
    (Pos.hom_ext fun l => ?_) x
  change positiveHalfEquiv D q (Pos.twist D q γ (theta D q l)) =
    PositiveHalf.torusActHom k q _ γ (positiveHalfEquiv D q (theta D q l))
  rw [Pos.twist_theta, map_smul, positiveHalfEquiv_theta, PositiveHalf.torusActHom,
    PositiveHalf.lift_theta, hform]

/-- **The antiautomorphism that fixes the generators**, as a homomorphism to the opposite
algebra. -/
theorem sigma_positiveHalfEquiv (x : Pos D q) :
    PositiveHalf.sigma k q (RootDatum.cartanDatum D) (positiveHalfEquiv D q x) =
      op (positiveHalfEquiv D q (unop (Pos.revHom D q x))) := by
  refine DFunLike.congr_fun
    (f := (PositiveHalf.sigmaHom k q (RootDatum.cartanDatum D)).comp
      (positiveHalfEquiv D q).toAlgHom)
    (g := (AlgHom.op (positiveHalfEquiv D q).toAlgHom).comp (Pos.revHom D q))
    (Pos.hom_ext fun l => ?_) x
  change PositiveHalf.sigmaHom k q _ (positiveHalfEquiv D q (theta D q l)) =
    op (positiveHalfEquiv D q (unop (Pos.revHom D q (theta D q l))))
  rw [Pos.revHom, Pos.lift_theta, unop_op, positiveHalfEquiv_theta, PositiveHalf.sigmaHom,
    PositiveHalf.lift_theta]

/-- **The antiautomorphism that fixes the generators**, as a linear map. -/
theorem positiveHalfEquiv_rev (x : Pos D q) :
    positiveHalfEquiv D q (Pos.rev D q x) =
      unop (PositiveHalf.sigma k q (RootDatum.cartanDatum D) (positiveHalfEquiv D q x)) :=
  (congrArg unop (sigma_positiveHalfEquiv D q x)).symm

/-- **The left skew derivation** is the official `_i r`. -/
theorem positiveHalfEquiv_leftDeriv (i : I) (x : Pos D q) :
    positiveHalfEquiv D q (Pos.leftDeriv D q i x) =
      PositiveHalf.der k q (RootDatum.cartanDatum D) i (positiveHalfEquiv D q x) := by
  classical
  have h := DFunLike.congr_fun
    (f := (positiveHalfEquiv D q).toAlgHom.mapMatrix.comp (Pos.skewHom D q i))
    (g := (PositiveHalf.derHom k q (RootDatum.cartanDatum D) i).comp
      (positiveHalfEquiv D q).toAlgHom) (Pos.hom_ext fun l => ?_) x
  · exact congrFun (congrFun h 0) 1
  change (Pos.skewHom D q i (theta D q l)).map (positiveHalfEquiv D q) =
    PositiveHalf.derHom k q _ i (positiveHalfEquiv D q (theta D q l))
  rw [Pos.skewHom, Pos.lift_theta, positiveHalfEquiv_theta, PositiveHalf.derHom,
    PositiveHalf.lift_theta]
  ext u v
  by_cases h : l = i <;> fin_cases u <;> fin_cases v <;>
    simp [Canon.skewMatrix, positiveHalfEquiv_theta, Canon.CartanDatum.dot, CartanDatum.pairing, h]

/-- **The right skew derivation** is the official `r_i`. -/
theorem positiveHalfEquiv_rightDeriv (i : I) (x : Pos D q) :
    positiveHalfEquiv D q (Pos.rightDeriv D q i x) =
      PositiveHalf.derRight k q (RootDatum.cartanDatum D) i (positiveHalfEquiv D q x) := by
  change positiveHalfEquiv D q (Pos.rev D q (Pos.leftDeriv D q i (Pos.rev D q x))) =
    unop (PositiveHalf.sigma k q _ (PositiveHalf.der k q _ i
      (unop (PositiveHalf.sigma k q _ (positiveHalfEquiv D q x)))))
  rw [positiveHalfEquiv_rev, positiveHalfEquiv_leftDeriv, positiveHalfEquiv_rev]

/-- The degree of a word in the root lattice is a sum of simple roots. -/
private theorem wordDegree_eq (w : List I) :
    Pos.wordDegree w =
      ((w.map fun i => Finsupp.single i 1).sum : I →₀ ℕ).mapRange (↑) Nat.cast_zero := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [Pos.wordDegree_cons, ih, List.map_cons, List.sum_cons,
      Finsupp.mapRange_add (fun m n => Nat.cast_add m n), Finsupp.mapRange_single, Nat.cast_one]

/-- **The weight spaces.**  For `ν = ∑ n_i α_i` with natural numbers `n_i`, the span of the
monomials of degree `ν` is the official weight space. -/
theorem map_degreePart (ν : I →₀ ℕ) :
    (Pos.degreePart D q (ν.mapRange (↑) Nat.cast_zero)).map
        (positiveHalfEquiv D q).toLinearMap =
      PositiveHalf.weightSpace k q (RootDatum.cartanDatum D) ν := by
  have hprod (w : List I) : positiveHalfEquiv D q (w.map (theta D q)).prod =
      (w.map (PositiveHalf.theta k q (RootDatum.cartanDatum D))).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => positiveHalfEquiv_theta D q i)
  rw [Pos.degreePart, Submodule.map_span, PositiveHalf.weightSpace]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective
      ((wordDegree_eq w).symm.trans hw), hprod w⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨_, ⟨w, wordDegree_eq w, rfl⟩, hprod w⟩

/-- For any other element `ν` of the root lattice there are no monomials of degree `ν`. -/
theorem degreePart_eq_bot_of_forall_ne {ν : I →₀ ℤ}
    (h : ∀ μ : I →₀ ℕ, μ.mapRange (↑) Nat.cast_zero ≠ ν) : Pos.degreePart D q ν = ⊥ := by
  rw [Pos.degreePart, Submodule.span_eq_bot]
  rintro _ ⟨w, hw, rfl⟩
  exact absurd ((wordDegree_eq w).symm.trans hw) (h _)

end Published3.Links
