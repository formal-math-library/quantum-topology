import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.Reducible.LowestWeights

/-!
# Degrees of dominant weights on Borel and Levi reductions

Let a bundle on a curve be induced from a bundle `Q` for the Levi subgroup of a dominant cocharacter
`l`, and let it have a reduction to the Borel subgroup whose degrees are not positive on the roots
that are positive on `l`. Then a dominant weight that is a character of the Levi subgroup has on the
Borel reduction at most the degree that it has on `Q`.

## Main results

* `HopfAlgebra.WeightRep.isGroupLikeElem_lowFunction`: determinants of lowest parts.
* `MainEquivalence.subsingleton_of_isDominantWeight`: the bound, for families.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
  PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {n : ℕ}
  (V : WeightRep P.torus n) (l : X →+ ℤ) (e : ℤ)

/-- The weight of the determinant of the lowest part of a representation. -/
theorem torus_lowFunction :
    P.torus (V.lowFunction l e) = AddMonoidAlgebra.single (∑ i with l (V.χ i) < e, V.χ i) 1 := by
  have h : (P.torus : H →ₐ[k] AddMonoidAlgebra k X).mapMatrix
      ((Matrix.of V.c).toSquareBlockProp fun i => l (V.χ i) < e) = Matrix.diagonal
        fun i : {i // l (V.χ i) < e} => AddMonoidAlgebra.of k X (.ofAdd (V.χ i)) := by
    refine Matrix.ext fun i j => (V.torus_c i j).trans ?_
    rw [Matrix.diagonal_apply]
    simp only [Subtype.ext_iff]
    rfl
  refine (AlgHom.map_det (P.torus : H →ₐ[k] AddMonoidAlgebra k X) _).trans ?_
  rw [h, Matrix.det_diagonal, ← map_prod, ← ofAdd_sum,
    Finset.sum_subtype (p := fun i => l (V.χ i) < e) _ (by simp)]
  rfl

/-- **The determinant of the lowest part of a representation** is a character of the Levi
subgroup. -/
theorem isGroupLikeElem_lowFunction : IsGroupLikeElem k
    (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l) (V.lowFunction l e)) where
  counit_eq_one := by
    change Coalgebra.counit (R := k) (V.lowFunction l e) = 1
    have := V.pointHom_lowFunction (l := l) (e := e) (1 : Points k H k)
    rwa [pointHom_one, V.lowMinor_one] at this
  comul_eq_tmul_self := by
    let L := H ⧸ fixedIdeal (innerAction P.torus) l
    let p : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeLeft
    let q : Points k L (L ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
    have h := V.lowMinor_mul_left (p := subgroupPoints _ p) (fun a ha =>
      subgroupPoints_vanish _ p (attractorIdeal_le_fixedIdeal _ _ ha)) e (subgroupPoints _ q)
    rw [← map_mul, ← pointHom_lowFunction, ← pointHom_lowFunction, ← pointHom_lowFunction] at h
    have h₁ : pointHom (p * q) (Ideal.Quotient.mk _ (V.lowFunction l e)) = _ := h
    rw [pointHom_mul] at h₁
    refine (DFunLike.congr_fun
      (Algebra.TensorProduct.lift_includeLeft_includeRight (R := k) (S := k) (A := L) (B := L))
      _).symm.trans (h₁.trans ?_)
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
    rw [mul_one, one_mul]
    rfl

end HopfAlgebra.WeightRep

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Borel and Levi reductions**: a bundle from a Levi bundle has no reduction to the Borel
subgroup on which a dominant character of the Levi subgroup has larger degree. -/
theorem subsingleton_of_isDominantWeight (hH : IsReductive k H) {P : BorelTorus k H Λ}
    {l : Λ →+ ℤ} (hl : P.IsDominant l) {χ : Λ} (hχ : P.IsDominantWeight χ)
    (hχl : ∀ α ∈ P.simpleRoots, ∀ c, P.IsCoroot α c → l α = 0 → c χ = 0)
    {E : BunPoint X P.ambientGroup} {d : Λ →+ ℤ} (hE : HasBorelDegree P E d)
    (hd : ∀ α ∈ P.positiveRoots, 0 < l α → d α ≤ 0)
    {Q : BunPoint X (leviGroup (innerAction P.torus) l)} {q : Λ →+ ℤ}
    (hq : ∀ (W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction P.torus) l)) (c) (ν : Λ),
      Module.finrank k W = 1 → (∀ w : W, W.coact w = w ⊗ₜ[k] c) →
        (leviBorelTorus hH P l).torus c = AddMonoidAlgebra.single ν 1 →
          HasFibreDegree (Q.torsor.associatedBundle W) (q ν))
    (hdq : q χ < d χ) {y : BunPoint X P.ambientGroup} (f : E ⟶ y) (g : leviBundle Q ⟶ y) :
    Subsingleton y.algebra := by
  obtain ⟨β, h⟩ := exists_weightRep_sum_eq hH P hl hχ hχl
  obtain ⟨r, V, hV⟩ := h ((d β - q β).toNat + 1)
  have hg := V.isGroupLikeElem_lowFunction l (1 - l χ)
  refine subsingleton_of_hasBorelDegree hH hl V (1 - l χ) (W := FDComod.characterObj _ hg)
    (Module.finrank_self k) (fun _ => rfl) hE hd (hq _ _ _ (Module.finrank_self k) (fun _ => rfl)
      (V.torus_lowFunction l (1 - l χ))) ?_ f g
  rw [← map_sum, hV, map_sub, map_sub, map_nsmul, map_nsmul]
  have := Int.self_le_toNat (d β - q β)
  simp only [nsmul_eq_mul]
  push_cast
  nlinarith

end MainEquivalence

end
