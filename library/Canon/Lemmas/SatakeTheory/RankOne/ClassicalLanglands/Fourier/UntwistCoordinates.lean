import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Untwist

/-!
# Monomial presentations from coordinates along the fibres

If over an affine open the monomials in functions `ξ i` pulled back from the base present `P` on
`P₀` and each covariant derivative of a section of `P₀` is an operator on `P₀` plus `ξ i` times
it, as for the universal connection `∇ i = θ i + ξ i` in fibre coordinates, then the monomials in
the covariant derivatives present `P` as well.

## Main results

* `ClassicalLanglands.ConnectionAlong.isMonomialPresentation_of_coordinates`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

attribute [local instance] sectionsAlgebra

variable {n : ℕ} (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) {q : Z ⟶ S}
  (C : ConnectionAlong (ρ ≫ p) q P) {O : S.left.Opens}
  (hO : ρ.left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ O) (ξ : Fin n → Γ(S.left, O))

/-- A monomial in the coordinates times a section of `P₀`. -/
def coordinateMonomial (α : Fin n →₀ ℕ) : Γ(P₀, W) →+ Γ(P, ρ.left ⁻¹ᵁ W) :=
  (DistribSMul.toAddMonoidHom Γ(P, ρ.left ⁻¹ᵁ W) (pullSection q hO (∏ i, ξ i ^ α i))).comp
    (ι.app W).hom

include hv in
/-- Twisted coordinates give a monomial presentation. -/
theorem isMonomialPresentation_of_coordinates
    (hc : Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      coordinateMonomial ρ ι hO ξ α))
    (θ : Fin n → Γ(P₀, W) →+ Γ(P₀, W))
    (hθ : ∀ i (s : Γ(P₀, W)),
      C.act (preimage_le_comp_preimage p ρ h) (restrictVectorField (le_top : U ≤ ⊤) (F i))
          ((ι.app W).hom s) =
        (show Γ(P, ρ.left ⁻¹ᵁ W) from (ι.app W).hom (θ i s)) +
          pullSection q hO (ξ i) • (show Γ(P, ρ.left ⁻¹ᵁ W) from (ι.app W).hom s)) :
    IsMonomialPresentation p ρ ι h Φ hΦ F hv C := by
  let := pulledModule p P₀ h
  let := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  let h' := preimage_le_comp_preimage p ρ h
  let c := AddEquiv.ofBijective _ hc
  let j : Γ(P₀, W) →+ Γ(P, ρ.left ⁻¹ᵁ W) := (ι.app W).hom
  let a := fun i => C.act h' (restrictVectorField (le_top : U ≤ ⊤) (F i))
  let π : Γ(S.left, O) →+* Γ(Z.left, ρ.left ⁻¹ᵁ W) := pullSection q hO
  have hc₁ : ∀ α s, c (Finsupp.single α s) = π (∏ i, ξ i ^ α i) • j s := fun α s =>
    Finsupp.liftAddHom_apply_single _ _ _
  have hc₀ : ∀ s, c (Finsupp.single 0 s) = j s := fun s => by
    rw [hc₁]
    simp
  have hmul : ∀ i, (∏ l, ξ l ^ (Finsupp.single i 1 : Fin n →₀ ℕ) l) = ξ i := fun i => by
    rw [Finset.prod_eq_single i (fun l _ hl => by rw [Finsupp.single_eq_of_ne hl, pow_zero])
      (by simp), Finsupp.single_eq_same, pow_one]
  have hnabla : ∀ i α s, a i (c (Finsupp.single α s)) =
      c (Finsupp.single α (θ i s)) + c (Finsupp.single (Finsupp.single i 1 + α) s) := fun i α s =>
        by
    rw [hc₁, hc₁, hc₁]
    refine (C.act_const h' hO _ _ _).trans ?_
    refine (congrArg (π (∏ l, ξ l ^ α l) • ·) (hθ i s)).trans ?_
    rw [smul_add]
    refine congrArg (π (∏ l, ξ l ^ α l) • j (θ i s) + ·) ?_
    rw [smul_smul, ← map_mul]
    refine congrArg (fun r => π r • j s) ?_
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, hmul]
    exact mul_comm _ _
  have hθcomm : ∀ i l (s : Γ(P₀, W)), θ i (θ l s) = θ l (θ i s) := fun i l s => by
    have e : ∀ i l, a i (a l (c (Finsupp.single 0 s))) =
        c (Finsupp.single 0 (θ i (θ l s))) + c (Finsupp.single (Finsupp.single i 1) (θ l s)) +
          (c (Finsupp.single (Finsupp.single l 1) (θ i s)) +
            c (Finsupp.single (Finsupp.single i 1 + Finsupp.single l 1) s)) := fun i l => by
      rw [hnabla, map_add, hnabla, hnabla, add_zero, add_zero]
    have h₁ := (e i l).symm.trans
      ((C.act_frame_comm Φ hv h' i l _).trans (e l i))
    rw [add_comm (Finsupp.single l 1) (Finsupp.single i 1)] at h₁
    refine Finsupp.single_injective 0 (c.injective ?_)
    rw [← sub_eq_zero] at h₁ ⊢
    rw [← h₁]
    abel
  exact Φ.bijective_rightMonomials_of_coordinates (C.act_frame_smul Φ hΦ hv h')
    (C.act_frame_comm Φ hv h') (pushLinear p ρ ι h) c θ hθcomm hc₀ hnabla

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

end
