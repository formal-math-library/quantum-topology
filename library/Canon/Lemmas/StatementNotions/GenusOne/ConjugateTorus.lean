/-
A torus that commutes with a conjugate of a regular point.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant

/-!
# Tori that commute with a regular point

Let a torus of a reductive group commute with a point that is conjugate to a regular point of a
maximal torus. Then the same element conjugates the torus into the maximal one, and the embedding
comes from a surjective map of the character lattices.

## Main results

* `StatementNotions.GenusOne.exists_bialgHom_comp_eq`: maps of bialgebras factor through surjective
  ones.
* `StatementNotions.GenusOne.exists_conj_torusPoints_mapDomain`: conjugation into the maximal torus.
-/

open AddMonoidAlgebra AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

/-- A map of bialgebras factors through a surjective one if it is zero where the latter is. -/
theorem exists_bialgHom_comp_eq {k A B C : Type*} [CommRing k] [CommRing A] [Bialgebra k A]
    [CommRing B] [Bialgebra k B] [CommRing C] [Bialgebra k C] {π : A →ₐc[k] B}
    (hπ : Function.Surjective π) {ψ : A →ₐc[k] C} (h : ∀ a, π a = 0 → ψ a = 0) :
    ∃ f : B →ₐc[k] C, f.comp π = ψ := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := (π : A →ₐ[k] B)) hπ
  let f : B →ₐ[k] C := (Ideal.Quotient.liftₐ _ (ψ : A →ₐ[k] C) h).comp e.symm.toAlgHom
  have hf (a : A) : f (π a) = ψ a :=
    congrArg (Ideal.Quotient.liftₐ _ (ψ : A →ₐ[k] C) h) (e.symm_apply_apply (Ideal.Quotient.mk _ a))
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, BialgHom.ext hf⟩
  · refine (AlgHom.cancel_right (f := (π : A →ₐ[k] B)) hπ).1 (AlgHom.ext fun a => ?_)
    exact (congrArg _ (hf a)).trans ((CoalgHomClass.counit_comp_apply ψ a).trans
      (CoalgHomClass.counit_comp_apply π a).symm)
  · refine (AlgHom.cancel_right (f := (π : A →ₐ[k] B)) hπ).1 (AlgHom.ext fun a => ?_)
    refine Eq.trans ?_ ((CoalgHomClass.map_comp_comul_apply ψ a).trans (congrArg _ (hf a)).symm)
    refine (congrArg (Algebra.TensorProduct.map f f)
      (CoalgHomClass.map_comp_comul_apply π a).symm).trans ?_
    generalize Coalgebra.comul (R := k) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => exact congrArg₂ (· ⊗ₜ ·) (hf b) (hf c)
    | add x y hx hy => simp only [map_add, hx, hy]

/-- **A torus that commutes with a conjugate of a regular point** is conjugate into the maximal
torus of the regular point, by the same element. -/
theorem exists_conj_torusPoints_mapDomain {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FiniteType ℂ H] {Λ X Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    {R : RootDatum ι Λ Y} {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (F : RootDecomposition φ₀ R)
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} (hφ : Function.Surjective φ) {g y : Points ℂ H ℂ}
    {σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hσ : ∀ i, characterValue (R.root i) σ ≠ 1)
    (hy : g * y * g⁻¹ = torusPoints φ₀ σ)
    (h : ∀ s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, Commute y (torusPoints φ s)) :
    ∃ b : Λ →+ X, Function.Surjective b ∧ ∀ s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
      g * torusPoints φ s * g⁻¹ = torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ b) s) := by
  obtain ⟨_, _⟩ := finiteType_connectedSpace_addMonoidAlgebra ℂ X
  let ρ : _root_.Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) :=
    lieAdjointRepresentation ℂ H
  -- conjugation with `y` does not move the torus
  have h1 : φ.comp (pointConjugationHom y.hom) = φ := BialgHom.ext fun f =>
    sub_eq_zero.1 (eq_zero_of_forall_point (k := ℂ) fun s => by
      have h2 : y * torusPoints φ (.of s) * y⁻¹ = torusPoints φ (.of s) := by
        rw [(h _).eq, mul_inv_cancel_right]
      rw [map_sub, sub_eq_zero]
      exact (HopfAlgebra.apply_conj y _ f).symm.trans
        (congrArg (fun z : Points ℂ H ℂ => z.hom f) h2))
  have h2 (x) : ρ y (PointDerivation.map φ x) = PointDerivation.map φ x :=
    PointDerivation.ext fun f => congrArg _ (DFunLike.congr_fun h1 f)
  let ψ := φ.comp (pointConjugationHom g.hom)
  have h3 (x) : ρ g (PointDerivation.map φ x) ∈ (PointDerivation.map φ₀).range :=
    mem_range_of_adjoint_eq F hσ <| by
      change ρ (torusPoints φ₀ σ) _ = _
      rw [← hy, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
        Module.End.mul_apply, h2]
  have hψ (s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) (f : H) :
      (g * torusPoints φ s * g⁻¹).hom f = s.hom (ψ f) := HopfAlgebra.apply_conj g _ f
  obtain ⟨f, hf⟩ := exists_bialgHom_comp_eq F.surjective (ψ := ψ) fun a ha =>
    eq_zero_of_forall_point (k := ℂ) fun s => by
      obtain ⟨τ, hτ⟩ := exists_conj_torusPoints_eq F.surjective h3 (.of s)
      refine (hψ (.of s) a).symm.trans ?_
      rw [hτ]
      exact (congrArg τ.hom ha).trans (map_zero _)
  obtain ⟨b, rfl⟩ := (mapDomainBialgHomEquiv (R := ℂ)).surjective f
  refine ⟨b, fun x => ?_, fun s => ?_⟩
  · have hs : Function.Surjective ψ := hφ.comp (pointConjugationEquiv g.hom).surjective
    obtain ⟨a, ha⟩ := hs (single x 1)
    by_contra h4
    have h5 : Finsupp.mapDomain b (φ₀ a).coeff x = (single x (1 : ℂ)).coeff x :=
      congrArg (fun p => p.coeff x) ((DFunLike.congr_fun hf a).trans ha)
    rw [Finsupp.mapDomain_of_notMem_range _ _ h4] at h5
    simp at h5
  · refine Points.ext fun f => (hψ s f).trans ?_
    exact congrArg s.hom (DFunLike.congr_fun hf f).symm

end StatementNotions.GenusOne

end
