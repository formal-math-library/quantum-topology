import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeOrbit

/-!
# The quotient by a subgroup with a retraction

Let `M` be a closed subgroup of an affine group `P` and `P → M` a homomorphism that is the identity
on `M`.  Then `P / M` is affine and one orbit: the points `p m(p)⁻¹` are a section of it.

## Main results

* `MainEquivalence.isOpenOrbit_of_retraction`: the quotient is one orbit with stabiliser `M`.
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {S : Type u} [CommRing S] [Algebra k S]

variable (ι ρ) in
/-- The quotient of a point by its image under the retraction. -/
def retractionPoint (x : Points k A S) : Points k A S :=
  x * pointsPrecomp ι (.of k S) (pointsPrecomp ρ (.of k S) x)⁻¹

/-- The quotient is a function of the point. -/
theorem pointHom_retractionPoint (x : Points k A S) (a : A) : pointHom (retractionPoint ι ρ x) a =
    pointHom x (pointHom (retractionPoint ι ρ (Points.ofAlgHom k A (AlgHom.id k A))) a) := by
  have h := pointsMap_mul_pointsPrecomp (π := ι) (pointHom x) (Points.ofAlgHom k A (AlgHom.id k A))
    (pointsPrecomp ρ (.of k A) (Points.ofAlgHom k A (AlgHom.id k A)))⁻¹
  have h₁ : HopfAlgebra.pointsMap k A (pointHom x) (Points.ofAlgHom k A (AlgHom.id k A)) = x :=
    Units.ext rfl
  have h₂ : HopfAlgebra.pointsMap k B (pointHom x) (pointsPrecomp ρ (.of k A)
      (Points.ofAlgHom k A (AlgHom.id k A))) = pointsPrecomp ρ (.of k S) x := Units.ext rfl
  rw [map_inv (HopfAlgebra.pointsMap k B (pointHom x)), h₁, h₂] at h
  exact (congrArg (fun y => pointHom y a) h).symm

variable (h : ι.comp ρ = BialgHom.id k B)

include h

/-- It does not change under right translations by the subgroup. -/
theorem retractionPoint_mul (x : Points k A S) (p : Points k B S) :
    retractionPoint ι ρ (x * pointsPrecomp ι (.of k S) p) = retractionPoint ι ρ x := by
  have h₁ : pointsPrecomp ρ (.of k S) (pointsPrecomp ι (.of k S) p) = p :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg (pointHom p) (DFunLike.congr_fun h b)))
  rw [retractionPoint, map_mul, h₁, mul_inv_rev, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rfl

/-- **A subgroup `M` with a retraction `P → M`**: the quotient `P / M` is one orbit. -/
theorem isOpenOrbit_of_retraction : IsOpenOrbit (invariantCoaction ι)
    ((Bialgebra.counitAlgHom k A).comp (rightInvariants ι).val) ι ⊤ := by
  let x₀ : Points k A A := Points.ofAlgHom k A (AlgHom.id k A)
  let ν : A →ₐ[k] rightInvariants ι := (pointHom (retractionPoint ι ρ x₀)).codRestrict _ fun a =>
    mem_rightInvariants_iff_pointHom.2 fun x p => by
      rw [← pointHom_retractionPoint, ← pointHom_retractionPoint, retractionPoint_mul h]
  have hν (b : rightInvariants ι) : ν b = b :=
    Subtype.ext (mem_rightInvariants_iff_pointHom.1 b.2 x₀ _)
  refine .of_exists_section {
    surjective := fun b => ⟨ρ b, DFunLike.congr_fun h b⟩
    comp_orbitMap := (congrArg _ (orbitMap_invariantCoaction ι)).trans (comp_val_rightInvariants ι)
    exists_comp_eq := fun {S _ _ g} hg => by
      rw [orbitMap_invariantCoaction] at hg
      have h₁ : retractionPoint ι ρ (Points.ofAlgHom k A g) = retractionPoint ι ρ 1 :=
        Units.ext (WithConv.ext (AlgHom.ext fun a => (pointHom_retractionPoint _ a).trans
          ((DFunLike.congr_fun hg (ν a)).trans (pointHom_retractionPoint 1 a).symm)))
      refine ⟨g.comp ρ, ?_⟩
      rw [retractionPoint, retractionPoint, map_one, inv_one, map_one, mul_one, map_inv,
        mul_inv_eq_one] at h₁
      exact (congrArg pointHom h₁).symm } (fun _ => by
        rw [Ideal.map_top]
        trivial) (Ideal.map_top _) fun {q} _ => ⟨1, (Ideal.ne_top_iff_one _).1 q.2.ne_top,
      (IsScalarTower.toAlgHom k (rightInvariants ι) _).comp ν, ?_⟩
  rw [orbitMap_invariantCoaction]
  exact AlgHom.ext fun b => congrArg (algebraMap (rightInvariants ι) _) (hν b)

end MainEquivalence
