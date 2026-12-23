import Canon.Lemmas.AffineGroup.Torsor.HomFamilyTwist
import Canon.Lemmas.SatakeTheory.Parabolic.Contraction
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The contraction of an attractor as a family of homomorphisms

A cocharacter of a torus contracts its attractor to the fixed points. A function on a base gives a
family of these contractions, and over the units it is the conjugation by the cocharacter.

## Main definitions and results

* `SatakeTheory.Parabolic.contractionFamily`: the family.
* `SatakeTheory.Parabolic.contractionFamily_hom_of_unit`: the family over the units.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra TensorProduct

namespace SatakeTheory.Parabolic

section Unit

variable {X R : Type*} [AddCommGroup X] (l : X →+ ℤ) [CommRing R]

/-- The point of the torus with character group `X` given by a cocharacter and a unit. -/
def cocharacterUnit (τ : Rˣ) : Multiplicative X →* R :=
  (Units.coeHom R).comp ((zpowersHom Rˣ τ).comp l.toMultiplicative)

/-- Ring maps carry the points of a cocharacter to those of the images. -/
theorem cocharacterUnit_map {S : Type*} [CommRing S] (f : R →* S) (τ : Rˣ) :
    cocharacterUnit l (τ.map f) = f.comp (cocharacterUnit l τ) :=
  MonoidHom.ext fun x => by simp [cocharacterUnit, ← map_zpow]

/-- The inverse of a point of the torus of a cocharacter. -/
theorem torusPoint_cocharacterUnit_inv {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra k R] (φ : H →ₐc[k] AddMonoidAlgebra k X) (τ : Rˣ) :
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterUnit l τ))⁻¹ =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterUnit l τ⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ((torusPoint_mul φ _ _).symm.trans
    ((congrArg _ (MonoidHom.ext fun x => ?_)).trans (torusPoint_one φ)))
  simp [cocharacterUnit]

end Unit

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- **The contraction of an attractor** by a function on the base, as a family of homomorphisms to
the group. -/
def contractionFamily {D : Type u} [CommRing D] [Algebra k D] (t : D) :
    HomFamily k (H ⧸ attractorIdeal T l) H D where
  hom δ := (subgroupPoints (attractorIdeal T l)).comp
    (MonoidHom.mk' (contract T l (δ t)) (contract_mul T l (δ t)))
  pointsMap_hom f δ g :=
    congrArg (subgroupPoints (attractorIdeal T l)) (pointsMap_contract T l f (δ t) g)

/-- A unit contracts the attractor by the action of the cocharacter. -/
theorem subgroupPoints_contract {R : Type u} [CommRing R] [Algebra k R] (τ : Rˣ)
    (g : Points k (H ⧸ attractorIdeal T l) R) :
    subgroupPoints (attractorIdeal T l) (contract T l (τ : R) g) =
      T.act (cocharacterUnit l τ) (subgroupPoints (attractorIdeal T l) g) := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => LinearMap.congr_fun (linearMap_ext_grading T
    (f := (pointHom (subgroupPoints (attractorIdeal T l) (contract T l (τ : R) g))).toLinearMap)
    (g := (pointHom (T.act (cocharacterUnit l τ)
      (subgroupPoints (attractorIdeal T l) g))).toLinearMap) fun x a ha => ?_) a))
  change pointHom (contract T l (τ : R) g) (Ideal.Quotient.mk _ a) = pointHom (T.act _ _) a
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  change _ = pointHom g (Ideal.Quotient.mk _ a) * ((τ ^ l x : Rˣ) : R)
  rcases lt_or_ge (l x) 0 with hx | hx
  · rw [mk_eq_zero_of_neg T l ha hx, map_zero, map_zero, zero_mul]
  · rw [pointHom_contract_of_mem T l _ g ha hx, mul_comm]
    congr 1
    lift l x to ℕ using hx with n
    simp

/-- **Over the units the contraction is conjugation by the cocharacter.** -/
theorem contractionFamily_hom_of_unit (φ : H →ₐc[k] AddMonoidAlgebra k X) {D R : Type u}
    [CommRing D] [Algebra k D] [CommRing R] [Algebra k R] (t : D) (δ : D →ₐ[k] R) (τ : Rˣ)
    (h : τ = δ t) (p : Points k (H ⧸ attractorIdeal (innerAction φ) l) R) :
    (contractionFamily (innerAction φ) l t).hom δ p =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterUnit l τ) *
        pointsComap (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l))
          R p *
        (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterUnit l τ))⁻¹ :=
  (congrArg (fun s => subgroupPoints _ (contract (innerAction φ) l s p)) h.symm).trans
    (subgroupPoints_contract (innerAction φ) l τ p)

/-- The vectors of the weights that are not negative on a cocharacter are tangent to its
attractor. -/
theorem exists_map_eq_of_weight [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {α : X} (hα : 0 ≤ l α)
    {ξ : PointDerivation k H} (hξ : ξ ∈ FDComod.weightSpace φ (adjointComodule k H) α) :
    ∃ η, PointDerivation.map
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) η = ξ :=
  exists_map_mkBialgHom_eq _ ((mem_idealLie_attractorIdeal _ l).2 fun _ hx _ ha =>
    toForm_eq_zero_of_weight (mem_weightSpace_adjointComodule_iff.1 hξ)
      (fun h => hα.not_gt (h ▸ hx)) ha)

end SatakeTheory.Parabolic

/-- A point of a torus acts on a vector of a weight through its character. -/
theorem HopfAlgebra.FDComod.lift_coact_torusPoint {k H X : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {M : FDComod k H}
    {α : X} {v : M} (hv : v ∈ FDComod.weightSpace φ M α) {R : Type*} [CommRing R] [Algebra k R]
    (f : M →ₗ[k] R) (σ : Multiplicative X →* R) :
    TensorProduct.lift ((LinearMap.mul k R).compl₁₂ f
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) σ).val.ofConv.toLinearMap) (M.coact v) =
      f v * σ (.ofAdd α) := by
  have h (z : M ⊗[k] H) : TensorProduct.lift ((LinearMap.mul k R).compl₁₂ f
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) σ).val.ofConv.toLinearMap) z =
      TensorProduct.lift ((LinearMap.mul k R).compl₁₂ f (AddMonoidAlgebra.lift k R X σ).toLinearMap)
        (φ.toCoalgHom.toLinearMap.lTensor M z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  rw [h, FDComod.mem_weightSpace.1 hv]
  simp

end
