import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeOrbit
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.MainEquivalence.AffineQuotient

/-!
# Weights of the functions on the quotient of a parabolic subgroup by its Levi subgroup

Let `l` be a one-parameter group of a torus in an affine group, `P` its attractor and `M` the
subgroup of its fixed points.  The weights of the representation of `P` on the functions on `P / M`
are negative, except on the constants.

## Main results

* `MainEquivalence.IsLeviDatum.hasWeightsLE_of_functions`: quotients that kill the constants.
* `MainEquivalence.IsLeviDatum.hasWeightsLE_cokernel`: the quotient by a trivial representation.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry HopfAlgebra PositiveGradedBialgebra
  SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum φ l π ι ρ ζ)

include hD

/-- Functions of degree at most zero come from the Levi subgroup. -/
theorem IsLeviDatum.apply_of_mem_grading {x : Λ} (hx : l x ≤ 0) {a : H}
    (ha : a ∈ (innerAction φ).grading x) : ρ (ι (π a)) = π a := by
  rcases hx.lt_or_eq with h | h
  · have h₀ : a ∈ RingHom.ker π := hD.ker_eq ▸ Ideal.subset_span ⟨x, h, ha⟩
    rw [RingHom.mem_ker.1 h₀, map_zero, map_zero]
  · obtain ⟨e, e', he, he', hρ⟩ := hD.exists_bialgEquiv
    rw [← he', hρ, leviHom_of_mem _ _ ha h, he]

/-- The parts of weight at least zero of a function on `P / M` are constant. -/
theorem IsLeviDatum.exists_lTensor_coact_eq (b : rightInvariants ι) {n : ℤ} (hn : 0 ≤ n) :
    ∃ c : k, (FDComod.weightFunctional (ζ.comp ι) n).lTensor (rightInvariants ι)
      ((functionComodule (invariantCoaction ι)).coact b) = 1 ⊗ₜ c := by
  let F : AddMonoidAlgebra A ℤ →ₗ[k] A :=
    Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let g₀ : Points k A (AddMonoidAlgebra A ℤ) :=
    Points.ofAlgHom k A AddMonoidAlgebra.singleZeroAlgHom
  let θ : AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra A ℤ :=
    AddMonoidAlgebra.lift k _ ℤ (AddMonoidAlgebra.of A ℤ)
  let τ : Points k B (AddMonoidAlgebra A ℤ) :=
    Points.ofAlgHom k B (θ.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))
  let u : Points k A (AddMonoidAlgebra A ℤ) := pointsPrecomp ι (.of k (AddMonoidAlgebra A ℤ)) τ
  let y : rightInvariants ι := TensorProduct.rid k _
    ((FDComod.weightFunctional (ζ.comp ι) n).lTensor (rightInvariants ι)
      ((functionComodule (invariantCoaction ι)).coact b))
  have h₀ (w : AddMonoidAlgebra k ℤ) (r : A) :
      F (θ w * AddMonoidAlgebra.single 0 r) = w.coeff n • r := by
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add w w' h h' =>
      rw [map_add, add_mul, map_add, h, h', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
    | single m c =>
      rw [AddMonoidAlgebra.lift_single, smul_mul_assoc, map_smul, AddMonoidAlgebra.of_apply,
        AddMonoidAlgebra.single_mul_single, toAdd_ofAdd, add_zero, one_mul]
      change c • Finsupp.single m r n = Finsupp.single m c n • r
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
  have h₁ (z : A ⊗[k] rightInvariants ι) :
      F (Algebra.TensorProduct.lift (pointHom u⁻¹) (pointHom g₀) (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (AlgHom.id k A) (rightInvariants ι).val z)) =
      (TensorProduct.rid k _ ((FDComod.weightFunctional (ζ.comp ι) n).lTensor (rightInvariants ι)
        (flipCoaction z)) : rightInvariants ι) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h', AddMemClass.coe_add]
    | tmul a r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, pointHom_inv]
      exact h₀ _ _
  have hy : (y : A) = F (pointHom (u⁻¹ * g₀) b) := by
    rw [pointHom_mul, ← map_val_invariantCoact]
    exact (h₁ _).symm
  obtain ⟨h, hh⟩ := hD.surjective b
  let t (l : Λ →+ ℤ) : Multiplicative Λ →* AddMonoidAlgebra A ℤ :=
    (AddMonoidAlgebra.of A ℤ).comp (AddMonoidHom.toMultiplicative l)
  have ht : pointsPrecomp π (.of k (AddMonoidAlgebra A ℤ)) u =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (t l) := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
    refine (congrArg θ (DFunLike.congr_fun hD.comp_comp_eq a)).trans ?_
    exact DFunLike.congr_fun (f := θ.comp (AddMonoidAlgebra.mapDomainBialgHom k l : _ →ₐ[k] _))
      (g := AddMonoidAlgebra.lift k _ _ (t l)) (algHom_ext_single fun x => by
        rw [AddMonoidAlgebra.lift_single, one_smul]
        exact (congrArg θ AddMonoidAlgebra.mapDomain_single).trans
          ((AddMonoidAlgebra.lift_single ..).trans (one_smul _ _))) (φ a)
  have ht' : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (t (-l)) =
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (t l))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← torusPoint_mul, ← torusPoint_one φ]
    refine congrArg _ (MonoidHom.ext fun x => ?_)
    refine (AddMonoidAlgebra.single_mul_single ..).trans ?_
    rw [mul_one]
    refine congrArg (AddMonoidAlgebra.single · 1) (?_ : -l x.toAdd + l x.toAdd = 0)
    exact neg_add_cancel _
  have h₂ : pointHom (u⁻¹ * g₀) b = (((innerAction φ).coaction h).coeff.sum fun x a =>
      AddMonoidAlgebra.single (-l x) (π a)) := by
    have h₃ : pointsPrecomp π (.of k (AddMonoidAlgebra A ℤ)) (u⁻¹ * g₀ * u) =
        (innerAction φ).act (t (-l)) (pointsPrecomp π (.of k (AddMonoidAlgebra A ℤ)) g₀) := by
      rw [map_mul, map_mul, map_inv, ht, ← ht']
      exact congrArg _ (inv_eq_iff_eq_inv.2 ht').symm
    rw [← mem_rightInvariants_iff_pointHom.1 b.2 (u⁻¹ * g₀) τ, ← hh]
    refine (congrArg (pointHom · h) h₃).trans
      (((innerAction φ).pointHom_act_apply _ _ h).trans (Finsupp.sum_congr fun x _ => ?_))
    refine (AddMonoidAlgebra.single_mul_single ..).trans ?_
    rw [zero_add, mul_one]
    rfl
  have h₃ : ρ (ι y) = y := by
    rw [hy, h₂, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show F (AddMonoidAlgebra.single (-l x) (π (((innerAction φ).coaction h).coeff x))) = _ from
      Finsupp.single_apply]
    split_ifs with hx
    · exact hD.apply_of_mem_grading (by omega) ((innerAction φ).coeff_coaction_mem h x)
    · rw [map_zero, map_zero]
  refine ⟨Coalgebra.counit (y : A), (TensorProduct.rid k _).injective (Subtype.ext ?_)⟩
  refine h₃.symm.trans ((congrArg ρ (AlgHom.congr_fun (comp_val_rightInvariants ι) y)).trans ?_)
  rw [TensorProduct.rid_tmul]
  exact (AlgHomClass.commutes ρ _).trans (Algebra.algebraMap_eq_smul_one _)

/-- **Weights of the functions on `P / M`**: they are negative, except on the constants. -/
theorem IsLeviDatum.hasWeightsLE_of_functions {Q : Comod.{u, u, u} k A}
    {f : functionComodule (invariantCoaction ι) ⟶ Q}
    (hf : Function.Surjective (Comod.Hom.toLinearMap f))
    (h : Comod.Hom.toLinearMap f (1 : rightInvariants ι) = 0) :
    HasWeightsLE (ζ.comp ι) (-1) Q := fun n hn q => by
  obtain ⟨b, rfl⟩ := hf q
  obtain ⟨c, hc⟩ := hD.exists_lTensor_coact_eq b (n := n) (by omega)
  rw [Comod.Hom.comm_apply, ← ComoduleComplex.lTensor_rTensor]
  exact (congrArg _ hc).trans ((congrArg (· ⊗ₜ[k] c) h).trans (TensorProduct.zero_tmul _ _))

/-- The quotient of the functions on `P / M` by a trivial representation has negative weights. -/
theorem IsLeviDatum.hasWeightsLE_cokernel
    {g : (𝟙_ (FDComod.{u, u} k A)).toComod ⟶ functionComodule (invariantCoaction ι)} (hg : g ≠ 0) :
    Mono g ∧ HasWeightsLE (ζ.comp ι) (-1) (cokernel g) := by
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  let g' : k →ₗ[k] rightInvariants ι := Comod.Hom.toLinearMap g
  obtain ⟨c, hc⟩ := hD.exists_lTensor_coact_eq (g' 1) le_rfl
  have h₁ : g' 1 = c • 1 := by
    have h : (functionComodule (invariantCoaction ι)).coact (g' 1) = g' 1 ⊗ₜ 1 :=
      Comod.Hom.comm_apply g (1 : k)
    have hw : FDComod.weightFunctional (ζ.comp ι) 0 1 = 1 :=
      (congrArg (fun a => a.coeff 0) (map_one (ζ.comp ι))).trans Finsupp.single_eq_same
    have h₂ : (g' 1 ⊗ₜ[k] FDComod.weightFunctional (ζ.comp ι) 0 1 : rightInvariants ι ⊗[k] k) =
      1 ⊗ₜ c := (congrArg _ h).symm.trans hc
    simpa [hw] using congrArg (TensorProduct.rid k _) h₂
  have hg' (x : k) : g' x = (x * c) • 1 := by
    rw [mul_smul, ← h₁, ← map_smul, smul_eq_mul, mul_one]
  have hc₀ : c ≠ 0 := fun h => hg (Comod.hom_ext (LinearMap.ext fun x => (hg' x).trans (by
    rw [h, mul_zero, zero_smul]; rfl)))
  refine ⟨Comod.mono_of_injective' _ fun x y h => ?_, hD.hasWeightsLE_of_functions
    (f := cokernel.π g) ?_ ?_⟩
  · exact mul_right_cancel₀ hc₀ (smul_left_injective k (one_ne_zero (α := rightInvariants ι))
      ((hg' x).symm.trans (h.trans (hg' y))))
  · exact (ModuleCat.epi_iff_surjective ((Comod.forget k _).map (cokernel.π g))).1 inferInstance
  · have h : Comod.Hom.toLinearMap (cokernel.π g) (g' 1) = 0 :=
      LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (cokernel.condition g)) 1
    rw [h₁] at h
    exact (smul_eq_zero.1 ((map_smul (Comod.Hom.toLinearMap (cokernel.π g)) c
      (1 : rightInvariants ι)).symm.trans h)).resolve_left hc₀

end MainEquivalence
