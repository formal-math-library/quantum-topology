import Canon.Lemmas.AffineGroup.Torsor.EtaleSection
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.Trivial
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.TorsorLifting.Frame

/-!
# The quotient of an affine group by a linearly reductive closed subgroup

For a surjection `π` of Hopf algebras from `H'` to `H` with `H` linearly reductive and smooth,
`Spec H' → Spec B` for the invariants `B` of right translation by `G = Spec H` is a torsor.  So it
is flat, its fibres on points are the cosets, and points of the base lift étale locally.

## Main definitions and results

* `DerivedGeometry.subgroupCoaction`: right translation by the subgroup.
* `DerivedGeometry.exists_affineCosets`: the base, with the three properties.
-/

universe u

open CategoryTheory TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H)

/-- Right translation of functions on a group by a closed subgroup, as a map of algebras. -/
def subgroupTranslate : H' →ₐ[k] H' ⊗[k] H :=
  (Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)).comp (Bialgebra.comulAlgHom k H')

/-- Right translation of functions on a group by a closed subgroup. -/
def subgroupCoaction : RightComodule k H H' :=
  RightComodule.ofAlgHom (subgroupTranslate π)
    (LinearMap.ext fun a => by
      let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
      have h₁ : ∀ z : H' ⊗[k] H', TensorProduct.assoc k H' H H
          ((subgroupTranslate π).toLinearMap.rTensor H (p.lTensor H' z)) =
          TensorProduct.map LinearMap.id (TensorProduct.map p p)
            (TensorProduct.assoc k H' H' H' ((comul (R := k) (A := H')).rTensor H' z)) := fun z =>
            by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, subgroupTranslate,
            AlgHom.toLinearMap_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
          induction comul (R := k) x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
          | tmul x₁ x₂ => simp [p]
      have h₂ : ∀ z : H' ⊗[k] H', TensorProduct.map LinearMap.id (TensorProduct.map p p)
          ((comul (R := k) (A := H')).lTensor H' z) =
            (comul (R := k) (A := H)).lTensor H' (p.lTensor H' z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
          exact congrArg (x ⊗ₜ[k] ·) (CoalgHomClass.map_comp_comul_apply π y)
      have hρ : ∀ b : H', (subgroupTranslate π).toLinearMap b = p.lTensor H' (comul b) := fun b =>
        rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hρ a, h₁, ← h₂]
      exact congrArg _ (DFunLike.congr_fun (RightComodule.self k H').coassoc a))
    (LinearMap.ext fun a => by
      let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
      have h : ∀ z : H' ⊗[k] H', (counit (R := k) (A := H)).lTensor H' (p.lTensor H' z) =
          (counit (R := k) (A := H')).lTensor H' z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => exact congrArg (x ⊗ₜ[k] ·) (CoalgHomClass.counit_comp_apply π y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact (congrArg _ (h (comul a))).trans
        (DFunLike.congr_fun (RightComodule.self k H').coact_counit a))

/-- Right translation is by algebra maps. -/
theorem isAlgebraCoaction_subgroupCoaction : (subgroupCoaction π).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- Right translation by a closed subgroup is free. -/
theorem surjective_shear_subgroupCoaction (hπ : Function.Surjective π) :
    Function.Surjective (isAlgebraCoaction_subgroupCoaction π).shear := by
  intro w
  let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
  obtain ⟨w', rfl⟩ := LinearMap.lTensor_surjective H' (g := p) hπ w
  obtain ⟨z, rfl⟩ := (HopfAlgebra.isTorsor_regular k H').bijective_relShear.2 w'
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by simp only [map_add, hx', hy']⟩
  | tmul a b =>
    refine ⟨a ⊗ₜ b, ?_⟩
    rw [IsAlgebraCoaction.shear_tmul, relShear_tmul]
    change (a ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)
      (comul b) = Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)
        ((a ⊗ₜ[k] (1 : H')) * comul b)
    rw [map_mul, Algebra.TensorProduct.map_tmul, map_one]
    rfl

/-- Translation of points by the subgroup is multiplication by their images. -/
theorem act_subgroupCoaction {T : CommAlgCat.{u} k} (x : H' →ₐ[k] T)
    (s : HopfAlgebra.Points k H T) :
    (isAlgebraCoaction_subgroupCoaction π).act x (s : WithConv (H →ₐ[k] T)) =
      (toConv x * (pointsPrecomp π T s : WithConv (H' →ₐ[k] T))).ofConv := by
  refine AlgHom.ext fun a => ?_
  rw [act_apply, AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift x _ _ (Algebra.TensorProduct.map (AlgHom.id k H')
    (π : H' →ₐ[k] H) (comul a)) = _
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [pointsPrecomp]

/-- **The cosets of a linearly reductive smooth closed subgroup are affine**: there are `B` and a
flat `ι : B → H'` whose fibres on points are the cosets, every point of which lifts étale locally.
-/
theorem exists_affineCosets [Infinite k] [Algebra.Smooth k H] (hπ : Function.Surjective π)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (B : CommAlgCat.{u} k) (ι : B →ₐ[k] H'), ι.toRingHom.Flat ∧
      (∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
        (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
          g₁⁻¹ * g₂ ∈ subgroupPoints π R) ∧
      ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
        (g : HopfAlgebra.Points k H' R'), f.hom.toRingHom.Etale ∧
          f.hom.toRingHom.FaithfullyFlat ∧
            (g : WithConv (H' →ₐ[k] R')).ofConv.comp ι = (y ≫ f).hom := by
  have hP := isAlgebraCoaction_subgroupCoaction π
  have h := hP.isTorsor_invariantSubalgebra hμ (surjective_shear_subgroupCoaction π hπ)
  have := h.faithfullyFlat
  refine ⟨CommAlgCat.of k hP.invariantSubalgebra, hP.invariantSubalgebra.val, ?_,
    fun R g₁ g₂ => ⟨fun e => ?_, fun ⟨s, hs⟩ => ?_⟩, fun R y => ?_⟩
  · exact RingHom.flat_algebraMap_iff.2
      (inferInstance : Module.Flat hP.invariantSubalgebra H')
  · let x := (g₁ : WithConv (H' →ₐ[k] R)).ofConv
    let z := (g₂ : WithConv (H' →ₐ[k] R)).ofConv
    have hxz : ∀ r : hP.invariantSubalgebra, x (algebraMap _ H' r) = z (algebraMap _ H' r) :=
      fun r => DFunLike.congr_fun e r
    let s : HopfAlgebra.Points k H R :=
      HopfAlgebra.Points.ofAlgHom k H (h.translation x z hxz).ofConv
    refine ⟨s, (eq_inv_mul_iff_mul_eq (G := HopfAlgebra.Points k H' R)).2
      (Units.ext (ofConv_injective ?_))⟩
    exact (act_subgroupCoaction π x s).symm.trans (h.act_translation x z hxz)
  · refine AlgHom.ext fun r => ?_
    have e : g₂ = g₁ * pointsPrecomp π R s := by rw [hs, mul_inv_cancel_left]
    rw [e]
    refine (act_algebraMap hP h.isInvariantOver (g₁ : WithConv (H' →ₐ[k] R)).ofConv
      (s : WithConv (H →ₐ[k] R)) r).symm.trans ?_
    rw [act_subgroupCoaction]
    rfl
  · obtain ⟨R', f, x, hf, hf', hx⟩ := h.exists_etale_point (T := R) y.hom
    exact ⟨R', f, HopfAlgebra.Points.ofAlgHom k H' x, hf, hf', AlgHom.ext hx⟩

end SatakeTheory.RankOne.DerivedGeometry
