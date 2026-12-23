import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.RationalSplitting
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Primitive
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalTensor

/-!
# Central primitive elements at `ℏ = 0`

The classical limit of `U_ℏ` of finite type has no non-zero central element which the
comultiplication followed by the multiplication doubles: such an element lies in the Lie
algebra, whose centre is zero.

## Main statements

* `Canon.FormalQuantumGroup.Classical.eq_zero_of_doubling_of_central`
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup.Classical

open FiniteType.EnvelopingPower
open UniversalEnvelopingAlgebra (ι)

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type*} [CommRing k]

omit [DecidableEq I] in
private theorem comul_generators (i : I) :
    comul D.a k (H D.a k i) = diag D.a k (H D.a k i) ∧
      comul D.a k (E D.a k i) = diag D.a k (E D.a k i) ∧
        comul D.a k (F D.a k i) = diag D.a k (F D.a k i) :=
  ⟨comul_of_mem_lieAlgebra (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)),
    comul_of_mem_lieAlgebra (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩))),
    comul_of_mem_lieAlgebra (LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩)))⟩

/-- The square of the classical limit in the square of the enveloping algebra. -/
private def toPower : Classical D.a k ⊗[k] Classical D.a k →ₐ[k]
    FiniteType.EnvelopingPower k (D.lieAlgebra k) 2 :=
  Algebra.TensorProduct.lift ((atLeg 0).comp (envelopingEquiv D k).toAlgHom)
    ((atLeg 1).comp (envelopingEquiv D k).toAlgHom)
    fun _ _ ↦ Commute.tprod (Pi.mulSingle_commute (by decide) _ _)

private theorem toPower_tmul (x y : Classical D.a k) :
    toPower (x ⊗ₜ y) = atLeg 0 (envelopingEquiv D k x) * atLeg 1 (envelopingEquiv D k y) := rfl

private theorem mulPair_toPower (t : Classical D.a k ⊗[k] Classical D.a k) :
    mulPair (toPower t) = envelopingEquiv D k (LinearMap.mul' k _ t) := by
  induction t with
  | zero => simp
  | tmul x y => simp [toPower_tmul, mulPair_atLeg]
  | add x y hx hy => simp [hx, hy]

/-- The comultiplication followed by the multiplication is the doubling of the enveloping
algebra. -/
theorem envelopingEquiv_mul'_comul (x : Classical D.a k) :
    envelopingEquiv D k (LinearMap.mul' k _ (comul D.a k x)) =
      doubling (envelopingEquiv D k x) := by
  have h : (toPower (D := D) (k := k)).comp (comul D.a k) =
      comulOne.comp (envelopingEquiv D k).toAlgHom := by
    refine algHom_ext (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_ <;>
      simp [toPower_tmul, comul_generators i, diag_apply, comulOne_ι,
        atLeg_ι, -UniversalEnvelopingAlgebra.ι_apply]
  rw [← mulPair_toPower]
  exact congrArg mulPair (DFunLike.congr_fun h x)

/-- A central element which the comultiplication followed by the multiplication doubles is
zero. -/
theorem eq_zero_of_doubling_of_central [Fintype I] [Algebra ℚ k] (hD : D.IsFiniteType)
    {x : Classical D.a k} (h2 : LinearMap.mul' k _ (comul D.a k x) = (2 : k) • x)
    (hcen : ∀ y, x * y = y * x) : x = 0 := by
  set U := UniversalEnvelopingAlgebra k (D.lieAlgebra k)
  set u : U := envelopingEquiv D k x with hu
  let ε : U →ₐ[k] k := UniversalEnvelopingAlgebra.lift k 0
  have hει : ∀ y : D.lieAlgebra k, UniversalEnvelopingAlgebra.lift k (A := k) 0 (ι k y) = 0 :=
    fun y ↦ UniversalEnvelopingAlgebra.lift_ι_apply k 0 y
  let εC : Classical D.a k →ₐ[k] k := ε.comp (envelopingEquiv D k).toAlgHom
  let G : Classical D.a k ⊗[k] Classical D.a k →ₐ[k] k :=
    Algebra.TensorProduct.lift εC εC fun _ _ ↦ Commute.all _ _
  have hG : ∀ t, εC (LinearMap.mul' k _ t) = G t := fun t ↦ by
    induction t with
    | zero => simp
    | tmul a b => simp [G]
    | add a b ha hb => simp [ha, hb]
  have hGc : G.comp (comul D.a k) = εC := by
    refine algHom_ext (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_ <;>
      simp [G, εC, ε, comul_generators i, diag_apply, hει, -UniversalEnvelopingAlgebra.ι_apply]
  have hε : ε u = 0 := by
    have e := congrArg εC h2
    rw [hG, ← AlgHom.comp_apply, hGc, map_smul, two_smul, left_eq_add] at e
    exact e
  have hd : doubling u = (2 : k) • u := by
    rw [hu, ← envelopingEquiv_mul'_comul, h2, map_smul]
  let π : U →ₗ[k] U := LinearMap.id - (Algebra.linearMap k U) ∘ₗ ε.toLinearMap
  have hmem := mem_span_ι_of_doubling (P := Unit) (fun _ ↦ LinearMap.id) doubling π
    (fun _ _ ↦ rfl) (fun _ ↦ by simp [π]) (fun _ y ↦ by
      simp [π, ε, hει, -UniversalEnvelopingAlgebra.ι_apply]) (D := u)
    (Submodule.subset_span ⟨((), u), rfl⟩) hd (by simp [π, hε])
  obtain ⟨y, hy⟩ : u ∈ LinearMap.range (ι k : D.lieAlgebra k →ₗ⁅k⁆ U).toLinearMap := by
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨⟨_, z⟩, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := SerreAlgebra.exists_ι_retraction (k := k) hD
  obtain ⟨κ, hκ⟩ := SerreAlgebra.exists_ad_leftInverse (k := k) hD
  have hy0 : y = 0 := by
    have had : LieAlgebra.ad k (D.lieAlgebra k) y = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨z', hz'⟩ := (envelopingEquiv D k).surjective (ι k z)
      have e := congrArg (envelopingEquiv D k) (hcen z')
      rw [map_mul, map_mul, hz', ← hu, ← hy] at e
      have e' : ι k ⁅y, z⁆ = 0 := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        exact sub_eq_zero.2 e
      simpa [e'] using (hr ⁅y, z⁆).symm
    simpa [had] using (hκ y).symm
  refine (envelopingEquiv D k).injective ?_
  rw [map_zero, ← hu, ← hy, hy0, map_zero]

end Canon.FormalQuantumGroup.Classical

end
