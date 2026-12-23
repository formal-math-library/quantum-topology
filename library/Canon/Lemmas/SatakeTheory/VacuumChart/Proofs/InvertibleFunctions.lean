import Canon.Lemmas.Algebra.Homology.RegularQuotient
import Canon.Lemmas.RingTheory.Flat.ExactCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.DivisorVanishing

/-!
# Functions that are invertible on a complex

Let the restrictions of a complex over the differential operators of a smooth algebra to locally
closed subschemes that contain all points of the zeros of a function be zero. Then the function acts
bijectively on the cohomology modules of the complex.

## Main results

* `SatakeTheory.CoarseFunctor.exactWith_of_isZero_derivedPullback`: the restrictions are the complex
  with coefficients.
* `SatakeTheory.CoarseFunctor.bijective_mulOperator_of_forall_isPrime`
-/

noncomputable section

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals DerivedCategory CochainComplex
open HomologicalComplex hiding homologyFunctor
open SatakeTheory.CoarseFunctor.Joint (derivedPullback isInverseImageAlong_derivedPullback)

/-- A scalar is bijective on the cohomology if it is so on cycles up to boundaries. -/
theorem CochainComplex.bijective_smul_homology {R : Type u} [Ring R]
    {K : CochainComplex (ModuleCat.{v} R) ℤ} {r : R} {i : ℤ}
    (h : ∀ x, K.d (i + 1) (i + 1 + 1) x = 0 →
      ((∃ y, K.d i (i + 1) y = r • x) → ∃ y, K.d i (i + 1) y = x) ∧
        ∃ z y, K.d (i + 1) (i + 1 + 1) z = 0 ∧ r • z + K.d i (i + 1) y = x) :
    Function.Bijective fun x : K.homology (i + 1) => r • x := by
  refine ⟨(injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ r)).2 fun x hx => ?_,
    fun x => ?_⟩ <;> obtain ⟨z, rfl⟩ := exists_homologyπ_apply _ x
  · rw [DistribSMul.toAddMonoidHom_apply, ← map_smul, homologyπ_add_one_apply_eq_zero_iff,
      map_smul] at hx
    exact (homologyπ_add_one_apply_eq_zero_iff i z).2 ((h _ (d_iCycles_apply _ _ z)).1 hx)
  · obtain ⟨z', y, hz', hy⟩ := (h _ (d_iCycles_apply _ _ z)).2
    obtain ⟨z', rfl⟩ := exists_iCycles_apply (i + 1) z' (by rwa [CochainComplex.next])
    refine ⟨K.homologyπ (i + 1) z', sub_eq_zero.1 ?_⟩
    dsimp only
    rw [← map_smul, ← map_sub, homologyπ_add_one_apply_eq_zero_iff]
    exact ⟨-y, by rw [map_neg, map_sub, map_smul, ← hy, sub_add_cancel_left]⟩

namespace SatakeTheory.CoarseFunctor

attribute [local instance] functionsModule

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- A complex with zero restriction to an algebra is exact with coefficients in that algebra. -/
theorem exactWith_of_isZero_derivedPullback
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {B : Type u} [CommRing B]
    [Algebra k B] (g : A →ₐ[k] B) (h : Limits.IsZero ((derivedPullback g).obj L)) :
    letI := g.toRingHom.toAlgebra
    FlatComplex.ExactWith (fun i j =>
      functionsMap ((SemifreeResolution.complex (Q.objPreimage L)).d i j)) B := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback g
  let P := (PointModels.inverseImageComplexes k A B).obj
    (SemifreeResolution.complex (Q.objPreimage L))
  have h0 : Limits.IsZero (Q.obj P) := h.of_iso
    ((e.app _).symm ≪≫ (derivedPullback g).mapIso (Q.objObjPreimageIso L))
  rw [DerivedCategory.isZero_Q_obj_iff_exactAt] at h0
  intro i j l hi hj
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((exactAt_iff' P i j l (by simp [← hi]) (by simp [← hj])).1 (h0 j))

/-- **Functions that are invertible on a complex.** -/
theorem bijective_mulOperator_of_forall_isPrime {h : A}
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hL : ∀ (p : Ideal A) [p.IsPrime], h ∈ p → ∃ f ∉ p, Limits.IsZero ((derivedPullback
      ((IsScalarTower.toAlgHom k (A ⧸ p) (Localization.Away (Ideal.Quotient.mk p f))).comp
        (Ideal.Quotient.mkₐ k p))).obj L)) (q : ℤ) :
    Function.Bijective fun x : (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) q).obj L
      => mulOperator (k := k) h • x := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let P := SemifreeResolution.complex (Q.objPreimage L)
  have hP (n : ℤ) : Module.Flat A (P.X n) :=
    Transforms.flat_finsupp _ (have := projective_free k A; inferInstance) _
  have hd (i j l : ℤ) : functionsMap (P.d j l) ∘ₗ functionsMap (P.d i j) = 0 :=
    LinearMap.ext fun x => congrArg (fun g : P.X i ⟶ P.X l => g x) (P.d_comp_d i j l)
  have hp {p : Ideal A} [p.IsPrime] {f : A} (hf : f ∉ p) {B : Type u} [CommRing B] [Algebra k B]
      [Algebra (A ⧸ p) B] [IsScalarTower k (A ⧸ p) B]
      [IsLocalization.Away (Ideal.Quotient.mk p f) B] (hB : Limits.IsZero ((derivedPullback
        ((IsScalarTower.toAlgHom k (A ⧸ p) B).comp (Ideal.Quotient.mkₐ k p))).obj L)) :=
    let := ((IsScalarTower.toAlgHom k (A ⧸ p) B).comp (Ideal.Quotient.mkₐ k p)).toRingHom.toAlgebra
    have : IsScalarTower A (A ⧸ p) B := .of_algebraMap_eq fun _ => rfl
    FlatComplex.exactWith_quotient hd hf (exactWith_of_isZero_derivedPullback _ hB)
  have hM (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (hM : h ∈ Module.annihilator A M) :
      FlatComplex.ExactWith (fun i j => functionsMap (P.d i j)) M :=
    FlatComplex.exactWith_of_le_annihilator hd (I := Ideal.span {h}) (fun p _ hI => by
      obtain ⟨f, hf, hB⟩ := hL p (hI (Ideal.mem_span_singleton_self h))
      exact hp hf hB) ((Ideal.span_singleton_le_iff_mem _).2 hM)
  obtain ⟨i, rfl⟩ : ∃ i, i + 1 = q := ⟨q - 1, sub_add_cancel q 1⟩
  have hq : Function.Bijective fun x : P.homology (i + 1) => mulOperator (k := k) h • x :=
    bijective_smul_homology fun x hx =>
      FlatComplex.exists_of_smul_eq_and_exists_smul_add hd hM rfl rfl hx
  have := SemifreeResolution.quasiIso_π (Q.objPreimage L)
  let v := (asIso (homologyMap (SemifreeResolution.π (Q.objPreimage L)) (i + 1)) ≪≫
      (homologyFunctorFactors _ (i + 1)).symm.app _ ≪≫
        (homologyFunctor _ (i + 1)).mapIso (Q.objObjPreimageIso L)).toLinearEquiv
  have h1 : (fun x => mulOperator (k := k) h • x) ∘ v = v ∘ fun x => mulOperator (k := k) h • x :=
    funext fun x => (v.map_smul _ x).symm
  exact (v.bijective.of_comp_iff _).1 (h1 ▸ v.bijective.comp hq)

end SatakeTheory.CoarseFunctor

end
