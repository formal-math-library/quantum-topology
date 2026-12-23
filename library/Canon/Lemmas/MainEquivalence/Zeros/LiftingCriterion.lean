import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Affine schemes whose points lift along thickenings

An affine scheme over a ring `k` is the spectrum of a `k`-algebra. If `k` is a field, the scheme is
of finite type and its points lift along square-zero thickenings, then it is smooth.

## Main results

* `MainEquivalence.exists_iso_algSpec`: affine schemes are spectra of algebras.
* `MainEquivalence.smooth_of_exists_lift`: the infinitesimal criterion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace MainEquivalence

/-- Affine schemes over a ring are spectra of algebras. -/
theorem exists_iso_algSpec {k : Type u} [CommRing k] (T : Over (Spec (CommRingCat.of k)))
    [IsAffine T.left] :
    ∃ A : CommAlgCat.{u} k, Nonempty (T ≅ (algSpec (.of k)).obj (op A)) := by
  let f : CommRingCat.of k ⟶ Γ(T.left, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop
  let := f.hom.toAlgebra
  refine ⟨.of k Γ(T.left, ⊤), ⟨Over.isoMk T.left.isoSpec ?_⟩⟩
  change T.left.isoSpec.hom ≫ Spec.map f = T.hom
  rw [Spec.map_comp, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- **Affine schemes of finite type whose points lift along thickenings are smooth.** -/
theorem smooth_of_exists_lift {k : Type u} [Field k] (T : Over (Spec (CommRingCat.of k)))
    [IsAffine T.left] [LocallyOfFiniteType T.hom]
    (h : ∀ {R R₀ : CommAlgCat.{u} k} (π : R ⟶ R₀), Function.Surjective π.hom →
      (∀ a b, π.hom a = 0 → π.hom b = 0 → a * b = 0) →
        ∀ q₀ : (algSpec (.of k)).obj (op R₀) ⟶ T, ∃ q : (algSpec (.of k)).obj (op R) ⟶ T,
          (algSpec (.of k)).map π.op ≫ q = q₀) : Smooth T.hom := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_algSpec T
  let i : T.left ≅ Spec (.of A) := (Over.forget _).mapIso e
  have hi : i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = T.hom := Over.w e.hom
  have hi' : i.inv ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) := Over.w e.inv
  have : Algebra.FiniteType k A := by
    have h' : LocallyOfFiniteType (i.inv ≫ T.hom) := inferInstance
    rw [hi', HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h'
    exact RingHom.finiteType_algebraMap.1 h'
  have : Algebra.FormallySmooth k A := by
    refine .of_comp_surjective fun B _ _ I hI φ => ?_
    obtain ⟨q, hq⟩ := h (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) Ideal.Quotient.mk_surjective
      (fun a b ha hb => by
        have := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 ha)
          (Ideal.Quotient.eq_zero_iff_mem.1 hb)
        rwa [← pow_two, hI] at this)
      ((algSpec (.of k)).map (CommAlgCat.ofHom φ).op ≫ e.inv)
    let F := algSpec.fullyFaithful (R := CommRingCat.of k)
    let ψ : op (CommAlgCat.of k B) ⟶ op A := F.preimage (q ≫ e.hom)
    have hψ : (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op ≫ ψ = (CommAlgCat.ofHom φ).op := by
      refine F.map_injective ?_
      rw [Functor.map_comp, F.map_preimage, reassoc_of% hq, e.inv_hom_id]
      exact Category.comp_id _
    exact ⟨ψ.unop.hom, congrArg (fun f => f.unop.hom) hψ⟩
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2
      ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  rw [← hi]
  infer_instance

end MainEquivalence

end
