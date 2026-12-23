import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValuesAlong

/-!
# Covectors of affine schemes

The covectors of an affine scheme at a point are the functionals on its tangent vectors there.

## Main definition

* `SatakeTheory.MainEquivalence.IsSchemeCovector`: covectors of a crystal on a scheme.

## Main result

* `SatakeTheory.MainEquivalence.exists_schemeCovector`: functionals on the tangent vectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- A covector of a scheme **belongs to a crystal** on which an algebra acts. -/
def IsSchemeCovector {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {A : Type u} [CommRing A] [Algebra k A] {Z : Over (Spec (CommRingCat.of k))}
    {K : CommAlgCat.{u} k} [IsDomain K] {M : SchemeCrystals Z} (β : A →ₐ[k] End M) (χ : A →ₐ[k] K)
    {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} (θ : FunctorCovector z) : Prop :=
  Joint.IsCharacteristic (X := .ofFunctor ((Scheme.schemePoints (.of k)).obj Z))
    (x := (⟨K, z⟩ : ((Scheme.schemePoints (.of k)).obj Z).Elements)) β χ θ

variable {k : Type u} [Field k] {R K : CommAlgCat.{u} k}

/-- **Functionals on the tangent vectors of an affine scheme** at a point are covectors. -/
theorem exists_schemeCovector (z : R ⟶ K) (φ : tangentVectors z.hom →ₗ[K] K) :
    ∃ θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z),
      ∀ D, θ.toFun (toPoint z) D = φ D := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  let F := (Scheme.schemePoints (.of k)).obj (testScheme R)
  let r (w : F.Elements) : R ⟶ w.1 := ((algSpec (CommRingCat.of k)).preimage w.2).unop
  have hr (w : F.Elements) : testHom (r w) = w.2 := (algSpec (CommRingCat.of k)).map_preimage _
  have hw {w w' : F.Elements} (m : w ⟶ w') : r w ≫ m.1 = r w' := by
    refine Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective ?_)
    rw [op_comp, Functor.map_comp]
    exact (congrArg (_ ≫ ·) (hr w)).trans (m.2.trans (hr w').symm)
  have hz : r ⟨K, testHom z⟩ = z :=
    Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective (hr _))
  have h₁ : r ⟨R, 𝟙 _⟩ = 𝟙 _ :=
    Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective
      ((hr _).trans ((algSpec (CommRingCat.of k)).map_id _).symm))
  have hp {w : F.Elements} (g : w ⟶ ⟨K, testHom z⟩) (a) : g.1.hom ((r w).hom a) = z.hom a :=
    congrArg (fun f : R ⟶ K => f.hom a) ((hw g).trans hz)
  let c {w : F.Elements} (g : w ⟶ ⟨K, testHom z⟩) :
      tangentVectors g.1.hom →ₗ[K] tangentVectors z.hom :=
    { toFun := fun D => ⟨D.1 ∘ₗ (r w).hom.toLinearMap, comp_mem_tangentVectors _ D.2 (hp g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨fun w g => (φ ∘ₗ c g : tangentVectors g.1.hom →ₗ[K] K),
    fun w w' m g D => congrArg φ (Subtype.ext (LinearMap.ext fun a => ?_))⟩,
      fun D => congrArg φ (Subtype.ext (LinearMap.ext fun a => ?_))⟩
  · exact congrArg (fun f : R ⟶ w'.1 => D.1 (f.hom a)) (hw m)
  · exact congrArg (fun f : R ⟶ R => D.1 (f.hom a)) h₁

end SatakeTheory.MainEquivalence

end
