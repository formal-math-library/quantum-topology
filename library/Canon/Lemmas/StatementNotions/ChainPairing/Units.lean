import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Mathlib.Algebra.Homology.Linear

/-!
# Elements of degree zero as chain maps

## Main results

* `StatementNotions.ChainPairing.unitHom_injective`, `StatementNotions.ChainPairing.unitHom_surjective`:
  the chain maps from the unit are given by the elements of degree zero.
* `StatementNotions.ChainPairing.unitHom_sum`: linear combinations.
* `StatementNotions.ChainPairing.unitHom_tensor_comp`: the pairing of two elements of degree zero.
-/

open CategoryTheory MonoidalCategory
open ChainFactorization FieldTheoryResults.BlobAction

universe u

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R] {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The chain map of an element of degree zero determines the element. -/
theorem unitHom_injective : Function.Injective (unitHom (X := X)) := fun e e' h => by
  have h0 := congr(($h).f 0)
  simp only [unitHom, HomologicalComplex.mkHomFromSingle_f, cancel_epi] at h0
  simpa using congr(ModuleCat.Hom.hom $h0 1)

/-- Every chain map from the unit is given by an element of degree zero. -/
theorem unitHom_surjective : Function.Surjective (unitHom (X := X)) := fun f => by
  let i := HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of R R)
  refine ⟨(i.inv ≫ f.f 0).hom 1, HomologicalComplex.from_single_hom_ext ?_⟩
  refine (HomologicalComplex.mkHomFromSingle_f _ _).trans ((Iso.eq_inv_comp i).1 ?_)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _))

/-- The chain map of a linear combination of elements of degree zero. -/
theorem unitHom_sum {ι : Type*} (u : ι →₀ R) (f : ι → X.X 0) :
    unitHom (u.sum fun i c => c • f i) = u.sum fun i c => c • unitHom (f i) := by
  let φ : X.X 0 →ₗ[R] (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ X) :=
    { toFun := unitHom
      map_add' := fun e e' => HomologicalComplex.from_single_hom_ext <| by
        simp only [unitHom, HomologicalComplex.add_f_apply, HomologicalComplex.mkHomFromSingle_f,
          ← Preadditive.comp_add]
        congr 1
        exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
      map_smul' := fun c e => HomologicalComplex.from_single_hom_ext <| by
        simp only [unitHom, HomologicalComplex.smul_f_apply, HomologicalComplex.mkHomFromSingle_f,
          RingHom.id_apply, ← Linear.comp_smul]
        congr 1
        exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp)) }
  exact (map_finsuppSum φ u _).trans (Finsupp.sum_congr fun i _ => map_smul φ _ _)

/-- The chain maps of two elements of degree zero, paired. -/
theorem unitHom_tensor_comp (e : X.X 0) (e' : Y.X 0) (f : X ⊗ Y ⟶ Z) :
    (unitHom e ⊗ₘ unitHom e') ≫ f = (λ_ _).hom ≫ unitHom (pairing f (zero_add 0) e e') := by
  have h := (unit_left_iff e f ((λ_ Y).inv ≫ unitHom e ▷ Y ≫ f)).1 (by simp) e'
  rw [h, ← unitHom_comp, tensorHom_def', Category.assoc, ← leftUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc]

end StatementNotions.ChainPairing
