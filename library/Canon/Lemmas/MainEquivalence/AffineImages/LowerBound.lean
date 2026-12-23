import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension

/-!
# Lower bounds for left adjoints from injective dimension

Let an exact functor send injective objects to objects of injective dimension at most `d`.  Then its
partial left adjoint on derived categories lowers the degrees of an object by at most `d`, without
any finiteness.

## Main results

* `DerivedCategory.isGE_of_hasInjectiveDimensionLT`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits SatakeTheory.CoarseFunctor

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory.{w} A]

/-- An object of the derived category maps to an object with injective homology, zero in degrees
from `b` on, by monomorphisms on the homology in degrees below `b`. -/
theorem exists_hom_mono_homology_lt (C : DerivedCategory A) (b : ℤ) :
    ∃ (E : DerivedCategory A) (φ : C ⟶ E), (∀ j, Injective ((homologyFunctor A j).obj E)) ∧
      (∀ j, b ≤ j → IsZero ((homologyFunctor A j).obj E)) ∧
      ∀ j, j < b → Mono ((homologyFunctor A j).map φ) := by
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (C ≅ Q.obj N) := ⟨Q.objPreimage C, ⟨(Q.objObjPreimageIso C).symm⟩⟩
  have h (j : ℤ) : ∃ (I : A) (f : N.homology j ⟶ I), Injective I ∧ (b ≤ j → IsZero I) ∧
      (j < b → Mono f) := by
    obtain hj | hj := lt_or_ge j b
    · exact ⟨_, Injective.ι _, inferInstance, fun h => (hj.not_ge h).elim, fun _ => inferInstance⟩
    · exact ⟨_, 0, (isZero_zero A).injective, fun _ => isZero_zero A, fun h => (h.not_ge hj).elim⟩
  choose I f hI hI' hf using h
  let E : CochainComplex A ℤ := { X := I, d := fun _ _ => 0 }
  have : ∀ j, Injective (E.X j) := hI
  obtain ⟨φ, hφ⟩ := exists_hom_of_homology N E (fun _ _ => rfl) f
  choose ε hε using hφ
  let i (j : ℤ) : (homologyFunctor A j).obj (Q.obj E) ≅ I j :=
    (homologyFunctorFactors A j).app E ≪≫ ε j
  refine ⟨Q.obj E, e.hom ≫ Q.map φ, fun j => Injective.of_iso (i j).symm (hI j),
    fun j hj => (hI' j hj).of_iso (i j), fun j hj => ?_⟩
  have := hf j hj
  have key : (homologyFunctor A j).map (Q.map φ) = (homologyFunctorFactors A j).hom.app N ≫
      (HomologicalComplex.homologyFunctor A _ j).map φ ≫ (homologyFunctorFactors A j).inv.app E :=
    (NatIso.naturality_2 (homologyFunctorFactors A j) φ).symm
  have : Mono ((HomologicalComplex.homologyFunctor A _ j).map φ) := by
    change Mono (HomologicalComplex.homologyMap φ j)
    rw [(Iso.eq_comp_inv (ε j)).2 (hε j)]
    infer_instance
  rw [Functor.map_comp, key]
  infer_instance

variable {B : Type u'} [Category.{v'} B] [Abelian B] [EnoughInjectives B]
  [HasDerivedCategory.{w'} B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- **Lower bound for left adjoints from injective dimension.** -/
theorem isGE_of_hasInjectiveDimensionLT {d : ℕ}
    (hG : ∀ I : A, Injective I → HasInjectiveDimensionLT (G.obj I) (d + 1))
    {M : DerivedCategory B} {C : DerivedCategory A} (η : M ⟶ G.mapDerivedCategory.obj C)
    (hη : ∀ (E : DerivedCategory A) (φ : C ⟶ E), η ≫ G.mapDerivedCategory.map φ = 0 → φ = 0)
    {a : ℤ} [M.IsGE a] : C.IsGE (a - d) := by
  obtain ⟨E, φ, hE, hE', hφ⟩ := exists_hom_mono_homology_lt C (a - d)
  let i (j : ℤ) : G.obj ((homologyFunctor A j).obj E) ≅
      (homologyFunctor B j).obj (G.mapDerivedCategory.obj E) :=
    ((G.mapDerivedHomologyIso j).app E).symm
  have : (G.mapDerivedCategory.obj E).IsLE (a - d - 1) := (isLE_iff _ _).2 fun j hj =>
    (G.map_isZero (hE' j (by omega))).of_iso (i j).symm
  have := subsingleton_hom_of_hasInjectiveDimensionLT (d + 1) (a := a) (b := a - d - 1)
    (by push_cast; omega) M (G.mapDerivedCategory.obj E) fun j =>
      have := hG _ (hE j)
      hasInjectiveDimensionLT_of_iso (i j) (d + 1)
  obtain rfl := hη E φ (Subsingleton.elim _ _)
  refine (isGE_iff _ _).2 fun j hj => ?_
  have := hφ j hj
  exact IsZero.of_mono_eq_zero ((homologyFunctor A j).map (0 : C ⟶ E)) (Functor.map_zero ..)

end DerivedCategory
