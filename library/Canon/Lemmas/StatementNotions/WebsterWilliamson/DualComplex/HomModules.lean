import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SystemHom
import Mathlib.Algebra.Homology.FullSubcategory

/-!
# Maps to modules over the quotients by the powers of a prime number

The complex of the maps between two complexes of Weil sheaves consists of modules over the rings
`R / ℓ ^ m`, if the second complex does.

## Main definitions and results

* `WebsterWilliamson.liftComplexes`: functors to the complexes of a full subcategory.
* `WebsterWilliamson.Adic.isModule_homSystem`
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex

namespace WebsterWilliamson

section

variable {V A : Type*} [Category* V] [Preadditive V] [Category* A] {P : ObjectProperty V}
  (H : A ⥤ CochainComplex V ℤ) (hH : ∀ K n, P ((H.obj K).X n))

/-- A functor to complexes with members in a full subcategory, as a functor to the complexes of this
subcategory. -/
def liftComplexes :
    letI : HasZeroMorphisms P.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
    A ⥤ CochainComplex P.FullSubcategory ℤ :=
  HomologicalComplex.liftFunctorObjectProperty _ H hH

/-- The inclusion of the subcategory gives the functor back. -/
def liftComplexesIso :
    letI : HasZeroMorphisms P.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
    liftComplexes H hH ⋙ P.ι.mapHomologicalComplex _ ≅ H :=
  NatIso.ofComponents (fun _ ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
    fun _ _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
      fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm

end

namespace Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- The sections of level `m` of a system of modules over the rings `R / ℓ ^ m` are killed by
`ℓ ^ m`. -/
theorem smul_section_eq_zero {V : WeilSystem S F R} (hV : IsModule ℓ V) (X : ℕ × LisseEtale S F)
    (s : ((Weil.toSheaf S F R).obj V).obj.obj (op X)) : ℓ ^ X.1 • s = 0 :=
  congr(($(hV X.1)).hom.app (op X.2) s)

theorem isModule_ofSheaf {M : Sheaf (Weil.pairTopology S F) (ModuleCat.{0} R)}
    (φ : (Weil.pairPullback S F R).obj M ≅ M) (h : ∀ X (s : M.obj.obj (op X)), ℓ ^ X.1 • s = 0) :
    IsModule ℓ (Weil.ofSheaf φ) := fun m ↦
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ h (m, p.unop) s)))

section

variable {K L : CochainComplex (Sheaf (Weil.pairTopology S F) (ModuleCat.{0} R)) ℤ} {n : ℤ}
  (hL : ∀ n X (s : (L.X n).obj.obj (op X)), ℓ ^ X.1 • s = 0) (X : ℕ × LisseEtale S F)

include hL

theorem smul_cochain_eq_zero (z : Cochain (restrictedComplex K X) (restrictedComplex L X) n) :
    ℓ ^ X.1 • z = 0 := by
  ext a b hab Y x
  obtain ⟨c, hc⟩ : ℓ ^ Y.unop.left.1 ∣ ℓ ^ X.1 := pow_dvd_pow _ Y.unop.hom.1.le
  refine (congrArg (· • (z.v a b hab).app Y x) (hc.trans (mul_comm _ c))).trans ?_
  exact (mul_smul _ _ _).trans ((congrArg (c • ·) (hL b Y.unop.left _)).trans (smul_zero c))

theorem smul_homComplex_eq_zero (s : ((homComplex K L).X n).obj.obj (op X)) : ℓ ^ X.1 • s = 0 :=
  let e := Shrink.linearEquiv R (Cochain (restrictedComplex K X) (restrictedComplex L X) n)
  e.injective (((map_nsmul e _ s).trans (smul_cochain_eq_zero hL X _)).trans (map_zero e).symm)

end

/-- The maps to a system of modules over the rings `R / ℓ ^ m` are a system of such modules. -/
theorem isModule_homSystem {H : (CochainComplex (IsModule ℓ).FullSubcategory ℤ)ᵒᵖ ×
      CochainComplex (IsModule ℓ).FullSubcategory ℤ ⥤ CochainComplex (WeilSystem S F R) ℤ}
    (h : H = ((IsModule ℓ).ι.mapHomologicalComplex _).op.prod
      ((IsModule ℓ).ι.mapHomologicalComplex _) ⋙ Weil.homSystem S F R) (P) (n : ℤ) :
    IsModule ℓ ((H.obj P).X n) := by
  subst h
  exact isModule_ofSheaf _ (smul_homComplex_eq_zero fun n ↦ smul_section_eq_zero (P.2.X n).property)

end Adic

end WebsterWilliamson
