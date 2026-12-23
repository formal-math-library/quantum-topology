import Canon.Lemmas.MainEquivalence.Coefficients.KernelCone
import Canon.Lemmas.MainEquivalence.Koszul.ConeLength

/-!
# The cohomology of the cone of a map of exact functors

Let `u : U ⟶ V` be a map of exact functors between abelian categories and `K` a complex. The
cohomology of the cone of `u` on `K` is an extension of the kernel of `u` by the cokernel of `u` on
the cohomology of `K`.

## Main definitions and results

* `DerivedCategory.toConeHomology`: the cohomology of the complex maps to that of the cone.
* `DerivedCategory.exists_exact_toConeHomology`: the long exact sequence.
-/

noncomputable section

universe v v' u u'

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {U V : B ⥤ A} [U.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (u : U ⟶ V) {K L : CochainComplex B ℤ}

variable (V K) in
/-- The cohomology of the image of a complex under an exact functor. -/
def mapHomology (p : ℤ) :
    ((V.mapHomologicalComplex (.up ℤ)).obj K).homology p ≅ V.obj (K.homology p) :=
  (K.sc p).mapHomologyIso V

/-- It is natural in the complex. -/
theorem mapHomology_naturality (f : K ⟶ L) (p : ℤ) :
    homologyMap ((V.mapHomologicalComplex (.up ℤ)).map f) p ≫ (mapHomology V L p).hom =
      (mapHomology V K p).hom ≫ V.map (homologyMap f p) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor B (.up ℤ) p).map f) V

variable (K) in
/-- It is natural in the functor. -/
theorem mapHomology_app [PreservesFiniteLimits U] [PreservesFiniteColimits U] (p : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex u (.up ℤ)).app K) p ≫ (mapHomology V K p).hom =
      (mapHomology U K p).hom ≫ u.app (K.homology p) :=
  (congrArg (· ≫ (mapHomology V K p).hom) (ShortComplex.homologyMap_mapNatTrans (K.sc p) u)).trans
    ((Category.assoc _ _ _).trans (congrArg ((mapHomology U K p).hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (u.app (K.homology p) ≫ ·)
        (mapHomology V K p).inv_hom_id).trans (Category.comp_id _)))))

variable (K) in
/-- The cohomology of a complex maps to that of the cone. -/
def toConeHomology (p : ℤ) : V.obj (K.homology p) ⟶
    (mappingCone ((NatTrans.mapHomologicalComplex u (.up ℤ)).app K)).homology p :=
  (mapHomology V K p).inv ≫ homologyMap (mappingCone.inr _) p

/-- It is natural. -/
theorem toConeHomology_naturality (f : K ⟶ L) (p : ℤ) :
    V.map (homologyMap f p) ≫ toConeHomology u L p = toConeHomology u K p ≫
      homologyMap (mappingCone.map ((NatTrans.mapHomologicalComplex u (.up ℤ)).app K)
        ((NatTrans.mapHomologicalComplex u (.up ℤ)).app L) _ _
        ((NatTrans.mapHomologicalComplex u (.up ℤ)).naturality f).symm) p := by
  rw [← cancel_epi (mapHomology V K p).hom, ← Category.assoc, ← mapHomology_naturality,
    toConeHomology, toConeHomology]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← homologyMap_comp]
  congr 1
  exact (mappingCone.inr_desc _ _ _ _).symm

variable (K) in
/-- **The cohomology of the cone** of a map of exact functors lies between the cokernel and the
kernel of the map on the cohomology. -/
theorem exists_exact_toConeHomology [PreservesFiniteLimits U] [PreservesFiniteColimits U] (p : ℤ) :
    ∃ d : (mappingCone ((NatTrans.mapHomologicalComplex u (.up ℤ)).app K)).homology p ⟶
        U.obj (K.homology (p + 1)),
      (∃ w, (ShortComplex.mk (u.app (K.homology p)) (toConeHomology u K p) w).Exact) ∧
      (∃ w, (ShortComplex.mk (toConeHomology u K p) d w).Exact) ∧
      ∃ w, (ShortComplex.mk d (u.app (K.homology (p + 1))) w).Exact := by
  obtain ⟨d, ⟨w₁, h₁⟩, ⟨w₂, h₂⟩, w₃, h₃⟩ :=
    exists_exact_homology_mappingCone ((NatTrans.mapHomologicalComplex u (.up ℤ)).app K) p
  exact ⟨d ≫ (mapHomology U K (p + 1)).hom,
    exists_exact_of_iso h₁ (mapHomology U K p) (mapHomology V K p) (Iso.refl _)
      (mapHomology_app u K p) (by simp [toConeHomology]),
    exists_exact_of_iso h₂ (mapHomology V K p) (Iso.refl _) (mapHomology U K (p + 1))
      (by simp [toConeHomology]) (by simp),
    exists_exact_of_iso h₃ (Iso.refl _) (mapHomology U K (p + 1)) (mapHomology V K (p + 1))
      (by simp) (mapHomology_app u K (p + 1))⟩

end DerivedCategory

end
