import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Models.FurtherTheory.DerivedInfinityCategory.Rectification
import Canon.SatakeTheory.GroundLinear

/-!
# Linear functors from actions

A map out of the operator category of the action of complexes of `k`-modules on complexes of
`A`-modules that keeps tensor products and inverts quasi-isomorphisms induces a linear functor on
the derived infinity-category.

## Main results

* `SatakeTheory.exists_isGroundLinear`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  CobordismGeneral.Localisation

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A single complex of `A`-modules lies over the set with one element. -/
theorem nerveMap_single_toNFin : nerveMap (ActionTuple.single k A) ≫ ActionTuple.toNFin k A =
    SSet.const (NFin.pt.{u + 1} 1) := by
  ext d F
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable [Algebra ℚ k] {Y : Prestack k}

/-- **An action induces a linear functor.** -/
theorem exists_isGroundLinear
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k)))
    {Λ : nerve (ActionTuple k A) ⟶ (QCohTensor Y : SSet.{u + 1})}
    (hΛ : IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y) Λ)
    (hcomplexes : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap (ActionTuple.ofComplexes k A) ≫ Λ) (V ≫ pullback (toPoint Y)))
    (hinv : ∀ ⦃K L : ChainComplex (ModuleCat.{u} A) ℤ⦄ (f : K ⟶ L), QuasiIso f →
      InvertsEdge Λ (ComposableArrows.mk₁ ((ActionTuple.single k A).map f))) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1}),
      IsGroundLinear E ∧ AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫ Λ)
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) := by
  have := hcomplexes.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (QCohTensor Y : SSet.{u + 1}) := quasicategory_of_innerFibration (qcohProj Y)
  let single := (IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A
  have hproj : (nerveMap single ≫ Λ) ≫ qcohProj Y = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hΛ.1]
    exact congrArg (nerveMap (IsFibrantComplex (ModuleCat.{u} A)).ι ≫ ·) nerveMap_single_toNFin
  let G : nerve (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory ⟶ (QCoh Y : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap single ≫ Λ) (range_le_fibre _ _ _ hproj)
  obtain ⟨E, hE⟩ := exists_extension (isLocalizationAt_derivedOfFibrant (ModuleCat.{u} A))
    inferInstance G fun e he => by
      let f := (e : ComposableArrows (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory 1).hom
      let e₀ : (nerve (ActionTuple k A)) _⦋1⦌ := ComposableArrows.mk₁ (single.map f)
      have hG' : (G.app _ e).1 = Λ.app _ e₀ := congrArg (Λ.app _)
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      obtain ⟨e', he', h⟩ := exists_invertible_fibre_edge (q := qcohProj Y) (s := NFin.pt 1)
        (hinv f.hom he) ((congrArg ((qcohProj Y).app _) hG'.symm).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hproj _) e))
      obtain ⟨I⟩ := h.nonempty_invStruct
      exact (Subtype.ext (he'.trans hG'.symm) : e' = G.app _ e) ▸ ⟨I.ofEq rfl⟩
  have h : AreNaturallyEquivalentOver (qcohProj Y) (nerveMap single ≫ Λ)
      (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) :=
    AreNaturallyEquivalent.comp_fibre_ι (areNaturallyEquivalent_of_natEquiv (natEquiv_symm hE))
  exact ⟨E, ⟨V, Λ, hV, hΛ, hcomplexes, hinv, h⟩, h⟩

end SatakeTheory
