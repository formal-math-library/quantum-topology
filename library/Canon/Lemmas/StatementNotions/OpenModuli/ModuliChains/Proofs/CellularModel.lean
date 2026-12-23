/-
The cellular category of open surfaces is a model of the chains on moduli spaces.
-/
import Canon.ChainFactorization.OpenCategory.Inclusion
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenSymmetry
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.DiscValues
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Flags

/-!
# The cellular model of the chains on moduli spaces

Functors that are quasi-isomorphisms on complexes of morphisms join the cellular category of open
surfaces to the category of chains on the moduli spaces of Riemann surfaces with open boundaries.
This is Lemma 6.1.7 of Costello's paper for the categories of open surfaces.

## Main results

* `ChainFactorization.nonempty_homology_cellChains_iso`: the cells compute the homology of the
  moduli spaces.
* `ChainFactorization.isHomotopyEquivalent_open`: both categories have the same field theories.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory ClosedSector DerivedExtension StatementNotions.OpenModuli

section Homology

variable (K : Type u) [Field K]

/-- The complexes of morphisms of a dg category. -/
def homComplexes (A : Type u) [Category.{u} A] [Preadditive A] [Linear K A] [ChainDGCategory K A] :
    ComplexFamily.{u, u} K (A × A) where
  obj p := ModuleCat.of K (p.1 ⟶ p.2)
  deg p := ChainDGCategory.homDeg p.1 p.2
  decomposition p := ChainDGCategory.decomposition p.1 p.2
  d p := ChainDGCategory.d p.1 p.2
  d_mem h := ChainDGCategory.d_mem h
  d_d := ChainDGCategory.d_d

variable {K} in
/-- A functor that is a quasi-isomorphism on complexes of morphisms keeps their homology. -/
theorem hasHomology_homComplexes_iff {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
    [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B]
    [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
    {f : DGSymmetricMonoidalFunctor K A B} (hf : IsQuasiFullyFaithful f) (X Y : A)
    {H : ℤ → ModuleCat.{u} K} : HasHomology (homComplexes K A) (X, Y) H ↔
      HasHomology (homComplexes K B) (f.obj X, f.obj Y) H :=
  ⟨fun h => h.map (g := mapLinear f X Y) (fun hx => f.map_mem hx) (hf X Y),
    fun h => h.comap (g := mapLinear f X Y) (fun hx => f.map_mem hx) (hf X Y)⟩

variable [CharZero K] (d : ℤ) {L : Type u}

/-- **The cells compute the homology of the moduli spaces.** Between boundary types without circles
the cellular chains have the homology of the moduli space of Riemann surfaces with coefficients in
`det^d`. -/
theorem nonempty_homology_cellChains_iso (α β : OpenBoundary L) (n : ℤ) :
    Nonempty (homology (CellChains K d L) (α.1, β.1) n ≅
      homology (moduliComplex K α.1 β.1) (det K d α β) n) := by
  have hE := isQuasiFullyFaithful_flaggedSurfacesToSurfaces (K := K)
    (SurfaceFamily.isSmooth_orientationTheory L) d
  have hW := isQuasiFullyFaithful_flaggedSurfacesToFlags (K := K) (L := L) d
  have hD := isQuasiFullyFaithful_discSystem (K := K) (L := L) (d := d)
  have hO := (orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
    bijective_classMap_orientedFamilyMap (K := K) (d := d)
  have hC := ModuliChains.isQuasiFullyFaithful_ofClasses K d L
  have hI : IsQuasiFullyFaithful (openInclusion K d L) := fun _ _ => .of_bijective
    (LinearMap.ext fun f => (openInclusion K d L).map_d f)
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  have h0 := (hasHomology_homComplexes_iff hI (⟨⟨α.1⟩, α.2⟩ : Open K d L) ⟨⟨β.1⟩, β.2⟩).2
    (hasHomology_homology (CellChains K d L) (α.1, β.1))
  have h1 := (hasHomology_homComplexes_iff hD _ _).1 h0
  have h2 := (hasHomology_homComplexes_iff hW (⟨α⟩ : OrientedCategory.ChainCategory
    (flaggedSurfaces (SurfaceFamily.orientationTheory L)) K d) ⟨β⟩).2 h1
  have h3 := (hasHomology_homComplexes_iff hO _ _).1 ((hasHomology_homComplexes_iff hE _ _).1 h2)
  exact (((hasHomology_homComplexes_iff hC _ _).1 h3).nonempty_homology_iso n).map Iso.symm

end Homology

/-- The chains on the moduli spaces of open surfaces and the cellular category of open surfaces have
homotopy equivalent categories of field theories. -/
theorem isHomotopyEquivalent_open (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    IsHomotopyEquivalent (theoryQuasiIso.{u, u, u, u} K (ModuliChains K d L))
      (theoryQuasiIso.{u, u, u, u} K (Open K d L)) :=
  have hE := isQuasiFullyFaithful_flaggedSurfacesToSurfaces
    (SurfaceFamily.isSmooth_orientationTheory L) d
  have hW := isQuasiFullyFaithful_flaggedSurfacesToFlags d
  let D := (Universal.contraction L K d).discSystem
  IsHomotopyEquivalent.trans
    (IsHomotopyEquivalent.symm (ModuliChains.isHomotopyEquivalent_orientationTheory K d L))
    (isHomotopyEquivalent_theories _ hE hW D.splitting D.surjective_functor_obj
      isQuasiFullyFaithful_discSystem)

end ChainFactorization

end
