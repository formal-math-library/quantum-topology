import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.CosetLattice
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.Lift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.Presentation
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The quotient `LG/L⁺G` as admissible lattices

The map from cosets of loops to admissible lattices is injective and, fppf locally, surjective.
As the lattices form a sheaf, it identifies the sheaf quotient `LG/L⁺G` with them.

## Main definitions

* `HopfAlgebra.MatrixModel.cosetToLattice`: the map from cosets to lattices.

## Main results

* `HopfAlgebra.MatrixModel.exists_loopQuotient_iso`: the quotient sheaf is the functor of
  admissible lattices, compatibly with the classes of loops.
-/

noncomputable section

universe u

open CategoryTheory Opposite PowerSeries AlgebraicGeometry SatakePackage.AlgebraicGeometry

namespace SatakePackage.AlgebraicGeometry

/-- A faithfully flat algebra map of finite presentation gives a covering sieve. -/
theorem generate_singleton_mem_affineFppfTopology {k : CommRingCat.{u}} {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (hf : f.hom.toRingHom.FaithfullyFlat)
    (hfp : f.hom.toRingHom.FinitePresentation) :
    Sieve.generate (Presieve.singleton f.op) ∈ affineFppfTopology k (op R) := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  let g := Spec.map (CommRingCat.ofHom f.hom.toRingHom)
  have h := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hf
  have : Flat g := (HasRingHomProperty.Spec_iff (P := @Flat)).2 h.1
  have : LocallyOfFinitePresentation g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 hfp
  have : Surjective g := ⟨h.2⟩
  exact Scheme.Hom.singleton_mem_fppfPrecoverage g

/-- A locally bijective map of presheaves of sets to a sheaf identifies the associated sheaf with
its target. -/
theorem isIso_sheafifyLift {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    {P Q : Cᵒᵖ ⥤ Type (u + 1)} (η : P ⟶ Q) [Presheaf.IsLocallyInjective J η]
    [Presheaf.IsLocallySurjective J η] (hQ : Presheaf.IsSheaf J Q) :
    IsIso (sheafifyLift J η hQ) := by
  have : J.HasSheafCompose (forget (Type (u + 1))) := ⟨fun P hP ↦ hP⟩
  have : Presheaf.IsLocallySurjective J (toSheafify J P) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  have hfac : toSheafify J P ≫ sheafifyLift J η hQ = η := toSheafify_sheafifyLift J η hQ
  let L : (presheafToSheaf J _).obj P ⟶ ⟨Q, hQ⟩ := ⟨sheafifyLift J η hQ⟩
  have : IsIso L := (Sheaf.isLocallyBijective_iff_isIso L).1
    ⟨Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J η hfac,
      Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hfac⟩
  exact inferInstanceAs (IsIso ((sheafToPresheaf J _).map L))

end SatakePackage.AlgebraicGeometry

namespace SatakePackage.HopfAlgebra.MatrixModel

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (M : MatrixModel k H)

/-- The lattice of a coset of loops, naturally in the algebra. -/
def cosetToLattice : loopCosetFunctor k H ⟶ M.latticeFunctor where
  app R := TypeCat.ofHom fun a : AffineGrassmannian k H R ↦
    ⟨cosetLattice M.isComatrix M.adjoin_eq_top a,
      isFrameLattice_cosetLattice M.isComatrix M.adjoin_eq_top a,
      isAdmissible_cosetLattice M.isComatrix M.adjoin_eq_top a⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun a ↦
    Subtype.ext (cosetLattice_map M.isComatrix M.adjoin_eq_top φ a)

/-- The map from cosets to lattices is injective. -/
theorem cosetToLattice_injective (R : CommAlgCat.{u} k) :
    Function.Injective (M.cosetToLattice.app R) := fun _ _ h ↦
  cosetLattice_injective M.isComatrix M.adjoin_eq_top (congrArg Subtype.val h)

/-- Locally distinct cosets have distinct lattices. -/
theorem isLocallyInjective_cosetToLattice :
    Presheaf.IsLocallyInjective (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
      (Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1})) :=
  Presheaf.isLocallyInjective_of_injective _ _
    fun _ _ _ h ↦ ULift.down_injective (M.cosetToLattice_injective _ (congrArg ULift.down h))

variable [Algebra.Smooth k H]

/-- Every lattice comes fppf locally from a coset. -/
theorem isLocallySurjective_cosetToLattice :
    Presheaf.IsLocallySurjective (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
      (Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1})) :=
  ⟨fun {T} x ↦ by
    obtain ⟨⟨Λ, hfr, hadm⟩⟩ := x
    obtain ⟨R', _, _, φ, hflat, hfp, g, hg⟩ :=
      exists_fppf_pointLattice M.isIntegral M.isComatrix M.adjoin_eq_top hadm hfr
    refine (affineFppfTopology (CommRingCat.of k)).superset_covering ?_
      (generate_singleton_mem_affineFppfTopology (CommAlgCat.ofHom φ) hflat hfp)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    obtain ⟨a, ha⟩ := exists_cosetLattice_eq M.isComatrix M.adjoin_eq_top g
    refine ⟨ULift.up a, ULift.down_injective (Subtype.ext ?_)⟩
    refine ha.trans (hg.symm.trans ?_)
    rfl⟩

/-- **The sheaf quotient `LG/L⁺G` is the functor of admissible lattices.** -/
theorem exists_loopQuotient_iso :
    ∃ e : loopQuotient k H ≅ M.latticeFunctor ⋙ uliftFunctor.{u + 1},
      ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
        e.hom.app R (loopQuotientPoint k H R g) =
          ULift.up (M.cosetToLattice.app R (AffineGrassmannian.ofLoop k H R g)) := by
  set J := affineFppfTopology (CommRingCat.of k)
  let P : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
    unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}
  let Q : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
    unopUnop _ ⋙ M.latticeFunctor ⋙ uliftFunctor.{u + 1}
  let η : P ⟶ Q :=
    Functor.whiskerLeft (unopUnop _) (Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1})
  have hQ : Presheaf.IsSheaf J Q :=
    (isSheaf_iff_isSheaf_of_type _ _).2 M.isSheaf_latticeFunctor
  have : Presheaf.IsLocallyInjective J η := M.isLocallyInjective_cosetToLattice
  have : Presheaf.IsLocallySurjective J η := M.isLocallySurjective_cosetToLattice
  have hfac : toSheafify J P ≫ sheafifyLift J η hQ = η := toSheafify_sheafifyLift J η hQ
  have : IsIso (sheafifyLift J η hQ) := isIso_sheafifyLift J η hQ
  let e : loopQuotient k H ≅ M.latticeFunctor ⋙ uliftFunctor.{u + 1} :=
    Functor.isoWhiskerLeft (opOp (CommAlgCat.{u} k)) (asIso (sheafifyLift J η hQ))
  refine ⟨e, fun R g ↦ ?_⟩
  have h : ∀ z : P.obj (op (op R)),
      (sheafifyLift J η hQ).app (op (op R)) ((toSheafify J P).app (op (op R)) z) =
        η.app (op (op R)) z :=
    fun z ↦ congrArg (fun f : P.obj (op (op R)) ⟶ Q.obj (op (op R)) ↦ f z)
      (NatTrans.congr_app hfac (op (op R)))
  exact h ⟨AffineGrassmannian.ofLoop k H R g⟩

end SatakePackage.HopfAlgebra.MatrixModel

end
