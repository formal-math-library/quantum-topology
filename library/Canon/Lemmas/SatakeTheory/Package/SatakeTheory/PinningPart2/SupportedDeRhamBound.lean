import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.StructureModuleDual
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupFaithfulVanishing

/-!
# Holonomic modules on a small subset have no low de Rham cohomology

If a holonomic D-module lives on a closed subset of dimension at most `e` of the part of dimension
`n` of a smooth variety, `Ext^q(O_n, M)` vanishes for `q + e < n`: duality is faithful, fixes `O_n`
and keeps the module holonomic on that subset, so this is the vanishing of extensions by `O_n`.

## Main results

* `SatakeTheory.injective_duality_map`
* `SatakeTheory.subsingleton_ext_structureModuleOfDim_of_supported`
-/

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules DerivedCategory

noncomputable section

namespace SatakePackage.SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **Duality is faithful** on bounded complexes with holonomic cohomology. -/
theorem injective_duality_map
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicComplexes X A) (hB : holonomicComplexes X B) :
    Function.Injective fun f : A ⟶ B => (duality X).map f.op := by
  obtain ⟨β⟩ := nonempty_duality_duality_iso X
  intro f g h
  let A' : (holonomicComplexes X).FullSubcategory := ⟨A, hA⟩
  let B' : (holonomicComplexes X).FullSubcategory := ⟨B, hB⟩
  have hf := β.hom.naturality (X := A') (Y := B') (ObjectProperty.homMk f)
  have hg := β.hom.naturality (X := A') (Y := B') (ObjectProperty.homMk g)
  refine (cancel_epi (β.hom.app A')).1 (hf.symm.trans (Eq.trans ?_ hg))
  have h' : (duality X).map ((duality X).map f.op).op = (duality X).map ((duality X).map g.op).op :=
    congrArg (fun e => (duality X).map (Quiver.Hom.op e)) h
  exact congrArg (· ≫ β.hom.app B') h'

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable [IsAlgClosed k] [QuasiCompact X.hom] [IsSeparated X.hom]

variable (X) in
/-- The part of dimension `n` of the structure module is its own dual, in degree `0`. -/
private theorem nonempty_duality_ofDim
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (n : ℕ) :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (structureModuleOfDim X n))) ≅
      (singleFunctor _ 0).obj (structureModuleOfDim X n)) := by
  obtain ⟨X', rfl⟩ : ∃ X' : ProperComparison.SmoothVariety k, X'.obj = X :=
    ⟨⟨X, ‹_›, inferInstance, inferInstance⟩, rfl⟩
  exact LanglandsSatake.nonempty_duality_structureModuleOfDim X' n

/-- **A holonomic module on a small closed subset has no low de Rham cohomology.** -/
theorem subsingleton_ext_structureModuleOfDim_of_supported {D : Set X.left} (hD : IsClosed D)
    {n e : ℕ} (hDn : D ⊆ dimensionLocus X n) (hdim : topologicalKrullDim D ≤ (e : ℕ))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hMD : ∀ x, x ∉ D → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M)) {q : ℕ}
    (hq : q + e < n) : Subsingleton (Ext.{u} (structureModuleOfDim X n) M q) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have : IsNoetherian X.left := { }
  obtain ⟨M', hM', ⟨eM⟩⟩ := LanglandsSatake.exists_isHolonomicDModule_iso_duality hM
  obtain ⟨eO⟩ := nonempty_duality_ofDim X n
  have hMD' : ∀ x, x ∉ D → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M') :=
    fun x hx => Semipurity.isZero_stalkAb_of_isZeroOn
      (LanglandsSatake.isZeroOn_of_iso_duality hM eM (W := ⟨Dᶜ, hD.isOpen_compl⟩)
        (LanglandsSatake.isZeroOn_of_isZero_stalkAb hMD)) hx
  obtain ⟨eS⟩ := Pretriangulated.nonempty_iso_obj_shift (duality X)
    (exists_distinguished_duality_map X) ((singleFunctor _ 0).obj M) (q : ℤ)
  have hM'' := subsingleton_ext_of_supported hD hDn hdim (isHolonomicDModule_iff.1 hM').1 hMD' hq
  let O' := (singleFunctor _ 0).obj (structureModuleOfDim X n)
  have h1 : Subsingleton ((singleFunctor _ 0).obj M' ⟶ O'⟦(q : ℤ)⟧) :=
    (Ext.homEquiv (X := M') (Y := structureModuleOfDim X n) (n := q)).symm.subsingleton
  let adj := (shiftEquiv (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (q : ℤ)).symm.toAdjunction
  have h2 : Subsingleton (((singleFunctor _ 0).obj M')⟦-(q : ℤ)⟧ ⟶ O') :=
    @Equiv.subsingleton _ _ (adj.homEquiv ((singleFunctor _ 0).obj M') O') h1
  refine ⟨fun a b => Ext.homEquiv.injective (injective_duality_map ?_ ?_ ?_)⟩
  · exact LanglandsSatake.holonomicComplexes_of_module
      (isHolonomicDModule_structureModuleOfDim n)
  · exact (holonomicComplexes X).le_shift (q : ℤ) _
      (LanglandsSatake.holonomicComplexes_of_module hM)
  · rw [← cancel_epi (eS ≪≫ (shiftFunctor _ (-(q : ℤ))).mapIso eM).inv, ← cancel_mono eO.hom]
    exact h2.elim _ _

end SatakePackage.SatakeTheory

end
