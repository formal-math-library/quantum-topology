import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ModuleTransposition
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.TestClasses

/-!
# Cell modules

The intermediate extensions of the structure sheaves of irreducible subvarieties are simple,
self-dual and holonomic, their endomorphisms are the scalars and their external products are of the
same kind.  The functions have no classes with values in one below its codimension, and a line of
them in this degree.

## Main definitions and results

* `SatakeTheory.IsCellModule`
* `SatakeTheory.isCellModule_structureModule`: the functions.
* `SatakeTheory.IsCellModule.externalProduct`: products.
* `SatakeTheory.IsCellModule.exists_ext`: the class out of the functions.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsSatake TopologicalSpace

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra operatorsRing smooth_prod

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- **A cell module**: a simple module that is the intermediate extension of the structure sheaf of
an irreducible subvariety. -/
structure IsCellModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop where
  isSimple : IsSimpleDModule M
  exists_locus : ∃ Z, IsLocallyClosed Z ∧ IsIrreducible Z ∧ IsIntermediateExtensionOfStructure X Z M

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

namespace IsCellModule

variable (hM : IsCellModule X M)

include hM

/-- Cell modules are holonomic. -/
theorem isHolonomicDModule : IsHolonomicDModule M :=
  isHolonomic_of_isIntermediateExtension hM.exists_locus.choose_spec.2.2

/-- Cell modules are not zero. -/
theorem not_isZero : ¬ IsZero M := fun h => by
  obtain ⟨hq, _⟩ := hM.isSimple
  exact id_nonzero (⟨M, hq⟩ : DModule X) (ObjectProperty.hom_ext _ (h.eq_of_src _ _))

variable [IsAlgClosed k] [Smooth X.hom]

/-- **The endomorphisms of a cell module are the scalars.** -/
theorem exists_smul_id_eq (e : M ⟶ M) : ∃ r : k, r • 𝟙 M = e := by
  obtain ⟨-, Z, hZ, hZi, hM⟩ := hM
  exact (exists_eq_smul_id_of_isIntermediateExtension hZ hZi hM e).imp fun _ => Eq.symm

/-- **Cell modules are self-dual.** -/
theorem nonempty_dual [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [CompactSpace X.left] : Nonempty ((dualTransposition X).Dual M) := by
  obtain ⟨-, Z, hZ, hZi, hM⟩ := hM
  exact nonempty_dual_of_isIntermediateExtension hZ hZi hM

/-- **External products of cell modules** are cell modules. -/
theorem externalProduct [Smooth Y.hom] [CompactSpace (X ⨯ Y).left] (hN : IsCellModule Y N) :
    IsCellModule (X ⨯ Y) (((LanglandsSatake.externalProduct X Y).obj M).obj N) := by
  obtain ⟨-, S, hS, hSi, hM⟩ := hM
  obtain ⟨-, T, hT, hTi, hN⟩ := hN
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_externalProduct hS hSi hT hTi hM hN
  refine ⟨isSimpleDModule_externalProduct hS hSi hT hTi hM hN, _, ?_, hi, h⟩
  exact (hS.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous).inter
    (hT.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)

/-- **The class out of the functions**: in the least degree there is one class of the functions with
values in a cell module up to scalars. -/
theorem exists_ext [IsSeparated X.hom] [QuasiCompact X.hom] :
    ∃ (c : ℕ) (x : Ext.{u} (structureModule X) M c), x ≠ 0 ∧
      (∀ q < c, Subsingleton (Ext.{u} (structureModule X) M q)) ∧
      ∀ y : Ext.{u} (structureModule X) M c, ∃ r : k, r • x = y := by
  have hM₀ := hM.not_isZero
  obtain ⟨hS, Z, hZ, hZi, hI⟩ := hM
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have : Nonempty X.left := hZi.nonempty.to_type
  obtain ⟨c, t, h₀, h₁, h₂⟩ := exists_testClass hZ hZi hI hS
  have ht : t ≠ 0 := by
    rintro rfl
    have : Smooth (𝟙 X : X ⟶ X).left := inferInstanceAs (Smooth (𝟙 _))
    have : PreservesFiniteLimits (modulePullback (𝟙 X)) :=
      preservesFiniteLimits_transferPullback (𝟙 X)
    have : PreservesFiniteColimits (modulePullback (𝟙 X)) :=
      preservesFiniteColimits_transferPullback (𝟙 X)
    have h := h₂ (𝟙 X) (𝟙 _) (by rw [Ext.mapExactFunctor_zero, Ext.comp_zero])
    exact hM₀ (((IsZero.iff_id_eq_zero _).2 h).of_iso ((transferPullbackIdIso X).app M).symm)
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨δ⟩ := nonempty_dual_of_isIntermediateExtension hZ hZi hI
  obtain ⟨e⟩ := nonempty_duality_functions_iso X
  let T := dualTransposition X
  let ε : T.Dual (structureModule X) := ⟨e, isHolonomicDModule_structureModule⟩
  let E (n : ℕ) : Ext.{u} M (structureModule X) n ≃ₗ[k] Ext.{u} (structureModule X) M n :=
    LinearEquiv.ofBijective (T.map δ ε) (T.bijective_map δ ε n)
  refine ⟨c, E c t, (E c).map_ne_zero_iff.2 ht, fun q hq => ?_, fun y => ?_⟩
  · have := h₀ q hq
    exact (E q).symm.toEquiv.subsingleton
  · obtain ⟨r, hr⟩ := h₁ ((E c).symm y)
    exact ⟨r, by rw [← map_smul, hr, LinearEquiv.apply_symm_apply]⟩

end IsCellModule

variable [Smooth X.hom]

/-- **The functions are the intermediate extension** of the structure sheaf of the whole variety. -/
theorem isIntermediateExtensionOfStructure_structureModule :
    IsIntermediateExtensionOfStructure X Set.univ (structureModule X) := by
  refine isIntermediateExtensionOfStructure_iff.2
    ⟨isHolonomicDModule_structureModule, fun V hV => ?_, fun N _ hN => ?_, fun x _ => ?_⟩
  · obtain rfl : V = ⊥ := eq_bot_iff.2 fun y hy => (hV hy (subset_closure trivial)).elim
    exact inferInstanceAs (Subsingleton Γ(X.left, ⊥))
  · have hz : IsZero N := SheafOfModules.isZero_of_stalkAb _ fun x =>
      Semipurity.isZero_stalkAb_of_isZeroOn hN (by simp)
    exact ⟨fun f => hz.eq_of_src _ _, fun g => hz.eq_of_tgt _ _⟩
  · obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
    refine ⟨U, hU, n, c, ∅, hxU, fun y _ => by simp, ?_⟩
    rw [IsDeltaOn, deltaRelations, Set.image_empty, Set.empty_union, Set.compl_empty,
      Set.image_univ]
    exact nonempty_quotient_derivations_equiv_functions hU c

/-- **The functions on an irreducible variety** are a cell module. -/
theorem isCellModule_structureModule [IrreducibleSpace X.left] :
    IsCellModule X (structureModule X) :=
  ⟨isSimpleDModule_structureModule X, _, isClosed_univ.isLocallyClosed,
    IrreducibleSpace.isIrreducible_univ _, isIntermediateExtensionOfStructure_structureModule⟩

end SatakeTheory

end
