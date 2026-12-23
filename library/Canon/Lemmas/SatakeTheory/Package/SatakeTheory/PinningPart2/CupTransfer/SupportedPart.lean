import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.NaturalDuality
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The part of a holonomic complex supported on a closed subset

On a smooth proper variety a holonomic complex has a supported part, through which the maps into it
from complexes supported on a closed `Z` factor uniquely; the supported part is again holonomic.
A map from the restriction of a module to `Z` to a supported complex is determined by its
composite with the restriction.

## Main results

* `SatakeTheory.CupTransfer.supportedOn`: cohomology supported on `Z`.
* `SatakeTheory.CupTransfer.exists_supportedPart`: the supported part.
* `SatakeTheory.CupTransfer.detectsInto_restrictToClosed`: restriction detects.
-/

noncomputable section

universe w w' u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory Pretriangulated
  TopologicalSpace

open scoped ZeroObject

namespace SatakePackage.SatakeTheory.CupTransfer

section Generic

universe v u'

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A map detects the maps from its target into a complex. -/
def DetectsInto {M N : C} (r : M ⟶ N) (K : DerivedCategory C) : Prop :=
  ∀ y : (singleFunctor C 0).obj N ⟶ K, (singleFunctor C 0).map r ≫ y = 0 → y = 0

omit [HasDerivedCategory.{w} C] in
/-- Restriction is natural in classes. -/
theorem comp_mk₀_app [HasExt.{w'} C] (hC : EnoughInjectives C) {G : C ⥤ C} [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {r : 𝟭 C ⟶ G} {L N : C}
    {a : L ⟶ G.obj L} (ha : r.app L = a) {c : N ⟶ G.obj N} (hc : r.app N = c) {q : ℕ}
    (b : Ext L N q) : b.comp (Ext.mk₀ c) (add_zero q) =
      (Ext.mk₀ a).comp (b.mapExactFunctor G) (zero_add q) := by
  subst ha hc
  have h := ExtExternal.mapExactFunctor_naturality r b
  rwa [LanglandsSatake.mapExactFunctor_id_of_enoughInjectives] at h

/-- A map that restriction inverts detects the maps into the complexes with restricted
cohomology. -/
theorem detectsInto_of_isIso [HasExt.{w'} C] (hC : EnoughInjectives C) {G : C ⥤ C} [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {r : 𝟭 C ⟶ G} {M N : C} {a : M ⟶ N}
    (hM : Epi a) (hM' : IsIso (G.map a)) {K : DerivedCategory C} (hK : TStructure.t.bounded K)
    (hKr : ∀ i : ℤ, IsIso (r.app ((homologyFunctor C i).obj K))) : DetectsInto a K := by
  intro y hy
  let S := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have hS : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (kernelIsKernel a)
      mono_f := inferInstanceAs (Mono (kernel.ι a))
      epi_g := hM }
  let L := kernel a
  have hL : IsZero (G.obj L) := by
    have := (hS.map_of_exact G).mono_f
    refine IsZero.of_mono_eq_zero (G.map (kernel.ι a)) ?_
    rw [← cancel_mono (G.map a), ← G.map_comp, kernel.condition, G.map_zero, zero_comp]
  have hExt : ∀ N, IsIso (r.app N) → ∀ q, Subsingleton (Ext L N q) := by
    intro N hN q
    refine subsingleton_of_forall_eq 0 fun b => ?_
    have h1 := comp_mk₀_app hC (r := r) rfl rfl b
    rw [hL.eq_of_tgt (r.app L) 0, Ext.mk₀_zero, Ext.zero_comp] at h1
    have h2 := congrArg (fun z => z.comp (Ext.mk₀ (inv (r.app N))) (add_zero q)) h1
    simpa using h2
  let Φ := preadditiveCoyoneda.obj (op ((singleFunctor C 0).obj L))
  let Sp : ObjectProperty C := fun N => IsIso (r.app N)
  have : Sp.IsClosedUnderIsomorphisms := ⟨fun {A B} φ (h : IsIso (r.app A)) => by
    have h' : r.app B = φ.inv ≫ r.app A ≫ G.map φ.hom := by
      have := r.naturality φ.hom
      simp only [Functor.id_map] at this
      rw [← this, φ.inv_hom_id_assoc]
    change IsIso (r.app B)
    rw [h']
    infer_instance⟩
  obtain ⟨⟨n, hn⟩, m, hm⟩ := hK
  have hK0 : Φ.homologicalKernel K := DerivedCategory.prop_of_homology_mem _ Sp (fun i N hN => by
    refine ObjectProperty.prop_of_iso _
      (((singleFunctors C).shiftIso (-i) i 0 (by omega)).app N) ?_
    refine Φ.homologicalKernel.le_shift (-i) _ fun m => ?_
    refine @AddCommGrpCat.isZero_of_subsingleton _ ?_
    change Subsingleton ((singleFunctor C 0).obj L ⟶ ((singleFunctor C 0).obj N)⟦m⟧)
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have := hExt N hN q
      exact Ext.homEquiv.symm.subsingleton
    · exact LanglandsStatement.subsingleton_hom_shift_of_neg L N hm) K n m fun i _ _ => hKr i
  obtain ⟨z, rfl⟩ := Triangle.yoneda_exact₃ _ (hS.singleTriangle_distinguished) y hy
  have hz : ∀ z : ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧ ⟶ K, z = 0 := fun z => by
    let ε := (shiftFunctorCompIsoId (DerivedCategory C) (-1 : ℤ) (1 : ℤ) (by omega)).app K
    obtain ⟨z', hz'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective (z ≫ ε.inv)
    have h0 : z' = 0 :=
      @Subsingleton.elim (_ ⟶ _) (AddCommGrpCat.subsingleton_of_isZero (hK0 (-1))) _ _
    rw [← cancel_mono ε.inv, zero_comp, ← hz', h0, Functor.map_zero]
  exact (congrArg (_ ≫ ·) (hz z)).trans comp_zero

end Generic

section Spaces

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X}

/-- Restriction to a closed subset is an isomorphism on its stalks. -/
theorem isIso_stalkAb_restrictToClosed (hZ : IsClosed Z) (M : SheafOfModules.{u} R) {x : X}
    (hx : x ∈ Z) : IsIso ((SheafOfModules.stalkAb R x).map (restrictToClosed M hZ)) := by
  have : IsIso ((SheafOfModules.stalkAb R x).map (restrictToClosed M hZ) ≫
      (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom) := by
    rw [restrictToClosed_stalk hZ hx]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom

/-- The restriction of the restriction map is invertible. -/
theorem isIso_map_restrictToClosed (hZ : IsClosed Z) (M : SheafOfModules.{u} R) :
    IsIso ((extendByZero (R := R) hZ.isLocallyClosed).map (restrictToClosed M hZ)) :=
  SheafOfModules.isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ Z
    · have := isIso_stalkAb_restrictToClosed hZ M hx
      have : IsIso ((SheafOfModules.stalkAb R x).map ((extendByZero (R := R)
          hZ.isLocallyClosed).map (restrictToClosed M hZ)) ≫
          (stalkExtendByZeroIso hZ.isLocallyClosed _ hx).hom) := by
        rw [stalkExtendByZeroIso_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed _ hx).hom
    · exact isIso_of_source_target_iso_zero _
        (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).isoZero
        (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).isoZero

/-- Restriction to a closed subset is an epimorphism. -/
theorem epi_restrictToClosed (hZ : IsClosed Z) (M : SheafOfModules.{u} R) :
    Epi (restrictToClosed M hZ) :=
  ⟨fun f g h => SheafOfModules.hom_ext_stalkAb fun x => by
    by_cases hx : x ∈ Z
    · have := isIso_stalkAb_restrictToClosed hZ M hx
      rw [← cancel_epi ((SheafOfModules.stalkAb _ x).map (restrictToClosed M hZ)),
        ← Functor.map_comp, h, Functor.map_comp]
    · exact (isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx).eq_of_src _ _⟩

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- **Restriction detects.** A map from the restriction of a module to `Z` into a bounded complex
living on `Z` vanishes if its composite with the restriction does. -/
theorem detectsInto_restrictToClosed (hZ : IsClosed Z)
    {K : DerivedCategory (SheafOfModules.{u} R)} (hK : TStructure.t.bounded K)
    (hKZ : ∀ (i : ℤ) (x : X), x ∉ Z →
      IsZero ((SheafOfModules.stalkAb R x).obj ((homologyFunctor _ i).obj K)))
    (M : SheafOfModules.{u} R) : DetectsInto (restrictToClosed M hZ) K := by
  obtain ⟨_, _⟩ := LanglandsSatake.preservesFiniteLimits_and_colimits_extendByZero
    (R := R) hZ.isLocallyClosed
  have := SheafOfModules.isGrothendieckAbelian R
  exact detectsInto_of_isIso inferInstance (G := extendByZero (R := R) hZ.isLocallyClosed)
    (r := { app := fun M => restrictToClosed M hZ
            naturality := fun _ _ f => restrictToClosed_naturality f hZ })
    (epi_restrictToClosed hZ M) (isIso_map_restrictToClosed hZ M) hK fun i =>
      isIso_restrictToClosed hZ (hKZ i)

end Spaces

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The complexes whose cohomology lives on a subset. -/
abbrev supportedOn (Z : Set X.left) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  fun K => ∀ (i : ℤ) (x : X.left), x ∉ Z →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj
      ((homologyFunctor _ i).obj K))

variable {Z : Set X.left} (hZ : IsClosed Z)

/-- Living on `Z` is vanishing on its complement. -/
theorem supportOutside_iff_supportedOn
    [HasDerivedCategory.{w'} (SheafOfModules.{u}
      (restrictSheafRing ⟨Zᶜ, hZ.isOpen_compl⟩ (differentialOperatorSheaf X)))]
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    supportOutside ⟨Zᶜ, hZ.isOpen_compl⟩ (differentialOperatorSheaf X) K ↔
      supportedOn Z K := by
  let D : X.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let r := restrictModules D (differentialOperatorSheaf X)
  refine ⟨fun h i y hy => ?_, fun h => ?_⟩
  · have h0 : IsZero (r.obj ((homologyFunctor _ i).obj K)) :=
      ((homologyFunctor _ i).map_isZero h).of_iso ((r.mapDerivedHomologyIso i).app _).symm
    have : Subsingleton ((SheafOfModules.stalkAb (restrictSheafRing D (differentialOperatorSheaf X))
        ⟨y, hy⟩).obj (r.obj ((homologyFunctor _ i).obj K))) :=
      AddCommGrpCat.subsingleton_of_isZero ((SheafOfModules.stalkAb _ _).map_isZero h0)
    have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom D
      ((homologyFunctor _ i).obj K) ⟨y, hy⟩).2.subsingleton
    exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
  · have hi : IsIso (0 : r.mapDerivedCategory.obj K ⟶ 0) := by
      refine (DerivedCategory.isIso_iff _ _).2 fun i => ?_
      refine isIso_of_source_target_iso_zero _ (IsZero.isoZero ?_)
        ((homologyFunctor _ i).map_isZero (isZero_zero _)).isoZero
      refine IsZero.of_iso ?_ ((r.mapDerivedHomologyIso i).app K)
      refine SheafOfModules.isZero_of_stalkAb _ fun y => ?_
      have := AddCommGrpCat.subsingleton_of_isZero (h i y.1 y.2)
      exact @AddCommGrpCat.isZero_of_subsingleton _
        (SixOperations.SheafRightQuotient.bijective_restrictStalkHom D
          ((homologyFunctor _ i).obj K) y).1.subsingleton
    exact (isZero_zero _).of_iso (@asIso _ _ _ _ _ hi)

include hZ in
/-- In a distinguished triangle the first object lives where the others do. -/
theorem supportedOn_obj₁ {T : Triangle (DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf X)))} (hT : T ∈ distTriang _)
    (h₂ : supportedOn Z T.obj₂) (h₃ : supportedOn Z T.obj₃) : supportedOn Z T.obj₁ := by
  let D : X.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X)))
  rw [← supportOutside_iff_supportedOn hZ] at h₂ h₃ ⊢
  have := isTriangulated_supportOutside D (differentialOperatorSheaf X)
  exact ObjectProperty.ext_of_isTriangulatedClosed₁ _ T hT h₂ h₃

include hZ in
/-- Shifts live where the complex does. -/
theorem supportedOn_shift {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (h : supportedOn Z K) (m : ℤ) : supportedOn Z (K⟦m⟧) := by
  let D : X.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X)))
  rw [← supportOutside_iff_supportedOn hZ] at h ⊢
  have := isTriangulated_supportOutside D (differentialOperatorSheaf X)
  exact (supportOutside D (differentialOperatorSheaf X)).le_shift m _ h

include hZ in
/-- The restriction of a module to `Z` lives on `Z`. -/
theorem supportedOn_single_extendByZero
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    supportedOn Z ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M)) := by
  intro i x hx
  rcases eq_or_ne i 0 with rfl | hi
  · exact (isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx).of_iso
      ((SheafOfModules.stalkAb _ x).mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app _))
  · refine (SheafOfModules.stalkAb _ x).map_isZero ?_
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact isZero_of_isGE _ 0 i hi
    · exact isZero_of_isLE _ 0 i hi

variable [CharZero k] [Smooth X.hom] [IsProper X.hom]

include hZ in
set_option maxHeartbeats 800000 in
/-- **The supported part.** Maps from complexes living on `Z` into a holonomic complex factor
uniquely, also after shifts, through a holonomic complex living on `Z`. -/
theorem exists_supportedPart
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) :
    ∃ (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (e : A ⟶ N),
      holonomicComplexes X A ∧ supportedOn Z A ∧
      (∀ (P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))),
        supportedOn Z P → Function.Bijective fun f : P ⟶ A => f ≫ e) ∧
      ∀ (P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (m : ℤ),
        supportedOn Z P → ∀ f : P ⟶ A⟦m⟧, f ≫ e⟦m⟧' = 0 → f = 0 := by
  let D : X.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have : CompactSpace X.left := compactSpace_of_quasiCompact (X := X)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := ⟨⟩
  have : X.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from X.left) (X.hom ≫ terminal.from _)]; infer_instance⟩
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf X)))
  obtain ⟨J, adj, Γ, adj', -, -, hT⟩ :=
    exists_supportOutside_adjunction D (differentialOperatorSheaf X)
  obtain ⟨δ, hΔ⟩ := hT N
  have hbij : ∀ (P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))),
      supportedOn Z P →
        Function.Bijective fun f : P ⟶ (Γ.obj N).obj => f ≫ adj'.counit.app N := by
    intro P hP
    let P' : (supportOutside D (differentialOperatorSheaf X)).FullSubcategory :=
      ⟨P, (supportOutside_iff_supportedOn hZ P).2 hP⟩
    refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_))
      ((ObjectProperty.fullyFaithfulι _).homEquiv.symm.trans (adj'.homEquiv P' N).symm).bijective
    exact (adj'.homEquiv_counit P' N
      ((ObjectProperty.fullyFaithfulι _).preimage (X := P') (Y := Γ.obj N) f)).symm
  refine ⟨(Γ.obj N).obj, adj'.counit.app N,
    boundedHomologyIn_of_distTriang_unit D adj (NoetherianSpace.isCompact _) hΔ hN,
    (supportOutside_iff_supportedOn hZ _).1 (Γ.obj N).property, hbij, fun P m hP f hf => ?_⟩
  obtain ⟨f', hf'⟩ := (shiftFunctor _ m).map_surjective
    ((shiftFunctorCompIsoId _ (-m) m (by omega)).hom.app P ≫ f)
  suffices f' = 0 by
    rw [this, Functor.map_zero] at hf'
    exact (cancel_epi _).1 (hf'.symm.trans comp_zero.symm)
  refine (hbij _ (supportedOn_shift hZ hP (-m))).1 (((shiftFunctor _ m).map_injective ?_).trans
    zero_comp.symm)
  rw [Functor.map_comp, hf', Category.assoc]
  exact ((congrArg _ hf).trans comp_zero).trans ((shiftFunctor _ m).map_zero _ _).symm

end SatakePackage.SatakeTheory.CupTransfer

end
