import Canon.Lemmas.Algebra.Homology.ConcentratedIntoKInjective
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenSummand
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClopenLocal
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionConcentration
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionParts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTargetIso

/-!
# The comparison of the two lifts of the resolutions

Let `f : X ⟶ Y` be smooth of relative dimension `d`. Over the preimage of the part of `Y` in
degree `j`, homomorphisms out of `D_{X→Y}` into the resolution of `D_X ⊗ ω⁻¹[dim X]` have
cohomology in degree `j` only, namely `D_{X→Y}` tensored with the part of `D_Y ⊗ ω⁻¹` there. So
they receive the tensor product with the resolution of `D_Y ⊗ ω⁻¹[dim Y]` by a quasi-isomorphism,
compatibly with both actions.

## Main results

* `ClassicalLanglands.exists_quasiIso_transferLiftTensor_transferLiftHom`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

section General

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  [CategoryWithHomology A] [CategoryWithHomology B]

/-- A map agreeing up to homotopy with a quasi-isomorphism, after one, is a quasi-isomorphism. -/
theorem quasiIso_of_homotopy_comp {S J I : CochainComplex A ℤ} {j : S ⟶ J} (hj : QuasiIso j)
    {g : S ⟶ I} (hg : QuasiIso g) {c : J ⟶ I} (hc : Homotopy (j ≫ c) g) : QuasiIso c := by
  have : QuasiIso (j ≫ c) := ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (by
    rw [hc.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap _ i).1 (hg.quasiIsoAt i))⟩
  exact quasiIso_of_comp_left j c

/-- The same after an exact functor, a resolution coming in between. -/
theorem quasiIso_map_of_homotopy_comp (Γ : A ⥤ B) [Γ.Additive] [Γ.PreservesHomology]
    {S J W I : CochainComplex A ℤ} {j : S ⟶ J} [QuasiIso j] {ι : W ⟶ I} [QuasiIso ι] {a : S ⟶ W}
    (ha : QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map a)) {c : J ⟶ I}
    (hc : Homotopy (j ≫ c) (a ≫ ι)) :
    QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map c) := by
  have e := Γ.mapHomotopy hc
  rw [Functor.map_comp, Functor.map_comp] at e
  have := HomologicalComplex.quasiIso_map_of_preservesHomology ι Γ
  exact quasiIso_of_homotopy_comp (HomologicalComplex.quasiIso_map_of_preservesHomology j Γ)
    (quasiIso_comp _ _) e

/-- A complex with zero differential maps by a quasi-isomorphism to a complex whose cohomology in
each degree comes from its term there. -/
theorem exists_quasiIso_of_single [HasZeroObject A] {W C : CochainComplex A ℤ}
    (hW : ∀ p q, W.d p q = 0)
    (hex : ∀ j, ∃ g : (HomologicalComplex.single A (ComplexShape.up ℤ) j).obj (W.X j) ⟶ C,
      IsIso (HomologicalComplex.homologyMap g j)) : ∃ g : W ⟶ C, QuasiIso g := by
  choose g hg using hex
  let g₀ : W ⟶ C :=
    { f := fun j => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (W.X j)).inv ≫
        (g j).f j
      comm' := fun p q _ => by
        rw [hW, zero_comp]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (((g p).comm p q).trans zero_comp)).trans comp_zero) }
  refine ⟨g₀, ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap g₀ j).2 ?_⟩⟩
  let s : (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj (W.X j) ⟶ W :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun _ _ => by simp [hW]
  let t : W ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj (W.X j) :=
    HomologicalComplex.mkHomToSingle (𝟙 _) fun _ _ => by simp [hW]
  have : IsIso (HomologicalComplex.homologyMap s j) := by
    refine ⟨HomologicalComplex.homologyMap t j, ?_, ?_⟩ <;>
    · rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
      exact HomologicalComplex.homologyMap_eq_of_f_eq j (by simp [s, t])
  have h : HomologicalComplex.homologyMap s j ≫ HomologicalComplex.homologyMap g₀ j =
      HomologicalComplex.homologyMap (g j) j := by
    rw [← HomologicalComplex.homologyMap_comp]
    exact HomologicalComplex.homologyMap_eq_of_f_eq j (by simp [s, g₀])
  have := hg j
  exact IsIso.of_isIso_fac_left h

end General

section Generic

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Sections supported in an open and closed part split off. -/
theorem exists_retraction_of_isClosed {U : Opens T}
    (hU : IsClosed (U : Set T)) (M : SheafOfModules.{u} R) :
    ∃ r : M ⟶ sectionsSupportedIn M U, ∀ x ∈ U, IsIso ((stalkAb R x).map r) := by
  obtain ⟨r, hr, -⟩ := exists_retraction_sectionsSupportedIn (M := M)
    (U' := ⟨(U : Set T)ᶜ, hU.isOpen_compl⟩) (disjoint_iff.2 (Opens.ext (Set.inter_compl_self _)))
      (Opens.ext (Set.union_compl_self _))
  refine ⟨r, fun x hx => ?_⟩
  have := isIso_stalkAb_sectionsSupportedInι M hx
  have : IsIso ((stalkAb R x).map (sectionsSupportedInι M U) ≫ (stalkAb R x).map r) := by
    rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left ((stalkAb R x).map (sectionsSupportedInι M U)) _

/-- A map into a complex with zero differential whose terms other than the `m`-th vanish on a
part, as a map of complexes into its shift. -/
theorem exists_hom_shift_of_supported {U : Opens T} {W : CochainComplex (SheafOfModules.{u} R) ℤ}
    (hd : ∀ p q, W.d p q = 0) {M : SheafOfModules.{u} R} (m : ℤ) (r : M ⟶ W.X m)
    (hr : ∀ x ∈ U, IsIso ((stalkAb R x).map r))
    (hW : ∀ q, q ≠ m → ∀ x ∈ U, IsZero ((stalkAb R x).obj (W.X q))) :
    ∃ a : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M ⟶ W⟦m⟧,
      QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
        a) := by
  let r' : M ⟶ W.X (0 + m) := r ≫ (W.XIsoOfEq (zero_add m).symm).hom
  let a : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M ⟶ W⟦m⟧ :=
    HomologicalComplex.mkHomFromSingle r' fun _ _ =>
      (congrArg (r' ≫ ·) ((congrArg (m.negOnePow • ·) (hd _ _)).trans (smul_zero _))).trans
        comp_zero
  let Γ := (sectionsSupportedInFunctor (R := R) U).mapHomologicalComplex (ComplexShape.up ℤ)
  have : ∀ p, IsIso ((Γ.map a).f p) := fun p =>
    isIso_sectionsSupportedInMap_of_stalks (a.f p) fun x hx => by
      by_cases hp : p = 0
      · subst hp
        have h₂ : IsIso ((stalkAb R x).map r') := (congrArg IsIso ((stalkAb R x).map_comp _ _)).mpr
          (IsIso.comp_isIso' (hr x hx)
            ((stalkAb R x).mapIso (W.XIsoOfEq (zero_add m).symm)).isIso_hom)
        exact (congrArg (fun t => IsIso ((stalkAb R x).map t))
          (HomologicalComplex.mkHomFromSingle_f _ _)).mpr
            ((congrArg IsIso ((stalkAb R x).map_comp _ _)).mpr (IsIso.comp_isIso'
              ((stalkAb R x).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                M)).isIso_hom h₂))
      · exact IsZero.isIso ((stalkAb R x).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p hp))
          (hW (p + m) (by omega) x hx) _
  have := HomologicalComplex.Hom.isIso_of_components (Γ.map a)
  exact ⟨a, inferInstanceAs (QuasiIso (Γ.map a))⟩

/-- A K-injective complex whose cohomology on a part is in degree `j` only, and in degree `j`
only on that part, receives that cohomology from a single object. -/
theorem exists_single_hom_of_supported {U : Opens T} {C : CochainComplex (SheafOfModules.{u} R) ℤ}
    [C.IsKInjective] (j : ℤ)
    (hin : ∀ q, q ≠ j → ∀ x ∈ U, IsZero ((stalkAb R x).obj (C.homology q)))
    (hout : ∀ x, x ∉ U → IsZero ((stalkAb R x).obj (C.homology j)))
    {B : SheafOfModules.{u} R} (e : B ≅ C.homology j) :
    ∃ g : (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj B ⟶ C,
      IsIso (HomologicalComplex.homologyMap g j) := by
  let G := sectionsSupportedInFunctor (R := R) U
  let ι := complexSupportedι U C
  have hzero : ∀ q x, (q ≠ j ∨ x ∉ U) →
      IsZero ((stalkAb R x).obj (((G.mapHomologicalComplex _).obj C).homology q)) :=
    fun q x hq => by
      refine IsZero.of_iso ?_ ((stalkAb R x).mapIso ((C.sc q).mapHomologyIso G))
      by_cases hx : x ∈ U
      · exact (hin q (hq.resolve_right (not_not.2 hx)) x hx).of_iso
          (@asIso _ _ _ _ _ (isIso_stalkAb_sectionsSupportedInι (C.homology q) hx))
      · exact isZero_stalkAb_sectionsSupportedIn _ hx
  have : ∀ n, IsIso (((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ι).f n) := fun n =>
    isIso_sectionsSupportedInMap_of_stalks _ fun x hx =>
      isIso_stalkAb_sectionsSupportedInι (C.X n) hx
  have := HomologicalComplex.Hom.isIso_of_components
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ι)
  have : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ι) := inferInstanceAs (QuasiIso
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ι))
  have : IsIso (HomologicalComplex.homologyMap ι j) := isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ U
    · exact isIso_stalkAb_homologyMap ι j hx
    · exact (hzero j x (.inr hx)).isIso (hout x hx) _
  exact CochainComplex.exists_single_hom_isIso_homologyMap ι j (fun q hq =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (isZero_of_stalkAb _ fun x => hzero q x (.inl hq))) e

/-- A map into a shift which is invertible on a part gives, after a local functor, a comparison of
cohomology there. -/
theorem exists_homology_comparison_of_isLocalAlong {S : Sheaf (Opens.grothendieckTopology T)
    RingCat.{u}} {U : Opens T} (hU : IsClosed (U : Set T))
    {L : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S}
    [L.Additive] (hL : IsLocalAlong (𝟙 T) L) {J D : CochainComplex (SheafOfModules.{u} R) ℤ}
    [J.IsKInjective] {m : ℤ} [CochainComplex.IsKInjective (D⟦m⟧)] (c : J ⟶ D⟦m⟧)
    (hc : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map c)) {q q' : ℤ} (hq : m + q = q') :
    ∃ φ : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology q ⟶
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D).homology q',
      ∀ x ∈ U, IsIso ((stalkAb S x).map φ) := by
  have := quasiIso_supported_map_of_isLocalAlong hU hL c
  let e := (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q).mapIso
      ((L.mapCochainComplexShiftIso m).app D) ≪≫
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso m q q' hq).app _
  refine ⟨HomologicalComplex.homologyMap
    ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map c) q ≫ e.hom, fun x hx => ?_⟩
  have h := isIso_stalkAb_homologyMap (U := U)
    ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map c) q hx
  exact (congrArg IsIso ((stalkAb S x).map_comp _ _)).mpr
    (IsIso.comp_isIso' h ((stalkAb S x).mapIso e).isIso_hom)

/-- The parts of a module on the members of a decomposition of the space, each in its degree. -/
def partsComplex (M : SheafOfModules.{u} R) (U : ℤ → Opens T) :
    CochainComplex (SheafOfModules.{u} R) ℤ where
  X j := sectionsSupportedIn M (U j)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

section Parts

variable {S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U : ℤ → Opens T}
  (hU : ∀ m, IsClosed (U m : Set T)) (hd : ∀ {p q x}, x ∈ U p → x ∈ U q → p = q)
  {M : SheafOfModules.{u} R} {D J : CochainComplex (SheafOfModules.{u} R) ℤ}
  [D.IsKInjective] [J.IsKInjective] {ι : partsComplex M U ⟶ D} (hι : QuasiIso ι)
  (j : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M ⟶ J) [QuasiIso j]
  {L : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} [L.Additive] (hL : IsLocalAlong (𝟙 T) L)

include hU hd hι j hL in
/-- Over the part in degree `m` the cohomology of the images of the resolutions agree, shifted. -/
theorem exists_homology_comparison {m q q' : ℤ} (hq : m + q = q') :
    ∃ φ : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology q ⟶
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D).homology q',
      ∀ x ∈ U m, IsIso ((stalkAb S x).map φ) := by
  have : CochainComplex.IsKInjective (D⟦m⟧) :=
    (CochainComplex.isKInjective_shift_iff _ m).2 inferInstance
  obtain ⟨r, hr⟩ := exists_retraction_of_isClosed (hU m) M
  obtain ⟨a, ha⟩ := exists_hom_shift_of_supported (W := partsComplex M U) (fun _ _ => rfl) m r hr
    fun q hq x hx => isZero_stalkAb_sectionsSupportedIn M fun hx' => hq (hd hx' hx)
  obtain ⟨c, ⟨hc⟩⟩ := CochainComplex.exists_homotopy_comp_eq j (a ≫ (shiftFunctor _ m).map ι)
  exact exists_homology_comparison_of_isLocalAlong (hU m) hL c
    (quasiIso_map_of_homotopy_comp (sectionsSupportedInFunctor (U m)) ha hc) hq

variable (hcov : ∀ x, ∃ m, x ∈ U m) {d : ℤ}
  (hJ : ∀ q, q ≠ d → ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt q)

include hU hd hι j hL hcov hJ in
/-- If the image of the resolution of a module has cohomology in degree `d` only, that of the
resolution of its parts has the `j`-th cohomology on the part in degree `j - d` only. -/
theorem isZero_stalkAb_homology_parts {i : ℤ} {x : T} (hx : x ∉ U (i - d)) :
    IsZero ((stalkAb S x).obj
      (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D).homology i)) := by
  obtain ⟨m, hm⟩ := hcov x
  obtain ⟨φ, hφ⟩ := exists_homology_comparison hU hd hι j hL (m := m) (q := i - m) (q' := i)
    (by omega)
  have := hφ x hm
  refine IsZero.of_iso ((stalkAb S x).map_isZero
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hJ (i - m) fun h => hx ?_)))
      (asIso ((stalkAb S x).map φ)).symm
  rwa [show i - d = m by omega]

include hU hd hι j hL hcov hJ in
/-- **A complex with zero differential whose terms are those parts** maps by a quasi-isomorphism
to the image of the resolution of the parts. -/
theorem exists_quasiIso_parts
    [CochainComplex.IsKInjective ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D)]
    {V : CochainComplex (SheafOfModules.{u} S) ℤ} (hV : ∀ p q, V.d p q = 0)
    (b : ∀ i, V.X i ⟶ ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology d)
    (hb : ∀ i, ∀ x ∈ U (i - d), IsIso ((stalkAb S x).map (b i)))
    (hV' : ∀ i x, x ∉ U (i - d) → IsZero ((stalkAb S x).obj (V.X i))) :
    ∃ g : V ⟶ (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj D, QuasiIso g := by
  refine exists_quasiIso_of_single hV fun i => ?_
  obtain ⟨φ, hφ⟩ := exists_homology_comparison hU hd hι j hL (m := i - d) (q := d) (q' := i)
    (by omega)
  have : ∀ x, IsIso ((stalkAb S x).map (b i ≫ φ)) := fun x => by
    by_cases hx : x ∈ U (i - d)
    · exact (congrArg IsIso ((stalkAb S x).map_comp _ _)).mpr
        (IsIso.comp_isIso' (hb i x hx) (hφ x hx))
    · exact (hV' i x hx).isIso (isZero_stalkAb_homology_parts hU hd hι j hL hcov hJ hx) _
  refine exists_single_hom_of_supported (U := U (i - d)) i (fun q hq x hx => ?_)
    (fun x hx => isZero_stalkAb_homology_parts hU hd hι j hL hcov hJ hx)
      (@asIso _ _ _ _ (b i ≫ φ) (isIso_of_stalkAb _ this))
  exact isZero_stalkAb_homology_parts hU hd hι j hL hcov hJ fun hxq => hq (by
    have := hd hxq hx
    omega)

include hU hd hι j hL hcov in
/-- **The image of a resolution of a complex with zero differential whose terms go to those parts**
maps by a quasi-isomorphism to the image of the resolution of the parts. -/
theorem exists_quasiIso_map_parts
    {o : CochainComplex (SheafOfModules.{u} R) ℤ → CochainComplex (SheafOfModules.{u} S) ℤ}
    (ho : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj = o)
    (hD : CochainComplex.IsKInjective (o D)) (hJ : ∀ q, q ≠ d → (o J).ExactAt q)
    {A : Type*} [Category* A] [Preadditive A] [CategoryWithHomology A]
    {F : A ⥤ SheafOfModules.{u} S} [F.Additive] [F.PreservesHomology]
    {o' : CochainComplex A ℤ → CochainComplex (SheafOfModules.{u} S) ℤ}
    (ho' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj = o') {W E : CochainComplex A ℤ}
    (hW : ∀ p q, W.d p q = 0) (κ : W ⟶ E) [QuasiIso κ] {N : A}
    {N' : SheafOfModules.{u} S} (τ : F.obj N ≅ N') (e : (o J).homology d ≅ N')
    (s : ∀ i, W.X i ⟶ N) (hs : ∀ i, ∀ x ∈ U (i - d), IsIso ((stalkAb S x).map (F.map (s i))))
    (hW' : ∀ i x, x ∉ U (i - d) → IsZero ((stalkAb S x).obj (F.obj (W.X i)))) :
    ∃ g : o' E ⟶ o D, QuasiIso g := by
  subst ho ho'
  obtain ⟨g, hg⟩ := exists_quasiIso_parts hU hd hι j hL hcov hJ
    (V := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj W)
    (fun p q => (congrArg F.map (hW p q)).trans (F.map_zero _ _))
    (fun i => F.map (s i) ≫ (τ ≪≫ e.symm).hom)
    (fun i x hx => (congrArg IsIso ((stalkAb S x).map_comp _ _)).mpr
      (IsIso.comp_isIso' (hs i x hx) ((stalkAb S x).mapIso (τ ≪≫ e.symm)).isIso_hom)) hW'
  have h := HomologicalComplex.quasiIso_map_of_preservesHomology κ F
  obtain ⟨γ, ⟨hγ⟩⟩ := CochainComplex.exists_homotopy_comp_eq
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map κ) g
  exact ⟨γ, quasiIso_of_homotopy_comp h hg hγ⟩

end Parts

end Generic

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The lift of `Hom(D_{X→Y}, -)` is local. -/
theorem isLocalAlong_transferLiftHom (f : X ⟶ Y) :
    IsLocalAlong (𝟙 _) (transferLiftHom f) :=
  (transferBimodule f).isLocalAlong_liftHom (hasConstants_transferBimodule f)
    (φ := firstFactor X) (ψ := secondFactor X) (toE := toBiOperatorSheaf X)
    (isTensorPair_biOperators X) (hφ := (rfl : (firstFactor X).hom =
      firstFactorPresheaf X ≫ toBiOperatorSheaf X)) (hψ := (rfl : (secondFactor X).hom =
      secondFactorPresheaf X ≫ toBiOperatorSheaf X))

variable [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- The resolution of `D_X ⊗ ω⁻¹` with injective terms. -/
theorem exists_injective_resolution_dualityTarget :
    ∃ (J : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) (_ : J.IsKInjective)
      (j : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (dualityTarget X) ⟶ J),
      QuasiIso j ∧ ∀ q, Injective (J.X q) := by
  have := SheafOfModules.isGrothendieckAbelian (biOperatorSheaf X)
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (biOperatorSheaf X))
  exact ⟨_, (h _).2.2.1, η.app _, (h _).2.1, (h _).2.2.2⟩

variable [IsAlgClosed k]

include d in
/-- **The comparison map of the resolutions.** -/
theorem exists_quasiIso_transferLiftTensor_transferLiftHom :
    ∃ g : (RelativeBimodule.onComplexes (transferLiftTensor f)).obj (dualityResolution Y) ⟶
      (RelativeBimodule.onComplexes (transferLiftHom f)).obj (dualityResolution X),
        QuasiIso g := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  have := preservesHomology_transferLiftTensor f
  obtain ⟨τ⟩ := nonempty_transferLiftTensor_dualityTarget_iso f
  obtain ⟨J, _, ε, hε, hJ⟩ := exists_injective_resolution_dualityTarget (X := X)
  obtain ⟨e⟩ := nonempty_homology_transferLiftHom_iso f d ε
  have hι : QuasiIso (dualityResolutionι X) := inferInstance
  exact exists_quasiIso_map_parts (U := dualityLocus X) (isClosed_dualityLocus X)
    (fun {p q x} hp hq => by
      obtain ⟨n, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
      exact ((mem_dualityLocus_iff X (hV hxV).2).1 hp).trans
        ((mem_dualityLocus_iff X (hV hxV).2).1 hq).symm)
    hι ε (isLocalAlong_transferLiftHom f) (exists_mem_dualityLocus X) (d := d)
    (o := (RelativeBimodule.onComplexes (transferLiftHom f)).obj) rfl
    (isKInjective_onComplexes_transferLiftHom f (dualityResolution X))
    (fun q hq => exactAt_transferLiftHom_resolution f d hJ ε hq)
    (F := transferLiftTensor f) (o' := (RelativeBimodule.onComplexes (transferLiftTensor f)).obj)
    rfl (fun _ _ => rfl) (dualityResolutionι Y) τ e
    (fun i => sectionsSupportedInι (dualityTarget Y) (dualityLocus Y i))
    (fun i x hx => (ConcreteCategory.isIso_iff_bijective _).2
      (isStalkLocalAlong_transferLiftTensor f _ x ((ConcreteCategory.isIso_iff_bijective _).1
        (isIso_stalkAb_sectionsSupportedInι (dualityTarget Y)
          ((mem_dualityLocus_sub_iff f d x i).1 hx)))))
    (fun i x hx => isZero_stalkAb_transferLiftTensor f (isZero_stalkAb_sectionsSupportedIn _
      fun h => hx ((mem_dualityLocus_sub_iff f d x i).2 h)))

end SatakePackage.ClassicalLanglands

end
