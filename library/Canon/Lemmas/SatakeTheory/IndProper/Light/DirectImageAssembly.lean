/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Canon.ClassicalLanglands.DModule.HolonomicComplexes

/-!
# Direct images of holonomic complexes are reduced to charts, cheaply in the kernel

For a map `f : X ⟶ Y` of smooth schemes with quasi-compact source, dévissage and Mayer–Vietoris
reduce the holonomy of direct images to the extensions, from charts of `X` over charts of `Y`, of
a K-injective model of `D_{Y←X} ⊗^L M` for one holonomic module `M`.  The derived tensor product
with a module in degree zero is compared with its tensor complex over an arbitrary bimodule, so
that the kernel does not unfold the transfer bimodule.

## Main results

* `SatakeTheory.holonomicComplexes_directImage_of_chart`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace SatakeTheory

open ClassicalLanglands

/-- A compact open of an affine open is a finite union of its basic opens. -/
theorem exists_finset_sup_basicOpen_eq {X : Scheme.{u}} {U W : X.Opens} (hU : IsAffineOpen U)
    (hWU : W ≤ U) (hW : IsCompact (W : Set X)) :
    ∃ s : Finset X.Opens, (∀ D ∈ s, ∃ g : Γ(X, U), D = X.basicOpen g) ∧ s.sup id = W := by
  classical
  choose g hgW hxg using fun x : W => hU.exists_basicOpen_le x (hWU x.2)
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun x : W => (X.basicOpen (g x) : Set X))
    (fun x => (X.basicOpen (g x)).2) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
  refine ⟨t.image fun x => X.basicOpen (g x), fun D hD => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hD
    exact ⟨g x, rfl⟩
  · exact Finset.sup_le fun D hD => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hD
      exact hgW x
  · intro y hy
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun x => X.basicOpen (g x)) hxt) hxy

attribute [local instance] sectionsAlgebra

/-- The derived tensor product of a module in degree zero is computed by its tensor complex. -/
theorem nonempty_derivedTensor_single_iso {Z Z' : TopCat.{u}} {k : Type u} [Field k] {g : Z ⟶ Z'}
    {S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Z') RingCat.{u}} (α : constRing Z' k ⟶ R.obj)
    (T : RelativeBimodule g S.obj R.obj)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} S)] (N : SheafOfModules.{u} R)
    {J : DerivedCategory (SheafOfModules.{u} S)}
    (e : DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex α T).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) ≅ J) :
    Nonempty ((RelativeBimodule.derivedTensor α T).obj
      ((DerivedCategory.singleFunctor _ 0).obj N) ≅ J) := by
  have h : ∀ x : CochainComplex (SheafOfModules.{u} R) ℤ,
      x = (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N →
      Nonempty ((DerivedCategory.singleFunctor (SheafOfModules.{u} R) 0).obj N ≅
        DerivedCategory.Q.obj x) := by
    rintro _ rfl
    exact ⟨(DerivedCategory.singleFunctorIsoCompQ _ 0).app N⟩
  exact ⟨(RelativeBimodule.derivedTensor α T).mapIso (h _ rfl).some ≪≫
    (RelativeBimodule.derivedTensorFactors α T).app _ ≪≫ e⟩

/-- A triangulated property of a complex of flasque modules may be checked on the extensions from
the members of a basis of each part of a finite cover. -/
theorem prop_of_finite_cover {Z : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (hK : ∀ n, IsFlasqueModule (K.X n)) (s : Finset (Opens Z)) (hsup : s.sup id = ⊤)
    (B : Opens Z → Set (Opens Z)) (hs : ∀ U ∈ s, IsCompact (U : Set Z))
    (hinf : ∀ U ∈ s, ∀ W ≤ U, IsCompact (W : Set Z) → ∀ W' : Opens Z, IsCompact (W' : Set Z) →
      IsCompact ((W ⊓ W' : Opens Z) : Set Z))
    (hB : ∀ U ∈ s, ∀ D ∈ B U, ∀ D' ∈ B U, D ⊓ D' ∈ B U)
    (hcover : ∀ U ∈ s, ∀ W ≤ U, IsCompact (W : Set Z) →
      ∃ t : Finset (Opens Z), (∀ D ∈ t, D ∈ B U) ∧ t.sup id = W)
    (h : ∀ U ∈ s, ∀ D ∈ B U, P (DerivedCategory.Q.obj (extendComplex D K))) :
    P (DerivedCategory.Q.obj K) := by
  have htop : P (DerivedCategory.Q.obj (extendComplex ⊤ K)) := by
    rw [← hsup]
    refine prop_extendFromOpen_finset_sup P hK {W | IsCompact (W : Set Z) ∧ ∃ U ∈ s, W ≤ U} ?_ ?_ s
      fun U hU => ⟨hs U hU, U, hU, le_rfl⟩
    · rintro W ⟨hW, U, hU, hWU⟩ W' ⟨hW', -⟩
      exact ⟨hinf U hU W hWU hW W' hW', U, hU, inf_le_left.trans hWU⟩
    · rintro W ⟨hW, U, hU, hWU⟩
      obtain ⟨t, ht, rfl⟩ := hcover U hU W hWU hW
      exact prop_extendFromOpen_finset_sup P hK (B U) (hB U hU) (h U hU) t ht
  exact P.prop_of_iso (DerivedCategory.Q.mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun i => ((extendFromTopIso (R := R)).app (K.X i)).symm)
      fun i j _ => ((extendFromTopIso (R := R)).inv.naturality (K.d i j)).symm)) htop

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [CharZero k]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- The source is covered by finitely many affine charts, each inside the preimage of a chart of
the target. -/
theorem exists_finset_charts_over_charts :
    ∃ s : Finset X.left.Opens, s.sup id = ⊤ ∧ ∀ U ∈ s, IsAffineOpen U ∧
      (∃ d : ℕ, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin d))) ∧
      ∃ V : Y.left.Opens, IsAffineOpen V ∧ U ≤ f.left ⁻¹ᵁ V ∧
        ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(Y.left, V) (Fin n)) := by
  classical
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose V hxV hV n hc using fun x : X.left => exists_isAffineOpen_coordinateSystem Y (f.left x)
  choose U hxU hUV hU d he using fun x : X.left =>
    exists_coordinateSystem_le (V := f.left ⁻¹ᵁ V x) (y := x) (hxV x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨t.image U, eq_top_iff.2 fun y _ => ?_, fun W hW => ?_⟩
  · obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem U hxt) hxy
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨hU x, ⟨d x, he x⟩, V x, hV x, hUV x, n x, hc x⟩

/-- **The direct image preserves bounded complexes with holonomic cohomology as soon as it does
so on charts lying over charts.** -/
theorem holonomicComplexes_directImage_of_chart
    (hchart :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsHolonomicDModule M →
      ∀ (I : CochainComplex (SheafOfModules.{u}
          (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ℤ)
        [I.IsKInjective],
      (DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex (constantsHom X)
          (transferBimoduleLeft f)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅ DerivedCategory.Q.obj I) →
      ∀ {V : Y.left.Opens} (_ : IsAffineOpen V) {n : ℕ}
        (_ : CoordinateSystem k Γ(Y.left, V) (Fin n)) (_ : V ≤ dimensionLocus Y n)
        {A : X.left.Opens} (_ : IsAffineOpen A) {d : ℕ}
        (_ : CoordinateSystem k Γ(X.left, A) (Fin d)) (_ : A ≤ dimensionLocus X d)
        (_ : A ≤ f.left ⁻¹ᵁ V),
      DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
        ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj (extendComplex A I))))
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : holonomicComplexes Y ((directImage f).obj M) := by
  classical
  let R' := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj
  let := HasDerivedCategory.standard (SheafOfModules.{u} R')
  let PY := DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
  refine DerivedCategory.boundedHomologyIn_obj_of_single _ (directImage f) _ (fun m N hN => ?_) hM
  suffices PY ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj N)) by
    refine PY.prop_of_iso ((directImage f).mapIso
      (((DerivedCategory.singleFunctors _).shiftIso (-m) m 0 (by omega)).app N)) ?_
    exact PY.prop_of_iso (((directImage f).commShiftIso (-m)).app _).symm
      (PY.le_shift (-m) _ this)
  have := SheafOfModules.isGrothendieckAbelian R'
  obtain ⟨Res, η, hRes⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R')
  let K : CochainComplex (SheafOfModules.{u} R') ℤ :=
    (RelativeBimodule.tensorComplex (constantsHom X) (transferBimoduleLeft f)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)
  let I := Res.obj K
  obtain ⟨-, hη, hI, hinj⟩ := hRes K
  have : IsIso (DerivedCategory.Q.map (η.app K)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) (η.app K) hη
  let e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I :=
    @asIso _ _ _ _ (DerivedCategory.Q.map (η.app K)) this
  have hflasque : ∀ i, IsFlasqueModule (I.X i) := fun i U V h =>
    have := hinj i
    Scheme.Modules.surjective_map_of_injective (I.X i) (homOfLE h)
  suffices h : PY ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj I)) by
    refine PY.prop_of_iso ?_ h
    exact ((derivedPushforwardModules f).mapIso
      (nonempty_derivedTensor_single_iso (constantsHom X) (transferBimoduleLeft f) N e).some).symm
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨s, hsup, hs⟩ := exists_finset_charts_over_charts f
  refine prop_of_finite_cover (PY.inverseImage (derivedPushforwardModules f)) I hflasque s hsup
    (fun U => {D | ∃ g : Γ(X.left, U), D = X.left.basicOpen g}) (fun U hU => (hs U hU).1.isCompact)
    (fun U hU W hWU _ W' _ => ?_) (fun U _ => ?_)
    (fun U hU W hWU hW => exists_finset_sup_basicOpen_eq (hs U hU).1 hWU hW) fun U hU => ?_
  · have h := isCompact_inf_of_smooth (hs U hU).1 (W ⊓ W')
    rwa [inf_eq_right.2 (inf_le_left.trans hWU)] at h
  · rintro D ⟨a, rfl⟩ D' ⟨b, rfl⟩
    exact ⟨a * b, (X.left.basicOpen_mul a b).symm⟩
  · rintro D ⟨g, rfl⟩
    obtain ⟨hU, ⟨d, ⟨cU⟩⟩, V, hV, hUV, n, ⟨c⟩⟩ := hs U hU
    have : Algebra.Smooth k Γ(Y.left, V) := smooth_sections hV
    have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (hU.basicOpen g)
    exact hchart N hN I e hV c (le_dimensionLocus_of_coordinateSystem hV c) (hU.basicOpen g)
      (basicOpenCoordinates X hU g cU)
      (le_dimensionLocus_of_coordinateSystem (hU.basicOpen g) (basicOpenCoordinates X hU g cU))
      ((X.left.basicOpen_le g).trans hUV)

end SatakeTheory
