import Canon.Lemmas.Algebra.Homology.DerivedCategory.PureDuals
import Canon.Lemmas.LanglandsStatement.Whittaker.ConnectionExtensions
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SectionMaps

/-!
# The shriek image of a connection along an affine map is bounded below

Let `A → C` be a map of smooth algebras over a field of characteristic zero, with `n` coordinates on
`A` and differentials of `C` of rank at most `d`. If the complex `S` corepresents the maps from a
connection on `C` to inverse images, it is in degrees at least `n - d`: the cohomology of its dual
is holonomic and in degrees at most `d`. There need not be coordinates on `C`, as it is a retract of
an algebra with coordinates.

## Main results

* `DerivedGeometry.CoordinateSystem.hasCharDimLE_dual`: the dual of a shriek image is holonomic.
* `SatakeTheory.CoarseFunctor.Joint.isGE_of_isUniversalArrowTo`: **the bound.**
-/

noncomputable section

open CategoryTheory Category Limits Abelian DerivedGeometry DerivedGeometry.SmoothCrystals
  MulOpposite PerfectCorepresentation

universe u

namespace CategoryTheory.Functor.IsUniversalArrowTo

/-- The object of a universal arrow to a retract of a functor is a retract of that of a universal
arrow to the functor. -/
theorem nonempty_retract {C C' D : Type*} [Category* C] [Category* C'] [Category* D] {f : D ⥤ C}
    {g : D ⥤ C'} {i : C ⥤ C'} {p : C' ⥤ C} (e : f ⋙ i ≅ g) (s : i ⋙ p ≅ 𝟭 C) {M : C} {N N' : D}
    {η : M ⟶ f.obj N} (hη : f.IsUniversalArrowTo η) {η' : i.obj M ⟶ g.obj N'}
    (hη' : g.IsUniversalArrowTo η') : Nonempty (Retract N N') := by
  obtain ⟨a, ha⟩ := (hη N').2 (s.inv.app M ≫ p.map (η' ≫ e.inv.app N') ≫ s.hom.app (f.obj N'))
  obtain ⟨b, hb⟩ := (hη' N).2 (i.map η ≫ e.hom.app N)
  dsimp only at ha hb
  refine ⟨⟨a, b, (hη N).1 ?_⟩⟩
  have h₁ := s.hom.naturality (f.map b)
  have h₂ := s.hom.naturality η
  have h₃ := e.inv.naturality b
  dsimp at h₁ h₂ h₃ ⊢
  have h₄ : (η' ≫ e.inv.app N') ≫ i.map (f.map b) = i.map η := by
    rw [assoc, ← h₃, reassoc_of% hb, Iso.hom_inv_id_app]
    exact comp_id _
  rw [f.map_comp, reassoc_of% ha, ← h₁, ← p.map_comp_assoc, h₄, h₂, Iso.inv_hom_id_app_assoc,
    f.map_id, comp_id]

end CategoryTheory.Functor.IsUniversalArrowTo

/-- If the dual of an object has no extensions by a module, so have those of its retracts. -/
theorem CategoryTheory.PerfectCorepresentation.subsingleton_ext_dual_of_retract {D : Type*}
    [Category.{u} D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] {U : D}
    {R : Type u} [Ring R] {ρ : R ≃+* End U} {S S' : D} {j : ℤ} {L : ModuleCat.{u} R} {i : ℕ}
    (h : Subsingleton (Ext.{u} (dual ρ S' j) L i)) (r : Retract S S') :
    Subsingleton (Ext.{u} (dual ρ S j) L i) := by
  let := homModule U ρ S j
  let := homModule U ρ S' j
  let a : dual ρ S j ⟶ dual ρ S' j := ModuleCat.ofHom (dualMap ρ r.r j)
  let b : dual ρ S' j ⟶ dual ρ S j := ModuleCat.ofHom (dualMap ρ r.i j)
  have hab : a ≫ b = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun v => r.retract_assoc (Z := U⟦j⟧) v)
  refine subsingleton_of_forall_eq 0 fun z => ?_
  rw [← z.mk₀_id_comp, ← hab, ← Ext.mk₀_comp_mk₀_assoc,
    Subsingleton.elim ((Ext.mk₀ b).comp z (zero_add i)) 0, Ext.comp_zero]

namespace DerivedGeometry

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
  [G.CommShift ℤ] [G.Additive]
  {e : G.obj (DerivedCategory.freeObject (differentialOperators k A)) ≅ transferObject k A B}
  (he : ∀ r : differentialOperators k A,
    G.map ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
      e.hom ≫ (DerivedCategory.singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))

include he

/-- Maps from a shriek image to translates of the free module are maps to translates of the transfer
module. -/
theorem exists_injective_shriek {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
    (hη : G.IsUniversalArrowTo η) (j : ℤ) :
    ∃ v : (S ⟶ (DerivedCategory.freeObject (differentialOperators k A))⟦j⟧) →+
        (X ⟶ (transferObject k A B)⟦j⟧), Function.Injective v ∧
      ∀ (r : (differentialOperators k A)ᵐᵒᵖ) (x), v (x ≫ (shiftFunctor _ j).map
        ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar r))) =
          v x ≫ (shiftFunctor _ j).map ((DerivedCategory.singleFunctor _ 0).map
            (DifferentialFrame.transferAction (differentialOperators k B)
              (transferOperators k A B) r)) := by
  let ε : G.obj ((DerivedCategory.freeObject (differentialOperators k A))⟦j⟧) ≅
      (transferObject k A B)⟦j⟧ := (G.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso e
  refine ⟨⟨⟨fun f => η ≫ G.map f ≫ ε.hom, by simp⟩, by simp⟩, fun f g h => (hη _).1
    ((cancel_mono ε.hom).1 (by simpa using h)), fun r x => ?_⟩
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, G.map_comp, assoc]
  congr 2
  simp only [ε, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  erw [← assoc, G.commShiftIso_hom_naturality]
  rw [assoc, assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (_ ≫ (shiftFunctor _ j).map ·) (he r.unop)

variable [CharZero k] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
  (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k B (Fin d))

include c c' in
/-- **The dual of the shriek image of a holonomic module is holonomic.** -/
theorem CoordinateSystem.hasCharDimLE_dual {M : ModuleCat.{u} (differentialOperators k B)}
    (hM : c'.differentialFrame.HasCharDimLE M d)
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    {η : (DerivedCategory.singleFunctor _ 0).obj M ⟶ G.obj S} (hη : G.IsUniversalArrowTo η)
    (j : ℤ) : c.differentialFrame.transpose.HasCharDimLE
      (dual (R := (differentialOperators k A)ᵐᵒᵖ) (DerivedCategory.scalarEquiv _) S j) n := by
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Module.Flat B (transferOperators k A B) := c.flat_transferOperators
  obtain ⟨N, hN, π, hπ⟩ := DifferentialFrame.exists_hasCharDimLE_ext_transfer.{u}
    c'.differentialFrame
    c.differentialFrame.transpose (c.isTransferModule c')
    (fun r => (IsScalarTower.algebraMap_apply k A B r).symm) c.transpose_coeff_algebraMap
    c.coord (fun i j => c.deriv_coord i j) (fun r => (mulOperator (k := k)).commutes r) c'.coord
    (fun i j => c'.deriv_coord i j) c'.isCoordinate_differentialFrame (fun _ _ => inferInstance)
    (fun P _ => c'.height_add_ringKrullDim_quotient_mvPolynomial P) hM j.toNat
  obtain ⟨v, hv, hv'⟩ := exists_injective_shriek he hη j
  rcases lt_or_ge j 0 with hj | hj
  · have : Subsingleton (dual (R := (differentialOperators k A)ᵐᵒᵖ)
        (DerivedCategory.scalarEquiv _) S j) :=
      subsingleton_of_forall_eq 0 fun f => hv ((DerivedCategory.single_hom_shift_eq_zero
        hj _).trans (map_zero v).symm)
    exact hN.of_injective 0 fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  let h := Ext.homAddEquiv (X := M) (Y := ModuleCat.of _ (transferOperators k A B)) (n := i)
  have hh (r : (differentialOperators k A)ᵐᵒᵖ) (z : Ext.{u} M
      (ModuleCat.of _ (transferOperators k A B)) i) :
      h (z.comp (Ext.mk₀ (DifferentialFrame.transferAction _ _ r)) (add_zero i)) =
        h z ≫ (shiftFunctor _ (i : ℤ)).map ((DerivedCategory.singleFunctor _ 0).map
          (DifferentialFrame.transferAction _ _ r)) := by
    show Ext.hom _ = _
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    rfl
  let f : (S ⟶ (DerivedCategory.freeObject (differentialOperators k A))⟦(i : ℤ)⟧) →+ N :=
    π.symm.toAddMonoidHom.comp (h.symm.toAddMonoidHom.comp v)
  have hf (x) : π (f x) = h.symm (v x) := π.apply_symm_apply _
  have hf' : Function.Injective f := fun x y hxy => hv (h.symm.injective (π.symm.injective hxy))
  have hsmul (r : (differentialOperators k A)ᵐᵒᵖ)
      (x : S ⟶ (DerivedCategory.freeObject (differentialOperators k A))⟦(i : ℤ)⟧) :
      f (x ≫ (shiftFunctor _ (i : ℤ)).map
        ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar r))) = r • f x := by
    refine π.injective (h.injective ?_)
    rw [hf, h.apply_symm_apply, hv', hπ, hf]
    exact ((hh r _).trans (congrArg (· ≫ _) (h.apply_symm_apply _))).symm
  exact hN.of_injective (N := dual (R := (differentialOperators k A)ᵐᵒᵖ)
    (DerivedCategory.scalarEquiv _) S i) { f with map_smul' := hsmul } hf'

end DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

variable {k A C : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing C] [Algebra k C] [Algebra.Smooth k C]

/-- **Shriek images of connections** along maps of algebras with coordinates are built from the free
module, and their duals have extensions by the operators in one degree only. -/
theorem exists_isUniversalArrowTo_of_finite {n d : ℕ} (c : CoordinateSystem k A (Fin n))
    (c' : CoordinateSystem k C (Fin d)) (f : A →ₐ[k] C)
    (M : ModuleCat.{u} (differentialOperators k C)) [Module.Finite C M] :
    ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
      (η : (DerivedCategory.singleFunctor _ 0).obj M ⟶ (derivedPullback f).obj S),
      (derivedPullback f).IsUniversalArrowTo η ∧
      (∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
        [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
          P (DerivedCategory.freeObject _) → P S) ∧
      ∀ (j : ℤ) (i : ℕ), i ≠ n → Subsingleton (Ext.{u}
        (dual (R := (differentialOperators k A)ᵐᵒᵖ) (DerivedCategory.scalarEquiv _) S j)
        (ModuleCat.of _ (differentialOperators k A)ᵐᵒᵖ) i) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨G, _, _, _, e, he, hG⟩ := exists_derivedInverseImage (k := k) A C
  obtain ⟨θ⟩ := IsInverseImageAlong.nonempty_iso (f := f) hG (isInverseImageAlong_derivedPullback f)
  have hM : c'.differentialFrame.HasCharDimLE M d :=
    c'.differentialFrame.hasCharDimLE_of_finite (fun _ _ => rfl) c'.ringKrullDim_le
  obtain ⟨S, η, hη, -, hS⟩ := c.exists_shriek c' G e he M hM
  refine ⟨S, η ≫ θ.hom.app S, (Functor.IsUniversalArrowTo.comp_iso_iff θ η).2 hη, hS,
    fun j i hi => ?_⟩
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact (c.hasCharDimLE_dual he c' hM hη j).subsingleton_ext
    (c.differentialFrame.isCoordinate_transpose c.isCoordinate_differentialFrame)
    (fun _ _ => inferInstance) (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P)
    (Iso.refl _) hi

/-- **Shriek images along affine maps are left exact**: the bound for connections. -/
theorem isGE_of_isUniversalArrowTo {n d : ℕ} (c : CoordinateSystem k A (Fin n))
    (hd : ∀ p : PrimeSpectrum C, Module.rankAtStalk (R := C) Ω[C⁄k] p ≤ d) (f : A →ₐ[k] C)
    {M : ModuleCat.{u} (differentialOperators k C)} [Module.Finite C M]
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    {η : (DerivedCategory.singleFunctor _ 0).obj M ⟶ (derivedPullback f).obj S}
    (hη : (derivedPullback f).IsUniversalArrowTo η) : S.IsGE (n - d) := by
  obtain ⟨m, U, _, _, _, i, r, hi, hir, ⟨c'⟩⟩ := exists_coordinateSystem_smooth_retraction k C
  obtain ⟨M', _, ⟨θ⟩⟩ : ∃ (M' : ModuleCat.{u} (differentialOperators k U)) (_ : Module.Finite U M'),
      Nonempty ((derivedPullback i).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        (DerivedCategory.singleFunctor _ 0).obj M') := by
    let := i.toRingHom.toAlgebra
    have : IsScalarTower k C U := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
    have : Algebra.Smooth C U := hi
    have : Module.Flat C U := inferInstance
    exact ⟨(inverseImage k C U).obj M, .equiv (inverseImageFunctions M).symm,
      nonempty_single_iso (isInverseImageAlong_derivedPullback i) M⟩
  obtain ⟨S', η', hη', hS', hpure⟩ := exists_isUniversalArrowTo_of_finite c c' (i.comp f) M'
  have h {X Y : Type u} [CommRing X] [Algebra k X] [Algebra.Smooth k X] [CommRing Y] [Algebra k Y]
    (g : X →ₐ[k] Y) := isInverseImageAlong_derivedPullback g
  obtain ⟨e⟩ := (h f).nonempty_comp_iso rfl (h i) (h (i.comp f))
  obtain ⟨s⟩ := (h i).nonempty_comp_iso hir.symm (h r) (h (AlgHom.id k C))
  obtain ⟨s'⟩ := (h (AlgHom.id k C)).nonempty_id_iso
  obtain ⟨ρ⟩ := hη.nonempty_retract e (s ≪≫ s') (η' := θ.hom ≫ η') fun W => by
    have hθ := (Iso.homCongr θ.symm (Iso.refl ((derivedPullback (i.comp f)).obj W))).bijective.comp
      (hη' W)
    refine (iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_))).1 hθ
    simp [Iso.homCongr]
  have := c.isNoetherianRing_differentialOperators.2
  refine DerivedCategory.isGE_of_subsingleton_ext (b := d)
    (fun P _ _ _ hP => P.prop_of_retract ρ (hS' P hP)) (fun j hj g => ?_) fun j i hi => ?_
  · let := f.toRingHom.toAlgebra
    have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    obtain ⟨G, _, _, _, e, he, hG⟩ := exists_derivedInverseImage (k := k) A C
    obtain ⟨κ⟩ := IsInverseImageAlong.nonempty_iso (f := f) (h f) hG
    obtain ⟨v, hv, -⟩ := exists_injective_shriek he
      ((Functor.IsUniversalArrowTo.comp_iso_iff κ η).2 hη) j
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    refine hv (Eq.trans ?_ (map_zero v).symm)
    have := congrArg Ext.hom (ext_eq_zero_of_rankAtStalk_le hd M
      (ModuleCat.of _ (transferOperators k A C)) (i := l) (by omega) (Ext.homEquiv.symm (v g)))
    rwa [Ext.hom, Equiv.apply_symm_apply, Ext.zero_hom] at this
  · exact subsingleton_ext_dual_of_retract (hpure j i hi) ρ

end SatakeTheory.CoarseFunctor.Joint

end
