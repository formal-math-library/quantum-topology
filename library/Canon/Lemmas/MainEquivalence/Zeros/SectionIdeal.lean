import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.LocalSection
import Canon.Lemmas.MainEquivalence.Push.Cocycle
import Canon.Lemmas.MainEquivalence.Zeros.ContractedIdeal
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions
import Canon.MainEquivalence.LocallyPrincipal

/-!
# The ideal of a section of a line

A section of a line is a function on its frames.  The function of a frame generates an ideal, which
does not change with the frame; so the section has an ideal on the base, and this ideal is locally
principal.

## Main results

* `MainEquivalence.exists_frame_of_isLocalRing`: lines have frames over local rings.
* `MainEquivalence.SectionOfLine.exists_ideal`: the ideal of a section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SplitTorus (spec)

namespace MainEquivalence

/-- A faithfully flat affine map is faithfully flat on affine parts. -/
theorem faithfullyFlat_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [IsAffineHom f]
    {U : Y.Opens} (hU : IsAffineOpen U) : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.FaithfullyFlat := by
  have hV := hU.preimage f
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨f.flat_appLE hU hV le_rfl, fun p => ?_⟩
  obtain ⟨x, hx⟩ := f.surjective (hU.fromSpec p)
  have hxU : x ∈ f ⁻¹ᵁ U := by
    change f x ∈ U
    rw [hx]
    exact hU.range_fromSpec.le ⟨p, rfl⟩
  refine ⟨hV.primeIdealOf ⟨x, hxU⟩, hU.fromSpec.isOpenEmbedding.injective ?_⟩
  exact (congr($(IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl)
    (hV.primeIdealOf ⟨x, hxU⟩))).trans ((congrArg f (hV.fromSpec_primeIdealOf _)).trans hx)

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- The function of a map along a map of algebras. -/
theorem coordinateOfMap_algHomEquivSpec_comp {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') {f : spec k R ⟶ lineMonoid k} {r : R}
    (h : coordinateOfMap f = (Scheme.ΓSpecIso (.of R)).inv r) :
    coordinateOfMap (algHomEquivSpec φ ≫ f) = (Scheme.ΓSpecIso (.of R')).inv (φ r) := by
  rw [coordinateOfMap_comp, h]
  exact congr($((Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm) r)

variable (L : SchemeTorsor (lineUnits k) Y)

/-- **Lines have frames over local rings.** -/
theorem exists_frame_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
    (f : spec k R ⟶ Y) : ∃ x : spec k R ⟶ L.tot, x ≫ L.proj = f := by
  let e := (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ)
  let g := AddMonoidAlgebra.mapDomainBialgHom k (e.symm : ℤ →+ ULift.{u} ℤ)
  let g' := AddMonoidAlgebra.mapDomainBialgHom k (e : ULift.{u} ℤ →+ ℤ)
  let ε : SplitTorus.scheme k (ULift.{u} ℤ) ⟶ lineUnits k := algHomEquivSpec (g : _ →ₐ[k] _)
  have : IsMonHom ε := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec g
  have : IsIso ε := by
    refine ⟨algHomEquivSpec (g' : _ →ₐ[k] _), ?_, ?_⟩ <;>
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id] <;>
    refine congrArg _ (AlgHom.ext fun x =>
      (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..).trans ?_) <;>
    simp
  let : RightActObj (lineUnits k) L.tot := ⟨L.act, L.action.act_one_point, L.action.act_mul⟩
  let : RightActObj (SplitTorus.scheme k (ULift.{u} ℤ)) L.tot := RightActObj.comap ε
  have := L.flat
  have := L.surjective
  have := L.locallyOfFinitePresentation
  refine SplitTorus.exists_lift_of_isLocalRing (M := ULift.{u} ℤ) L.proj ?_ f
  exact L.isPullback.of_iso' (asIso (L.tot ◁ ε)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Eq.trans (congrArg (· ≫ L.act) (CartesianMonoidalCategory.hom_ext _
      (lift (fst _ _) (snd _ _ ≫ ε)) (by simp) (by simp))) (Category.comp_id _).symm)
    (by simp) (by simp) (by simp)

namespace SectionOfLine

variable {L} (s : SectionOfLine L)

/-- Near each point of the base the function of a frame is a function on the base times a unit. -/
theorem exists_dvd {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] {i : spec k A ⟶ Y} {j : spec k B ⟶ L.tot}
    (h : j ≫ L.proj = algHomEquivSpec (IsScalarTower.toAlgHom k A B) ≫ i) {b : B}
    (hb : coordinateOfMap (j ≫ s.toFun) = (Scheme.ΓSpecIso (.of B)).inv b) {p : Ideal A}
    (hp : p.IsPrime) :
    ∃ f ∉ p, ∃ a : A, b ∣ algebraMap A B a ∧ algebraMap A B a ∣ algebraMap A B f * b := by
  let S := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  let R := Localization.AtPrime p
  have hu (f : p.primeCompl) : IsUnit (algebraMap A S f) := by
    rw [IsScalarTower.algebraMap_apply A B S]
    exact IsLocalization.map_units S
      (⟨_, f, f.2, rfl⟩ : Algebra.algebraMapSubmonoid B p.primeCompl)
  let φ : R →ₐ[k] S := IsLocalization.liftAlgHom (M := p.primeCompl)
    (f := IsScalarTower.toAlgHom k A S) hu
  have hφ (a : A) : φ (algebraMap A R a) = algebraMap A S a := IsLocalization.lift_eq hu a
  obtain ⟨x, hx⟩ := exists_frame_of_isLocalRing L
    (algHomEquivSpec (IsScalarTower.toAlgHom k A R) ≫ i)
  let : RightActObj (lineUnits k) L.tot := ⟨L.act, L.action.act_one_point, L.action.act_mul⟩
  obtain ⟨g, hg, -⟩ := RightActObj.existsUnique_translation (G := lineUnits k) L.isPullback
    (algHomEquivSpec φ ≫ x) (algHomEquivSpec (IsScalarTower.toAlgHom k B S) ≫ j) (by
      rw [Category.assoc, Category.assoc, hx, h, ← algHomEquivSpec_comp_assoc,
        ← algHomEquivSpec_comp_assoc]
      exact congrArg (algHomEquivSpec · ≫ i) (AlgHom.ext hφ))
  have e := congrArg coordinateOfMap (s.lift_act_mul (algHomEquivSpec φ ≫ x) g)
  obtain ⟨r, hr⟩ := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.surjective
    (coordinateOfMap (x ≫ s.toFun))
  obtain ⟨a, f, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
  rw [← Category.assoc, show lift (algHomEquivSpec φ ≫ x) g ≫ L.act = _ from hg, Category.assoc,
    coordinateOfMap_mul, coordinateOfMap_algHomEquivSpec_comp _ hb, Category.assoc,
    coordinateOfMap_algHomEquivSpec_comp φ hr.symm, coordinateOfMap_lineUnitsInclusion] at e
  let γ := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm
  obtain ⟨v, hv⟩ := γ.surjective (MultiplicativePoint.coordinate g)
  have hv' : IsUnit v := (MulEquiv.isUnit_map γ).1 (hv ▸ MultiplicativePoint.isUnit_coordinate g)
  rw [← hv] at e
  refine exists_dvd_of_associated (S := S) (a := a) ⟨hv'.unit * (hu f).unit, ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← mul_assoc]
  refine (congrArg (· * _) (γ.injective ((map_mul γ _ _).trans e))).trans ?_
  rw [← hφ, ← map_mul]
  exact (congrArg φ (IsLocalization.mk'_spec R a f)).trans (hφ a)

/-- Over an affine part of the base the ideal of a section on the frames is generated by one
element, which is near each point of the base a function on the base times a unit. -/
theorem exists_span {U : Y.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (L.proj.left ⁻¹ᵁ U)) :
    ∃ b, ((lineZero k).comap s.toFun.left).ideal ⟨L.proj.left ⁻¹ᵁ U, hV⟩ = Ideal.span {b} ∧
      ∀ p : Ideal Γ(Y.left, U), p.IsPrime → ∃ f ∉ p, ∃ a,
        b ∣ (L.proj.left.appLE U _ le_rfl).hom a ∧ (L.proj.left.appLE U _ le_rfl).hom a ∣
          (L.proj.left.appLE U _ le_rfl).hom f * b := by
  let _ := (Spec.preimage (hU.fromSpec ≫ Y.hom)).hom.toAlgebra
  let _ := (Spec.preimage (hV.fromSpec ≫ L.tot.hom)).hom.toAlgebra
  let _ := (L.proj.left.appLE U (L.proj.left ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let i : spec k Γ(Y.left, U) ⟶ Y := Over.homMk hU.fromSpec (Spec.map_preimage _).symm
  let j : spec k Γ(L.tot.left, L.proj.left ⁻¹ᵁ U) ⟶ L.tot :=
    Over.homMk hV.fromSpec (Spec.map_preimage _).symm
  have e := IsAffineOpen.SpecMap_appLE_fromSpec L.proj.left hU hV le_rfl
  have : IsScalarTower k Γ(Y.left, U) Γ(L.tot.left, L.proj.left ⁻¹ᵁ U) := by
    refine .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Spec.map_injective ?_ :
      Spec.preimage (hV.fromSpec ≫ L.tot.hom) = Spec.preimage (hU.fromSpec ≫ Y.hom) ≫
        L.proj.left.appLE U (L.proj.left ⁻¹ᵁ U) le_rfl))
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, reassoc_of% e, Over.w]
  refine ⟨_, ideal_comap_lineZero s.toFun ⟨_, hV⟩, fun p hp => s.exists_dvd (i := i) (j := j)
    (Over.OverMorphism.ext e.symm) ?_ hp⟩
  exact congr($(hV.fromSpec_app_of_le ⊤ le_top) (coordinateOfMap s.toFun)).trans
    congr($((Spec _).presheaf.map_id _) _)

/-- **The ideal of a section** of a line. -/
theorem exists_ideal : ∃ J : Y.left.IdealSheafData, IsLocallyPrincipal J ∧
    J.comap L.proj.left = (lineZero k).comap s.toFun.left := by
  have : IsAffineHom (lineUnits k).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := L.isAffineHom_proj
  have := L.flat
  have := L.surjective
  refine ⟨((lineZero k).comap s.toFun.left).map L.proj.left, fun z => ?_, ?_⟩
  · obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
    let _ := (L.proj.left.appLE U (L.proj.left ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    have : Module.FaithfullyFlat Γ(Y.left, U) Γ(L.tot.left, L.proj.left ⁻¹ᵁ U) :=
      faithfullyFlat_appLE L.proj.left hU
    obtain ⟨b, hb, hp⟩ := s.exists_span hU (hU.preimage L.proj.left)
    obtain ⟨f, hf, a, ha, h⟩ := exists_comap_span_dvd hp _ (hU.primeIdealOf ⟨z, hz⟩).2
    have hJ : (((lineZero k).comap s.toFun.left).map L.proj.left).ideal ⟨U, hU⟩ =
        (Ideal.span {b}).comap (algebraMap _ Γ(L.tot.left, L.proj.left ⁻¹ᵁ U)) := by
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, hb, ← Scheme.Hom.appLE_eq_app]
      rfl
    have hle := Y.left.basicOpen_le f
    refine ⟨⟨_, hU.basicOpen f⟩, ?_, ⟨Y.left.presheaf.map (homOfLE hle).op a, ?_⟩⟩
    · have := (PrimeSpectrum.mem_basicOpen f (hU.primeIdealOf ⟨z, hz⟩)).2 hf
      rw [← hU.fromSpec_preimage_basicOpen] at this
      exact (hU.fromSpec_primeIdealOf ⟨z, hz⟩).subst (motive := (· ∈ Y.left.basicOpen f)) this
    · rw [← Scheme.IdealSheafData.map_ideal _ (U := ⟨_, hU.basicOpen f⟩) (V := ⟨U, hU⟩) hle, hJ]
      refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun j hj => Ideal.mem_span_singleton.2 ?_)
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ ha))
      let r := (Y.left.presheaf.map (homOfLE hle).op).hom
      have hr : IsUnit (r f) := RingedSpace.isUnit_res_basicOpen Y.left.toRingedSpace f
      exact hr.dvd_mul_left.1 ((map_dvd r (h j hj)).trans (map_mul r f j).dvd)
  · refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : Y.left.affineOpens => ⟨L.proj.left ⁻¹ᵁ U.1, U.2.preimage L.proj.left⟩) ?_ fun U => ?_
    · exact (L.proj.left.preimage_iSup _).symm.trans
        (congrArg (L.proj.left ⁻¹ᵁ ·) (iSup_affineOpens_eq_top Y.left))
    · let _ := (L.proj.left.appLE U.1 (L.proj.left ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
      obtain ⟨b, hb, hp⟩ := s.exists_span U.2 (U.2.preimage L.proj.left)
      rw [Scheme.IdealSheafData.ideal_comap_eq_map _ L.proj.left U _ le_rfl,
        Scheme.IdealSheafData.ideal_map_of_isAffineHom, hb, ← Scheme.Hom.appLE_eq_app]
      exact map_comap_span hp

end SectionOfLine

end MainEquivalence

end
