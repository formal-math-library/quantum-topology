import Canon.Lemmas.MainEquivalence.Chart.NormalisedFrames
import Canon.Lemmas.MainEquivalence.Torsors.RootValues
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate
import Mathlib.RingTheory.Unramified.Basic

/-!
# Normalised frames exist

Near a point of a curve a generator of the differentials is a unit times `dt` for each coordinate
`t`. So it has an invertible inverse image on the disc at the point. Arcs in a torus have given
values at the simple roots after an extension of the parameters. So a torus bundle has normalised
frames on the discs at finitely many points.

## Main results

* `PowerSeries.isUnit_pullbackForm`: inverse images of generators of the differentials.
* `ClassicalLanglands.Picard.TwoChartCover.exists_seriesHom`: functions on a chart as series.
* `LanglandsStatement.TorusFrame.exists_isNormalised`: normalised frames.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open LanglandsStatement SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow
open KaehlerDifferential TensorProduct
open Multiplicative (ofAdd)

namespace PowerSeries

variable {k A B C : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C] [Algebra B C] [IsScalarTower k B C] (φ : C →ₐ[k] PowerSeries A)

/-- The inverse image of the restriction of a differential. -/
theorem pullbackForm_comp (η : Ω[B⁄k]) :
    pullbackForm (φ.comp (IsScalarTower.toAlgHom k B C)) η =
      pullbackForm φ (KaehlerDifferential.map k k B C η) := by
  have hη : η ∈ Submodule.span B (Set.range (D k B)) := span_range_derivation k B ▸ trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [pullbackForm_D, KaehlerDifferential.map_D, pullbackForm_D]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul b x _ hx =>
    rw [pullbackForm_smul, map_smul, ← algebraMap_smul C b, pullbackForm_smul, hx]
    rfl

/-- **Inverse images of generators of the differentials** are invertible if a function has an
invertible derivative. -/
theorem isUnit_pullbackForm [Algebra.FormallyUnramified B C] {η : Ω[B⁄k]}
    (hη : Submodule.span B {η} = ⊤) {s : C} (hs : IsUnit (derivative A (φ s))) :
    IsUnit (pullbackForm (φ.comp (IsScalarTower.toAlgHom k B C)) η) := by
  obtain ⟨x, hx⟩ : D k C s ∈ LinearMap.range (mapBaseChange k B C) := by
    rw [range_mapBaseChange]
    exact Subsingleton.elim _ _
  suffices h : ∀ x, ∃ c, pullbackForm φ (mapBaseChange k B C x) =
      c * pullbackForm (φ.comp (IsScalarTower.toAlgHom k B C)) η by
    obtain ⟨c, hc⟩ := h x
    rw [hx, pullbackForm_D] at hc
    exact isUnit_of_mul_isUnit_right (hc ▸ hs)
  intro x
  induction x with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, map_add, ha, hc, add_mul]⟩
  | tmul c ω =>
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hη.ge (Submodule.mem_top (x := ω)))
    refine ⟨φ c * φ (algebraMap B C b), ?_⟩
    rw [mapBaseChange_tmul, pullbackForm_smul, ← pullbackForm_comp, pullbackForm_smul, mul_assoc]
    rfl

end PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- A point of an affine open is given by the values of functions. -/
theorem exists_algHom_curveValue (q : testScheme R ⟶ X) {U : X.left.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ q.left ⁻¹ᵁ U) :
    letI := (constants X.hom U).toAlgebra
    ∃ φ : Γ(X.left, U) →ₐ[k] R, (∀ a, φ a = curveValue q h a) ∧
      algHomEquivSpec φ ≫ Over.homMk hU.fromSpec (TwoChartCover.fromSpec_comp_hom hU) = q := by
  let _ := (constants X.hom U).toAlgebra
  refine ⟨{ curveValue q h with commutes' := curveValue_constants q h }, fun _ => rfl,
    Over.OverMorphism.ext ?_⟩
  have h₁ := IsAffineOpen.SpecMap_appLE_fromSpec q.left hU (isAffineOpen_top (Spec (.of R))) h
  have h₂ : Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ (isAffineOpen_top (Spec (.of R))).fromSpec =
      𝟙 _ := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id]
  exact (congrArg (· ≫ hU.fromSpec) (Spec.map_comp (q.left.appLE U ⊤ h)
    (Scheme.ΓSpecIso (.of R)).hom)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q.left) h₂).trans (Category.id_comp _)))))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Functions on an affine open as series on the disc at a point. -/
theorem exists_seriesHom {x : testScheme R ⟶ X} {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ U) {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hD : IsDiscIn V (pointDisc x)) :
    letI := (constants X.hom U).toAlgebra
    ∃ φ : Γ(X.left, U) →ₐ[k] PowerSeries R,
      algHomEquivSpec φ ≫ Over.homMk hU.fromSpec (TwoChartCover.fromSpec_comp_hom hU) =
          seriesOn hV hs hD ≫ pointDiscι x ≫ fst X (testScheme R) ∧
        ∀ η : Ω[Γ(X.left, U)⁄k], Submodule.span Γ(X.left, U) {η} = ⊤ →
          IsUnit (PowerSeries.pullbackForm φ η) := by
  let _ := (constants X.hom U).toAlgebra
  let _ := (constants X.hom V).toAlgebra
  let _ := (X.left.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, V) :=
    .of_algebraMap_eq fun c => (map_constants X.hom hVU c).symm
  have : Algebra.Etale Γ(X.left, U) Γ(X.left, V) := by
    have := HasRingHomProperty.appLE (P := @Etale) (𝟙 X.left) inferInstance ⟨U, hU⟩ ⟨V, hV⟩ hVU
    rwa [show (𝟙 X.left : X.left ⟶ X.left).appLE U V hVU =
      X.left.presheaf.map (homOfLE hVU).op from Category.id_comp _] at this
  have h := le_preimage_discCurvePoint hD.le_preimage
  obtain ⟨ψ, hψ, hψ'⟩ := exists_algHom_curveValue (discCurvePoint (pointDisc x)) hU
    fun _ h' => hVU (h h')
  obtain ⟨χ, hχ, -⟩ := exists_algHom_curveValue (discCurvePoint (pointDisc x)) hV h
  let σ := (openSeries hD hV hs).toAlgHom
  have e : σ.comp ψ = (σ.comp χ).comp (IsScalarTower.toAlgHom k Γ(X.left, U) Γ(X.left, V)) :=
    AlgHom.ext fun a => congrArg σ
      ((hψ a).trans ((curveValue_res _ h hVU a).symm.trans (hχ _).symm))
  refine ⟨σ.comp ψ, (algHomEquivSpec_comp_assoc σ ψ _).trans
    (congrArg (algHomEquivSpec σ ≫ ·) hψ'), fun η hη => ?_⟩
  rw [e]
  refine PowerSeries.isUnit_pullbackForm (σ.comp χ) hη (s := s) ?_
  have h₁ : σ (χ s) =
      PowerSeries.X + PowerSeries.C (curveValue hD.point hD.le_preimage_point s) := by
    have h₂ := openSeries_openCoordinate hD hV hs
    rw [openCoordinate, map_sub, openSeries_baseHom] at h₂
    rw [hχ]
    exact eq_add_of_sub_eq h₂
  simp [h₁]

/-- Functions on the second chart of a curve as series on the disc at a point. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCover.exists_seriesHom
    (C : TwoChartCover X.hom) {x : testScheme R ⟶ X} {V : X.left.Opens} (hVU : V ≤ C.U₁)
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hD : IsDiscIn V (pointDisc x)) :
    ∃ φ : C.toTwoChartCurve.A₁ →ₐ[k] PowerSeries R,
      algHomEquivSpec φ ≫ C.ι₁ = seriesOn hV hs hD ≫ pointDiscι x ≫ fst X (testScheme R) ∧
        ∀ η : Ω[C.toTwoChartCurve.A₁⁄k], Submodule.span C.toTwoChartCurve.A₁ {η} = ⊤ →
          IsUnit (PowerSeries.pullbackForm φ η) :=
  MainEquivalence.exists_seriesHom C.isAffineOpen₁ hVU hV hs hD

/-- The disc of series at a point of the curve is natural in the parameters. -/
theorem discOverMap_seriesOn {S : CommAlgCat.{u} k} (f : R ⟶ S) {x : testScheme R ⟶ X}
    {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hD : IsDiscIn V (pointDisc x)) (hD' : IsDiscIn V (pointDisc (testHom f ≫ x))) :
    discOverMap f ≫ seriesOn hV hs hD ≫ pointDiscι x =
      seriesOn hV hs hD' ≫ pointDiscι (testHom f ≫ x) ≫ X ◁ testHom f :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pointDiscι x)
    (seriesOn_naturality hV hs hD hD' (PointSection.discMap f rfl))).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (seriesOn hV hs hD' ≫ ·) (PointSection.discMap_comp f
        rfl (isDiscToCurve_pointDiscι x) (isDiscToCurve_pointDiscι (testHom f ≫ x))))))

end SatakeTheory.MainEquivalence

/-- **Normalised frames exist** after an extension of the parameters. -/
theorem LanglandsStatement.TorusFrame.exists_isNormalised {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F) {ι Y : Type u} [AddCommGroup Y]
    {D : CellDatum k H ι Λ Y} {b : D.P.Base} {η : b.support → Ω[w.curve.A₁⁄k]}
    (hη : ∀ i, Submodule.span w.curve.A₁ {η i} = ⊤) {T : CommAlgCat.{u} k} [IsDomain T]
    [Algebra.FiniteType k T] {J : Type*} [Finite J] {x : J → (testScheme T ⟶ X)}
    {V : J → X.left.Opens} {s : ∀ j, Γ(X.left, V j)} (hVU : ∀ j, V j ≤ w.cover.U₁)
    (hV : ∀ j, IsAffineOpen (V j)) (hs : ∀ j, IsCoordinate X.hom (s j))
    (hD : ∀ j, IsDiscIn (V j) (pointDisc (x j))) :
    ∃ (S : CommAlgCat.{u} k) (f : T ⟶ S), Algebra.Smooth k S ∧ IsDomain S ∧
      Function.Injective f.hom ∧ ∀ (j) {y : testScheme S ⟶ X}, testHom f ≫ x j = y →
        ∀ hD' : IsDiscIn (V j) (pointDisc y), ∃ a : discOver k S ⟶ F.tot, w.IsNormalised η a ∧
          a ≫ F.proj = seriesOn (hV j) (hs j) hD' ≫ pointDiscι y ≫ fst X (testScheme S) := by
  choose φ hφ hφ' using fun j => w.cover.exists_seriesHom (hVU j) (hV j) (hs j) (hD j)
  obtain ⟨S, f, θ, h₁, h₂, h₃, hθ⟩ :=
    b.exists_hom_powerSeries fun j i => (hφ' j (η i) (hη i)).unit⁻¹
  refine ⟨S, f, h₁, h₂, h₃, ?_⟩
  rintro j _ rfl hD'
  refine ⟨_, ⟨(PowerSeries.mapAlgHom f.hom).comp (φ j), θ j, rfl, fun i => ?_⟩, ?_⟩
  · rw [hθ, PowerSeries.pullbackForm_map, ← map_mul, IsUnit.val_inv_mul, map_one]
  · have h₄ := congrArg (· ≫ fst X (testScheme T)) (discOverMap_seriesOn f (hV j) (hs j) (hD j) hD')
    simp only [Category.assoc, whiskerLeft_fst] at h₄
    rw [Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, w.sect₁_proj,
      algHomEquivSpec_comp_assoc, hφ]
    exact h₄

end
