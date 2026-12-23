import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.MainEquivalence.OpenCell.MovedPoints
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# Frames from sections on affine charts

A section of a torsor of a split torus on an affine chart gives a frame of the line of each
character, and the frames of two charts differ by the characters of the point of the torus that
moves one section to the other.

## Main definitions and results

* `AlgebraicGeometry.SplitTorus.exists_algHom_of_mem`: points with values in fields.
* `AlgebraicGeometry.SplitTorus.chartFrame`: the frame.
* `AlgebraicGeometry.SplitTorus.chartFrame_transition`: the change of frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace HopfAlgebra
open AlgebraicGeometry.Scheme.Modules BunUnipotent ClassicalLanglands.CurveBridge
open PositiveGradedBialgebra (pointHom)
open PositiveGradedBialgebra.Generators (specPointsEquiv)

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- The inclusion of an affine chart, as a point with values in its functions. -/
def chartPoint {U : Y.left.Opens} (hU : IsAffineOpen U) :
    overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ Y :=
  chartι hU

/-- Restriction of points. -/
def chartPointRes {U V : Y.left.Opens} (h : V ≤ U) :
    overSpec (k := CommRingCat.of k) (chartAlg Y.hom V) ⟶ overSpec (chartAlg Y.hom U) :=
  overSpecMap (chartAlgRes Y.hom h).hom

/-- Restriction commutes with the inclusions. -/
@[reassoc]
theorem chartPointRes_chartPoint {U V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : chartPointRes h ≫ chartPoint hU = chartPoint hV :=
  chartRes_chartι hU hV h

/-- Restriction in two steps. -/
theorem chartPointRes_comp {U V W : Y.left.Opens} (h : V ≤ U) (h' : W ≤ V) :
    chartPointRes h' ≫ chartPointRes h = chartPointRes (h'.trans h) := by
  rw [chartPointRes, chartPointRes, overSpecMap_comp]
  exact congrArg overSpecMap (AlgHom.ext fun a => (ConcreteCategory.congr_hom
    (Y.left.presheaf.map_comp (homOfLE h).op (homOfLE h').op) a).symm)

/-- The inclusion of an affine chart is a monomorphism. -/
theorem mono_chartPoint {U : Y.left.Opens} (hU : IsAffineOpen U) : Mono (chartPoint hU) :=
  have : Mono (chartPoint hU).left := inferInstanceAs (Mono hU.fromSpec)
  Over.mono_of_mono_left _

/-- A point whose image lies in an affine chart is given by a map of the functions on the chart. -/
theorem exists_algHom_of_range_subset {A : Type u} [CommRing A] [Algebra k A]
    (m : overSpec (k := CommRingCat.of k) A ⟶ Y) {U : Y.left.Opens} (hU : IsAffineOpen U)
    (h : Set.range m.left ⊆ U) :
    ∃ i : chartAlg Y.hom U →ₐ[k] A, overSpecMap i ≫ chartPoint hU = m := by
  have hr : Set.range m.left ⊆ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ h
  let e := IsOpenImmersion.lift hU.fromSpec m.left hr
  have he : e ≫ hU.fromSpec = m.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨i, hi⟩ := algHomEquivSpec.surjective (Over.homMk e
    ((congrArg (e ≫ ·) (Over.w (chartPoint hU)).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.hom) he).trans (Over.w m)))) :
        overSpec (k := CommRingCat.of k) A ⟶ overSpec (chartAlg Y.hom U))
  exact ⟨i, (congrArg (· ≫ chartPoint hU) hi).trans (Over.OverMorphism.ext he)⟩

/-- A point with values in a field whose image lies in an affine chart is given by a map of the
functions on the chart, and the functions that are units at the image do not map to zero. -/
theorem exists_algHom_of_mem {κ : Type u} [Field κ] [Algebra k κ]
    (m : overSpec (k := CommRingCat.of k) κ ⟶ Y) {U : Y.left.Opens} (hU : IsAffineOpen U)
    (h : m.left (IsLocalRing.closedPoint κ) ∈ U) :
    ∃ i : chartAlg Y.hom U →ₐ[k] κ, overSpecMap i ≫ chartPoint hU = m ∧
      ∀ a : Γ(Y.left, U), m.left (IsLocalRing.closedPoint κ) ∈ Y.left.basicOpen a →
        i (show chartAlg Y.hom U from a) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_algHom_of_range_subset m hU (by
    rintro _ ⟨y, rfl⟩
    rwa [show y = IsLocalRing.closedPoint κ from Subsingleton.elim (α := PrimeSpectrum κ) _ _])
  refine ⟨i, hi, fun a ha h0 => ?_⟩
  have hp : m.left (IsLocalRing.closedPoint κ) =
      hU.fromSpec (Spec.map (CommRingCat.ofHom i.toRingHom) (IsLocalRing.closedPoint κ)) := by
    rw [← hi]
    rfl
  rw [hp] at ha
  have h1 : Spec.map (CommRingCat.ofHom i.toRingHom) (IsLocalRing.closedPoint κ) ∈
      PrimeSpectrum.basicOpen a := by
    rw [← hU.fromSpec_preimage_basicOpen]
    exact ha
  refine h1 (show i.toRingHom a ∈ IsLocalRing.maximalIdeal κ from ?_)
  rw [show i.toRingHom a = 0 from h0]
  exact zero_mem _

/-- An affine open subscheme is the spectrum of its functions. -/
def openToPoint {U : Y.left.Opens} (hU : IsAffineOpen U) :
    openOver U ⟶ overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) :=
  openToChart hU

@[reassoc]
theorem openToPoint_chartPoint {U : Y.left.Opens} (hU : IsAffineOpen U) :
    openToPoint hU ≫ chartPoint hU = openι U :=
  openToChart_chartι hU

@[reassoc]
theorem openToPoint_chartPointRes {U V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : openToPoint hV ≫ chartPointRes h = openRes h ≫ openToPoint hU :=
  openToChart_chartRes hU hV h

variable {M : Type u} [AddCommGroup M] (F : SchemeTorsor (scheme k M) Y)

/-- The frame of the line of a character given by a section of the torsor on an affine chart. -/
def chartFrame {U : Y.left.Opens} (hU : IsAffineOpen U)
    {s : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ F.tot}
    (hs : s ≫ F.proj = chartPoint hU) (χ : M) :
    Γ(F.associatedBundle (FDComod.character k χ), U) :=
  sectionFrame F (σ := openToPoint hU ≫ s)
    (by rw [Category.assoc, hs, openToPoint_chartPoint]) χ

theorem isTrivializingSection_chartFrame {U : Y.left.Opens} (hU : IsAffineOpen U)
    {s : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ F.tot}
    (hs : s ≫ F.proj = chartPoint hU) (χ : M) :
    (F.associatedBundle (FDComod.character k χ)).IsTrivializingSection (chartFrame F hU hs χ) :=
  isTrivializingSection_sectionFrame F _ χ

/-- **The change of frames.** -/
theorem chartFrame_transition {U₀ U₁ : Y.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    {s₀ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₀) ⟶ F.tot}
    {s₁ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U₁) ⟶ F.tot}
    (hs₀ : s₀ ≫ F.proj = chartPoint h₀) (hs₁ : s₁ ≫ F.proj = chartPoint h₁)
    {w : Points k (AddMonoidAlgebra k M) (chartAlg Y.hom (U₀ ⊓ U₁))}
    (hw : F.moved (chartPointRes inf_le_left ≫ s₀) w = chartPointRes inf_le_right ≫ s₁) (χ : M) :
    (F.associatedBundle (FDComod.character k χ)).presheaf.map (homOfLE inf_le_right).op
        (chartFrame F h₁ hs₁ χ) =
      (show Γ(Y.left, U₀ ⊓ U₁) from
          (pointHom w (AddMonoidAlgebra.single χ 1) : chartAlg Y.hom (U₀ ⊓ U₁))) •
        (F.associatedBundle (FDComod.character k χ)).presheaf.map (homOfLE inf_le_left).op
          (chartFrame F h₀ hs₀ χ) := by
  let t : Multiplicative M →* chartAlg Y.hom (U₀ ⊓ U₁) :=
    (pointHom w : AddMonoidAlgebra k M →* chartAlg Y.hom (U₀ ⊓ U₁)).comp (AddMonoidAlgebra.of k M)
  have ht : charPoint t = specPointsEquiv (chartAlg Y.hom (U₀ ⊓ U₁)) w := by
    refine Over.OverMorphism.ext (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) ?_)
    refine congrArg AlgHom.toRingHom (AddMonoidAlgebra.algHom_ext (fun x => ?_)
      (AlgHom.ext fun c => (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm))
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have h := sectionRes_sectionFrame F (σ₀ := openToPoint h₀ ≫ s₀) (σ₁ := openToPoint h₁ ≫ s₁)
    (by rw [Category.assoc, hs₀, openToPoint_chartPoint])
    (by rw [Category.assoc, hs₁, openToPoint_chartPoint]) (τ := openToPoint h₀₁ ≫ charPoint t) (by
      rw [ht, ← openToPoint_chartPointRes_assoc h₀ h₀₁, ← openToPoint_chartPointRes_assoc h₁ h₀₁,
        ← hw, SchemeTorsor.moved, comp_lift_assoc]) χ
  have h' : charFun (U₀ ⊓ U₁) (openToPoint h₀₁ ≫ charPoint t) (Multiplicative.ofAdd χ) = t _ :=
    charFun_openToChart h₀₁ t _
  rw [h'] at h
  exact h

end AlgebraicGeometry.SplitTorus

end
