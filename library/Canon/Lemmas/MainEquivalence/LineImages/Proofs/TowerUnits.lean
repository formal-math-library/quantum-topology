import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerImage
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.UnitImage

/-!
# Direct images of constant sheaves along affine spaces

The direct image of the unit along affine space of dimension `d` over a point is the unit in degree
`-2 d`, and that of a constant sheaf is a multiple of this one.

## Main results

* `SatakeTheory.MainEquivalence.isUnitIn_iff_nonempty_iso`: the unit in a degree, by shifts.
* `SatakeTheory.MainEquivalence.exists_isUnitIn_towerImage`: the direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry LanglandsSpectral
open LanglandsSpectral.RankOne
open DerivedGeometry.ClassicalPrestack (deRhamMap base)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours

/-- A crystal is the unit in the degree `n` when its shift by `n` is the unit. -/
theorem isUnitIn_iff_nonempty_iso [SSet.Quasicategory (DGAlgebra k)]
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)) {n : ℤ}
    {N : sheafColours (base k).deRham} :
    IsUnitIn n N ↔ Nonempty ((shiftFunctor (ColoursQCoh hm (base k).deRham) n).obj N ≅ 𝟙_ _) := by
  let Y := (base k).deRham
  let L : StableHomotopy (Prestack.isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y := toSheafColours Y
  have : L.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  let _ : L.CommShift ℤ := (chosenColours hm Y).commShift
  let F := shiftFunctor (ColoursQCoh hm Y) n
  refine ⟨fun ⟨M, ⟨e⟩, ⟨i⟩⟩ => ⟨F.mapIso e.symm ≪≫ ((L.commShiftIso n).app M).symm ≪≫ i⟩,
    fun ⟨i⟩ => ⟨L.objPreimage N, ⟨L.objObjPreimageIso N⟩, ⟨(L.commShiftIso n).app _ ≪≫
      F.mapIso (L.objObjPreimageIso N) ≪≫ i⟩⟩⟩

/-- Products of units in two degrees. -/
theorem IsUnitIn.tensor {a b : ℤ} {N N' : sheafColours (base k).deRham}
    (h : IsUnitIn a N) (h' : IsUnitIn b N') : IsUnitIn (a + b) (N ⊗ N') := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨i⟩ := (isUnitIn_iff_nonempty_iso hm).1 h
  obtain ⟨j⟩ := (isUnitIn_iff_nonempty_iso hm).1 h'
  refine (isUnitIn_iff_nonempty_iso hm).2 ?_
  let A : ColoursQCoh hm (base k).deRham := N
  let B : ColoursQCoh hm (base k).deRham := N'
  let e : A⟦a⟧ ⊗ B⟦b⟧ ≅ ((A ⊗ B)⟦a⟧)⟦b⟧ := ((tensorLeft (A⟦a⟧)).commShiftIso b).app B ≪≫
    (shiftFunctor _ b).mapIso (((tensorRight B).commShiftIso a).app A)
  exact ⟨(shiftFunctorAdd _ a b).app (A ⊗ B) ≪≫ e.symm ≪≫ (i ⊗ᵢ j) ≪≫ λ_ _⟩

/-- **Direct images of constant sheaves** along affine spaces. -/
theorem exists_isUnitIn_towerImage (d : ℕ) : ∃ L : sheafColours (base k).deRham,
    IsUnitIn (-2 * d) L ∧ ∀ N, Nonempty ((towerImage (base k) d).obj
      ((colourPullback (deRhamMap (affineTowerProj (base k) d))).obj N) ≅ N ⊗ L) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  induction d with
  | zero =>
    have e : deRhamMap (affineTowerProj (base k) 0) = 𝟙 _ := rfl
    refine ⟨𝟙_ _, (isUnitIn_iff_nonempty_iso hm).2 ⟨?_⟩, fun N => ⟨?_⟩⟩
    · exact (shiftFunctorZero' (ColoursQCoh hm (base k).deRham) (-2 * (0 : ℕ) : ℤ) (by simp)).app _
    · exact eqToIso ((congrArg (fun f => (colourPullback f).obj N) e).trans
        (colourPullback_id_obj N)) ≪≫ (ρ_ N).symm
  | succ d ih =>
    obtain ⟨L, hL, h⟩ := ih
    let p := affineTowerProj (base k) d
    let q := timesFunctorProj (affineTower (base k) d) (forget (CommAlgCat.{u} k))
    let L₁ := (lineImage (base k)).obj (𝟙_ _)
    let R := lineImage (affineTower (base k) d)
    have h₁ : IsUnitIn (-2) L₁ := isUnitIn_lineImage (exists_isLineImage _).choose_spec
    refine ⟨L₁ ⊗ L, ?_, fun N => ?_⟩
    · have := h₁.tensor hL
      rwa [show -2 + -2 * (d : ℤ) = -2 * ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this
    · obtain ⟨i⟩ := h (N ⊗ L₁)
      obtain ⟨j⟩ := nonempty_lineImage_pullback (exists_isLineImage
        (affineTower (base k) d)).choose_spec
      obtain ⟨l⟩ := nonempty_lineImage_comp p (exists_isLineImage (base k)).choose_spec
        (exists_isLineImage (affineTower (base k) d)).choose_spec
      let M := (colourPullback (deRhamMap p)).obj N
      have e : (colourPullback (deRhamMap (q.comp p))).obj N =
        (colourPullback (deRhamMap q)).obj M :=
          (colourPullback_deRhamMap_comp_obj q p N).symm
      let l' : (colourPullback (deRhamMap p)).obj L₁ ≅ R.obj (𝟙_ _) :=
        l.app (𝟙_ _) ≪≫ R.mapIso (Functor.Monoidal.εIso (colourPullback _)).symm
      let r₁ : R.obj ((colourPullback (deRhamMap (q.comp p))).obj N) ≅ M ⊗ R.obj (𝟙_ _) :=
        R.mapIso (eqToIso e) ≪≫ j.app M
      let r₂ : M ⊗ R.obj (𝟙_ _) ≅ (colourPullback (deRhamMap p)).obj (N ⊗ L₁) :=
        whiskerLeftIso M l'.symm ≪≫ Functor.Monoidal.μIso (colourPullback (deRhamMap p)) N L₁
      have e₁ : (towerImage (base k) (d + 1)).obj ((colourPullback (deRhamMap
        (affineTowerProj (base k) (d + 1)))).obj N) =
          (towerImage (base k) d).obj (R.obj ((colourPullback (deRhamMap (q.comp p))).obj N)) := rfl
      exact ⟨eqToIso e₁ ≪≫ ((towerImage (base k) d).mapIso (r₁ ≪≫ r₂) ≪≫ i) ≪≫ α_ N L₁ L⟩

end SatakeTheory.MainEquivalence

end
