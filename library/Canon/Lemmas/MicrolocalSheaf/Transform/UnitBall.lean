import Canon.Lemmas.MicrolocalSheaf.Derived.LineSegments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The integrals over the open unit ball and over a lens

For a Euclidean space `E` of dimension `n`, pulling back to `E × Y`, cutting to the open unit ball
and pushing forward is the shift by `-n`: one coordinate at a time the ball is a family of open
segments. Cutting also to the closed ball about a non-zero `-d` gives zero, as the lines along `d`
meet the lens in half open segments.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal
open scoped RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf.Transform

attribute [local instance] directImagePlusCommShift

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {E : Type u} [NormedAddCommGroup E] {Y : TopCat.{u}}

variable (E Y) in
/-- The open unit ball in the fibres. -/
def unitBallRegion : Opens (TopCat.of (E × Y)) :=
  ⟨{z | ‖z.1‖ ^ 2 < 1}, isOpen_lt (by fun_prop) (by fun_prop)⟩

variable (Y) in
/-- The closed unit ball about `-d` in the fibres. -/
def shiftedBallRegion (d : E) : Closeds (TopCat.of (E × Y)) :=
  ⟨{z | ‖z.1 + d‖ ^ 2 ≤ 1}, isClosed_le (by fun_prop) (by fun_prop)⟩

variable (R E Y) in
/-- Pulling back, cutting to the open unit ball and pushing forward. -/
abbrev unitBallFunctor : DPlus R Y ⥤ DPlus R Y :=
  inverseImagePlus R (fibreProj E Y) ⋙ cutOpenPlus R (unitBallRegion E Y) ⋙
    directImagePlus R (fibreProj E Y)

section Coordinates

variable [InnerProductSpace ℝ E]

/-- The hyperplane orthogonal to a vector. -/
abbrev hyperplane (e : E) : Submodule ℝ E := (ℝ ∙ e)ᗮ

variable (Y) in
/-- The coordinate along a unit vector and the orthogonal one. -/
def lineCoordinates {e : E} (he : ‖e‖ = 1) :
    TopCat.of (E × Y) ≅ TopCat.of (Line.{u} × (hyperplane e × Y)) :=
  TopCat.isoOfHomeo
    { toFun := fun z ↦ (ULift.up ⟪e, z.1⟫, ⟨z.1 - ⟪e, z.1⟫ • e,
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring)⟩, z.2)
      invFun := fun z ↦ (z.1.down • e + (z.2.1 : E), z.2.2)
      left_inv := fun z ↦ Prod.ext (by simp) rfl
      right_inv := fun z ↦ by
        have h : ⟪e, z.1.down • e + (z.2.1 : E)⟫ = z.1.down := by
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
            Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2.1.2]
          ring
        refine Prod.ext (ULift.ext _ _ h) (Prod.ext (Subtype.ext ?_) rfl)
        change z.1.down • e + (z.2.1 : E) - ⟪e, z.1.down • e + (z.2.1 : E)⟫ • e = _
        rw [h, add_sub_cancel_left]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The projection factors through the coordinates. -/
theorem lineCoordinates_proj {e : E} (he : ‖e‖ = 1) :
    (lineCoordinates Y he).hom ≫ lineProj (TopCat.of (hyperplane e × Y)) ≫
      fibreProj (hyperplane e) Y = fibreProj E Y := rfl

/-- The square of the norm in the coordinates. -/
theorem norm_sq_lineCoordinates_inv {e : E} (he : ‖e‖ = 1) (t : ℝ) (w : hyperplane e) :
    ‖t • e + (w : E)‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2, norm_smul, he, Real.norm_eq_abs,
    mul_one, sq_abs]
  simp

variable (Y) in
/-- Half the length of the trace of the unit ball on the lines along `e`. -/
def halfChord (e : E) : C(TopCat.of (hyperplane e × Y), ℝ) :=
  ⟨fun w ↦ Real.sqrt (1 - ‖w.1‖ ^ 2), by fun_prop⟩

/-- Half chords lie between zero and one. -/
theorem halfChord_mem (e : E) (w : hyperplane e × Y) :
    0 ≤ halfChord Y e w ∧ halfChord Y e w ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ‖w.1‖])⟩

/-- The ball in the coordinates. -/
theorem mem_unitBallRegion_iff {e : E} (he : ‖e‖ = 1) (z : Line.{u} × (hyperplane e × Y)) :
    (lineCoordinates Y he).inv.hom z ∈ unitBallRegion E Y ↔
      -halfChord Y e z.2 < z.1.down ∧ z.1.down < halfChord Y e z.2 := by
  change ‖z.1.down • e + (z.2.1 : E)‖ ^ 2 < 1 ↔
    -Real.sqrt (1 - ‖z.2.1‖ ^ 2) < z.1.down ∧ z.1.down < Real.sqrt (1 - ‖z.2.1‖ ^ 2)
  rw [norm_sq_lineCoordinates_inv he, ← abs_lt, ← Real.sqrt_sq_eq_abs,
    Real.sqrt_lt_sqrt_iff (sq_nonneg _), lt_sub_iff_add_lt]

/-- The upper end of the lens on the lines along `d`. -/
def lensTop (d : E) (e : E) : C(TopCat.of (hyperplane e × Y), ℝ) :=
  ⟨fun w ↦ max (-halfChord Y e w) (halfChord Y e w - ‖d‖), by fun_prop⟩

/-- The lens in the coordinates along `d`. -/
theorem mem_lens_iff {d e : E} (hd : d ≠ 0) (he : ‖e‖ = 1) (hd' : d = ‖d‖ • e)
    (z : Line.{u} × (hyperplane e × Y)) :
    (lineCoordinates Y he).inv.hom z ∈ unitBallRegion E Y ∧
        (lineCoordinates Y he).inv.hom z ∈ shiftedBallRegion Y d ↔
      -halfChord Y e z.2 < z.1.down ∧ z.1.down ≤ lensTop (Y := Y) d e z.2 := by
  have hD : 0 < ‖d‖ := norm_pos_iff.2 hd
  rw [mem_unitBallRegion_iff he]
  set t := z.1.down
  set h := halfChord Y e z.2 with hh
  have hh0 : 0 ≤ h := (halfChord_mem e z.2).1
  have key : (lineCoordinates Y he).inv.hom z ∈ shiftedBallRegion Y d ↔
      ‖z.2.1‖ ^ 2 ≤ 1 ∧ |t + ‖d‖| ≤ h := by
    change ‖t • e + (z.2.1 : E) + d‖ ^ 2 ≤ 1 ↔ _
    rw [show t • e + (z.2.1 : E) + d = (t + ‖d‖) • e + (z.2.1 : E) by
      rw [add_smul, ← hd']; abel, norm_sq_lineCoordinates_inv he]
    change _ ↔ _ ∧ _ ≤ Real.sqrt (1 - ‖z.2.1‖ ^ 2)
    rw [← Real.sqrt_sq_eq_abs]
    constructor
    · intro hz
      exact ⟨by nlinarith [sq_nonneg (t + ‖d‖)], Real.sqrt_le_sqrt (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have := (Real.sqrt_le_sqrt_iff (by linarith)).1 h2
      linarith
  rw [key]
  change _ ↔ -h < t ∧ t ≤ max (-h) (h - ‖d‖)
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, (le_max_right _ _).trans' (by linarith [(abs_le.1 h3).2])⟩
  · rintro ⟨h1, h2⟩
    rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · refine ⟨⟨h1, by linarith⟩, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
      by_contra h4
      have : h = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith [not_le.1 h4])
      linarith

end Coordinates

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The closed cut to the whole space is the identity. -/
def cutClosedTopIso (X : TopCat.{u}) : cutClosedPlus R (⊤ : Closeds X) ≅ 𝟭 (DPlus R X) :=
  haveI : IsIso (cutClosedPlusMap R (⊤ : Closeds X)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ ↦
      isIso_cutClosedPlusMap ⊤ fun _ hx ↦ absurd trivial hx
  (asIso (cutClosedPlusMap R (⊤ : Closeds X))).symm

/-- An open cut inside a closed subset is that of the cut to the closed subset. -/
def cutOpenOfSubsetIso {X : TopCat.{u}} {U : Opens X} {C : Closeds X} (h : ∀ x ∈ U, x ∈ C) :
    cutOpenPlus R U ≅ cutClosedPlus R C ⋙ cutOpenPlus R U :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (cutClosedTopIso X).symm _ ≪≫
    cutLocallyClosedPlusCongr fun x ↦ ⟨fun hx ↦ ⟨hx.1, h x hx.1⟩, fun hx ↦ ⟨hx.1, trivial⟩⟩

variable [InnerProductSpace ℝ E] [T2Space Y]

variable (R Y) in
/-- The unit ball functor loses one dimension and a shift along a unit vector. -/
def unitBallStepIso {e : E} (he : ‖e‖ = 1) :
    unitBallFunctor R E Y ≅ unitBallFunctor R (hyperplane e) Y ⋙
      shiftFunctor (DPlus R Y) (-1 : ℤ) :=
  let Y₁ := TopCat.of (hyperplane e × Y)
  let h := halfChord Y e
  let φ := lineCoordinates Y he
  let q₂ := fibreProj (hyperplane e) Y
  let B' : Opens (TopCat.of (Line.{u} × Y₁)) := aboveRegion (-h) ⊓ belowRegion h
  have hB : unitBallRegion E Y = (Opens.map φ.hom).obj B' := Opens.ext (Set.ext fun z ↦ by
    have := mem_unitBallRegion_iff (Y := Y) he (φ.hom.hom z)
    rw [show φ.inv.hom (φ.hom.hom z) = z from ConcreteCategory.congr_hom φ.hom_inv_id z] at this
    exact this.trans Iff.rfl)
  let eq : inverseImagePlus R (fibreProj E Y) ≅
      (inverseImagePlus R q₂ ⋙ inverseImagePlus R (lineProj Y₁)) ⋙ inverseImagePlus R φ.hom :=
    (inverseImagePlusCompIso φ.hom (lineProj Y₁ ≫ q₂)).symm ≪≫
      Functor.isoWhiskerRight (inverseImagePlusCompIso (lineProj Y₁) q₂).symm _
  let eR : directImagePlus R (fibreProj E Y) ≅
      directImagePlus R φ.hom ⋙ directImagePlus R (lineProj Y₁) ⋙ directImagePlus R q₂ :=
    directImageCompIso R φ.hom (lineProj Y₁ ≫ q₂) ≪≫
      Functor.isoWhiskerLeft _ (directImageCompIso R (lineProj Y₁) q₂)
  let ec : inverseImagePlus R φ.hom ⋙ cutOpenPlus R (unitBallRegion E Y) ⋙
      directImagePlus R φ.hom ≅ cutOpenPlus R B' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _ (eqToIso (congrArg (cutOpenPlus R) hB)) ≪≫
        (cutOpenPlusPullbackIso φ.hom B').symm) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (homeomorphImageIso φ) ≪≫
      Functor.rightUnitor _
  let es : inverseImagePlus R (lineProj Y₁) ⋙ cutOpenPlus R B' ⋙ directImagePlus R (lineProj Y₁) ≅
      cutOpenPlus R (unitBallRegion (hyperplane e) Y) ⋙ shiftFunctor (DPlus R Y₁) (-1 : ℤ) :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (cutOpenOfSubsetIso
        (U := B') (C := segmentRegion (-h) h) fun z hz ↦
          (⟨le_of_lt hz.1, le_of_lt hz.2⟩ : (-h) z.2 ≤ z.1.down ∧ z.1.down ≤ h z.2)) _ ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _
        (shiftFunctorCompIsoId (DPlus R Y₁) (1 : ℤ) (-1) (by norm_num)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (openSegmentIso (M := 1)
        (fun w ↦ neg_le_self (halfChord_mem e w).1)
        (fun w ↦ neg_le_neg (halfChord_mem e w).2) fun w ↦ (halfChord_mem e w).2) _ ≪≫
      Functor.isoWhiskerRight (eqToIso (congrArg (cutOpenPlus R) (Opens.ext (Set.ext fun w ↦ by
        change -Real.sqrt (1 - ‖w.1‖ ^ 2) < Real.sqrt (1 - ‖w.1‖ ^ 2) ↔ ‖w.1‖ ^ 2 < 1
        rw [neg_lt_self_iff, Real.sqrt_pos, sub_pos]) :
          positiveRegion (-h) h = unitBallRegion (hyperplane e) Y))) _
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ eR) ≪≫
    Functor.isoWhiskerRight eq (cutOpenPlus R (unitBallRegion E Y) ⋙ directImagePlus R φ.hom ⋙
      directImagePlus R (lineProj Y₁) ⋙ directImagePlus R q₂) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R q₂ ⋙ inverseImagePlus R (lineProj Y₁))
      (Functor.isoWhiskerRight ec (directImagePlus R (lineProj Y₁) ⋙ directImagePlus R q₂)) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R q₂)
      (Functor.isoWhiskerRight es (directImagePlus R q₂)) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R q₂ ⋙ cutOpenPlus R (unitBallRegion _ Y))
      ((directImagePlus R q₂).commShiftIso (-1 : ℤ))

variable (R Y) in
omit [InnerProductSpace ℝ E] [T2Space Y] in
/-- Over a point the unit ball functor is the identity. -/
theorem nonempty_unitBallIso_of_subsingleton [Subsingleton E] :
    Nonempty (unitBallFunctor R E Y ≅ 𝟭 (DPlus R Y)) := by
  let φ : TopCat.of (E × Y) ≅ Y := TopCat.isoOfHomeo
    { toFun := Prod.snd
      invFun := fun y ↦ ((0 : E), y)
      left_inv := fun z ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd
      continuous_invFun := Continuous.prodMk_right 0 }
  have hU : ∀ z : E × Y, z ∈ unitBallRegion E Y := fun z ↦ by
    change ‖z.1‖ ^ 2 < 1
    simp [Subsingleton.elim z.1 0]
  have : IsIso (cutOpenPlusMap R (unitBallRegion E Y)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ ↦
      isIso_cutOpenPlusMap _ fun z hz ↦ absurd (hU z) hz
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (asIso (cutOpenPlusMap R (unitBallRegion E Y))) _ ≪≫ Functor.leftUnitor _) ≪≫
    homeomorphImageIso φ⟩

variable (R) in
/-- The unit ball functor of an `n`-dimensional space is the shift by `-n`. -/
theorem nonempty_unitBallIso [FiniteDimensional ℝ E] (n : ℕ) (hn : Module.finrank ℝ E = n) :
    Nonempty (unitBallFunctor R E Y ≅ shiftFunctor (DPlus R Y) (-(n : ℤ))) := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.1 hn
    obtain ⟨e⟩ := nonempty_unitBallIso_of_subsingleton (E := E) R Y
    exact ⟨e ≪≫ (shiftFunctorZero _ ℤ).symm⟩
  | succ n ih =>
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have he : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
    have : Fact (Module.finrank ℝ E = n + 1) := ⟨hn⟩
    obtain ⟨e⟩ := ih (E := hyperplane (‖x‖⁻¹ • x))
      (Submodule.finrank_orthogonal_span_singleton
        (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)))
    exact ⟨unitBallStepIso R Y he ≪≫ Functor.isoWhiskerRight e _ ≪≫
      (shiftFunctorAdd' _ (-(n : ℤ)) (-1) _ (by push_cast; ring)).symm⟩

/-- The lens of two unit balls with different centres is killed. -/
theorem isZero_lens [FiniteDimensional ℝ E] {d : E} (hd : d ≠ 0) (G : DPlus R Y) :
    IsZero ((directImagePlus R (fibreProj E Y)).obj ((cutOpenPlus R (unitBallRegion E Y)).obj
      ((cutClosedPlus R (shiftedBallRegion Y d)).obj
        ((inverseImagePlus R (fibreProj E Y)).obj G)))) := by
  obtain ⟨e, he, hd'⟩ : ∃ e : E, ‖e‖ = 1 ∧ d = ‖d‖ • e := ⟨‖d‖⁻¹ • d, norm_smul_inv_norm hd, by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), one_smul]⟩
  let Y₁ := TopCat.of (hyperplane e × Y)
  let φ := lineCoordinates Y he
  let q₂ := fibreProj (hyperplane e) Y
  let l : C(Y₁, ℝ) := -halfChord Y e
  let r : C(Y₁, ℝ) := lensTop d e
  let W := (Opens.map φ.inv).obj (unitBallRegion E Y)
  let S := (shiftedBallRegion Y d).preimage φ.inv.hom.continuous
  have hz := isZero_halfOpenBelow (R := R) (l := l) (r := r) (M := 1)
    (fun w ↦ le_max_left _ _) (fun w ↦ neg_le_neg (halfChord_mem e w).2)
    (fun w ↦ max_le ((neg_nonpos.2 (halfChord_mem e w).1).trans zero_le_one)
      (by linarith [(halfChord_mem e w).2, norm_nonneg d]))
    ((inverseImagePlus R q₂).obj G)
  have eS : cutClosedPlus R S ⋙ cutOpenPlus R W ≅
      cutClosedPlus R (segmentRegion l r) ⋙ cutOpenPlus R (aboveRegion l) :=
    cutLocallyClosedPlusCongr fun z ↦ (mem_lens_iff hd he hd' z).trans
      ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hp : φ.inv ≫ fibreProj E Y = lineProj Y₁ ≫ q₂ := by
    rw [← lineCoordinates_proj he, φ.inv_hom_id_assoc]
  let Z := (cutOpenPlus R (unitBallRegion E Y)).obj ((cutClosedPlus R (shiftedBallRegion Y d)).obj
    ((inverseImagePlus R (fibreProj E Y)).obj G))
  let j₁ : (inverseImagePlus R φ.inv).obj Z ≅ (cutOpenPlus R (aboveRegion l)).obj
      ((cutClosedPlus R (segmentRegion l r)).obj
        ((inverseImagePlus R (lineProj Y₁)).obj ((inverseImagePlus R q₂).obj G))) :=
    (cutOpenPlusPullbackIso φ.inv (unitBallRegion E Y)).app _ ≪≫
      (cutOpenPlus R W).mapIso ((cutClosedPlusPullbackIso φ.inv (shiftedBallRegion Y d)).app _ ≪≫
        (cutClosedPlus R S).mapIso ((inverseImagePlusSquareIso hp).app G)) ≪≫
      eS.app _
  have j₂ : Z ≅ (directImagePlus R φ.inv).obj ((inverseImagePlus R φ.inv).obj Z) :=
    ((homeomorphImageIso φ.symm).app Z).symm
  refine ((directImagePlus R q₂).map_isZero hz).of_iso ?_
  exact (directImagePlus R (fibreProj E Y)).mapIso
      (j₂ ≪≫ (directImagePlus R φ.inv).mapIso j₁) ≪≫
    ((directImageCompIso R φ.inv (fibreProj E Y)).symm ≪≫ directImagePlusCongr hp ≪≫
      directImageCompIso R (lineProj Y₁) q₂).app _

end MicrolocalSheaf.Transform
