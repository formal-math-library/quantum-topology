import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.CocyclePoints
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointRepresentation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.UnitValue
import Canon.Lemmas.OblomkovRozansky.ChartEquivariance
import Canon.Lemmas.OblomkovRozansky.SheafComplexes

/-!
# Equivariant sheaves on the free flag Hilbert scheme

A quasi-coherent sheaf on the free flag Hilbert scheme with an equivariant structure for the torus
`T_sc` gives representations of `T_sc` on the sections over the intersections of the charts.

## Main definitions

* `OblomkovRozansky.equivariantChartSheaf E φ`: these representations.

## Main results

* `OblomkovRozansky.hasWeight_iff_chartRep`: the weight of a map of equivariant sheaves.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules GluedSpectra
open ComplementaryLemmas MatrixFactorization

namespace OblomkovRozansky

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} (E : (freeHilbertScheme n).Modules)
  (φ : SheafEquivariance scalingTorus (freeHilbertOver n) E)

theorem complex_smul_eq (J : ChartSet n) (c : ℂ) (m : ChartSections E J) :
    c • m = (show ChartSections E J from constants (X := freeHilbertOver n) (openChart J) c •
      (show Γ(E, openChart J) from m)) := by
  rw [constants_openChart]
  rfl

theorem isField_complexPoint : IsField Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField ℂ)

/-- The points of the torus separate its functions. -/
theorem eq_zero_of_torusPoint (f : Γ(scalingTorus.left, ⊤))
    (hf : ∀ t : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ scalingTorus, t.left.appTop f = 0) :
    f = 0 := by
  refine (torusFunctionEquiv 0).injective (Subtype.ext (funext fun t => ?_))
  rw [torusFunctionEquiv_apply, hf, map_zero, map_zero]
  rfl

theorem actionAtPoint_one (J : ChartSet n) (m : Γ(E, openChart J)) :
    actionAtPoint φ.iso.hom (isStableOpen_chart J) 1 m = m :=
  DFunLike.congr_fun (actionAtPoint_one_eq_id φ.iso_unit (isStableOpen_chart J)) m

/-- The inverse of an element of `T_sc` as a point of the torus. -/
def inversePoint (t : EquivGroup Unit n 0) : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ scalingTorus :=
  torusPoint _ t⁻¹

theorem inversePoint_eq (t : EquivGroup Unit n 0) : inversePoint t = torusPoint _ t⁻¹ :=
  rfl

theorem inversePoint_one : inversePoint (1 : EquivGroup Unit n 0) = 1 := by
  rw [inversePoint, inv_one, map_one]

theorem inversePoint_mul (s t : EquivGroup Unit n 0) :
    inversePoint (s * t) = inversePoint t * inversePoint s := by
  rw [inversePoint, mul_inv_rev, map_mul]
  rfl

/-- The regular map `t ↦ t⁻¹ m` from `T_sc` to the sections over a chart. -/
def chartOrbit (J : ChartSet n) (m : ChartSections E J) (t : EquivGroup Unit n 0) :
    ChartSections E J :=
  actionAtPoint φ.iso.hom (isStableOpen_chart J) (torusPoint _ t) m

theorem chartOrbit_eq (J : ChartSet n) (m : ChartSections E J) (t : EquivGroup Unit n 0) :
    chartOrbit E φ J m t = actionAtPoint φ.iso.hom (isStableOpen_chart J) (torusPoint _ t) m :=
  rfl

variable [E.IsQuasicoherent]

variable {E} in
theorem actionAtPoint_mul (J : ChartSet n)
    (s t : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ scalingTorus) (m : Γ(E, openChart J)) :
    actionAtPoint φ.iso.hom (isStableOpen_chart J) (s * t) m =
      actionAtPoint φ.iso.hom (isStableOpen_chart J) t
        (actionAtPoint φ.iso.hom (isStableOpen_chart J) s m) :=
  (iso_cocycle_iff isField_complexPoint eq_zero_of_torusPoint isStableOpen_chart
    (isAffineOpen_chart (quotientRings n)) exists_mem_openChart φ.iso).1 φ.iso_cocycle J s t m

theorem exists_chartRep (J : ChartSet n) :
    ∃ ρ : Representation ℂ (EquivGroup Unit n 0) (ChartSections E J), ∀ t m,
      ρ t m = actionAtPoint φ.iso.hom (isStableOpen_chart J) (inversePoint t) m :=
  letI : Module ℂ Γ(E, openChart J) := inferInstanceAs (Module ℂ (ChartSections E J))
  ⟨pointRep φ.iso.hom (isStableOpen_chart J) (complex_smul_eq E J) inversePoint_one inversePoint_mul
    (actionAtPoint_one E φ J) (actionAtPoint_mul φ J), fun _ _ => rfl⟩

/-- The action of `T_sc` on the sections over an intersection of charts. -/
def chartRep (J : ChartSet n) : Representation ℂ (EquivGroup Unit n 0) (ChartSections E J) :=
  (exists_chartRep E φ J).choose

theorem chartRep_apply (J : ChartSet n) (t : EquivGroup Unit n 0) (m : ChartSections E J) :
    chartRep E φ J t m = actionAtPoint φ.iso.hom (isStableOpen_chart J) (inversePoint t) m :=
  (exists_chartRep E φ J).choose_spec t m

theorem chartRep_eq_chartOrbit (J : ChartSet n) (t : EquivGroup Unit n 0) (m : ChartSections E J) :
    chartRep E φ J t m = chartOrbit E φ J m t⁻¹ := by
  rw [chartRep_apply, inversePoint_eq, chartOrbit_eq]

theorem chartOrbit_mem_regularMaps (J : ChartSet n) (m : ChartSections E J) :
    chartOrbit E φ J m ∈ regularMaps (equivGroupRing unitFunctions n 0) (ChartSections E J) :=
  letI : Module ℂ Γ(E, openChart J) := inferInstanceAs (Module ℂ (ChartSections E J))
  actionAtPoint_mem_regularMaps φ.iso.hom (isStableOpen_chart J) (complex_smul_eq E J)
    (torusFunctionEquiv n) torusFunctionEquiv_apply (isAffineOpen_chart _ J) m

theorem isRationalRep_chartRep (J : ChartSet n) : IsRationalRep unitFunctions (chartRep E φ J) :=
  fun m => by
    have h := comp_mem_regularMaps Inv.inv (fun _ ha => MatrixFactorization.inv_mem_equivGroupRing
      (fun _ _ => Algebra.mem_top) ha) (chartOrbit_mem_regularMaps E φ J m)
    simp only [chartRep_eq_chartOrbit]
    exact h

theorem appLE_inversePoint (J : ChartSet n) (t : EquivGroup Unit n 0) (a : quotientFunctions J.1) :
    (pointSection (freeHilbertOver n) (inversePoint t) ≫
      γ[scalingTorus, freeHilbertOver n]).left.appLE _ _
        (le_preimage_pointSection_smul (isStableOpen_chart J) _) (chartFunctions J a) =
      chartFunctions J (quotientTranslate J.1 t a) := by
  have h := chartIso_translation t⁻¹ J (le_preimage_pointSection_smul (isStableOpen_chart J) _) a
  rw [inv_inv] at h
  exact h

theorem chartRep_smul (J : ChartSet n) (t : EquivGroup Unit n 0) (a : quotientFunctions J.1)
    (m : ChartSections E J) :
    chartRep E φ J t (a • m) = quotientTranslate J.1 t a • chartRep E φ J t m := by
  rw [chartRep_apply, chartRep_apply, ChartSections.smul_def, ChartSections.smul_def]
  exact (actionAtPoint_smul φ.iso.hom (isStableOpen_chart J) (inversePoint t)
    (chartFunctions J a) m).trans (congrArg (· • _) (appLE_inversePoint J t a))

theorem restrict_chartRep {J K : ChartSet n} (h : J ≤ K) (t : EquivGroup Unit n 0)
    (m : ChartSections E J) :
    (chartSheaf E).restrict h (chartRep E φ J t m) =
      chartRep E φ K t ((chartSheaf E).restrict h m) := by
  rw [chartRep_apply, chartRep_apply]
  exact res_actionAtPoint φ.iso.hom (isStableOpen_chart J) (isStableOpen_chart K) (inversePoint t)
    (chart_mono _ h) m

/-- **The representations of an equivariant sheaf** on the sections over the charts. -/
def equivariantChartSheaf : EquivariantQuotientSheaf n where
  toQuotientSheaf := chartSheaf E
  rep := chartRep E φ
  rational := isRationalRep_chartRep E φ
  rep_smul := chartRep_smul E φ
  restrict_rep := restrict_chartRep E φ

variable {E} {F : (freeHilbertScheme n).Modules} [F.IsQuasicoherent]
  {ψ : SheafEquivariance scalingTorus (freeHilbertOver n) F} {f : E ⟶ F}
  {c : Γ(scalingTorus.left, ⊤)}

theorem hasWeight_iff_chartOrbit :
    HasWeight ((fst scalingTorus (freeHilbertOver n)).left.appTop c) φ ψ f ↔
      ∀ J (t : EquivGroup Unit n 0) m, (chartMap f).linear J (chartOrbit E φ J m t) =
        (torusFunctionEquiv n c).1 t • chartOrbit F ψ J ((chartMap f).linear J m) t := by
  let (J : ChartSet n) : Module ℂ Γ(F, openChart J) :=
    inferInstanceAs (Module ℂ (ChartSections F J))
  refine (comp_map_eq_iff_actionAtPoint (torusFunctionEquiv n) torusFunctionEquiv_apply
    (isAffineOpen_chart (quotientRings n)) exists_mem_openChart isStableOpen_chart
      (complex_smul_eq F)).trans (forall₃_congr fun J t m => iff_of_eq (congrArg (_ = ·) ?_))
  rw [appLE_pointSection_appTop_fst, complex_smul_eq, torusFunctionEquiv_apply]
  rfl

/-- **The weight of a map of equivariant sheaves** on the sections over the charts. -/
theorem hasWeight_iff_chartRep :
    HasWeight ((fst scalingTorus (freeHilbertOver n)).left.appTop c) φ ψ f ↔
      ∀ J t m, (chartMap f).linear J ((equivariantChartSheaf E φ).rep J t m) =
        (torusFunctionEquiv n c).1 t⁻¹ •
          (equivariantChartSheaf F ψ).rep J t ((chartMap f).linear J m) := by
  change _ ↔ ∀ J t m, (chartMap f).linear J (chartRep E φ J t m) =
    (torusFunctionEquiv n c).1 t⁻¹ • chartRep F ψ J t ((chartMap f).linear J m)
  simp only [hasWeight_iff_chartOrbit, chartRep_eq_chartOrbit]
  exact forall_congr' fun J => ((Equiv.inv _).forall_congr fun t => Iff.rfl).symm

/-- The maps of weight `1` are the equivariant ones. -/
theorem hasWeight_one_iff_chartRep : HasWeight 1 φ ψ f ↔
    ∀ J t m, (chartMap f).linear J ((equivariantChartSheaf E φ).rep J t m) =
      (equivariantChartSheaf F ψ).rep J t ((chartMap f).linear J m) := by
  have h := hasWeight_iff_chartRep φ (ψ := ψ) (f := f) (c := 1)
  rw [map_one, map_one] at h
  refine h.trans (forall₃_congr fun J t m => iff_of_eq (congrArg (_ = ·) ?_))
  exact one_smul ℂ _

variable (n) in
/-- The function on `T_sc × X` of the degree `t`. -/
def degreeCharacter : Γ((scalingTorus ⊗ freeHilbertOver n).left, ⊤) :=
  (fst scalingTorus (freeHilbertOver n)).left.appTop
    ((torusFunctionEquiv n).symm ⟨fun t => (t.2.2.2 : ℂ)⁻¹, Algebra.subset_adjoin (by simp)⟩)

theorem hasWeight_degreeCharacter_iff : HasWeight (degreeCharacter n) φ ψ f ↔
    ∀ J t m, (chartMap f).linear J ((equivariantChartSheaf E φ).rep J t m) =
      (t.2.2.2 : ℂ) • (equivariantChartSheaf F ψ).rep J t ((chartMap f).linear J m) := by
  refine (hasWeight_iff_chartRep φ).trans
    (forall₃_congr fun J t m => iff_of_eq (congrArg (_ = ·) (congrArg (· • _) ?_)))
  rw [RingEquiv.apply_symm_apply]
  simp

end OblomkovRozansky
