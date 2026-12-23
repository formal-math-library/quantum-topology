/-
External products with the structure sheaf of a point.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLike

/-!
# The structure sheaf of a point is a unit for the external product

On a product with a point-like first factor the external product with its structure sheaf is
restriction along the second projection.

## Main results

* `GradedRingDiagram.externalUnitLeftNatIso`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

open External

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The projection from a product with a point-like first factor identifies the functions. -/
theorem Map.bijective_snd_app [IsPointLike X] (U : P × Q) :
    Function.Bijective ((Map.snd X Y).app U) := by
  let e : Y.ring U.2 ≃ₐ[ℂ] X.ring U.1 ⊗[ℂ] Y.ring U.2 :=
    (Algebra.TensorProduct.lid ℂ (Y.ring U.2)).symm.trans
      (Algebra.TensorProduct.congr (X.constEquiv U.1) AlgEquiv.refl)
  have h : ∀ f, (Map.snd X Y).app U f = e f := fun f => by
    show (1 : X.ring U.1) ⊗ₜ[ℂ] f = X.constEquiv U.1 (1 : ℂ) ⊗ₜ[ℂ] f
    rw [map_one]
  exact (funext h : _ = ⇑e) ▸ e.bijective

/-- The sums of the weights of the structure sheaf of a point-like diagram are the scalars. -/
def unitConstEquiv [IsPointLike Y] (V : Q) : Tot (unitSheaf Y) V ≃ₗ[ℂ] ℂ :=
  (totUnitEquiv V).restrictScalars ℂ ≪≫ₗ (Y.constEquiv V).symm.toLinearEquiv

theorem totUnitValue_eq_unitConstEquiv [IsPointLike Y] {V : Q} (y : Tot (unitSheaf Y) V) :
    algebraMap ℂ _ (unitConstEquiv V y) = totUnitEquiv V y :=
  algebraMap_constEquiv_symm _

theorem totOf_eq_zero_of_ne [IsPointLike Y] {V : Q} {j : ℤ} (hj : j ≠ 0)
    (y : (unitSheaf Y).obj.obj (⟨V, j⟩ : Y.Site)) : totOf (unitSheaf Y) V j y = 0 := by
  refine (totUnitEquiv V).injective ?_
  rw [map_zero]
  show totUnitValue V (totOf (unitSheaf Y) V j y) = 0
  rw [totUnitValue_totOf]
  exact pointLike_eq_zero_of_mem_piece hj (unitValue_mem (⟨V, j⟩ : Y.Site) y)

/-- Restriction is linear over the constants. -/
theorem totRes_smul_const (M : X.Modules) {U V : P} (h : U ≤ V) (c : ℂ) (x : Tot M U) :
    totRes M h (c • x) = c • totRes M h x := by
  rw [← IsScalarTower.algebraMap_smul (X.ring U) c x, map_smulₛₗ,
    ← IsScalarTower.algebraMap_smul (X.ring V) c]
  exact congrArg (· • _) ((X.res h).commutes c)

section Left

variable [IsPointLike X] (M : Y.Modules)

/-- Sections of `O ⊠ M` are those of `M`. -/
def unitLeftSections (U : P × Q) : Tot (obj (unitSheaf X) M) U ≃ₗ[ℂ] Tot M U.2 :=
  totEquivPairTot (unitSheaf X) M U ≪≫ₗ
    TensorProduct.congr (unitConstEquiv U.1) (LinearEquiv.refl ℂ _) ≪≫ₗ TensorProduct.lid ℂ _

theorem unitLeftSections_sectionTmul (U : P × Q) (y : Tot (unitSheaf X) U.1) (x : Tot M U.2) :
    unitLeftSections M U (sectionTmul (unitSheaf X) M U y x) = unitConstEquiv U.1 y • x := by
  simp [unitLeftSections, totEquivPairTot_sectionTmul]

theorem unitLeftSections_totOf_mem (U : P × Q) (d : ℤ)
    (z : (obj (unitSheaf X) M).obj.obj (⟨U, d⟩ : (X.prod Y).Site)) :
    unitLeftSections M U (totOf (obj (unitSheaf X) M) U d z) ∈ LinearMap.range (totOf M U.2 d) :=
  apply_totOf_mem _ M (unitLeftSections M U).toLinearMap _
  (fun j i h y x => by
    rw [LinearEquiv.coe_coe, unitLeftSections_sectionTmul]
    by_cases hj : j = 0
    · obtain rfl : i = d := by omega
      exact ⟨unitConstEquiv U.1 (totOf _ U.1 j y) • x, map_smul _ _ _⟩
    · rw [totOf_eq_zero_of_ne hj, map_zero, zero_smul]
      exact zero_mem _) z

theorem unitLeftSections_smul (U : P × Q) (g : Y.ring U.2) (t : Tot (obj (unitSheaf X) M) U) :
    unitLeftSections M U ((Map.snd X Y).app U g • t) = g • unitLeftSections M U t := by
  induction t using sections_induction with
  | htmul y x =>
    refine (congrArg (unitLeftSections M U)
      ((smul_sectionTmul (unitSheaf X) M (1 : X.ring U.1) g y x).trans
        (congrArg (sectionTmul (unitSheaf X) M U · (g • x)) (one_smul (X.ring U.1) y)))).trans ?_
    erw [unitLeftSections_sectionTmul, unitLeftSections_sectionTmul]
    exact smul_comm _ (show Y.ring U.2 from g) x
  | hadd t t' ht ht' =>
    erw [smul_add, map_add, ht, ht', map_add, smul_add]

theorem unitLeftSections_totRes {U V : P × Q} (h : U ≤ V) (t : Tot (obj (unitSheaf X) M) U) :
    unitLeftSections M V (totRes (obj (unitSheaf X) M) h t) =
      totRes M h.2 (unitLeftSections M U t) := by
  induction t using sections_induction with
  | htmul y x =>
    rw [totRes_sectionTmul]
    erw [unitLeftSections_sectionTmul, unitLeftSections_sectionTmul, totRes_smul_const]
    refine congrArg (· • _) ?_
    refine (IsPointLike.bijective_algebraMap (Z := X) V.1).1 ?_
    rw [totUnitValue_eq_unitConstEquiv, ← (X.res h.1).commutes,
      totUnitValue_eq_unitConstEquiv]
    exact totUnitValue_totRes h.1 y
  | hadd t t' ht ht' =>
    erw [map_add, map_add, ht, ht', map_add, map_add]

/-- **`O ⊠ M` is the restriction of `M` along the projection.** -/
def externalUnitLeftIso : obj (unitSheaf X) M ≅
    (RightModule.restrict (k := ℂ) ((Map.snd X Y).siteFunctor Map.bijective_snd_app)).obj M :=
  restrictIsoOfSections (Map.snd X Y) Map.bijective_snd_app (unitLeftSections M)
    (unitLeftSections_totOf_mem M) (unitLeftSections_smul M) (unitLeftSections_totRes M)

variable (X Y) in
/-- The unit of the external product on the left, naturally in the other factor. -/
def externalUnitLeftNatIso : (externalProduct X Y).obj (unitSheaf X) ≅
    RightModule.restrict (k := ℂ) ((Map.snd X Y).siteFunctor Map.bijective_snd_app) :=
  NatIso.ofComponents (fun M => externalUnitLeftIso M) fun {M M'} α =>
    restrictIsoOfSections_naturality (Map.snd X Y) Map.bijective_snd_app
      (unitLeftSections M) (unitLeftSections_totOf_mem M) (unitLeftSections_smul M)
      (unitLeftSections_totRes M) (unitLeftSections M')
      (unitLeftSections_totOf_mem M') (unitLeftSections_smul M') (unitLeftSections_totRes M')
      (map (𝟙 (unitSheaf X)) α) α fun U t => by
        induction t using sections_induction with
        | htmul y x =>
          rw [totMapLin_map_sectionTmul, totMapLin_id]
          erw [unitLeftSections_sectionTmul, unitLeftSections_sectionTmul]
          exact (LinearMap.map_smul_of_tower (totMapLin U.2 α) _ x).symm
        | hadd t t' ht ht' =>
          erw [map_add, map_add, ht, ht', map_add, map_add]

end Left

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
