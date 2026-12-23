import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients

/-!
# Pullbacks of maps along homotopic maps of prestacks

Let two maps of prestacks from `X` to `Y` be homotopic over `Z`.  Then their pullbacks of a map
between sheaves that come from `Z` are the same.

## Main results

* `SatakeTheory.MainEquivalence.exists_natTrans_app_eq`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

section Homotopy

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- The homotopy of dg points of a homotopy followed by a map. -/
theorem dgPointsHomotopy_comp (p : Y ⟶ Z) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) {h' : X.points ⊗ Δ[1] ⟶ Z.points}
    (hh' : h' ≫ Z.proj = fst _ _ ≫ X.proj) (e : h ≫ Hom.points p = h') :
    dgPointsHomotopy h hh ≫ dgPointsMap p = dgPointsHomotopy h' hh' := by
  subst e
  rw [← cancel_mono (dgPoints Z).ι, Category.assoc, dgPointsHomotopy, dgPointsHomotopy,
    dgPointsMap, Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable [Algebra ℚ k]

/-- The transformation of a homotopy at the sheaves that come from `Z` is that of the homotopy of
maps to `Z`. -/
theorem whiskerRight_underlyingPullback_pullbackHomotopy (p : Y ⟶ Z)
    (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj)
    {h' : X.points ⊗ Δ[1] ⟶ Z.points} (hh' : h' ≫ Z.proj = fst _ _ ≫ X.proj)
    (e : h ≫ Hom.points p = h') :
    underlyingPullback p ▷ Δ[1] ≫ pullbackHomotopy h hh = pullbackHomotopy h' hh' := by
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_pullbackHomotopy,
    whiskerLeft_pullbackHomotopy, ← dgPointsHomotopy_comp p h hh hh' e]
  have h₁ : (dgPoints X : SSet.{u + 1}) ◁ (underlyingPullback p ▷ Δ[1]) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ fst _ _) ≫
        (dgPoints Y : SSet.{u + 1}) ◁ underlyingPullback p := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · simp
  rw [reassoc_of% h₁, whiskerLeft_underlyingPullback]
  simp only [← Category.assoc]
  congr 1

end Homotopy

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {T T' : X ⟶ Y}
  {h : X.points ⊗ Δ[1] ⟶ Y.points} (hh : h ≫ Y.proj = fst _ _ ≫ X.proj)
  (h₀ : ι₀ ≫ h = Hom.points T) (h₁ : ι₁ ≫ h = Hom.points T')

include hh h₀ h₁

/-- The transformation of a homotopy is an identity at the sheaves that come from a prestack over
which it is constant. -/
theorem exists_natTrans_app_eq : ∃ θ : hoPull T ⟶ hoPull T', ∀ {Z : Prestack k} (p : Y ⟶ Z)
    (p' : X ⟶ Z), h ≫ Hom.points p = fst _ _ ≫ Hom.points p' →
      ∀ M, ∃ e, θ.app ((hoPull p).obj M) = eqToHom e := by
  have := (isStableCategory_qcoh X).quasicategory
  let α := pullbackHomotopy h hh
  have α₀ : ι₀ ≫ α = underlyingPullback T := lift_const_pullbackHomotopy T h hh _ h₀
  have α₁ : ι₁ ≫ α = underlyingPullback T' := lift_const_pullbackHomotopy T' h hh _ h₁
  refine ⟨hoNatTrans α α₀ α₁, fun {Z} p p' hp M => ?_⟩
  obtain ⟨m, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective M
  have hp' : (fst _ _ ≫ Hom.points p') ≫ Z.proj = fst X.points Δ[1] ≫ X.proj := by
    rw [Category.assoc, Hom.points_proj]
  have key : underlyingPullback p ▷ Δ[1] ≫ α = fst _ _ ≫ underlyingPullback p' :=
    (whiskerRight_underlyingPullback_pullbackHomotopy p h hh hp' hp).trans
      (pullbackHomotopy_const p' hp' rfl)
  let m' : (QCoh Z : SSet.{u + 1}) _⦋0⦌ := m
  let a := MapEdge.component α α₀ α₁ ((underlyingPullback p).app _ m')
  let b := SSet.Edge.id ((underlyingPullback p').app _ m')
  have hab : a.edge = b.edge := by
    refine Eq.trans ?_ (congrArg SSet.Edge.edge (MapEdge.component_fst (underlyingPullback p') m'
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)))
    change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ α) = SSet.yonedaEquiv (_ ≫ _)
    rw [← key, ← SSet.const_comp, lift_whiskerRight_assoc]
  have hs := a.src_eq.symm.trans ((congrArg _ hab).trans b.src_eq)
  have ht := a.tgt_eq.symm.trans ((congrArg _ hab).trans b.tgt_eq)
  refine ⟨congrArg hoObj (hs.trans ht.symm), (homMk_eq_conj_of_edge_eq a b hab hs ht).trans ?_⟩
  refine (congrArg (eqToHom _ ≫ · ≫ eqToHom _) (SSet.Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj (QCoh X : SSet.{u + 1})) _)).trans ?_
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

end Sheaves

end SatakeTheory.MainEquivalence
