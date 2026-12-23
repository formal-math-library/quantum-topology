import Canon.Lemmas.SatakeTheory.PairAtlas.ExistsPointedCover
import Canon.Lemmas.SatakeTheory.PairAtlas.TwistCharts
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameValues
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairSteps
import Canon.Lemmas.SatakeTheory.TorusTorsors.RationalSections
import Canon.Lemmas.SatakeTheory.TorusTorsors.TranslationCharts

/-!
# Existence of charts for a pair and its twist

A torus bundle with maps of the simple roots and its twist at a point have rational sections with
the same images, whose orders differ at the point only. So both torus bundles have sections on two
charts at the point with the same rational coordinates, up to powers of a coordinate at the point.

## Main results

* `SatakeTheory.HeckeSlices.nonempty_twistCharts`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SplitTorus
open ClassicalLanglands CurveBridge LanglandsStatement HopfAlgebra BunUnipotent

namespace SatakeTheory.HeckeSlices

variable {k : Type u} [Field k] [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A pair and its twist have charts at the point.** -/
theorem nonempty_twistCharts {w w' : CharacterPair P X} {x : testScheme (.of k k) ⟶ X} {l : Λ →+ ℤ}
    (h : w.IsTwist w' (-Finsupp.single x l)) : Nonempty (TwistCharts w w' x l) := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  let F : SchemeTorsor (scheme k Λ) X := w.torsor
  let F' : SchemeTorsor (scheme k Λ) X := w'.torsor
  let _ := torsorActObj F
  let _ := torsorActObj F'
  obtain ⟨U, _, σ, hσ, σ', hσ', hmap, hord⟩ := h
  -- the charts, with sections of both torsors
  obtain ⟨D, ⟨⟨ρ₀, hρ₀⟩, τ₀, hτ₀⟩, ⟨ρ₁, hρ₁⟩, τ₁, hτ₁⟩ := exists_pointedCover x
    (p := fun N ↦ (∃ ρ : openOver N ⟶ F.tot, ρ ≫ F.proj = openι N) ∧
      ∃ ρ : openOver N ⟶ F'.tot, ρ ≫ F'.proj = openι N)
    (fun {N V} hV hN ↦ ⟨hN.1.imp' (openRes hV ≫ ·) fun ρ hρ ↦ by
        rw [Category.assoc, hρ, openRes_openι],
      hN.2.imp' (openRes hV ≫ ·) fun ρ hρ ↦ by rw [Category.assoc, hρ, openRes_openι]⟩)
    fun S ↦ by
      obtain ⟨N, -, ρ, hρ, hN⟩ := exists_section_of_finset w.torsor S
      obtain ⟨N', -, ρ', hρ', hN'⟩ := exists_section_of_finset w'.torsor S
      refine ⟨N ⊓ N', ⟨⟨openRes inf_le_left ≫ ρ, ?_⟩, openRes inf_le_right ≫ ρ', ?_⟩,
        fun y hy ↦ ⟨hN y hy, hN' y hy⟩⟩
      · exact (Category.assoc _ _ _).trans ((congrArg _ hρ).trans (openRes_openι _))
      · exact (Category.assoc _ _ _).trans ((congrArg _ hρ').trans (openRes_openι _))
  have := D.nonempty_inf
  have : Nonempty D.U₀ := D.nonempty_inf.map fun y ↦ ⟨y.1, y.2.1⟩
  have : Nonempty D.U₁ := D.nonempty_inf.map fun y ↦ ⟨y.1, y.2.2⟩
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  -- the coordinate as a rational function
  let s : X.left.functionFieldˣ := Units.map
    (X.left.germToFunctionField (D.U₀ ⊓ D.U₁)).hom.toMonoidHom D.isUnit_coordinate.unit
  let g : Multiplicative Λ →* X.left.functionFieldˣ :=
    (zpowersHom _ s).comp (AddMonoidHom.toMultiplicative l)
  have hg (m) : X.left.germToFunctionField (D.U₀ ⊓ D.U₁) (D.power l m) = g m :=
    congrArg Units.val (map_zpow (Units.map
      (X.left.germToFunctionField (D.U₀ ⊓ D.U₁)).hom.toMonoidHom) _ _)
  -- the orders of the sections
  have hO (q : testScheme (.of k k) ⟶ X)
      [IsDiscreteValuationRing (X.left.presheaf.stalk (q.left (IsLocalRing.closedPoint k)))]
      (m : Λ) : trivialisedOrder (M := Λ) (U := U) (q.left (IsLocalRing.closedPoint k))
        ⟨F', σ', hσ'⟩ m = trivialisedOrder (M := Λ) (U := U) (q.left (IsLocalRing.closedPoint k))
          ⟨F, σ, hσ⟩ m - Finsupp.single x l q m := by
    rw [← orderAt_sectionFrame, ← orderAt_sectionFrame]
    exact (hord m q).trans (sub_eq_add_neg _ _).symm
  obtain ⟨ρ₀', hρ₀', e₀⟩ := exists_section_ratTranslation_eq (F := F') (hσ := hσ') hτ₀
    (g := ratTranslation (M := Λ) F.isPullback hρ₀ hσ) fun y hy hc _ ↦ by
      obtain ⟨q, hq⟩ := (curvePointEquiv X).surjective ⟨y, hc⟩
      obtain rfl : q.left (IsLocalRing.closedPoint k) = y := congrArg Subtype.val hq
      have hne : q ≠ x := by
        rintro rfl
        exact D.notMem _ hy
      refine (torsorOrder_eq (M := Λ) F.isPullback hσ hρ₀ hy).trans
        (congrArg AddMonoidHom.toMultiplicative (AddMonoidHom.ext fun m ↦ ?_))
      rw [hO, Finsupp.single_eq_of_ne hne]
      exact (sub_zero _).symm
  obtain ⟨ρ₁', hρ₁', e₁⟩ := exists_section_ratTranslation_eq (F := F') (hσ := hσ') hτ₁
    (g := ratTranslation (M := Λ) F.isPullback hρ₁ hσ * g⁻¹) fun y hy hc _ ↦ by
      obtain ⟨q, hq⟩ := (curvePointEquiv X).surjective ⟨y, hc⟩
      obtain rfl : q.left (IsLocalRing.closedPoint k) = y := congrArg Subtype.val hq
      have h₁ := torsorOrder_eq (M := Λ) F.isPullback hσ hρ₁ hy
      have h₂ : pointOrder (q.left (IsLocalRing.closedPoint k)) s =
          .ofAdd (Finsupp.single x (1 : ℤ) q) :=
        D.pointOrder_coordinate (germToFunctionField_res inf_le_right _).symm hy
      have h₃ (m : Multiplicative Λ) : pointOrder (q.left (IsLocalRing.closedPoint k)) (g m) =
          .ofAdd (Finsupp.single x l q m.toAdd) := by
        change pointOrder _ (s ^ l m.toAdd) = _
        rw [map_zpow, h₂]
        rcases eq_or_ne q x with rfl | hne
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, ← ofAdd_zsmul, smul_eq_mul, mul_one]
        · rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne, ofAdd_zero, one_zpow]
          rfl
      refine MonoidHom.ext fun m ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, h₃]
      refine (congrArg (· * _) (DFunLike.congr_fun h₁ m)).trans ?_
      exact congrArg Multiplicative.ofAdd ((sub_eq_add_neg _ _).symm.trans (hO q m.toAdd).symm)
  -- the transitions
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  obtain ⟨τ, -, hτ⟩ := exists_ratTranslation_eq (M := Λ) F.isPullback hρ₀ hρ₁
    (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀) inf_le_right
  let p : Multiplicative Λ →* D.R := charFun (D.U₀ ⊓ D.U₁) τ
  have hp (m) : X.left.germToFunctionField (D.U₀ ⊓ D.U₁) (p m) =
      ratTranslation (M := Λ) F.isPullback hρ₀ hρ₁ m :=
    congrArg Units.val (DFunLike.congr_fun hτ m)
  have he : ratTranslation (M := Λ) F'.isPullback hρ₀' hρ₁' =
      ratTranslation (M := Λ) F.isPullback hρ₀ hρ₁ * g := by
    rw [← ratTranslation_mul F'.isPullback hρ₀' hσ' hρ₁',
      ← ratTranslation_inv F'.isPullback hρ₁' hσ', e₀, e₁,
      ← ratTranslation_mul F.isPullback hρ₀ hσ hρ₁, ← ratTranslation_inv F.isPullback hρ₁ hσ]
    refine MonoidHom.ext fun m ↦ ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv, inv_inv, mul_assoc]
  obtain ⟨c, hc₀, hc₁, hcs, hcp⟩ := exists_twoCharts_ratTranslation (F := F) D.isAffineOpen₀
    D.isAffineOpen₁ h₀₁ D.sup_eq_top hρ₀ hρ₁ hp
  obtain ⟨c', hc₀', hc₁', hcs', hcp'⟩ := exists_twoCharts_ratTranslation (F := F') D.isAffineOpen₀
    D.isAffineOpen₁ h₀₁ D.sup_eq_top hρ₀' hρ₁'
    (p := p * D.power l) fun m ↦ by
      rw [he]
      exact (map_mul (X.left.germToFunctionField (D.U₀ ⊓ D.U₁)).hom _ _).trans
        (congrArg₂ (· * ·) (hp m) (hg m))
  refine ⟨{ toPointedCover := D, charts := c, charts' := c', chart₀_eq := hc₀, chart₁_eq := hc₁,
            chart₀_eq' := hc₀', chart₁_eq' := hc₁', point_eq := hcp'.trans (hcp ▸ rfl)
            map_eq := fun α q q' _ _ hq ↦ ?_ }⟩
  have key {ρ : openOver D.U₀ ⟶ F.tot} {ρ' : openOver D.U₀ ⟶ F'.tot}
      (hρ : ρ ≫ F.proj = openι D.U₀) (hρ' : ρ' ≫ F'.proj = openι D.U₀) (h : ρ = ρ₀)
      (h' : ρ' = ρ₀') : (w.map α).app D.U₀ (sectionFrame F hρ α.1) =
        (w'.map α).app D.U₀ (sectionFrame F' hρ' α.1) := by
    subst h h'
    exact app_sectionFrame_eq (hasFrames_canonicalBundle X.hom) hσ hσ' hρ hρ' e₀ (hmap α)
  have h₁ : (openToChart D.isAffineOpen₀ ≫ c.sect₀) ≫ F.proj = openι D.U₀ := hcs ▸ hρ₀
  have h₁' : (openToChart D.isAffineOpen₀ ≫ c'.sect₀) ≫ F'.proj = openι D.U₀ := hcs' ▸ hρ₀'
  obtain ⟨a, rfl, rfl⟩ := exists_eq_smul_sectionFrame (P := P.toBorelTorus)
    (c.sect₀_proj.trans hc₀) (c'.sect₀_proj.trans hc₀') h₁ h₁' hq
  exact (Scheme.Modules.Hom.app_smul _ _ _).trans ((congrArg (a • ·) (key h₁ h₁' hcs hcs')).trans
    (Scheme.Modules.Hom.app_smul _ _ _).symm)

end SatakeTheory.HeckeSlices
