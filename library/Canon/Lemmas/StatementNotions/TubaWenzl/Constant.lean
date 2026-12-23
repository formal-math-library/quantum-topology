/-
One based ring for all generic parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Uniqueness
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericFamily
import Canon.Lemmas.StatementNotions.TubaWenzl.LabelledGeneric
import Canon.Lemmas.StatementNotions.TubaWenzl.ParityTwist

/-!
# One based ring for all generic parameters

The multiplicities of the categories labelled by all Young diagrams do not change along a connected
family of generic parameters.

* `StatementNotions.exists_marked_along`: from one categorification of a ring, labelled by all
  diagrams, one with the parameters of any other point of the family, with the same elements at all
  labels.
* `StatementNotions.exists_marked_generic`: the same for any two generic parameters and any two
  fourth roots of unity.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace StatementNotions

open TubaWenzl

universe w v u

/-- An object isomorphic to one with a pairing with itself has such a pairing with the same
loop. -/
theorem exists_exactPairing_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
    (e : X ≅ Y) (p : ExactPairing Y Y) : ∃ p' : ExactPairing X X,
      p'.coevaluation' ≫ p'.evaluation' = p.coevaluation' ≫ p.evaluation' := by
  refine ⟨exactPairingCongr e e, ?_⟩
  change ((p.coevaluation' ≫ Y ◁ e.inv) ≫ e.inv ▷ X) ≫
    X ◁ e.hom ≫ e.hom ▷ Y ≫ p.evaluation' = _
  rw [Category.assoc, ← whisker_exchange_assoc]
  simp

/-- The square of `q` is not `-1` for generic parameters. -/
theorem IsGeneric.sq_ne_neg_one {P : Param ℂ} (h : IsGeneric P) : (P.q : ℂ) ^ 2 ≠ -1 := by
  intro e
  refine (isGeneric_iff.1 h).1 2 two_ne_zero ?_
  rw [P.qz_two]
  have := P.q.ne_zero
  field_simp
  linear_combination e

variable {A : Type w} [Ring A] {B : Set A}

/-- **Constancy along a family.** On a connected family of generic parameters with power categories
everywhere, a categorification labelled by all diagrams at one point gives one at every point, with
the same elements at all labels. -/
theorem exists_marked_along {G : Type} [TopologicalSpace G] [PreconnectedSpace G]
    {F : ParamFamily ℂ G} (hF : ∀ t, IsGeneric (F.par t))
    (hC : ∀ t, HasPowerCategory.{v, u} (F.par t))
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling Set.univ X₀) {t₀ : G} (hP : HasParameters X₀ (F.par t₀) 1) (t : G) :
    ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling Set.univ X ∧
      (∀ μ, 𝒞.iso.1.symm (GrothendieckRing.mk (X μ)) =
        𝒞₀.iso.1.symm (GrothendieckRing.mk (X₀ μ))) ∧ HasParameters X (F.par t) 1 := by
  have hm : ∀ μ : YoungDiagram, μ ∈ (Set.univ : Set YoungDiagram) := Set.mem_univ
  have hreg := fun t => (hF t).isRegular_univ
  have := 𝒞₀.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒞₀.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒞₀.C := IsMultitensor.monoidalLinear
  have : ∀ Y Z : 𝒞₀.C, FiniteDimensional ℂ (Y ⟶ Z) := 𝒞₀.isTensor.finite_hom
  have : ∀ n, Module.Finite ℂ (End (lpow (X₀ oneBox) n)) := fun n => 𝒞₀.isTensor.finite_hom _ _
  -- the tower of `𝒞₀`
  have hs₀ := IsBoxRuleLabelling.hasThreeSummandSquare ℂ h₀ (hm _) (hm _)
  obtain ⟨p, T, hT, hbot, hright⟩ := exists_powerTower_of_eigenvalues hs₀ (F.par t₀)
    (one_pow 4) (hF t₀).sq_ne_neg_one hP.1 hP.2
  obtain ⟨A₀, _, B₀, 𝒵, Z, T₀, hZ, hnd₀, hgen₀⟩ :=
    HasModel.hasReference.{0, v, u} (hasModel_of_isRegular (hreg t₀) (hm _) (hm _) (hC t₀))
  have : ∀ Y W : 𝒵.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒵.isTensor.finite_hom
  have := 𝒵.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒵.C := IsMultitensor.monoidalPreadditiveB ℂ
  have hnd := Tower.isNondegenerate_of_labelled h₀ hZ T hbot hright T₀ hnd₀ hgen₀
  have hgen : ∀ n, Function.Surjective (T.genHom n) :=
    T.genHom_surjective_of_finrank_le T₀ hbot.injective hnd₀ hgen₀ fun n =>
      ((finrank_end_lpow ℂ h₀ n).trans (finrank_end_lpow ℂ hZ n).symm).le
  let W := F.regularFamily (hm ⊥) hreg two_ne_zero
  obtain ⟨K⟩ := Tower.exists_cornerRule (T.isGenerated_of_surjective hgen) hnd (W.rule t₀)
  let R₀ : W.Realisation t₀ :=
    { C := 𝒞₀.C
      X := X₀ oneBox
      pairing := p
      γ := 1
      γ_ne := one_ne_zero
      tower := T
      isPowerTower := hT
      corners := K
      isNondegenerate := hnd
      generated := hgen
      exists_retract := fun Z hZ => exists_retract_lpow ℂ h₀ (.of_le fun _ _ _ _ => hm _) Z hZ
      hom_eq_zero := fun hmn f => hom_lpow_eq_zero_of_not_modEq ℂ h₀ hmn f }
  have hΓ : ∀ t, (W.rule t).IsMarkedBoxRule Set.univ (Subtype.val ∘ (W.vertex t).symm) :=
    fun t => (hreg t).isMarkedBoxRule (hm _) (hm _)
  choose R hR using fun t => exists_realisation_of_isRegular hreg (hm _) (hm _) (hm ⊥) t (hC t)
  obtain ⟨Y₀, hY₀, hobj₀, ⟨e₀⟩, heig₀⟩ := R₀.exists_labelling Subtype.val rfl (hΓ t₀)
  obtain ⟨Y, hY, hobj, ⟨e⟩, heig⟩ := (R t).exists_labelling Subtype.val (hR t) (hΓ t)
  let := IsLocallyFinite.toAbelian ℂ (R t).C
  have : IsTensor ℂ (R t).C := { unit_end := (R t).isNondegenerate.1 }
  -- the same multiplicities
  have hN : ∀ μ ∈ (Set.univ : Set YoungDiagram), ∀ ν ∈ (Set.univ : Set YoungDiagram),
      ∀ l ∈ (Set.univ : Set YoungDiagram), Module.finrank ℂ (Y ν ⟶ Y μ ⊗ Y l) =
        Module.finrank ℂ (Y₀ ν ⟶ Y₀ μ ⊗ Y₀ l) := fun μ hμ ν hν l hl => by
    obtain ⟨ia⟩ := hobj ⟨μ, hμ⟩
    obtain ⟨ib⟩ := hobj ⟨l, hl⟩
    obtain ⟨ic⟩ := hobj ⟨ν, hν⟩
    obtain ⟨ja⟩ := hobj₀ ⟨μ, hμ⟩
    obtain ⟨jb⟩ := hobj₀ ⟨l, hl⟩
    obtain ⟨jc⟩ := hobj₀ ⟨ν, hν⟩
    rw [(Linear.homCongr ℂ ic (ia ⊗ᵢ ib)).finrank_eq, (Linear.homCongr ℂ jc (ja ⊗ᵢ jb)).finrank_eq]
    exact R₀.mult_eq R t ⟨μ, hμ⟩ ⟨l, hl⟩ ⟨ν, hν⟩
  obtain ⟨i, hi⟩ := 𝒞₀.exists_of_finrank_eq hY₀ hY hN
  let 𝒞 : BraidedCategorification.{0, w, v, u} ℂ B := { C := (R t).C, iso := i }
  obtain ⟨X, hX, hval⟩ := 𝒞₀.exists_labelling 𝒞 h₀
  refine ⟨𝒞, X, hX, fun μ => ?_, ?_⟩
  · rw [← hval μ (hm μ), RingEquiv.symm_apply_apply]
  have key : ∀ μ, (X₀ μ ≅ Y₀ μ) → Nonempty (X μ ≅ Y μ) := fun μ f => by
    refine 𝒞.nonempty_iso_of_iso_eq_mk (hval μ (hm μ)) ?_
    rw [GrothendieckRing.mk_eq_of_iso f]
    exact hi μ (hm μ)
  -- the marks
  obtain ⟨⟨f⟩, ⟨g⟩⟩ : Nonempty (X₀ twoRow ≅ Y₀ twoRow) ∧ Nonempty (X₀ twoCol ≅ Y₀ twoCol) := by
    refine (hs₀.summands_eq_labels ℂ hY₀ (hm _) (hm _) e₀).resolve_right fun ⟨⟨f⟩, ⟨g⟩⟩ => ?_
    have := heig₀.2.1.1
    have h := eq_of_rSymbol_eq (hP.1.of_iso e₀.symm f g).1.2 heig₀.2.1.2
    refine (hF t₀).sq_ne_neg_one ?_
    rw [one_mul, eq_neg_iff_add_eq_zero] at h
    linear_combination ((F.par t₀).q : ℂ) * h - mul_inv_cancel₀ (F.par t₀).q.ne_zero
  obtain ⟨e₁⟩ := key _ e₀.symm
  obtain ⟨f₁⟩ := key _ f
  obtain ⟨g₁⟩ := key _ g
  have heig' : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (1 * ((F.par t).q : ℂ))
      (-1 * ((F.par t).q : ℂ)⁻¹) (1 * ((F.par t).r : ℂ)⁻¹) := by
    rw [one_mul, neg_one_mul, one_mul]
    exact heig.of_iso e₁.symm f₁.symm g₁.symm
  obtain ⟨p', hp'⟩ := exists_exactPairing_of_iso (e₁ ≪≫ e) (R t).pairing
  refine ⟨heig', isSelfDualityScalar_of_loop
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX (hm _) (hm _)) heig' p' ?_⟩
  rw [hp', (R t).isPowerTower.loop, hR t, one_pow, div_one, one_mul]

/-- **One based ring for all generic parameters.** If one categorification of a ring is labelled by
all diagrams, then every generic parameter and every fourth root of unity has one, with the same
elements at all labels. -/
theorem exists_marked_generic (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P)
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling Set.univ X₀) {P : Param ℂ} (hP : IsGeneric P) {γ : ℂ}
    (hγ : γ ^ 4 = 1) :
    ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling Set.univ X ∧
      (∀ μ, 𝒞.iso.1.symm (GrothendieckRing.mk (X μ)) =
        𝒞₀.iso.1.symm (GrothendieckRing.mk (X₀ μ))) ∧ HasParameters X P γ := by
  have hunit : ∀ {z : ℂ}, z ^ 4 = 1 → ∃ ξ : ℂˣ, (ξ : ℂ) = z ∧ ξ ^ 4 = 1 := fun {z} hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    exact ⟨Units.mk0 z hz0, rfl, Units.ext (by simpa using hz)⟩
  obtain ⟨P₀, γ₀, hP₀, hγ₀, hX₀⟩ := exists_isGeneric 𝒞₀ h₀
  obtain ⟨ξ₀, rfl, hξ₀⟩ := hunit (z := γ₀) (by rcases hγ₀ with rfl | rfl <;> simp)
  obtain ⟨𝒞₁, X₁, h₁, e₁, hX₁⟩ := exists_parityTwist 𝒞₀ h₀ hX₀ (ξ := ξ₀⁻¹)
    (by rw [inv_pow, hξ₀, inv_one])
  rw [Units.inv_mul] at hX₁
  have := isPreconnected_iff_preconnectedSpace.1 isPreconnected_genericValues
  obtain ⟨t₀, rfl⟩ := exists_par_eq hP₀
  obtain ⟨t, rfl⟩ := exists_par_eq hP
  obtain ⟨𝒞₂, X₂, h₂, e₂, hX₂⟩ := exists_marked_along isGeneric_par
    (fun t => hC _ (isGeneric_par t)) 𝒞₁ h₁ hX₁ t
  obtain ⟨ξ, rfl, hξ⟩ := hunit hγ
  obtain ⟨𝒞₃, X₃, h₃, e₃, hX₃⟩ := exists_parityTwist 𝒞₂ h₂ hX₂ hξ
  rw [mul_one] at hX₃
  exact ⟨𝒞₃, X₃, h₃, fun μ => (e₃ μ).trans ((e₂ μ).trans (e₁ μ)), hX₃⟩

end StatementNotions
