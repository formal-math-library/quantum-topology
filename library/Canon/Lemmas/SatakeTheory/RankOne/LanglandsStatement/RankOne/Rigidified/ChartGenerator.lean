import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.AffineKaehler
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ChainRule
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.SquareZero
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.PairingPerfect

/-!
# The coordinate form on the neighbourhood of the diagonal of a product with any scheme

Let `t` be a coordinate on an affine open `U` of a curve `X` and let `g = t ∘ p₂ - t ∘ p₁` on the
first neighbourhood of the diagonal of `X`. Over every open `W` of `X × S` over `U` the functions
on the product of the neighbourhood with `S` are free on `1` and `g` over those of `W`, and
`r ∘ p₂ - r ∘ p₁ = (∂r) g` for the lift `∂` of `∂/∂t` to the functions on `X × S`.

## Main results

* `ClassicalLanglands.exists_differenceSections`: the statement on `X`.
* `ClassicalLanglands.sub_pullSection_coordinateField`: the difference on every open of a chart.
* `ClassicalLanglands.exists_chartGenerator`: the statement on `X × S`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (IsFormGenerator
  le_firstDiag_preimage)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The two projections of the neighbourhood have the same points. -/
theorem preimage_firstFst_le_firstSnd (U : X.left.Opens) :
    (firstFst X).left ⁻¹ᵁ U ≤ (firstSnd X).left ⁻¹ᵁ U :=
  (preimage_fst_eq_snd X.hom 1 U).le

/-- An open lies in its preimage on the diagonal. -/
theorem le_preimage_firstDiag (U : X.left.Opens) :
    U ≤ (firstDiag X).left ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, firstDiag_firstFst]
  exact le_rfl

omit [IsSeparated X.hom] in
/-- Pulling back along a section undoes pulling back. -/
theorem pullSection_section {Y Z : Over (Spec (CommRingCat.of k))} {g : Y ⟶ Z} {p : Z ⟶ Y}
    (e : g ≫ p = 𝟙 Y) {U : Y.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (h' : U ≤ g.left ⁻¹ᵁ V) (a : Γ(Y.left, U)) :
    pullSection g h' (pullSection p h a) = a := by
  refine (pullSection_comp g p e h h' (le_refl U) a).trans ?_
  change ((𝟙 Y.left : Y.left ⟶ Y.left).appLE U U le_rfl) a = a
  rw [Scheme.diagonalNeighbourhood.appLE_eq_id _ rfl]
  rfl

/-- **The functions on the neighbourhood over a chart with coordinate `t`** are free on `1` and
the difference `g` of the two inverse images of `t`. -/
theorem exists_differenceSections {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) :
    ∃ g : Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U), g * g = 0 ∧
      pullSection (firstDiag X) (le_preimage_firstDiag U) g = 0 ∧
      (Function.Bijective fun z : Γ(X.left, U) × Γ(X.left, U) =>
        pullSection (firstFst X) le_rfl z.1 + pullSection (firstFst X) le_rfl z.2 * g) ∧
      g = pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U) (c.coord 0) -
        pullSection (firstFst X) le_rfl (c.coord 0) ∧
      ∀ a, pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U) a -
          pullSection (firstFst X) le_rfl a =
        pullSection (firstFst X) le_rfl (c.deriv 0 a) * g := by
  obtain ⟨θ₁, hi, h0, hs, hsq, hsmul, hD⟩ := exists_kaehlerSections X.hom hU
    ((firstFst X).left ⁻¹ᵁ U) rfl (preimage_firstFst_le_firstSnd U) (le_preimage_firstDiag U)
  let θ : Ω[Γ(X.left, U)⁄k] →+ Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U) := θ₁
  have hω : ∀ ω : Ω[Γ(X.left, U)⁄k], ω = c.basis.repr ω 0 • c.basis 0 := fun ω => by
    conv_lhs => rw [← c.basis.sum_repr ω, Fin.sum_univ_one]
  have hθ : ∀ ω : Ω[Γ(X.left, U)⁄k], θ ω =
      pullSection (firstFst X) le_rfl (c.basis.repr ω 0) * θ (c.basis 0) := fun ω =>
    (congrArg θ (hω ω)).trans (hsmul _ _)
  have hdiag : ∀ a, pullSection (firstDiag X) (le_preimage_firstDiag U)
      (pullSection (firstFst X) le_rfl a) = a := fun a =>
    pullSection_section (firstDiag_firstFst X) _ _ a
  refine ⟨θ (c.basis 0), hsq _ _ (h0 _) (h0 _), h0 _, ⟨fun z z' h => ?_, fun x => ?_⟩, ?_,
    fun a => (hD a).symm.trans (hθ _)⟩
  · have h₁ : z.1 = z'.1 := by
      have e := congrArg (pullSection (firstDiag X) (le_preimage_firstDiag U)) h
      simp only [map_add, map_mul, hdiag, show pullSection (firstDiag X)
        (le_preimage_firstDiag U) (θ (c.basis 0)) = 0 from h0 _, mul_zero, add_zero] at e
      exact e
    dsimp only at h
    rw [h₁] at h
    have h₂ : θ (z.2 • c.basis 0) = θ (z'.2 • c.basis 0) :=
      (hsmul _ _).trans ((add_left_cancel h).trans (hsmul _ _).symm)
    refine Prod.ext h₁ ?_
    have h₃ := congrArg (fun ω => c.basis.repr ω 0) (hi h₂)
    simpa using h₃
  · let a := pullSection (firstDiag X) (le_preimage_firstDiag U) x
    obtain ⟨ω, hx⟩ := hs (x - pullSection (firstFst X) le_rfl a) (by
      change pullSection (firstDiag X) (le_preimage_firstDiag U) _ = 0
      rw [map_sub, hdiag, sub_self])
    refine ⟨(a, c.basis.repr ω 0), ?_⟩
    change _ + _ * _ = x
    rw [← hθ]
    change _ + θ₁ ω = x
    rw [hx, add_sub_cancel]
  · rw [c.basis_apply]
    exact hD _

variable [CharZero k]

/-- **The difference of the inverse images of a function on an open of a chart is its derivative
times that of the coordinate.** -/
theorem sub_pullSection_coordinateField {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {g : Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U)}
    (hg : g = pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U) (c.coord 0) -
      pullSection (firstFst X) le_rfl (c.coord 0))
    {U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U')) :
    pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U') a -
        pullSection (firstFst X) le_rfl a =
      pullSection (firstFst X) le_rfl ((coordinateField hU c le_rfl 0).1.1 ⟨U', h⟩ a) *
        (firstOver X).left.presheaf.map (homOfLE ((firstFst X).left.preimage_mono h)).op g := by
  choose f hf hyf using fun y : U' => hU.exists_basicOpen_le (V := U') ⟨y.1, y.2⟩ (h y.2)
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨(firstOver X).left.presheaf, (firstOver X).left.IsSheaf⟩ :
      TopCat.Sheaf CommRingCat.{u} (firstOver X).left.toTopCat)
    (fun y : U' => (firstFst X).left ⁻¹ᵁ X.left.basicOpen (f y)) _
    (fun y => homOfLE ((firstFst X).left.preimage_mono (hf y)))
    (fun z hz => Opens.mem_iSup.2 ⟨⟨_, hz⟩, hyf ⟨_, hz⟩⟩) _ _ fun y => ?_
  obtain ⟨g', -, -, -, hg', hsub⟩ := exists_differenceSections (hU.basicOpen (f y))
    (basicOpenCoordinates X hU (f y) c)
  have hres : ∀ {V : X.left.Opens} (hV : X.left.basicOpen (f y) ≤ V) (b : Γ(X.left, V)),
      (firstOver X).left.presheaf.map (homOfLE ((firstFst X).left.preimage_mono hV)).op
          (pullSection (firstSnd X) (preimage_firstFst_le_firstSnd V) b) =
        pullSection (firstSnd X) (preimage_firstFst_le_firstSnd _) (restrictSections X hV b) ∧
      (firstOver X).left.presheaf.map (homOfLE ((firstFst X).left.preimage_mono hV)).op
          (pullSection (firstFst X) le_rfl b) =
        pullSection (firstFst X) le_rfl (restrictSections X hV b) := fun {V} hV b =>
    ⟨(InvariantFrame.map_pullSection _ _ _ b).trans
        (InvariantFrame.pullSection_restrictSections _ hV _ b).symm,
      (InvariantFrame.map_pullSection _ _ _ b).trans
        (InvariantFrame.pullSection_restrictSections _ hV _ b).symm⟩
  have hgg : (firstOver X).left.presheaf.map
      (homOfLE ((firstFst X).left.preimage_mono (X.left.basicOpen_le (f y)))).op g = g' := by
    rw [hg, map_sub, (hres _ _).1, (hres _ _).2, hg']
    rfl
  have hop : restrictSections X (hf y) ((coordinateField hU c le_rfl 0).1.1 ⟨U', h⟩ a) =
      (basicOpenCoordinates X hU (f y) c).deriv 0 (restrictSections X (hf y) a) := by
    rw [coe_coordinateField, ((differentialFrameOn X hU c).op 0).2.1 ⟨U', h⟩
      ⟨_, X.left.basicOpen_le (f y)⟩ (hf y),
      ← differentialFrameOn_op_apply X (hU.basicOpen (f y)) (basicOpenCoordinates X hU (f y) c),
      ← restrictOperators_op]
    rfl
  dsimp only
  rw [map_sub, map_mul, (hres (hf y) _).1, (hres (hf y) _).2, (hres (hf y) _).2, hop, hsub, ← hgg,
    ← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

variable (S)

omit [IsSeparated X.hom] in
omit [CharZero k] in
/-- The neighbourhood times `S` is the base change of the neighbourhood. -/
theorem isPullback_firstFst_whisker :
    IsPullback (SemiCartesianMonoidalCategory.fst (firstOver X) S).left (firstFst X ▷ S).left
      (firstFst X).left
      (SemiCartesianMonoidalCategory.fst X S).left := by
  have h₁ : IsPullback (SemiCartesianMonoidalCategory.snd X S).left
    (SemiCartesianMonoidalCategory.fst X S).left S.hom X.hom :=
    (IsPullback.of_hasPullback X.hom S.hom).flip
  have h₂ : IsPullback ((firstFst X ▷ S).left ≫ (SemiCartesianMonoidalCategory.snd X S).left)
    (SemiCartesianMonoidalCategory.fst (firstOver X) S).left S.hom
      ((firstFst X).left ≫ X.hom) := by
    rw [Over.w, show (firstFst X ▷ S).left ≫ (SemiCartesianMonoidalCategory.snd X S).left =
      (SemiCartesianMonoidalCategory.snd (firstOver X) S).left from
      congrArg CommaMorphism.left (whiskerRight_snd (firstFst X) S)]
    exact (IsPullback.of_hasPullback (firstOver X).hom S.hom).flip
  exact (IsPullback.of_right h₂ (congrArg CommaMorphism.left (whiskerRight_fst (firstFst X) S))
    h₁).flip

variable {S}

omit [CharZero k] in
/-- The functions of the neighbourhood times `S` are free on `1` and the pullback of `g`. -/
theorem bijective_pullSection_squareZero {U : X.left.Opens} (hU : IsAffineOpen U)
    {g : Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U)} (hg : g * g = 0)
    (hb : Function.Bijective fun z : Γ(X.left, U) × Γ(X.left, U) =>
      pullSection (firstFst X) le_rfl z.1 + pullSection (firstFst X) le_rfl z.2 * g)
    {W : (X ⊗ S).left.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hle : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (SemiCartesianMonoidalCategory.fst (firstOver X) S).left
      ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U) :
    Function.Bijective fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
      pullSection (firstFst X ▷ S) le_rfl z.1 + pullSection (firstFst X ▷ S) le_rfl z.2 *
        pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S) hle g := by
  have hV : IsAffineOpen ((firstFst X).left ⁻¹ᵁ U) := by
    have e : (firstFst X).left ⁻¹ᵁ U =
        Scheme.diagonalNeighbourhood.ι X.hom 1 ⁻¹ᵁ squareOpen X.hom U := by
      change Scheme.diagonalNeighbourhood.fst X.hom 1 ⁻¹ᵁ U =
        Scheme.diagonalNeighbourhood.fst X.hom 1 ⁻¹ᵁ U ⊓ Scheme.diagonalNeighbourhood.snd X.hom 1
        ⁻¹ᵁ U
      rw [← preimage_fst_eq_snd, inf_idem]
    rw [e]
    exact (isAffineOpen_squareOpen X.hom hU).preimage _
  have H := (Scheme.Modules.isPushout_inf_preimage_of_isPullback (isPullback_firstFst_whisker S)
    hV hW hU le_rfl hWU).flip
  have hD := CommRingCat.bijective_squareZero_of_isPushout H g hg hb
  let D := (SemiCartesianMonoidalCategory.fst (firstOver X) S).left ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U ⊓
    (firstFst X ▷ S).left ⁻¹ᵁ W
  have he : D = (firstFst X ▷ S).left ⁻¹ᵁ W := inf_eq_right.2 hle
  have : IsIso ((firstOver X ⊗ S).left.presheaf.map (homOfLE he.ge).op) := by
    rw [show homOfLE he.ge = eqToHom he.symm from rfl]
    infer_instance
  convert (ConcreteCategory.bijective_of_isIso
    ((firstOver X ⊗ S).left.presheaf.map (homOfLE he.ge).op)).comp hD using 1
  funext z
  simp only [Function.comp_apply, map_add, map_mul]
  exact (congrArg₂ (· + ·) (InvariantFrame.map_pullSection _ _ _ z.1) (congrArg₂ (· * ·)
    (InvariantFrame.map_pullSection _ _ _ z.2) (InvariantFrame.map_pullSection _ _ _ g))).symm

omit [IsSeparated X.hom] in
omit [CharZero k] in
/-- The preimage on the neighbourhood times `S` of an open over an open of `X`. -/
theorem preimage_le_preimage_fst {W : (X ⊗ S).left.Opens} {U' : X.left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U') :
    (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (SemiCartesianMonoidalCategory.fst (firstOver X) S).left ⁻¹ᵁ
    (firstFst X).left ⁻¹ᵁ U' := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← whiskerRight_fst (firstFst X) S,
    Over.comp_left, Scheme.Hom.comp_preimage]
  exact (firstFst X ▷ S).left.preimage_mono hW

omit [CharZero k] in
/-- Over every open of the base the functions are free on `1` and the pullback of `g`. -/
theorem bijective_pullSection_generator {U : X.left.Opens} (hU : IsAffineOpen U)
    {g₀ : Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U)} (hsq : g₀ * g₀ = 0)
    (hb : Function.Bijective fun z : Γ(X.left, U) × Γ(X.left, U) =>
      pullSection (firstFst X) le_rfl z.1 + pullSection (firstFst X) le_rfl z.2 * g₀)
    {g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ
       (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)}
    (hg : g = pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
      (preimage_le_preimage_fst le_rfl) g₀)
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) :
    Function.Bijective fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
      pullSection (firstFst X ▷ S) le_rfl z.1 + pullSection (firstFst X ▷ S) le_rfl z.2 *
        (firstOver X ⊗ S).left.presheaf.map
          (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g := by
  have h₁ : ∀ {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
    U), Function.Bijective
      fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
      (firstFst X ▷ S).left.app W z.1 + (firstFst X ▷ S).left.app W z.2 *
        (firstOver X ⊗ S).left.presheaf.map
          (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g := by
    intro W hW
    refine Scheme.bijective_squareZero_of_affine (firstFst X ▷ S).left g
      (fun W hWa hW => ?_) hW
    rw [hg, InvariantFrame.map_pullSection, Scheme.Hom.app_eq_appLE]
    exact bijective_pullSection_squareZero hU hsq hb hWa hW _
  have h₂ := h₁ hW
  rw [Scheme.Hom.app_eq_appLE] at h₂
  exact h₂

omit [CharZero k] in
/-- If the functions are free on `1` and a function `g` vanishing on the diagonal, then `g`
generates those vanishing on the diagonal. -/
theorem isFormGenerator_of_bijective {O : (X ⊗ S).left.Opens}
    (g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ O))
    (hb : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ O),
      Function.Bijective fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
        pullSection (firstFst X ▷ S) le_rfl z.1 + pullSection (firstFst X ▷ S) le_rfl z.2 *
          (firstOver X ⊗ S).left.presheaf.map
            (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g)
    (hd : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ O), pullSection (firstDiag X ▷ S)
      (le_firstDiag_preimage W) ((firstOver X ⊗ S).left.presheaf.map
        (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g) = 0) :
    IsFormGenerator X S g := fun W hW h₀ => by
  refine ⟨fun a a' h => congrArg Prod.snd ((hb W hW).1 (a₁ := ((0 : _), a))
    (a₂ := ((0 : _), a')) ?_), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · change _ + _ = _ + _
    rw [map_zero, zero_add, zero_add]
    exact h
  · obtain ⟨⟨a, b⟩, rfl⟩ := (hb W hW).2 x
    refine ⟨b, ?_⟩
    change pullSection (firstDiag X ▷ S) h₀ (_ + _) = 0 at hx
    rw [map_add, map_mul, hd W hW, mul_zero, add_zero,
      pullSection_section SchemeTorsor.firstDiag_whisker_fst] at hx
    subst hx
    dsimp only
    rw [map_zero, zero_add]
  · rintro ⟨a, rfl⟩
    change pullSection (firstDiag X ▷ S) h₀ (pullSection (firstFst X ▷ S) le_rfl a * _) = 0
    rw [map_mul, hd W hW, mul_zero]

/-- The coefficient of the differences of inverse images lifts `∂/∂t`. -/
theorem isLiftedAlong_of_sub_eq {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {g₀ : Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U)}
    (hg₀ : g₀ = pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U) (c.coord 0) -
      pullSection (firstFst X) le_rfl (c.coord 0))
    (hsq : g₀ * g₀ = 0)
    (D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U →
      Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W))
    (hD : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
      (r : Γ((X ⊗ S).left, W)),
      pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
          pullSection (firstFst X ▷ S) le_rfl r =
        pullSection (firstFst X ▷ S) le_rfl (D W hW r) *
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst hW) g₀)
    (huniq : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
      U)
      (a b : Γ((X ⊗ S).left, W)), pullSection (firstFst X ▷ S) le_rfl a *
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst hW) g₀ =
        pullSection (firstFst X ▷ S) le_rfl b *
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst hW) g₀ → a = b) :
    IsLiftedAlong (coordinateField hU c le_rfl 0) D where
  res {W W'} hW i r := by
    refine huniq W' (i.trans hW) _ _ ((?_ : _ = _).trans (hD W' (i.trans hW) _))
    have e := congrArg ((firstOver X ⊗ S).left.presheaf.map
      (homOfLE ((firstFst X ▷ S).left.preimage_mono i)).op) (hD W hW r)
    rw [map_mul, map_sub, InvariantFrame.map_pullSection, InvariantFrame.map_pullSection,
      InvariantFrame.map_pullSection, InvariantFrame.map_pullSection] at e
    refine Eq.trans (congrArg (· * _) ?_) (e.symm.trans (congrArg₂ (· - ·) ?_ ?_))
    · exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE i).op) _
    · exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE i).op) r).symm
    · exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE i).op) r).symm
  leibniz W hW r r' := by
    refine huniq W hW _ _ ?_
    have h₁ := hD W hW r
    have h₂ := hD W hW r'
    have h₃ : pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
      (preimage_le_preimage_fst hW) g₀ *
        pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
          (preimage_le_preimage_fst hW) g₀ = 0 := by
      rw [← map_mul, hsq, map_zero]
    rw [sub_eq_iff_eq_add] at h₁ h₂
    rw [← hD, map_mul, h₁, h₂, map_add, map_mul, map_mul, map_mul]
    linear_combination (pullSection (firstFst X ▷ S) le_rfl (D W hW r) *
      pullSection (firstFst X ▷ S) le_rfl (D W hW r')) * h₃
  apply_fst {U'} hU' {W} h a := by
    refine huniq W (h.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono hU')) _ _ ?_
    refine (hD W _ _).symm.trans ?_
    have e := congrArg (pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
      (preimage_le_preimage_fst h))
      (sub_pullSection_coordinateField hU c hg₀ hU' a)
    rw [map_sub, map_mul] at e
    have e₁ : ∀ b : Γ(X.left, U'),
        pullSection (firstFst X ▷ S) le_rfl (pullSection (SemiCartesianMonoidalCategory.fst X S) h
          b) =
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst h)
            (pullSection (firstFst X) le_rfl b) := fun b =>
      (pullSection_comp (firstFst X ▷ S) (SemiCartesianMonoidalCategory.fst X S)
        (whiskerRight_fst (firstFst X) S) h le_rfl
        (preimage_le_preimage_fst h) b).trans
        (pullSection_comp _ (firstFst X) rfl le_rfl (preimage_le_preimage_fst h) _ b).symm
    have e₂ : pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W)
          (pullSection (SemiCartesianMonoidalCategory.fst X S) h a) =
        pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S) (preimage_le_preimage_fst h)
          (pullSection (firstSnd X) (preimage_firstFst_le_firstSnd U') a) :=
      (pullSection_comp (firstSnd X ▷ S) (SemiCartesianMonoidalCategory.fst X S)
        (whiskerRight_fst (firstSnd X) S) h
        (preimage_firstSnd_whisker W) (fun _ hz =>
          preimage_firstFst_le_firstSnd U' (preimage_le_preimage_fst h hz)) a).trans
        (pullSection_comp _ (firstSnd X) rfl (preimage_firstFst_le_firstSnd U')
          (preimage_le_preimage_fst h) _ a).symm
    rw [e₂, e₁, e₁]
    refine e.trans (congrArg (_ * ·) ?_)
    exact InvariantFrame.pullSection_restrictSections
      (SemiCartesianMonoidalCategory.fst (firstOver X) S) _ _ g₀
  apply_snd {R W} hW h r := by
    refine huniq W hW _ _ ((hD W hW _).symm.trans ?_)
    rw [map_zero, zero_mul, sub_eq_zero]
    have hR : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (SemiCartesianMonoidalCategory.snd (firstOver X) S).left
      ⁻¹ᵁ R := by
      rw [← whiskerRight_snd (firstFst X) S, Over.comp_left, Scheme.Hom.comp_preimage]
      exact (firstFst X ▷ S).left.preimage_mono h
    exact (pullSection_comp _ (SemiCartesianMonoidalCategory.snd X S)
      (whiskerRight_snd (firstSnd X) S) h
      (preimage_firstSnd_whisker W) hR r).trans
      (pullSection_comp (firstFst X ▷ S) (SemiCartesianMonoidalCategory.snd X S)
        (whiskerRight_snd (firstFst X) S) h le_rfl
        hR r).symm

variable (S)

/-- **The generator of a chart.** Over the opens `W` over `U` the functions on the neighbourhood
times `S` are free on `1` and `g`, and the differences of inverse images are given by the lift of
`∂/∂t`. -/
theorem exists_chartGenerator {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) :
    ∃ (g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ
      (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U))
      (D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U →
        Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W)),
      g * g = 0 ∧ IsFormGenerator X S g ∧
      (∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U),
        Function.Bijective fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
          pullSection (firstFst X ▷ S) le_rfl z.1 + pullSection (firstFst X ▷ S) le_rfl z.2 *
            (firstOver X ⊗ S).left.presheaf.map
              (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g) ∧
      IsLiftedAlong (coordinateField hU c le_rfl 0) D ∧
      ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
        (r : Γ((X ⊗ S).left, W)),
        pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
            pullSection (firstFst X ▷ S) le_rfl r =
          pullSection (firstFst X ▷ S) le_rfl (D W hW r) * (firstOver X ⊗ S).left.presheaf.map
            (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g := by
  obtain ⟨g₀, hsq, hd₀, hb, hg₀, -⟩ := exists_differenceSections hU c
  obtain ⟨g, hg⟩ : ∃ g, g = pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
      (preimage_le_preimage_fst (le_refl ((SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)))
      g₀ := ⟨_, rfl⟩
  have hgW : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
    U),
      (firstOver X ⊗ S).left.presheaf.map
          (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g =
        pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
          (preimage_le_preimage_fst hW) g₀ := fun W hW => by
    rw [hg, InvariantFrame.map_pullSection]
  have hbij := fun W (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) =>
    bijective_pullSection_generator hU hsq hb hg hW
  have hgen : IsFormGenerator X S g := isFormGenerator_of_bijective g hbij fun W hW => by
    rw [hgW W hW, pullSection_comp (firstDiag X ▷ S)
      (SemiCartesianMonoidalCategory.fst (firstOver X) S)
      (whiskerRight_fst (firstDiag X) S) (preimage_le_preimage_fst hW) (le_firstDiag_preimage W)
      (fun _ hz => le_preimage_firstDiag U (hW hz)) g₀,
      ← pullSection_comp (SemiCartesianMonoidalCategory.fst X S) (firstDiag X) rfl
        (le_preimage_firstDiag U) hW, hd₀, map_zero]
  have hex : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
    U)
      (r : Γ((X ⊗ S).left, W)), ∃ a, pullSection (firstFst X ▷ S) le_rfl a *
        pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
          (preimage_le_preimage_fst hW) g₀ =
      pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
        pullSection (firstFst X ▷ S) le_rfl r := fun W hW r => by
    obtain ⟨a, ha⟩ := ((hgen W hW (le_firstDiag_preimage W)).2
      (pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
        pullSection (firstFst X ▷ S) le_rfl r)).1 (by
      change pullSection (firstDiag X ▷ S) (le_firstDiag_preimage W) _ = 0
      rw [map_sub, pullSection_section SchemeTorsor.firstDiag_whisker_fst,
        pullSection_section SchemeTorsor.firstDiag_whisker_snd, sub_self])
    exact ⟨a, (congrArg (_ * ·) (hgW W hW).symm).trans ha⟩
  choose d hd using hex
  have huniq : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
    U)
      (a b : Γ((X ⊗ S).left, W)), pullSection (firstFst X ▷ S) le_rfl a *
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst hW) g₀ =
        pullSection (firstFst X ▷ S) le_rfl b *
          pullSection (SemiCartesianMonoidalCategory.fst (firstOver X) S)
            (preimage_le_preimage_fst hW) g₀ → a = b :=
    fun W hW a b h => by
      rw [← hgW W hW] at h
      exact (hgen W hW (le_firstDiag_preimage W)).1 h
  let D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U →
      Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W) := fun W hW =>
    AddMonoidHom.mk' (d W hW) fun r r' => huniq W hW _ _ (by
      rw [hd, map_add, map_add, map_add, add_mul, hd, hd]
      abel)
  refine ⟨g, D, by rw [hg, ← map_mul, hsq, map_zero], hgen, hbij,
    isLiftedAlong_of_sub_eq hU c hg₀ hsq D (fun W hW r => (hd W hW r).symm) huniq,
    fun W hW r => (hd W hW r).symm.trans (congrArg (_ * ·) (hgW W hW).symm)⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
