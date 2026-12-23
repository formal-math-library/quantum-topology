import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Coefficients
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.OddPart
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.ScalarTriple
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of the coefficients of an odd ambient

On three odd objects the composite of the projection to the even part of the last two factors,
that of the first two and the first again is a scalar multiple of the first; positivity of the
dagger makes the scalar positive, and the half twist gives the same scalar for the other order.
The braiding then compares the two projections by a factor of squared modulus the inverse scalar.

## Main results

* `Canon.OddAmbient.nonempty_coefficients`
-/

open CategoryTheory MonoidalCategory Limits ExactPairing ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

@[reassoc (attr := simp)]
theorem rightProj_idem (X Y Z : A.carrier) :
    A.rightProj X Y Z ≫ A.rightProj X Y Z = A.rightProj X Y Z := by
  simp [rightProj, ← MonoidalCategory.whiskerLeft_comp]

theorem dagger_rightProj (X Y Z : A.carrier) :
    A.unitary.dagger (A.rightProj X Y Z) = A.rightProj X Y Z := by
  rw [rightProj, A.unitary.toMonoidalUnitaryStructure.dagger_whiskerLeft, A.dagger_evenProj]

@[reassoc (attr := simp)]
theorem leftProj_idem (X Y Z : A.carrier) :
    A.leftProj X Y Z ≫ A.leftProj X Y Z = A.leftProj X Y Z := by
  simp [leftProj, ← comp_whiskerRight_assoc]

theorem dagger_leftProj (X Y Z : A.carrier) :
    A.unitary.dagger (A.leftProj X Y Z) = A.leftProj X Y Z := by
  have hα : A.unitary.dagger (α_ X Y Z).inv = (α_ X Y Z).hom := by
    rw [← A.unitary.dagger_associator, A.unitary.dagger_dagger]
  simp [leftProj, A.unitary.dagger_comp,
    A.unitary.toMonoidalUnitaryStructure.dagger_whiskerRight, A.unitary.dagger_associator, hα,
    A.dagger_evenProj]

omit [RigidCategory B] in
theorem dagger_crossing (X Y Z : A.carrier) :
    A.unitary.dagger (A.crossing X Y Z).hom = (A.crossing X Y Z).inv := by
  have hα : A.unitary.dagger (α_ X Y Z).inv = (α_ X Y Z).hom := by
    rw [← A.unitary.dagger_associator, A.unitary.dagger_dagger]
  simp [crossing, A.unitary.dagger_comp,
    A.unitary.toMonoidalUnitaryStructure.dagger_whiskerRight, A.unitary.dagger_associator, hα,
    A.unitary.dagger_braiding]

@[reassoc]
theorem leftProj_crossing (X Y Z : A.carrier) :
    A.leftProj X Y Z ≫ (A.crossing X Y Z).hom = (A.crossing X Y Z).hom ≫ A.leftProj Y X Z := by
  simp only [leftProj, crossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, A.evenProj_naturality, comp_whiskerRight_assoc]

@[reassoc]
theorem leftProj_crossing_inv (X Y Z : A.carrier) :
    A.leftProj Y X Z ≫ (A.crossing X Y Z).inv = (A.crossing X Y Z).inv ≫ A.leftProj X Y Z := by
  rw [Iso.comp_inv_eq, Category.assoc, A.leftProj_crossing, Iso.inv_hom_id_assoc]

/-- The two projections do not annihilate each other on the odd object, its dual and itself. -/
theorem leftProj_comp_rightProj_ne_zero :
    A.leftProj A.odd A.oddᘁ A.odd ≫ A.rightProj A.odd A.oddᘁ A.odd ≠ 0 := fun h => by
  set X := A.odd
  have h' : A.evenProj (X ⊗ (Xᘁ : A.carrier)) ▷ X ≫ (α_ X Xᘁ X).hom ≫
      X ◁ A.evenProj ((Xᘁ : A.carrier) ⊗ X) = 0 := by
    rw [leftProj, rightProj] at h
    simpa using congrArg ((α_ X (Xᘁ : A.carrier) X).hom ≫ ·) h
  refine id_nonzero X ?_
  have hz : η_ X (Xᘁ : A.carrier) ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X (Xᘁ : A.carrier) = 0 := by
    calc _ = η_ X (Xᘁ : A.carrier) ▷ X ≫ (A.evenProj (X ⊗ (Xᘁ : A.carrier)) ▷ X ≫
            (α_ X Xᘁ X).hom ≫ X ◁ A.evenProj ((Xᘁ : A.carrier) ⊗ X)) ≫
          X ◁ ε_ X (Xᘁ : A.carrier) := by
          simp only [Category.assoc]
          rw [← comp_whiskerRight_assoc, A.comp_evenProj A.even.prop_unit,
            ← MonoidalCategory.whiskerLeft_comp, A.evenProj_comp A.even.prop_unit]
      _ = 0 := by rw [h', zero_comp, comp_zero]
  rw [evaluation_coevaluation] at hz
  rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv]
  simpa using hz

/-- On three odd objects the projection to the last two factors, to the first two and to the last
two again is a positive multiple of the first. -/
theorem exists_rightProj_leftProj_rightProj [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [IsFusionCategory ℂ B] :
    ∃ r : ℝ, 0 < r ∧ ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
      A.rightProj X Y Z ≫ A.leftProj X Y Z ≫ A.rightProj X Y Z =
        (r : ℂ) • A.rightProj X Y Z := by
  let U := A.unitary.toMonoidalUnitaryStructure
  have hU := A.isPositiveDefinite
  obtain ⟨s, hs⟩ := (A.isEquivariant_rightProj.comp
    (A.isEquivariant_leftProj.comp A.isEquivariant_rightProj)).exists_eq_smul_rightProj
      fun _ _ _ => by simp
  have hX := A.isOdd_odd
  have hne := A.leftProj_comp_rightProj_ne_zero
  set R := A.rightProj A.odd A.oddᘁ A.odd
  set L := A.leftProj A.odd A.oddᘁ A.odd
  have hRL : R ≫ L ≠ 0 := fun e => hne <| by
    have := congrArg A.unitary.dagger e
    rwa [A.unitary.dagger_comp, A.dagger_leftProj, A.dagger_rightProj, U.dagger_zero'] at this
  obtain ⟨S, hS, g, hg⟩ : ∃ (S : A.carrier) (_ : Simple S) (g : S ⟶ _), g ≫ R ≫ L ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hRL (hom_ext_simple fun S hS g => by rw [h S hS g, comp_zero])
  have hg' : g ≫ R ≠ 0 := fun e => hg (by rw [reassoc_of% e, zero_comp])
  have hreal : ∀ f : S ⟶ A.odd ⊗ ((A.oddᘁ : A.carrier) ⊗ A.odd),
      ((U.homInner f f).re : ℂ) = U.homInner f f := fun f =>
    Complex.conj_eq_iff_re.1 (U.homInner_conj f f)
  have h1 : 0 < (U.homInner (g ≫ R ≫ L) (g ≫ R ≫ L)).re := U.re_homInner_pos hU hg
  have h2 : 0 < (U.homInner (g ≫ R) (g ≫ R)).re := U.re_homInner_pos hU hg'
  have key : U.homInner (g ≫ R ≫ L) (g ≫ R ≫ L) = s * U.homInner (g ≫ R) (g ≫ R) := by
    refine endScalar_eq_iff.2 ?_
    rw [mul_smul, ← U.homInner_smul_id, U.dagger_comp, U.dagger_comp, U.dagger_comp,
      A.dagger_rightProj, A.dagger_leftProj]
    have e := hs _ _ _ hX hX.rightDual hX
    calc (g ≫ R ≫ L) ≫ (L ≫ R) ≫ U.dagger g = g ≫ (R ≫ L ≫ R) ≫ U.dagger g := by simp [R, L]
      _ = g ≫ (s • R) ≫ U.dagger g := by rw [e]
      _ = s • ((g ≫ R) ≫ R ≫ U.dagger g) := by simp [R]
  refine ⟨(U.homInner (g ≫ R ≫ L) (g ≫ R ≫ L)).re / (U.homInner (g ≫ R) (g ≫ R)).re,
    div_pos h1 h2, fun hX hY hZ => (hs _ _ _ hX hY hZ).trans ?_⟩
  have hne' : U.homInner (g ≫ R) (g ≫ R) ≠ 0 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  rw [Complex.ofReal_div, hreal, hreal, key, mul_div_cancel_right₀ _ hne']

/-- With the half twist, the projection to the first two factors, to the last two and to the first
two again is the same multiple of the first. -/
theorem leftProj_rightProj_leftProj {r : ℝ}
    (hr : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
      A.rightProj X Y Z ≫ A.leftProj X Y Z ≫ A.rightProj X Y Z = (r : ℂ) • A.rightProj X Y Z)
    {X Y Z : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y) (hZ : A.IsOdd Z) :
    A.leftProj X Y Z ≫ A.rightProj X Y Z ≫ A.leftProj X Y Z = (r : ℂ) • A.leftProj X Y Z := by
  -- the half twist of the three factors
  let τ : X ⊗ (Y ⊗ Z) ≅ Z ⊗ (Y ⊗ X) :=
    (α_ X Y Z).symm ≪≫ β_ (X ⊗ Y) Z ≪≫ whiskerLeftIso Z (β_ X Y)
  have hτ : τ.hom = X ◁ (β_ Y Z).hom ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom := by
    simp [τ, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  have hl : A.leftProj X Y Z ≫ τ.hom = τ.hom ≫ A.rightProj Z Y X := by
    simp only [leftProj, rightProj, τ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
      A.evenProj_naturality, MonoidalCategory.whiskerLeft_comp]
  have hR : A.rightProj X Y Z ≫ τ.hom = τ.hom ≫ A.leftProj Z Y X := by
    simp only [leftProj, rightProj, hτ, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, A.evenProj_naturality,
      MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc]
  rw [← cancel_mono τ.hom]
  simp only [Category.assoc, hl, reassoc_of% hR, reassoc_of% hl, Linear.smul_comp]
  rw [hr hZ hY hX, Linear.comp_smul]

/-- The coefficients of an odd ambient exist. -/
theorem nonempty_coefficients [MonoidalPreadditive B] [MonoidalLinear ℂ B] [IsFusionCategory ℂ B] :
    Nonempty A.Coefficients := by
  obtain ⟨r, hr0, hr⟩ := A.exists_rightProj_leftProj_rightProj
  have hl := fun {X Y Z : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y) (hZ : A.IsOdd Z) =>
    A.leftProj_rightProj_leftProj hr hX hY hZ
  -- the outer projection cut down by the last two factors
  have hM : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
      A.rightProj X Y Z ≫ A.crossProj X Y Z ≫ A.rightProj X Y Z =
        (r : ℂ) • A.rightProj X Y Z := fun {X Y Z} hX hY hZ => by
    have e : A.crossProj X Y Z = X ◁ (β_ Z Y).inv ≫ A.leftProj X Z Y ≫ X ◁ (β_ Z Y).hom := by
      have h : (A.crossing X Y Z).hom =
          X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ (X ⊗ Z) Y).hom := by
        simp [crossing, BraidedCategory.braiding_tensor_left_hom]
      have h' : (A.crossing X Y Z).inv =
          (β_ (X ⊗ Z) Y).inv ≫ (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom := by
        simp [crossing, BraidedCategory.braiding_tensor_left_inv]
      rw [crossProj, rightProj, leftProj, h, h']
      simp only [Category.assoc]
      rw [← BraidedCategory.braiding_naturality_left_assoc]
      simp
    have hβ : A.rightProj X Y Z ≫ X ◁ (β_ Z Y).inv = X ◁ (β_ Z Y).inv ≫ A.rightProj X Z Y := by
      rw [rightProj, rightProj, ← MonoidalCategory.whiskerLeft_comp, A.evenProj_naturality,
        MonoidalCategory.whiskerLeft_comp]
    have hβ' : X ◁ (β_ Z Y).hom ≫ A.rightProj X Y Z = A.rightProj X Z Y ≫ X ◁ (β_ Z Y).hom := by
      rw [rightProj, rightProj, ← MonoidalCategory.whiskerLeft_comp, ← A.evenProj_naturality,
        MonoidalCategory.whiskerLeft_comp]
    rw [e]
    simp only [Category.assoc]
    rw [hβ', reassoc_of% hβ, reassoc_of% hr hX hZ hY]
    simp only [Linear.comp_smul, Linear.smul_comp]
    rw [← reassoc_of% hβ, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  obtain ⟨t, ht⟩ := (A.isEquivariant_rightProj.comp
    (A.isEquivariant_crossProj.comp
      (A.isEquivariant_leftProj.comp A.isEquivariant_rightProj))).exists_eq_smul_rightProj
        fun _ _ _ => by simp
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = t / (r : ℂ) ^ 2 := ⟨_, rfl⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  -- the braiding compares the projections
  have hb : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
      A.rightProj X Y Z ≫ (A.crossing X Y Z).hom ≫ A.rightProj Y X Z =
        k • (A.rightProj X Y Z ≫ A.leftProj X Y Z ≫ (A.crossing X Y Z).hom ≫
          A.rightProj Y X Z) := fun {X Y Z} hX hY hZ => by
    set R := A.rightProj X Y Z
    set R' := A.rightProj Y X Z
    set L := A.leftProj X Y Z
    set b := A.crossing X Y Z
    have h1 : (R' ≫ b.inv ≫ L ≫ R) ≫ R ≫ L ≫ b.hom ≫ R' = ((r : ℂ) ^ 2) • R' := by
      calc _ = R' ≫ b.inv ≫ (L ≫ R ≫ L) ≫ b.hom ≫ R' := by simp [R, L]
        _ = (r : ℂ) • (R' ≫ A.leftProj Y X Z ≫ R') := by
            rw [hl hX hY hZ]
            simp [b, -Complex.coe_smul, A.leftProj_crossing_assoc]
        _ = _ := by rw [hr hY hX hZ, smul_smul, sq]
    have h2 : (R ≫ b.hom ≫ R') ≫ R' ≫ b.inv ≫ L ≫ R = t • R := by
      rw [← ht _ _ _ hX hY hZ]
      simp [R, R', L, b, crossProj]
    have h3 := congrArg (R ≫ b.hom ≫ R' ≫ ·) h1
    simp only [← Category.assoc] at h3
    simp only [Category.assoc] at h2 h3
    rw [reassoc_of% h2] at h3
    simp only [R, R', Linear.comp_smul, Linear.smul_comp, rightProj_idem,
      rightProj_idem_assoc] at h3 ⊢
    rw [hk, div_eq_inv_mul, ← smul_smul, h3, inv_smul_smul₀ (pow_ne_zero 2 hr')]
  have hnorm : Complex.normSq k * r = 1 := by
    have hX := A.isOdd_odd
    have hY := hX.rightDual
    set R := A.rightProj A.odd A.oddᘁ A.odd
    set L := A.leftProj A.odd A.oddᘁ A.odd
    set R' := A.rightProj (A.oddᘁ : A.carrier) A.odd A.odd
    set b := A.crossing A.odd (A.oddᘁ : A.carrier) A.odd
    have h1 : (R ≫ b.hom ≫ R') ≫ A.unitary.dagger (R ≫ b.hom ≫ R') = (r : ℂ) • R := by
      rw [A.unitary.dagger_comp, A.unitary.dagger_comp, A.dagger_crossing, A.dagger_rightProj,
        A.dagger_rightProj, ← hM hX hY hX]
      simp [R, R', b, crossProj]
    have h2 : (R ≫ L ≫ b.hom ≫ R') ≫ A.unitary.dagger (R ≫ L ≫ b.hom ≫ R') =
        ((r : ℂ) ^ 2) • R := by
      rw [A.unitary.dagger_comp, A.unitary.dagger_comp, A.unitary.dagger_comp, A.dagger_crossing,
        A.dagger_rightProj, A.dagger_rightProj, A.dagger_leftProj]
      calc _ = R ≫ b.hom ≫ (A.leftProj _ _ _ ≫ R' ≫ A.leftProj _ _ _) ≫ b.inv ≫ R := by
            simp [R, R', L, b, A.leftProj_crossing_assoc, A.leftProj_crossing_inv_assoc]
        _ = (r : ℂ) • (R ≫ L ≫ R) := by
            rw [hl hY hX hX]
            simp [R, L, b, -Complex.coe_smul, ← A.leftProj_crossing_assoc]
        _ = _ := by rw [hr hX hY hX, smul_smul, sq]
    rw [hb hX hY hX, A.unitary.dagger_smul, Linear.smul_comp, Linear.comp_smul, h2, smul_smul,
      smul_smul] at h1
    have hR : R ≠ 0 := fun e => A.leftProj_comp_rightProj_ne_zero
      (show L ≫ R = 0 by rw [e, comp_zero])
    have h := smul_left_injective ℂ hR h1
    rw [Complex.mul_conj, sq, ← mul_assoc] at h
    exact_mod_cast mul_right_cancel₀ hr' (h.trans (one_mul _).symm)
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (k * (Real.sqrt r : ℂ)) (n := 2) two_pos
  have hsq : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr0).ne'
  have hκk : κ ^ 2 / (Real.sqrt r : ℂ) = k := by rw [hκ, mul_div_cancel_right₀ _ hsq]
  have hphase : ‖κ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg κ) (n := 4) (by norm_num)).1 ?_
    calc ‖κ‖ ^ 4 = ‖κ ^ 2‖ ^ 2 := by rw [norm_pow, ← pow_mul]
      _ = Complex.normSq (k * (Real.sqrt r : ℂ)) := by rw [hκ, Complex.normSq_eq_norm_sq]
      _ = 1 := by rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hr0.le, hnorm]
  refine ⟨{ ratio := r
            ratio_pos := hr0
            evenProj_right_left_right := fun hX hY hZ => by
              simpa [rightProj, leftProj] using hr hX hY hZ
            evenProj_left_right_left := fun {X Y Z} hX hY hZ => by
              have h := congrArg (fun f => (α_ X Y Z).hom ≫ f ≫ (α_ X Y Z).inv) (hl hX hY hZ)
              simpa [rightProj, leftProj, -Complex.coe_smul] using h
            phase := κ
            norm_phase := hphase
            evenProj_braiding := fun hX hY hZ => by
              rw [hκk]
              simpa [rightProj, leftProj, crossing] using hb hX hY hZ
            evenProj_braiding_inv := fun {X Y Z} hX hY hZ => ?_ }⟩
  have hc : conj κ ^ 2 / (Real.sqrt r : ℂ) = conj k := by
    rw [← hκk, map_div₀, map_pow, Complex.conj_ofReal]
  rw [hc]
  have h := congrArg A.unitary.dagger (hb hY hX hZ)
  simp only [A.unitary.dagger_smul, A.unitary.dagger_comp, A.dagger_crossing, A.dagger_rightProj,
    A.dagger_leftProj, Category.assoc] at h
  rw [← A.leftProj_crossing_inv_assoc] at h
  simpa [rightProj, leftProj, crossing] using h

end OddAmbient

end Canon

end
