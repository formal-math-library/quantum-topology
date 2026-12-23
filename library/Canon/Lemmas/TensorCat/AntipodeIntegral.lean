/-
The antipode of the coend fixes the integral.
-/
import Canon.Lemmas.TensorCat.AntipodeTangle
import Canon.Lemmas.TensorCat.RibbonDualChoice
import Canon.Lemmas.TensorCat.CointegralUnique

/-!
# The antipode of the coend and the integral

The antipode `γ` of the coend `F` is self-adjoint for the pairing, so for an integral `Λ` with
cointegral `ν = ω(Λ, -)` the element `γ ∘ Λ` is sent to `ν ∘ γ`, again a cointegral and so a
multiple of `ν`.  A form on `F` that is fixed by `γ` and does not vanish on `Λ`, such as that of
a twist when it does not vanish, makes the multiple equal to one.

* `TensorCat.IsDualCoendAntipode.whiskerRight_comp_pairing`: `ω(γ a, b) = ω(a, γ b)`.
* `TensorCat.IsDualCoendAntipode.comp_eq_of_natEndo`: a form `ev ∘ (f ⊗ X∨)` with `f` equal to
  its dual is fixed by the antipode.
* `TensorCat.IsDualCoendAntipode.exists_cointegral_smul`: `ν ∘ γ` is a multiple of `ν`.
* `TensorCat.IsDualCoendAntipode.integral_comp`: `γ ∘ Λ = Λ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory

section Tangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {γ : F ⟶ F}

omit [BraidedCategory C] in
/-- Morphisms out of `F ⊗ F` that agree on every pair of legs are equal. -/
theorem IsDualCoend.pair_hom_ext [RightRigidCategory C] (hF : IsDualCoend (𝟭 C) F i) {T : C}
    {a b : F ⊗ F ⟶ T}
    (h : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ a = (i X ⊗ₘ i Y) ≫ b) : a = b :=
  hF.isLegFamily.pair_hom_ext h

/-- The antipode is self-adjoint for the pairing. -/
theorem IsLegFamily.antipode_comp_pairing [RightRigidCategory C] (hi : IsLegFamily i)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) :
    γ ▷ F ≫ ω = F ◁ γ ≫ ω := by
  refine hi.pair_hom_ext fun X Y => ?_
  calc (i X ⊗ₘ i Y) ≫ γ ▷ F ≫ ω
      = dualCoendAntipodeTangle X ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (ᘁX : C) Y := by
        rw [← hω, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hγ X,
          Category.comp_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (X ⊗ (ᘁX : C)) ◁ dualCoendAntipodeTangle Y ≫ coendPairingTangle X (ᘁY : C) := by
        rw [dualCoendAntipodeTangle_whiskerRight_comp_tangle,
          whiskerLeft_dualCoendAntipodeTangle_comp_tangle]
    _ = (i X ⊗ₘ i Y) ≫ F ◁ γ ≫ ω := by
        rw [← hω, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hγ Y]

/-- The antipode is self-adjoint for the pairing of the coend. -/
theorem IsDualCoendAntipode.whiskerRight_comp_pairing [RightRigidCategory C]
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) :
    γ ▷ F ≫ ω = F ◁ γ ≫ ω :=
  hγ.1.isLegFamily.antipode_comp_pairing (fun X => hγ.2 X) hω

/-- A form `ev ∘ (f ⊗ X∨)`, for an endomorphism `f` of the identity that is its own dual, is
fixed by the antipode. -/
theorem IsLegFamily.antipode_comp_eq_of_natEndo (hi : IsLegFamily i)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) {f : ∀ X : C, X ⟶ X}
    (hf : ∀ X : C, X ◁ f (ᘁX : C) ≫ ε_ (ᘁX : C) X = f X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X)
    {g : F ⟶ 𝟙_ C} (hg : ∀ X : C, i X ≫ g = f X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) : γ ≫ g = g :=
  hi.hom_ext fun X => by
    rw [reassoc_of% hγ X, hg, dualCoendAntipodeTangle_comp_whiskerRight_evaluation, hf, hg]

/-- A form `ev ∘ (f ⊗ X∨)`, for an endomorphism `f` of the identity that is its own dual, is
fixed by the antipode; in particular the form of a ribbon twist. -/
theorem IsDualCoendAntipode.comp_eq_of_natEndo (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    {f : ∀ X : C, X ⟶ X}
    (hf : ∀ X : C, X ◁ f (ᘁX : C) ≫ ε_ (ᘁX : C) X = f X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X)
    {g : F ⟶ 𝟙_ C} (hg : ∀ X : C, i X ≫ g = f X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) : γ ≫ g = g :=
  hγ.1.isLegFamily.antipode_comp_eq_of_natEndo (fun X => hγ.2 X) hf hg

/-- The form of a ribbon twist is fixed by the antipode. -/
theorem IsDualCoendAntipode.comp_twist [RightRigidCategory C]
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {g : F ⟶ 𝟙_ C} (hg : ∀ X : C, i X ≫ g = θ.hom.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) :
    γ ≫ g = g :=
  hγ.comp_eq_of_natEndo (f := fun X => θ.hom.app X)
    (fun X => (hθ.app_whiskerRight_comp_evaluation (ᘁX : C) X).symm) hg

end Tangle

section Integral

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {ν : F ⟶ 𝟙_ C} {γ : F ⟶ F}

include k in
/-- A cointegral composed with the antipode is a multiple of it. -/
theorem IsDualCoendAntipode.exists_cointegral_smul [IsAlgClosed k] [Simple (𝟙_ C)]
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) (hD : IsDistinguishedInvertible (𝟙_ C))
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hM : HasTrivialMugerCenter C) (hν : Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ coendUnit (𝟭 C) i)
    (hν0 : ν ≠ 0) : ∃ c : k, γ ≫ ν = c • ν := by
  obtain ⟨m, hm, hnat, hfac⟩ := hγ.1.exists_factor_unit k hΔ hω hM hν
  let e : ∀ X : C, X ⟶ X := fun X => 𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) X ⊗≫
    (X ◁ m (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ X ⊗≫ 𝟙 _
  have he : ∀ X : C, e X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = X ◁ m (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
    intro X
    calc _ = 𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫
          ((X ◁ m (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ (X ⊗ (ᘁX : C)) ≫
            𝟙_ C ◁ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by simp only [e]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫
            (ᘁX : C) ◁ ε_ (ᘁX : C) X) ⊗≫ (X ◁ m (ᘁX : C) ≫ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  have hex : ∀ {X Y : C} {a b : X ⟶ Y},
      a ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y = b ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y → a = b := by
    intro X Y a b hab
    have h1 : ∀ g : X ⟶ Y, g = (ρ_ X).inv ≫ X ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫
        (g ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y) ▷ Y ≫ (λ_ Y).hom := fun g => by
      rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
      simp
    rw [h1 a, h1 b, hab]
  have henat : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ e Y = e X ≫ f := by
    intro X Y f
    apply hex
    rw [comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
      ← leftAdjointMate_comp_evaluation f, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc, he, ← MonoidalCategory.whiskerLeft_comp_assoc, hnat]
  -- each component is a sum of morphisms through the unit
  have hunit : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      e X = ∑ s, a s ≫ b s := by
    intro X
    obtain ⟨n, bb, q, j, ⟨hb⟩, -, hqj⟩ := hfac (ᘁX : C)
    refine ⟨n, fun t => (ρ_ X).inv ≫ X ◁ (bb.ι t ≫ j) ≫ ε_ (ᘁX : C) X,
      fun t => η_ (ᘁX : C) X ≫ (q ≫ bb.π t) ▷ X ≫ (λ_ X).hom, ?_⟩
    have hms : m (ᘁX : C) = ∑ t, (q ≫ bb.π t) ≫ (bb.ι t ≫ j) := by
      calc m (ᘁX : C) = q ≫ (∑ t, bb.π t ≫ bb.ι t) ≫ j := by
            rw [IsBilimit.total hb, Category.id_comp, hqj]
        _ = _ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
    calc e X = ∑ t, (𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) X ⊗≫
          (X ◁ ((q ≫ bb.π t) ≫ (bb.ι t ≫ j)) ≫ ε_ (ᘁX : C) X) ▷ X ⊗≫ 𝟙 _) := by
          simp only [e, hms, monoidalComp, whiskerLeft_sum, sum_whiskerRight,
            Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := Finset.sum_congr rfl fun t _ => by
          calc _ = 𝟙 _ ⊗≫ (X ◁ (η_ (ᘁX : C) X ≫ (q ≫ bb.π t) ▷ X ≫ (λ_ X).hom)) ⊗≫
                ((X ◁ (bb.ι t ≫ j) ≫ ε_ (ᘁX : C) X) ▷ X) ⊗≫ 𝟙 _ := by monoidal
            _ = 𝟙 _ ⊗≫ (((ρ_ X).inv ≫ X ◁ (bb.ι t ≫ j) ≫ ε_ (ᘁX : C) X) ▷ 𝟙_ C ≫
                𝟙_ C ◁ (η_ (ᘁX : C) X ≫ (q ≫ bb.π t) ▷ X ≫ (λ_ X).hom)) ⊗≫ 𝟙 _ := by
                rw [← whisker_exchange]; monoidal
            _ = _ := by monoidal
  obtain ⟨ν', hν', hν'l, -⟩ := exists_cointegral_of_natEndo hγ.1 hΔ
    { app := fun X => e X, naturality := fun {X Y} f => henat f } hunit
  have hγν : γ ≫ ν = ν' := hγ.1.hom_ext fun X => by
    change i X ≫ γ ≫ ν = i X ≫ ν'
    rw [reassoc_of% (show i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C) from hγ.2 X), hm,
      dualCoendAntipodeTangle_comp_whiskerRight_evaluation, hν']
    exact (he X).symm
  rw [hγν]
  exact hγ.1.exists_eq_smul_cointegral k hD hΔ hω hM hν hν0 hν'l

include k in
/-- The antipode fixes an element whose pairing is a cointegral, if a form fixed by the antipode
does not vanish on it. -/
theorem IsDualCoendAntipode.integral_comp [IsAlgClosed k] [Simple (𝟙_ C)]
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) (hD : IsDistinguishedInvertible (𝟙_ C))
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hM : HasTrivialMugerCenter C) (hnd : IsNondegeneratePairing ω) {Λ : 𝟙_ C ⟶ F}
    (hν : Δ ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom =
      ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫ coendUnit (𝟭 C) i)
    {g : F ⟶ 𝟙_ C} (hg : γ ≫ g = g) (hΛg : Λ ≫ g ≠ 0) : Λ ≫ γ = Λ := by
  have h0 : (λ_ F).inv ≫ Λ ▷ F ≫ ω ≠ 0 := fun h => hΛg <| by
    have : Λ = 0 := hnd.hom_ext (by rw [← cancel_epi (λ_ F).inv, h]; simp)
    rw [this, zero_comp]
  obtain ⟨c, hc⟩ := hγ.exists_cointegral_smul k hD hΔ hω hM hν h0
  have h1 : Λ ≫ γ = c • Λ := hnd.hom_ext <| by
    rw [← cancel_epi (λ_ F).inv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, comp_whiskerRight_assoc, hγ.whiskerRight_comp_pairing hω,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, hc]
  have h2 : (c - 1) • (Λ ≫ g) = 0 := by
    rw [sub_smul, one_smul, ← Linear.smul_comp, ← h1, Category.assoc, hg, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · rw [h1, sub_eq_zero.1 h, one_smul]
  · exact absurd h hΛg

end Integral

end TensorCat
