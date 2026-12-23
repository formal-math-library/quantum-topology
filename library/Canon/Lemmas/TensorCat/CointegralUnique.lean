/-
A coend of a braided category with non-degenerate pairing has one cointegral up to a scalar.
-/
import Canon.Lemmas.TensorCat.CoendPairingMul
import Canon.Lemmas.TensorCat.PairingIntegral
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.Lemmas.TensorCat.UnimodularCointegral

/-!
# Uniqueness of cointegrals and integrals of the coend

A one-sided cointegral `ν` of the coend is `ev ∘ (η ⊗ X∨)` for an endomorphism `η` of the
identity, and the image `K` of `η_X` coacts trivially: `i_K = u ∘ ev_K`.  Pairing this with a leg
shows that `K` is transparent, so, when the Müger centre is trivial, a sum of units.  Such an
endomorphism is determined by its component at the projective cover of the unit, which is a
multiple of top followed by socle.

* `TensorCat.eq_of_tangle_eq`: an endomorphism between two evaluations is determined by the
  composite.
* `TensorCat.IsDualCoend.exists_factor_unit`: the endomorphism of a cointegral.
* `TensorCat.IsDualCoend.exists_eq_smul_cointegral`: two cointegrals are proportional.
* `TensorCat.IsDualCoend.pairing_cointegral`: the pairing with an integral is a cointegral.
* `TensorCat.IsDualCoend.exists_eq_smul_integral`: two integrals are proportional.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

section Tangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- A morphism `Z ⟶ ᘁK ⊗ Y` is determined by what the evaluations of `K` and of `Y` leave of
it. -/
theorem eq_of_tangle_eq {K Y Z : C} {g g' : Z ⟶ (ᘁK : C) ⊗ Y}
    (h : K ◁ g ▷ (ᘁY : C) ⊗≫ ε_ (ᘁK : C) K ▷ (Y ⊗ (ᘁY : C)) ⊗≫ ε_ (ᘁY : C) Y =
      K ◁ g' ▷ (ᘁY : C) ⊗≫ ε_ (ᘁK : C) K ▷ (Y ⊗ (ᘁY : C)) ⊗≫ ε_ (ᘁY : C) Y) : g = g' := by
  have key : ∀ g : Z ⟶ (ᘁK : C) ⊗ Y, g =
      𝟙 _ ⊗≫ η_ (ᘁK : C) K ▷ Z ▷ 𝟙_ C ⊗≫ ((ᘁK : C) ⊗ K ⊗ Z) ◁ η_ (ᘁY : C) Y ⊗≫
        (ᘁK : C) ◁ (K ◁ g ▷ (ᘁY : C) ⊗≫ ε_ (ᘁK : C) K ▷ (Y ⊗ (ᘁY : C)) ⊗≫
          ε_ (ᘁY : C) Y) ▷ Y ⊗≫ 𝟙 _ := by
    intro g
    symm
    calc _ = 𝟙 _ ⊗≫ η_ (ᘁK : C) K ▷ Z ⊗≫ (ᘁK : C) ◁ K ◁ (Z ◁ η_ (ᘁY : C) Y ≫
          g ▷ ((ᘁY : C) ⊗ Y)) ⊗≫ (ᘁK : C) ◁ (ε_ (ᘁK : C) K ▷ (Y ⊗ (ᘁY : C))) ▷ Y ⊗≫
          (ᘁK : C) ◁ ε_ (ᘁY : C) Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ (ᘁK : C) K ▷ Z ≫ ((ᘁK : C) ⊗ K) ◁ g) ⊗≫
          ((ᘁK : C) ⊗ K ⊗ (ᘁK : C)) ◁ Y ◁ η_ (ᘁY : C) Y ⊗≫
          (ᘁK : C) ◁ (ε_ (ᘁK : C) K ▷ (Y ⊗ (ᘁY : C))) ▷ Y ⊗≫
          (ᘁK : C) ◁ ε_ (ᘁY : C) Y ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ η_ (ᘁK : C) K ▷ ((ᘁK : C) ⊗ Y) ⊗≫
          (ᘁK : C) ◁ ((K ⊗ (ᘁK : C)) ◁ (Y ◁ η_ (ᘁY : C) Y) ≫
            ε_ (ᘁK : C) K ▷ (Y ⊗ ((ᘁY : C) ⊗ Y))) ⊗≫
          (ᘁK : C) ◁ ε_ (ᘁY : C) Y ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ (ᘁK : C) K ▷ (ᘁK : C) ≫ (α_ _ _ _).hom ≫
            (ᘁK : C) ◁ ε_ (ᘁK : C) K) ▷ Y ⊗≫
          (ᘁK : C) ◁ (Y ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = g := by
        rw [ExactPairing.evaluation_coevaluation, ExactPairing.coevaluation_evaluation]; monoidal
  rw [key g, key g', h]

variable [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ C}

/-- An object with trivial coaction is transparent: if `i_K = u ∘ ev_K`, then `K` centralizes
every object. -/
theorem mugerCenter_of_leg_eq (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    {K : C} (hK : i K = ε_ (ᘁK : C) K ≫ coendUnit (𝟭 C) i) : mugerCenter C K := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let c : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) :=
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv
  have hu : coendUnit (𝟭 C) i = c ≫ i (𝟙_ C) := by simp [coendUnit, c]
  intro Y hY
  suffices hd : Centralize (ᘁK : C) Y from hd.of_exactPairing (X' := K)
  have h1 : mugerCenter C (𝟙_ C) := fun Z _ => centralize_unit_left Z
  have h2 : coendPairingTangle K Y =
      ((ε_ (ᘁK : C) K ≫ c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
    have hsplit : (((ε_ (ᘁK : C) K ≫ c) ≫ i (𝟙_ C)) ⊗ₘ i Y) =
        (ε_ (ᘁK : C) K ≫ c) ▷ (Y ⊗ (ᘁY : C)) ≫ (i (𝟙_ C) ⊗ₘ i Y) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [← hω, hK, hu, ← Category.assoc (ε_ (ᘁK : C) K) c, hsplit, Category.assoc, hω,
      coendPairingTangle_of_mugerCenter h1, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.assoc]
  have hc : c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = 𝟙 _ := by
    calc c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
          (α_ _ _ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
          simp only [c, unitors_equal]; monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; simp
  rw [hc, Category.comp_id] at h2
  refine eq_of_tangle_eq ?_
  rw [← cancel_epi ((α_ K (ᘁK : C) (Y ⊗ (ᘁY : C))).hom ≫ K ◁ (α_ _ _ _).inv)]
  calc _ = coendPairingTangle K Y := by
        simp only [coendPairingTangle, MonoidalCategory.tensorHom_def]; monoidal
    _ = _ := by rw [h2, MonoidalCategory.tensorHom_def]; monoidal

end Tangle

/-- A morphism into an object with a non-degenerate pairing is determined by pairing with it on
the right. -/
theorem IsNondegeneratePairing.hom_ext_right {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {F : D} [HasRightDual F] {ω : F ⊗ F ⟶ 𝟙_ D} (hnd : IsNondegeneratePairing ω) {Z : D}
    {a b : Z ⟶ F} (hab : F ◁ a ≫ ω = F ◁ b ≫ ω) : a = b := by
  have : IsIso (pairingTranspose ω) := hnd
  have key : ∀ c : Z ⟶ F, c = 𝟙 _ ⊗≫ η_ F (Fᘁ : D) ▷ Z ⊗≫
      F ◁ (inv (pairingTranspose ω) ▷ Z ≫ F ◁ c ≫ ω) ⊗≫ 𝟙 _ := fun c => by
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ F (Fᘁ : D) ▷ Z ≫ (F ⊗ (Fᘁ : D)) ◁ c) ⊗≫
          F ◁ (inv (pairingTranspose ω) ▷ F ≫ ω) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ c ⊗≫ (η_ F (Fᘁ : D) ▷ F ≫ (α_ _ _ _).hom ≫ F ◁ ε_ F (Fᘁ : D)) ⊗≫ 𝟙 _ := by
          have hinv : inv (pairingTranspose ω) ▷ F ≫ ω = ε_ F (Fᘁ : D) := by
            conv_lhs => arg 2; rw [← pairingTranspose_whiskerRight_comp_evaluation ω]
            rw [← comp_whiskerRight_assoc, IsIso.inv_hom_id]
            simp
          rw [hinv, ← whisker_exchange]; monoidal
      _ = c := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  rw [key a, key b, hab]

/-- The pairing with a left integral is a left cointegral. -/
theorem IsLegFamily.pairing_cointegral {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} (hi : IsLegFamily i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F}
    (hm : IsLegMul i m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    Δ ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom =
      ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫ coendUnit (𝟭 C) i := by
  refine hnd.hom_ext_right ?_
  calc F ◁ (Δ ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom) ≫ ω
      = 𝟙 _ ⊗≫ F ◁ (𝟙_ C ◁ Δ ≫ Λ ▷ (F ⊗ F)) ⊗≫ F ◁ (ω ▷ F ≫ (λ_ F).hom) ⊗≫ ω := by monoidal
    _ = 𝟙 _ ⊗≫ (F ◁ Λ) ▷ F ⊗≫ ((α_ F F F).hom ≫
          F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω) := by
        rw [whisker_exchange]; monoidal
    _ = ((ρ_ F).inv ≫ F ◁ Λ ≫ m) ▷ F ≫ ω := by
        rw [← hi.pairing_mul hω hm hΔ]; monoidal
    _ = 𝟙 _ ⊗≫ (((ρ_ F).inv ≫ F ◁ coendUnit (𝟭 C) i ≫ ω) ▷ F ≫ 𝟙_ C ◁
          ((λ_ F).inv ≫ Λ ▷ F ≫ ω)) ⊗≫ 𝟙 _ := by
        rw [hΛ, hi.pairing_unit hω he]; monoidal
    _ = F ◁ (((λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫ coendUnit (𝟭 C) i) ≫ ω := by
        rw [← whisker_exchange]; monoidal

/-- The pairing with a left integral of the coend is a left cointegral. -/
theorem IsDualCoend.pairing_cointegral {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    Δ ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom =
      ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫ coendUnit (𝟭 C) i :=
  hF.isLegFamily.pairing_cointegral hΔ hω hnd hm.isLegMul he hΛ

section Unique

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {ν : F ⟶ 𝟙_ C}

include k in
/-- A cointegral gives for every object `X` an endomorphism `q ≫ j` through a sum of units, `j` a
monomorphism, whose evaluation is the cointegral on the component of `X`. -/
theorem IsDualCoend.exists_factor_unit (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hM : HasTrivialMugerCenter C) (hν : Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ coendUnit (𝟭 C) i) :
    ∃ m : ∀ X : C, X ⟶ X, (∀ X : C, i X ≫ ν = m X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ∧
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ m Y = m X ≫ f) ∧
      ∀ X : C, ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ C)) (q : X ⟶ b.pt) (j : b.pt ⟶ X),
        Nonempty b.IsBilimit ∧ Mono j ∧ m X = q ≫ j := by
  have hdin : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun A B f => hF.1 f
  let m : ∀ X : C, X ⟶ X := fun X => (ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫
    (i X ≫ ν) ▷ X ≫ (λ_ X).hom
  have hm : ∀ X : C, i X ≫ ν = m X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
    intro X
    symm
    calc m X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X
        = 𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫
            ((i X ≫ ν) ▷ (X ⊗ (ᘁX : C)) ≫ 𝟙_ C ◁ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by
          simp only [m]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫
            (ᘁX : C) ◁ ε_ (ᘁX : C) X) ⊗≫ (i X ≫ ν) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = i X ≫ ν := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  have hz : ∀ {X : C} (f : X ⟶ X), f ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X =
      m X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X → f = m X := by
    intro X f hf
    have h1 : ∀ g : X ⟶ X, g = (ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫
        (g ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ X ≫ (λ_ X).hom := fun g => by
      rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
      simp
    rw [h1 f, h1 (m X), hf]
  have hnat : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ m Y = m X ≫ f := by
    intro X Y f
    have h1 : ∀ g : X ⟶ Y, g = 𝟙 _ ⊗≫ X ◁ η_ (ᘁY : C) Y ⊗≫
        (g ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y) ▷ Y ⊗≫ 𝟙 _ := fun g => by
      symm
      calc _ = 𝟙 _ ⊗≫ (X ◁ η_ (ᘁY : C) Y ≫ g ▷ ((ᘁY : C) ⊗ Y)) ⊗≫
            ε_ (ᘁY : C) Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ g ⊗≫ (Y ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ Y) ⊗≫
            𝟙 _ := by rw [whisker_exchange]; monoidal
        _ = g := by rw [ExactPairing.coevaluation_evaluation]; monoidal
    rw [h1 (f ≫ m Y), h1 (m X ≫ f), comp_whiskerRight_assoc f (m Y),
      comp_whiskerRight_assoc (m X) f, ← hm Y, reassoc_of% hdin f, hm X,
      ← leftAdjointMate_comp_evaluation f, whisker_exchange_assoc]
  -- the leg after `m X` is the unit after the cointegral
  have hleg : ∀ X : C, m X ▷ (ᘁX : C) ≫ i X = i X ≫ ν ≫ coendUnit (𝟭 C) i := by
    intro X
    rw [← hν, reassoc_of% hΔ X, MonoidalCategory.tensorHom_def', Category.assoc,
      ← comp_whiskerRight_assoc, hm, whisker_exchange_assoc, id_whiskerLeft]
    conv_lhs => rw [← coendComulLeg_evaluate_left (m X)]
    simp
  refine ⟨m, hm, hnat, fun X => ?_⟩
  let K := Abelian.image (m X)
  let q₀ : X ⟶ K := Abelian.factorThruImage (m X)
  let j₀ : K ⟶ X := Abelian.image.ι (m X)
  have hqj : q₀ ≫ j₀ = m X := Abelian.image.fac _
  have : Mono (𝟙 X) := inferInstance
  -- the image coacts trivially
  have hK : i K = ε_ (ᘁK : C) K ≫ coendUnit (𝟭 C) i := by
    have hmate : Epi (ᘁj₀) := ⟨fun {T} a b hab => by
      have key : ∀ c : (ᘁK : C) ⟶ T, c = (λ_ _).inv ≫ (η_ (ᘁK : C) K ≫ c ▷ K) ▷ (ᘁK : C) ≫
          (α_ _ _ _).hom ≫ T ◁ ε_ (ᘁK : C) K ≫ (ρ_ T).hom := fun c => by
        symm
        calc _ = 𝟙 _ ⊗≫ η_ (ᘁK : C) K ▷ (ᘁK : C) ⊗≫ (c ▷ (K ⊗ (ᘁK : C)) ≫
              T ◁ ε_ (ᘁK : C) K) ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ (η_ (ᘁK : C) K ▷ (ᘁK : C) ≫ (α_ _ _ _).hom ≫
              (ᘁK : C) ◁ ε_ (ᘁK : C) K) ⊗≫ c ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
          _ = c := by rw [ExactPairing.evaluation_coevaluation]; monoidal
      have : Mono (T ◁ j₀) := (IsFiniteTensorCategory.mono_epi_whiskerLeft k T j₀).1 inferInstance
      rw [key a, key b]
      suffices h : η_ (ᘁK : C) K ≫ a ▷ K = η_ (ᘁK : C) K ≫ b ▷ K by rw [h]
      rw [← cancel_mono (T ◁ j₀), Category.assoc, Category.assoc, ← whisker_exchange,
        ← whisker_exchange, ← Category.assoc, ← Category.assoc (η_ (ᘁK : C) K),
        ← coevaluation_comp_leftAdjointMate, Category.assoc, Category.assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, hab]⟩
    have : Epi (K ◁ (ᘁj₀)) := (IsFiniteTensorCategory.mono_epi_whiskerLeft k K (ᘁj₀)).2 hmate
    have : Epi (q₀ ▷ (ᘁX : C)) :=
      (IsFiniteTensorCategory.mono_epi_whiskerRight k q₀ (ᘁX : C)).2 inferInstance
    rw [← cancel_epi (K ◁ (ᘁj₀)), ← cancel_epi (q₀ ▷ (ᘁX : C))]
    calc q₀ ▷ (ᘁX : C) ≫ K ◁ (ᘁj₀) ≫ i K = m X ▷ (ᘁX : C) ≫ i X := by
          rw [← hdin j₀, ← comp_whiskerRight_assoc, hqj]
      _ = (m X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ≫ coendUnit (𝟭 C) i := by
          rw [hleg, ← hm, Category.assoc]
      _ = _ := by
          rw [← hqj, comp_whiskerRight, Category.assoc, Category.assoc,
            ← leftAdjointMate_comp_evaluation_assoc]
  obtain ⟨n, b, hb, ⟨e⟩⟩ := hM K (mugerCenter_of_leg_eq hω hK)
  exact ⟨n, b, q₀ ≫ e.hom, e.inv ≫ j₀, hb, mono_comp _ _, by simp [hqj]⟩

include k in
/-- Two cointegrals of the coend are proportional, when the Müger centre is trivial and the unit
is the socle of its projective cover. -/
theorem IsDualCoend.exists_eq_smul_cointegral [IsAlgClosed k] [Simple (𝟙_ C)]
    (hD : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hM : HasTrivialMugerCenter C) (hν : Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ coendUnit (𝟭 C) i)
    (hν0 : ν ≠ 0) {ν' : F ⟶ 𝟙_ C}
    (hν' : Δ ≫ ν' ▷ F ≫ (λ_ F).hom = ν' ≫ coendUnit (𝟭 C) i) : ∃ c : k, ν' = c • ν := by
  obtain ⟨P, p, hp, s, hs, hsoc, -⟩ := hD
  have := hp.projective
  have := hp.epi
  have hfin : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  -- morphisms from the unit to the cover are multiples of the socle
  have hsocle : ∀ b : 𝟙_ C ⟶ P, ∃ c : k, b = c • s := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, by rw [hb, zero_smul]⟩
    obtain ⟨f, hf⟩ := hsoc _ b inferInstance (mono_of_nonzero_from_simple hb)
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, by rw [← hf, ← hc, Linear.smul_comp, Category.id_comp]⟩
  -- at the cover every such endomorphism is a multiple of top followed by socle
  have hP : ∀ {n : ℕ} (b : Bicone (fun _ : Fin n => 𝟙_ C)), b.IsBilimit → ∀ (q : P ⟶ b.pt)
      (j : b.pt ⟶ P), ∃ c : k, q ≫ j = c • (p ≫ s) := by
    intro n b hb q j
    choose a ha using fun t => hom_cover_eq_smul k hp (q ≫ b.π t)
    choose d hd using fun t => hsocle (b.ι t ≫ j)
    refine ⟨∑ t, a t * d t, ?_⟩
    calc q ≫ j = q ≫ (∑ t, b.π t ≫ b.ι t) ≫ j := by rw [IsBilimit.total hb, Category.id_comp]
      _ = ∑ t, (q ≫ b.π t) ≫ (b.ι t ≫ j) := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = ∑ t, (a t * d t) • (p ≫ s) := Finset.sum_congr rfl fun t _ => by
          rw [ha, hd, Linear.smul_comp, Linear.comp_smul, smul_smul]
      _ = _ := (Finset.sum_smul ..).symm
  -- and it is determined there
  have hzero : ∀ {μ : F ⟶ 𝟙_ C}, Δ ≫ μ ▷ F ≫ (λ_ F).hom = μ ≫ coendUnit (𝟭 C) i →
      i P ≫ μ = 0 → μ = 0 := by
    intro μ hμ hμP
    obtain ⟨m, hm, hnat, hfac⟩ := hF.exists_factor_unit k hΔ hω hM hμ
    refine hF.hom_ext fun X => ?_
    change i X ≫ μ = i X ≫ 0
    have hmP : m P = 0 := by
      have h1 : ∀ g : P ⟶ P, g = (ρ_ P).inv ≫ P ◁ η_ (ᘁP : C) P ≫ (α_ _ _ _).inv ≫
          (g ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P) ▷ P ≫ (λ_ P).hom := fun g => by
        rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
          whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
        simp
      rw [h1 (m P), ← hm, hμP]
      simp
    obtain ⟨n, b, q, j, ⟨hb⟩, hj, hqj⟩ := hfac X
    have hq : ∀ t, q ≫ b.π t = 0 := by
      intro t
      by_contra hne
      have : Epi (q ≫ b.π t) := epi_of_nonzero_to_simple hne
      obtain ⟨g, hg⟩ := Projective.factors p (q ≫ b.π t)
      have h0 : g ≫ q = 0 := by
        rw [← cancel_mono j, Category.assoc, ← hqj, hnat g, hmP, zero_comp, zero_comp]
      have hp0 : p = 0 := by rw [← hg, reassoc_of% h0, zero_comp]
      exact Simple.not_isZero (𝟙_ C) (by
        have he := hp.epi
        rw [hp0] at he
        exact IsZero.of_epi_zero P _)
    rw [hm, hqj, show q = 0 from hb.isLimit.hom_ext fun t => (hq t.as).trans zero_comp.symm]
    simp
  obtain ⟨m, hm, -, hfac⟩ := hF.exists_factor_unit k hΔ hω hM hν
  obtain ⟨m', hm', -, hfac'⟩ := hF.exists_factor_unit k hΔ hω hM hν'
  obtain ⟨n, b, q, j, ⟨hb⟩, -, hqj⟩ := hfac P
  obtain ⟨n', b', q', j', ⟨hb'⟩, -, hqj'⟩ := hfac' P
  obtain ⟨c, hc⟩ := hP b hb q j
  obtain ⟨c', hc'⟩ := hP b' hb' q' j'
  have hc0 : c ≠ 0 := fun h0 => hν0 (hzero hν (by rw [hm, hqj, hc, h0, zero_smul]; simp))
  refine ⟨c' / c, ?_⟩
  rw [← sub_eq_zero]
  refine hzero ?_ ?_
  · rw [sub_eq_add_neg, ← neg_smul]
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, hν, hν']
  · rw [Preadditive.comp_sub, Linear.comp_smul, hm, hm', hqj, hqj', hc, hc']
    simp [MonoidalLinear.smul_whiskerRight, smul_smul, div_mul_cancel₀ _ hc0]

include k in
/-- Two left integrals of the coend are proportional, for a non-degenerate pairing, a trivial
Müger centre and a unimodular category. -/
theorem IsDualCoend.exists_eq_smul_integral [IsAlgClosed k] [Simple (𝟙_ C)]
    (hD : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hM : HasTrivialMugerCenter C) (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    {Λ Λ' : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0) (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ)
    (hΛ' : (ρ_ F).inv ≫ F ◁ Λ' ≫ m = e ≫ Λ') : ∃ c : k, Λ' = c • Λ := by
  have h0 : (λ_ F).inv ≫ Λ ▷ F ≫ ω ≠ 0 := fun h => hΛ0 <| hnd.hom_ext (by
    rw [← cancel_epi (λ_ F).inv, h]
    simp)
  obtain ⟨c, hc⟩ := hF.exists_eq_smul_cointegral k hD hΔ hω hM
    (hF.pairing_cointegral hΔ hω hnd hm he hΛ) h0 (hF.pairing_cointegral hΔ hω hnd hm he hΛ')
  refine ⟨c, hnd.hom_ext ?_⟩
  rw [← cancel_epi (λ_ F).inv, hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

end Unique

end TensorCat
