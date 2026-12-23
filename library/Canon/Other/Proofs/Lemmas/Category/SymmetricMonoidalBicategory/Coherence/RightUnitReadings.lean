import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LastVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonSquares

/-!
# The right unit of readings

The right unit of a second factor makes, with the right unit of both factors and a rebracketing,
the right unit 2-cell between their readings, by the equation (SM2.ii).
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

/-- A square with identity sides agrees along a 2-cell with a composite of two others when its
pieces do. -/
theorem BicatSquare.isNatural_of_triangle_third {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ p₁ n k₀ k₁ k : B} {u₁ : o₀ ⟶ o₁} {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₁} {V : o₀ ⟶ o₁}
    {A₀ : o₀ ⟶ k₀} {A₁ : o₁ ⟶ k₁} {Z : k₀ ⟶ k} {Z₁ : k₁ ⟶ k} {K : k ⟶ n} {f₁ : k₀ ⟶ k₁}
    {r₄ : p₁ ⟶ n} {C₃ : v₁ ≫ v₂ ≅ V} {T : u₁ ⟶ V} {F : u₁ ≫ A₁ ⟶ A₀ ≫ f₁} {X : f₁ ≫ Z₁ ⟶ Z}
    {R₄ : v₁ ≫ r₄ ≅ A₀ ≫ Z ≫ K} {R₅ : v₂ ≫ A₁ ≫ Z₁ ≫ K ≅ r₄}
    {S : BicatSquare (A₀ ≫ Z ≫ K) (A₁ ≫ Z₁ ≫ K) u₁ (𝟙 n)}
    (hS : S.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F ▷ (Z₁ ≫ K) ⊗≫ A₀ ◁ X ▷ K ⊗≫ 𝟙 _)
    (h : 𝟙 (u₁ ≫ A₁ ≫ Z₁ ≫ K) ⊗≫ F ▷ (Z₁ ≫ K) ⊗≫ A₀ ◁ X ▷ K ⊗≫ 𝟙 (A₀ ≫ Z ≫ K) =
      𝟙 _ ⊗≫ (T ≫ C₃.inv) ▷ (A₁ ≫ Z₁ ≫ K) ⊗≫ v₁ ◁ R₅.hom ⊗≫ R₄.hom ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural S
      (BicatSquare.changeSides C₃ (λ_ (𝟙 n))
        (BicatSquare.comp (R₄ ≪≫ (ρ_ _).symm) (R₅ ≪≫ (ρ_ _).symm))) T (𝟙 (𝟙 n)) := by
  dsimp [BicatSquare.IsNatural, whiskerLeftIso, whiskerRightIso] at h ⊢
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ (S.hom ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (u₁ ≫ A₁ ≫ Z₁ ≫ K) ⊗≫ (T ≫ C₃.inv) ▷ (A₁ ≫ Z₁ ≫ K) ⊗≫ v₁ ◁ R₅.hom ⊗≫
        R₄.hom ⊗≫ 𝟙 (A₀ ≫ Z ≫ K)) ⊗≫ 𝟙 _ := by
      rw [hS, ← h]
    _ = _ := by bicategory

/-- The image of a cancellation behind a cell is made of their images. -/
theorem map_cancel_cell {B : Type u} [Bicategory.{w, v} B] {C : Type*} [Bicategory C] (F : B ⥤ᵖ C)
    {a b c d : B} {r : a ⟶ b} {A : b ⟶ c} {x : c ⟶ a} (K : a ⟶ d) (μ : r ≫ A ≫ x ⟶ 𝟙 a) :
    (F.mapComp r (A ≫ x ≫ K)).inv ≫
        F.map₂ (r ◁ (α_ A x K).inv ≫ (α_ r (A ≫ x) K).inv ≫ μ ▷ K ≫ (λ_ K).hom) =
      𝟙 _ ⊗≫ F.map r ◁ (map₃Iso F A x K).inv ⊗≫
        ((map₃Iso F r A x).hom ≫ F.map₂ μ ≫ (F.mapId a).hom) ▷ F.map K ⊗≫ 𝟙 _ := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor,
    BicatSquare.map₂_associator_inv, map₃Iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  bicategory

/-- The cells of a right unit of readings paste, by the equation of the right unit. -/
theorem rightUnit_pasting {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ a₀ a₁ c₁ c₂ m n : B} {u : o₀ ⟶ o₁} {v₁ : o₀ ⟶ o₂} {v₂ : o₂ ⟶ o₁}
    {t : o₀ ⟶ a₀} {A₁ : o₁ ⟶ a₁} {ρ' : a₀ ⟶ a₁} {A : a₁ ⟶ c₁} {x : c₁ ⟶ a₀}
    {Q : a₀ ⟶ m} {K : m ⟶ n} {Z : a₁ ⟶ m} {A₂ : o₂ ⟶ c₂} {w : c₂ ⟶ o₀} {A₃ : c₂ ⟶ c₁}
    (T : u ⟶ v₁ ≫ v₂) (P : v₂ ≫ A₁ ≫ A ⟶ A₂ ≫ A₃) (P' : A₂ ≫ A₃ ⟶ v₂ ≫ A₁ ≫ A)
    (hP : P ≫ P' = 𝟙 _) (AT : A₃ ≫ x ⟶ w ≫ t) (μ : v₁ ≫ A₂ ≫ w ⟶ 𝟙 o₀) (S : v₁ ≫ v₂ ⟶ u)
    (hT : T ≫ S = 𝟙 u) (N : u ≫ A₁ ⟶ t ≫ ρ') (M : ρ' ≫ A ≫ x ⟶ 𝟙 a₀) (D : Z ⟶ A ≫ x ≫ Q)
    (X : ρ' ≫ Z ⟶ Q)
    (hX : X = 𝟙 (ρ' ≫ Z) ⊗≫ ρ' ◁ D ⊗≫ M ▷ Q ⊗≫ 𝟙 Q)
    (sm : 𝟙 (v₁ ≫ A₂ ≫ A₃ ≫ x) ⊗≫ v₁ ◁ A₂ ◁ AT ⊗≫ μ ▷ t ⊗≫ 𝟙 t =
      𝟙 _ ⊗≫ v₁ ◁ P' ▷ x ⊗≫ S ▷ (A₁ ≫ A ≫ x) ⊗≫ N ▷ (A ≫ x) ⊗≫ t ◁ M ⊗≫ 𝟙 t) :
    𝟙 (u ≫ A₁ ≫ Z ≫ K) ⊗≫ N ▷ (Z ≫ K) ⊗≫ t ◁ X ▷ K ⊗≫ 𝟙 (t ≫ Q ≫ K) =
      𝟙 _ ⊗≫ T ▷ (A₁ ≫ Z ≫ K) ⊗≫
        v₁ ◁ (𝟙 (v₂ ≫ A₁ ≫ Z ≫ K) ⊗≫ v₂ ◁ A₁ ◁ D ▷ K ⊗≫ P ▷ (x ≫ Q ≫ K) ⊗≫
          A₂ ◁ AT ▷ (Q ≫ K) ⊗≫ 𝟙 (A₂ ≫ w ≫ t ≫ Q ≫ K)) ⊗≫
        (𝟙 (v₁ ≫ A₂ ≫ w ≫ t ≫ Q ≫ K) ⊗≫ μ ▷ (t ≫ Q ≫ K) ⊗≫ 𝟙 (t ≫ Q ≫ K)) ⊗≫ 𝟙 _ := by
  subst hX
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ T ▷ (A₁ ≫ Z ≫ K) ⊗≫ v₁ ◁ v₂ ◁ A₁ ◁ D ▷ K ⊗≫ v₁ ◁ P ▷ (x ≫ Q ≫ K) ⊗≫
        (𝟙 (v₁ ≫ A₂ ≫ A₃ ≫ x) ⊗≫ v₁ ◁ A₂ ◁ AT ⊗≫ μ ▷ t ⊗≫ 𝟙 t) ▷ (Q ≫ K) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ T ▷ (A₁ ≫ Z ≫ K) ⊗≫ v₁ ◁ v₂ ◁ A₁ ◁ D ▷ K ⊗≫
        v₁ ◁ (P ≫ P') ▷ (x ≫ Q ≫ K) ⊗≫ S ▷ (A₁ ≫ A ≫ x ≫ Q ≫ K) ⊗≫
        N ▷ (A ≫ x ≫ Q ≫ K) ⊗≫ t ◁ M ▷ (Q ≫ K) ⊗≫ 𝟙 _ := by
      rw [sm]; bicategory
    _ = 𝟙 _ ⊗≫ T ▷ (A₁ ≫ Z ≫ K) ⊗≫ ((v₁ ≫ v₂) ◁ A₁ ◁ D ▷ K ≫ S ▷ (A₁ ≫ (A ≫ x ≫ Q) ≫ K)) ⊗≫
        N ▷ (A ≫ x ≫ Q ≫ K) ⊗≫ t ◁ M ▷ (Q ≫ K) ⊗≫ 𝟙 _ := by
      rw [hP]; bicategory
    _ = 𝟙 _ ⊗≫ (T ≫ S) ▷ (A₁ ≫ Z ≫ K) ⊗≫ ((u ≫ A₁) ◁ D ▷ K ≫ N ▷ ((A ≫ x ≫ Q) ≫ K)) ⊗≫
        t ◁ M ▷ (Q ≫ K) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hT, whisker_exchange]; bicategory

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory HomFunctor

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A right unit of a second factor makes the right unit 2-cell with that of both factors. -/
theorem rightUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    𝟙 (tensorHom (tensorHom (𝟙 a) (rightUnitor b).hom) (𝟙 L) ≫
          (associator a (tensorObj b unit) L).hom ≫
          tensorHom (𝟙 a) ((associator b unit L).hom ≫ tensorHom (𝟙 b) (leftUnitor L).hom ≫ Kb) ≫
          Ka) ⊗≫
      (associatorNatSecond a (rightUnitor b).hom L).hom ▷
        (tensorHom (𝟙 a) ((associator b unit L).hom ≫ tensorHom (𝟙 b) (leftUnitor L).hom ≫ Kb) ≫
          Ka) ⊗≫
      (associator a b L).hom ◁
        ((compTensorLeft a (tensorHom (rightUnitor b).hom (𝟙 L))
            ((associator b unit L).hom ≫ tensorHom (𝟙 b) (leftUnitor L).hom ≫ Kb)).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (rightUnitIso Kb).hom) ▷ Ka ⊗≫
      𝟙 ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) =
    𝟙 _ ⊗≫ (tensorHom₂ (rightUnit a b).hom (𝟙 (𝟙 L)) ≫
        (compTensorRight (rightUnitor (tensorObj a b)).hom (associator a b unit).hom L).inv) ▷
        ((associator a (tensorObj b unit) L).hom ≫
          tensorHom (𝟙 a) ((associator b unit L).hom ≫ tensorHom (𝟙 b) (leftUnitor L).hom ≫ Kb) ≫
          Ka) ⊗≫
      tensorHom (rightUnitor (tensorObj a b)).hom (𝟙 L) ◁
        (rebracketIso (leftUnitor L).hom Kb Ka).hom ⊗≫
      (rightUnitIso ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka)).hom ⊗≫ 𝟙 _ := by
  have hR : ∀ {p q r : M} (Kx : tensorObj p q ⟶ r), (rightUnitIso Kx).hom =
      𝟙 _ ⊗≫ (middleUnit p q).hom ▷ Kx ⊗≫ 𝟙 Kx := fun {p q r} Kx => by
    simp only [rightUnitIso]
    generalize middleUnit p q = μ
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  have h₁ := map_cancel_cell (SymmetricMonoidalHomomorphism.leftTensoring a) Kb
    (middleUnit b L).hom
  have hF : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      (SymmetricMonoidalHomomorphism.leftTensoring a).mapComp f g =
        (compTensorLeft a f g).symm := fun f g => by
    rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  simp only [← comp₃TensorLeft_eq_map₃Iso, leftTensoring_mapId] at h₁
  simp only [hF, Iso.symm_inv] at h₁
  rw [hR ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka), rebracketIso_hom,
    show (rightUnitIso Kb).hom = tensorHom (rightUnitor b).hom (𝟙 L) ◁
      (α_ _ _ Kb).inv ≫ (α_ _ _ Kb).inv ≫ (middleUnit b L).hom ▷ Kb ≫ (λ_ Kb).hom from rfl]
  have sm := SymmetricMonoidalBicategory.sm2ii a b L
  simp only [SM2ii] at sm
  refine (rightUnit_pasting (K := Ka) (T := tensorHom₂ (rightUnit a b).hom (𝟙 (𝟙 L)) ≫
      (compTensorRight (rightUnitor (tensorObj a b)).hom (associator a b unit).hom L).inv)
    (P := (pentagonator a b unit L).hom) (N := (associatorNatSecond a (rightUnitor b).hom L).hom)
    (AT := (associatorNatThird a b (leftUnitor L).hom).inv)
    (μ := (middleUnit (tensorObj a b) L).hom) (hX := h₁) (P' := (pentagonator a b unit L).inv)
    (hP := Iso.hom_inv_id _) (S := (compTensorRight (rightUnitor (tensorObj a b)).hom
      (associator a b unit).hom L).hom ≫ tensorHom₂ (rightUnit a b).inv (𝟙 (𝟙 L))) (hT := ?hT)
    (sm := sm)).trans ?_
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [← HomFunctor.tensorHom₂_comp]
    simp
    exact tensor.map₂_id _
  · generalize middleUnit (tensorObj a b) L = μ
    generalize pentagonator a b unit L = P
    generalize associatorNatThird a b (leftUnitor L).hom = AT
    generalize (comp₃TensorLeft a (associator b unit L).hom
      (tensorHom (𝟙 b) (leftUnitor L).hom) Kb).inv = D
    generalize tensorHom₂ (rightUnit a b).hom (𝟙 (𝟙 L)) ≫
      (compTensorRight (rightUnitor (tensorObj a b)).hom (associator a b unit).hom L).inv = T
    bicategory

/-- The right unit of readings as squares. -/
theorem isNatural_rightUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    BicatSquare.IsNatural
      (BicatSquare.paste (associatorNat (𝟙 a) (rightUnitor b).hom (𝟙 L))
        (BicatSquare.paste
          (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
            (BicatSquare.id (𝟙 a)) (f' := tensorHom (rightUnitor b).hom (𝟙 L)) (g' := 𝟙 M₁)
            (rightUnitIso Kb ≪≫ (ρ_ _).symm))
          (BicatSquare.changeSides (tensorId a M₁).symm (Iso.refl _) (BicatSquare.idSides Ka))))
      (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
        (BicatSquare.comp
          (rightUnitIso ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ≪≫ (ρ_ _).symm)
          (rebracketIso (leftUnitor L).hom Kb Ka ≪≫ (ρ_ _).symm)))
      (tensorHom₂ (rightUnit a b).hom (𝟙 (𝟙 L))) (𝟙 (𝟙 N)) :=
  BicatSquare.isNatural_of_triangle_third (pentagon_third_square _ Ka _)
    (rightUnit_readings a b Kb Ka)

end SymmetricMonoidalBicategoryData

end Canon
