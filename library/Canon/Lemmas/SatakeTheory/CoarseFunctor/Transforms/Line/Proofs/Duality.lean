import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.DualityBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.Diagonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineClass
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PullbackSquares

/-!
# Duality for products with the projective line

The direct image of crystals from a product with the projective line to the other factor is a right
adjoint of the inverse image up to a shift, since the class of the diagonal comes from both factors.

## Main results

* `SatakeTheory.Transforms.exists_comp_eq_smul_add`: a class of the diagonal.
* `SatakeTheory.Transforms.IsProduct.nonempty_dualAdjunction`: the duality, with
  `SatakeTheory.Transforms.IsProduct.exists_dualArrow` for one crystal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec projectiveLine)

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k]

section Class

variable {Q : ClassicalPrestack k}
  {p₁ p₂ : Q.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}
  {δ : (schemePoints (projectiveLine k)).toBasedCategory ⥤ᵇ Q.toBasedCategory} {Δ : Crystals Q}
  {d : 𝟙_ (Crystals (schemePoints (projectiveLine k))) ⟶ (pull δ).obj Δ}
  {κ : Δ ⟶ 𝟙_ (Crystals Q)}

/-- Classes on the square of the projective line come from the first factor and the diagonal. -/
theorem exists_eq_smul_add (hQ : IsProduct p₁ p₂) (h₁ : δ.comp p₁ = BasedFunctor.id _)
    (h₂ : δ.comp p₂ = BasedFunctor.id _) (hd : (pull δ).IsUniversalArrowTo d)
    (hκ : d ≫ (pull δ).map κ = ε (pull δ)) {L : Crystals (schemePoints (projectiveLine k))}
    {h : L ⟶ 𝟙_ _} (hh : ∀ h', ∃ c : k, h' = c • h) {z₁ : (pull p₁).obj L ⟶ 𝟙_ (Crystals Q)}
    (hz₁ : (pull p₁).map h = z₁ ≫ ε (pull p₁)) (z : (pull p₁).obj L ⟶ 𝟙_ (Crystals Q)) :
    ∃ (c : k) (g : (pull p₁).obj L ⟶ Δ), z = c • z₁ + g ≫ κ := by
  obtain ⟨C, m, n, hT⟩ := distinguished_cocone_triangle κ
  obtain ⟨h', hh'⟩ := (bijective_map_whiskerLeft_diagonal hQ h₁ h₂ hT (Iso.refl _) hd
    (hκ.trans ((congrArg _ ((pull δ).map_id _)).trans (Category.comp_id _)).symm) L (𝟙_ _)).2
      (z ≫ ε (pull p₁) ≫ (ρ_ _).inv ≫ _ ◁ m)
  obtain ⟨c, rfl⟩ := hh h'
  have key (y : (pull p₁).obj L ⟶ 𝟙_ (Crystals Q)) :
      y ≫ ε (pull p₁) ≫ (ρ_ _).inv ≫ (pull p₁).obj (𝟙_ _) ◁ m =
        (y ≫ m) ≫ (λ_ C).inv ≫ ε (pull p₁) ▷ C := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, ← unitors_inv_equal,
      Category.assoc, leftUnitor_inv_naturality_assoc m]
  have h3 : (z - c • z₁) ≫ m = 0 := by
    have h4 : (pull p₁).map (c • h) ≫ (ρ_ _).inv ≫ (pull p₁).obj (𝟙_ _) ◁ m =
        z ≫ ε (pull p₁) ≫ (ρ_ _).inv ≫ _ ◁ m :=
      (congrArg (fun x => (pull p₁).map (c • h) ≫ (ρ_ _).inv ≫ (pull p₁).obj (𝟙_ _) ◁ x)
        (Category.id_comp m).symm).trans hh'
    rw [← cancel_mono ((λ_ C).inv ≫ ε (pull p₁) ▷ C), ← key, Preadditive.sub_comp, ← h4,
      Functor.map_smul, hz₁]
    simp
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT _ h3
  exact ⟨c, g, (sub_eq_iff_eq_add'.1 hg)⟩

/-- **A class of the diagonal** that comes from both factors. -/
theorem exists_comp_eq_smul_add (hQ : IsProduct p₁ p₂) (h₁ : δ.comp p₁ = BasedFunctor.id _)
    (h₂ : δ.comp p₂ = BasedFunctor.id _) (hd : (pull δ).IsUniversalArrowTo d)
    (hκ : d ≫ (pull δ).map κ = ε (pull δ))
    {L : Crystals (schemePoints (projectiveLine k))} {h : L ⟶ 𝟙_ _} (hh : ∀ h', ∃ c : k, h' = c • h)
    (e : (pull p₁).obj L ≅ (pull p₂).obj L) {z₁ z₂ : (pull p₁).obj L ⟶ 𝟙_ (Crystals Q)}
    (hz₁ : (pull p₁).map h = z₁ ≫ ε (pull p₁)) (hz₂ : e.hom ≫ (pull p₂).map h = z₂ ≫ ε (pull p₂)) :
    ∃ (a b : k) (g : (pull p₁).obj L ⟶ Δ), a ≠ 0 ∧ b ≠ 0 ∧ g ≫ κ = a • z₁ + b • z₂ := by
  obtain ⟨c, g, hg⟩ := exists_eq_smul_add hQ h₁ h₂ hd hκ hh hz₁ z₂
  by_cases hc : c = 0
  · obtain ⟨c', g', hg'⟩ := exists_eq_smul_add (IsPullback.flip hQ) h₂ h₁ hd hκ hh
      (z₁ := e.inv ≫ z₂) (by rw [Category.assoc, ← hz₂, e.inv_hom_id_assoc]) (e.inv ≫ z₁)
    refine ⟨1, 1, g + c' • g + e.hom ≫ g', one_ne_zero, one_ne_zero, ?_⟩
    have h3 : e.hom ≫ g' ≫ κ = z₁ - c' • z₂ := by
      rw [← sub_eq_iff_eq_add'.2 hg']
      simp
    subst hc
    rw [zero_smul, zero_add] at hg
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, h3, ← hg]
    module
  · exact ⟨-c, 1, g, neg_ne_zero.2 hc, one_ne_zero, by rw [hg]; module⟩

end Class

variable (k) in
/-- The twist by the class of the projective line. -/
abbrev lineTwist (X : ClassicalPrestack k) : Crystals X :=
  (pull X.toFinal).obj ((𝟙_ (Crystals (base k)))⟦(-2 : ℤ)⟧)

variable {E X : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}

/-- **Duality for the projective line**: direct images are right adjoint to inverse images up to a
twist. -/
theorem IsProduct.nonempty_dualAdjunction (hE : IsProduct s t) {A : Crystals E ⥤ Crystals X}
    (adj : A ⊣ pull s) :
    Nonempty (pull s ⋙ tensorRight ((pull s).obj (lineTwist k X)) ⊣ A) := by
  obtain ⟨D, p₁, p₂, δ, hD, h₁, h₂, hδ⟩ := exists_diagonal (projectiveLine k)
  obtain ⟨W, r₁, r₂, w, Δ, hr, hrs, hr₁, hr₂, hΔ, hΔ₁, hΔ₂⟩ := hE.exists_square hD h₁ h₂
  have hP : HasDirectImages (schemePoints (projectiveLine k)).toFinal := hasDirectImages_toFinal
  let P := schemePoints (projectiveLine k)
  have hw : t.comp P.toFinal = s.comp X.toFinal := eq_of_pointsMap_eq
    ((pointsMap_pointsProjection t).trans (pointsMap_pointsProjection s).symm)
  have hw' : (schemeMap p₁).comp P.toFinal = (schemeMap p₂).comp P.toFinal := eq_of_pointsMap_eq
    ((pointsMap_pointsProjection (schemeMap p₁)).trans
      (pointsMap_pointsProjection (schemeMap p₂)).symm)
  have hsq : IsCartesian t s P.toFinal X.toFinal := IsPullback.flip hE
  have hs : HasDirectImages s := hP.of_isCartesian hsq
  obtain ⟨h, hh₀, hh⟩ := exists_class_projectiveLine k
  obtain ⟨V₁, -, θ, hθ, -⟩ := hP.exists_isPushed (Algebra.ofId k (End ((pull P.toFinal).obj
    ((𝟙_ (Crystals (base k)))⟦(-2 : ℤ)⟧))))
  obtain ⟨Δ', -, d, hd, -⟩ := hδ.exists_isPushed (Algebra.ofId k (End (𝟙_ (Crystals P))))
  obtain ⟨κ, hκ⟩ := (hd _).2 (ε (pull (schemeMap δ)))
  obtain ⟨e, _, he⟩ := exists_pull_square hrs
  obtain ⟨i₁, -, hi₁⟩ := exists_pull_id hΔ₁
  obtain ⟨i₂, -, hi₂⟩ := exists_pull_id hΔ₂
  obtain ⟨σ, _, hσ⟩ := exists_pull_square hw
  obtain ⟨ρ₁, _, hρ₁⟩ := exists_pull_square hr₁.symm
  obtain ⟨ρ₂, _, hρ₂⟩ := exists_pull_square hr₂.symm
  obtain ⟨τ, _, hτ⟩ := exists_pull_square (eq_of_pointsMap_eq (F := t.comp (schemeMap δ))
    (G := Δ.comp w) (CommSq.w (IsPullback.toCommSq hΔ)))
  obtain ⟨e₀, _, he₀⟩ := exists_pull_square hw'
  obtain ⟨c, hc, hL⟩ := exists_braiding_eq_smul (k := k) (-2)
  obtain ⟨p, hp⟩ := (hθ _).2 (h ≫ ε (pull P.toFinal))
  obtain ⟨q, hq⟩ := (hθ _).2 (𝟙 _)
  have hp₀ : p ≠ 0 := by
    rintro rfl
    have h3 : h ≫ ε (pull P.toFinal) = 0 := hp.symm.trans (by simp)
    exact hh₀ (by simpa using h3)
  obtain ⟨u, hu⟩ := exists_section_of_ne_zero hp₀
  have huq : u ≫ q = 0 := eq_zero_of_ne_zero (by simp) _
  let L := (𝟙_ (Crystals (base k)))⟦(-2 : ℤ)⟧
  let z₁ : (pull (schemeMap p₁)).obj ((pull P.toFinal).obj L) ⟶ 𝟙_ _ :=
    (pull (schemeMap p₁)).map h ≫ Functor.OplaxMonoidal.η (pull (schemeMap p₁))
  let z₂ : (pull (schemeMap p₁)).obj ((pull P.toFinal).obj L) ⟶ 𝟙_ _ :=
    e₀.hom.app L ≫ (pull (schemeMap p₂)).map h ≫ Functor.OplaxMonoidal.η (pull (schemeMap p₂))
  have hz₁ : (pull (schemeMap p₁)).map h = z₁ ≫ ε (pull (schemeMap p₁)) := by simp [z₁]
  have hz₂ : e₀.hom.app L ≫ (pull (schemeMap p₂)).map h = z₂ ≫ ε (pull (schemeMap p₂)) := by
    simp [z₂]
  obtain ⟨a, b, g, ha, hb, hg⟩ := exists_comp_eq_smul_add hD
    ((schemeMap_comp δ p₁).trans ((congrArg schemeMap h₁).trans (schemeMap_id _)))
    ((schemeMap_comp δ p₂).trans ((congrArg schemeMap h₂).trans (schemeMap_id _))) hd hκ hh
    (e₀.app L) hz₁ hz₂
  have hcube (U) : (pull w).map (e₀.hom.app U) ≫ ρ₂.hom.app ((pull P.toFinal).obj U) ≫
      (pull r₂).map (σ.hom.app U) = ρ₁.hom.app ((pull P.toFinal).obj U) ≫
        (pull r₁).map (σ.hom.app U) ≫ e.hom.app ((pull X.toFinal).obj U) :=
    cube_of_eqToHom he hσ hρ₁ hρ₂ he₀ U
  have hi (U) : (pull Δ).map (e.hom.app U) ≫ i₂.hom.app ((pull s).obj U) =
      i₁.hom.app ((pull s).obj U) := map_app_comp_of_eqToHom he hi₁ hi₂ U
  exact nonempty_dualAdjunction_of_baseChange e
    (fun hη K => hs.isUniversalArrowTo_whiskerRight hη K) (fun hη K =>
      hs.isUniversalArrowTo_tensor (IsPullback.flip hr) (e := e.symm)
        (exists_inv_app_eq_eqToHom he) hη K)
    (fun hη K => hs.isUniversalArrowTo_tensor hr he hη K) i₁ i₂ hi σ ρ₁ ρ₂ τ e₀ hcube hc hL
    (hP.isUniversalArrowTo_push hsq hσ hθ) hp hq hu huq ha hb
    (fun K => hδ.isUniversalArrowTo_tensor hΔ hτ hd K) hκ hz₁ hz₂ hg adj

/-- **Duality for the projective line** for one crystal. -/
theorem IsProduct.exists_dualArrow (hE : IsProduct s t) {F : Crystals E} {V : Crystals X}
    {ξ : F ⟶ (pull s).obj V} (hξ : (pull s).IsUniversalArrowTo ξ) :
    ∃ γ : (pull s).obj V ⊗ (pull s).obj (lineTwist k X) ⟶ F,
      (∀ U, Function.Bijective fun v : U ⟶ V => (pull s).map v ▷ (pull s).obj (lineTwist k X) ≫ γ) ∧
        ∀ (f : F ⟶ F) (g : V ⟶ V), f ≫ ξ = ξ ≫ (pull s).map g →
          (pull s).map g ▷ (pull s).obj (lineTwist k X) ≫ γ = γ ≫ f := by
  have hP : HasDirectImages (schemePoints (projectiveLine k)).toFinal := hasDirectImages_toFinal
  have := (hP.of_isCartesian (t := t) (s := X.toFinal) (IsPullback.flip hE)).isRightAdjoint_pull
  let adj := Adjunction.ofIsRightAdjoint (pull s)
  obtain ⟨b⟩ := hE.nonempty_dualAdjunction adj
  exact hξ.exists_dualArrow adj b

end SatakeTheory.Transforms

end
