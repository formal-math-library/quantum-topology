/-
Tensor functors on the category of the annulus.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Monoidal
import Canon.Lemmas.Supplements.AnnulusCategory.Extension

/-!
# Tensor functors on the category of the annulus

Tensor functors from the category of the annulus to a tensor category `B` are the same as tensor
functors from `A` to `B` with a loop that obeys the two laws.

* `Supplements.IsAnnulusCategory.exists_monoidal`: every tensor functor from `A` with a loop
  extends.
* `Supplements.IsAnnulusCategory.existsUnique_isMonoidal`: so does every monoidal transformation
  that commutes with the loops, in exactly one way.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal (μ ε)

noncomputable section

namespace Supplements.IsAnnulusCategory

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} (h : IsAnnulusCategory k I ν)
  {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  (hB : IsPrTensor k B) {F : A ⥤ B} [F.Monoidal] {ω : F ≅ F}

include h hB

/-- **Proposition 3.10**: a tensor functor from `A` to a tensor category `B` with a loop that obeys
the laws (3.4) and (3.5) extends to a tensor functor on the category of the annulus. -/
theorem exists_monoidal (hF : IsCocontinuousLinear k F)
    (hω : AnnulusTensor.IsAnnulusAutomorphism F ω) :
    ∃ (G : D ⥤ B) (_ : G.Monoidal) (e : I ⋙ G ≅ F), IsCocontinuousLinear k G ∧
      NatTrans.IsMonoidal e.hom ∧
        ∀ X, G.map (ν.hom.app X) ≫ e.hom.app X = e.hom.app X ≫ ω.hom.app X := by
  have : IsLocallyPresentable.{u} B := hB.locallyPresentable
  obtain ⟨G, hG, e, he⟩ := h.exists_functor B hF hω.isAnnulusBalancing_goRound
  let E : LoopExtension ν ω G := .ofTurn (fun X => e.app X) (fun f => e.hom.naturality f) he
  have hn {G H : D ⥤ B} (hG : IsCocontinuousLinear k G) (hH : IsCocontinuousLinear k H) :
      IsNaturalOnDiscs ν G H := fun θ h₁ h₂ X Y f => by
    obtain ⟨γ, hγ⟩ := h.exists_natTrans hG hH θ h₁ h₂
    simpa [hγ] using γ.naturality f
  have tD := h.isPrTensor.isCocontinuousBilinear_curriedTensor
  have tB := hB.isCocontinuousBilinear_curriedTensor
  let := discMonoidal I
  let := Monoidal.fromInducedMonoidal _ (discData I)
  let := E.discFunctorMonoidal h.toIsAnnulusAutomorphism hω
    (fun Z => hn (hG.comp k (tB.1 _)) ((tD.1 _).comp k hG))
    fun Z => hn (hG.comp k (tB.2 _)) ((tD.2 _).comp k hG)
  obtain ⟨hM, h₁, h₂⟩ := h.isCocontDense_disc.exists_monoidal h.isPrTensor hB hG
    (G := E.discFunctor) (NatIso.ofComponents (fun X => E.iso X) fun {X Y} f =>
      (Iso.hom_inv_id_assoc (E.iso X) (G.map f.hom ≫ (E.iso Y).hom)).symm)
  exact ⟨G, hM, e, hG, ⟨h₁, h₂⟩, fun X => (Iso.inv_comp_eq _).1 (E.inv_comp_map_loop_comp_hom X)⟩

/-- Monoidal transformations that commute with the loops come from exactly one monoidal
transformation on `D`. -/
theorem existsUnique_isMonoidal {G H : D ⥤ B} [G.Monoidal] [H.Monoidal]
    (hG : IsCocontinuousLinear k G) (hH : IsCocontinuousLinear k H) (θ : I ⋙ G ⟶ I ⋙ H)
    [NatTrans.IsMonoidal θ]
    (hθ : ∀ X, G.map (ν.hom.app X) ≫ θ.app X = θ.app X ≫ H.map (ν.hom.app X)) :
    ∃! γ : G ⟶ H, NatTrans.IsMonoidal γ ∧ Functor.whiskerLeft I γ = θ := by
  have : IsLocallyPresentable.{u} B := hB.locallyPresentable
  have tD := h.isPrTensor.isCocontinuousBilinear_curriedTensor
  have tB := hB.isCocontinuousBilinear_curriedTensor
  have ht (X Y : A) : μ G (I.obj X) (I.obj Y) ≫ G.map (μ I X Y) ≫ θ.app (X ⊗ Y) =
      (θ.app X ⊗ₘ θ.app Y) ≫ μ H (I.obj X) (I.obj Y) ≫ H.map (μ I X Y) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := θ) X Y
  have hl {K : D ⥤ B} [K.Monoidal] (X Y : A) : μ K (I.obj X) (I.obj Y) ≫ K.map (μ I X Y) ≫
      K.map (besideLoop I ν X Y) =
        K.obj (I.obj X) ◁ K.map (ν.hom.app Y) ≫ μ K (I.obj X) (I.obj Y) ≫ K.map (μ I X Y) := by
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← K.map_comp, ← K.map_comp]
    simp [besideLoop]
  obtain ⟨γ, hγ⟩ := h.exists_natTrans hG hH (fun X => θ.app X) (fun f => θ.naturality f)
    fun X Y => by
      refine (cancel_epi (μ G (I.obj X) (I.obj Y) ≫ G.map (μ I X Y))).1 ?_
      simp only [Category.assoc]
      rw [reassoc_of% hl, ht, reassoc_of% ht, hl]
      have e : G.obj (I.obj X) ◁ G.map (ν.hom.app Y) ≫ (θ.app X ⊗ₘ θ.app Y) =
          (θ.app X ⊗ₘ θ.app Y) ≫ H.obj (I.obj X) ◁ H.map (ν.hom.app Y) :=
        (whiskerLeft_comp_tensorHom _ _ _).trans ((congrArg (θ.app X ⊗ₘ ·) (hθ Y)).trans
          (tensorHom_comp_whiskerLeft _ _ _).symm)
      rw [reassoc_of% e]
  have hn {d d' : D} (f : d ⟶ d') := γ.naturality f
  refine ⟨γ, ⟨⟨?_, fun d d' => ?_⟩, NatTrans.ext (funext hγ)⟩, fun γ' hγ' =>
    h.natTrans_ext hG hH fun X => ?_⟩
  · refine (cancel_mono (H.map (ε I))).1 ?_
    rw [Category.assoc, ← hn, hγ]
    simpa using NatTrans.IsMonoidal.unit (τ := θ)
  · have h₁ (X Y : A) : μ G (I.obj X) (I.obj Y) ≫ γ.app (I.obj X ⊗ I.obj Y) =
        (γ.app (I.obj X) ⊗ₘ γ.app (I.obj Y)) ≫ μ H (I.obj X) (I.obj Y) := by
      refine (cancel_mono (H.map (μ I X Y))).1 ?_
      rw [Category.assoc, ← hn, hγ, hγ, hγ, ht, Category.assoc]
    have h₂ (X : A) (d : D) : μ G (I.obj X) d ≫ γ.app (I.obj X ⊗ d) =
        (γ.app (I.obj X) ⊗ₘ γ.app d) ≫ μ H (I.obj X) d :=
      h.eq_of_forall_disc (G := G ⋙ tensorLeft (G.obj (I.obj X))) (H := tensorLeft (I.obj X) ⋙ H)
        (hG.comp k (tB.1 _)) ((tD.1 _).comp k hH) (γ := fun d => μ G (I.obj X) d ≫ γ.app _)
        (γ' := fun d => (γ.app (I.obj X) ⊗ₘ γ.app d) ≫ μ H (I.obj X) d)
        (fun f => by simp) (fun f => by
          simp [whiskerLeft_comp_tensorHom_assoc, ← tensorHom_comp_whiskerLeft_assoc]) (h₁ X) d
    exact h.eq_of_forall_disc (G := G ⋙ tensorRight (G.obj d')) (H := tensorRight d' ⋙ H)
      (hG.comp k (tB.2 _)) ((tD.2 _).comp k hH) (γ := fun d => μ G d d' ≫ γ.app (d ⊗ d'))
      (γ' := fun d => (γ.app d ⊗ₘ γ.app d') ≫ μ H d d')
      (fun f => by simp) (fun f => by
        simp [whiskerRight_comp_tensorHom_assoc, ← tensorHom_comp_whiskerRight_assoc])
      (fun X => h₂ X d') d
  · rw [hγ, ← hγ'.2]
    rfl

end Supplements.IsAnnulusCategory

end
