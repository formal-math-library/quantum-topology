import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeRecognition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeRestrict
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageHomEquivalence

/-!
# Equivalences of the ends of an edge lift

Morphisms starting at the two vertices of a collage on `[1]` are, up to icons, the ends of a
morphism starting at it all of whose functors are equivalences: its target is the bimodule category
restricted along quasi-inverse monoidal equivalences.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Canon

universe w

variable {k : Type w} [Field k]

/-- All functors of a morphism of collages on one point are equivalences. -/
theorem CollageHom.isEquivalence_of_point {V W : CollageData k ⦋0⦌} (H : CollageHom V W)
    (i j : Fin 1) (h : i ≤ j) : (H.app i j h).IsEquivalence := by
  obtain rfl : i = j := Subsingleton.elim i j
  exact H.isEquivalence i

namespace Collage

/-- Morphisms starting at the vertices of a collage on `[1]` are, up to icons, the ends of a
morphism starting at it whose functors are equivalences. -/
theorem exists_lift_edge (E : CollageData k ⦋1⦌) (V : Fin 2 → CollageData k ⦋0⦌)
    (H : ∀ i, CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ i)) (V i)) :
    ∃ (E' : CollageData k ⦋1⦌) (F : CollageHom E E'),
      (∀ i j h, (F.app i j h).IsEquivalence) ∧
      ∀ i, E'.pullback (SimplexCategory.const ⦋0⦌ _ i) = V i ∧
        ∃ G : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ i)) (V i),
          HEq (F.pullback (SimplexCategory.const ⦋0⦌ _ i)) G ∧ Nonempty (G ≅ H i) := by
  suffices key : ∀ (E : CollageData k ⦋1⦌) (W₀ W₁ : CollageData k ⦋0⦌)
      (H₀ : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ 0)) W₀)
      (H₁ : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ 1)) W₁),
      ∃ (E' : CollageData k ⦋1⦌) (F : CollageHom E E'),
        (∀ i j h, (F.app i j h).IsEquivalence) ∧
        (E'.pullback (SimplexCategory.const ⦋0⦌ _ 0) = W₀ ∧
          ∃ G : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ 0)) W₀,
            HEq (F.pullback (SimplexCategory.const ⦋0⦌ _ 0)) G ∧ Nonempty (G ≅ H₀)) ∧
        (E'.pullback (SimplexCategory.const ⦋0⦌ _ 1) = W₁ ∧
          ∃ G : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ 1)) W₁,
            HEq (F.pullback (SimplexCategory.const ⦋0⦌ _ 1)) G ∧ Nonempty (G ≅ H₁)) by
    obtain ⟨E', F, hF, h₀, h₁⟩ := key E (V 0) (V 1) (H 0) (H 1)
    exact ⟨E', F, hF, fun i ↦ match i with
      | 0 => h₀
      | 1 => h₁⟩
  intro E
  let := E.monoidal 0
  let := E.monoidalPreadditive 0
  let := E.monoidalLinear 0
  have : ∀ X : E.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
    fun X ↦ (E.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
  have : ∀ X : E.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorRight X) :=
    fun X ↦ (E.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
  let := E.monoidal 1
  let := E.monoidalPreadditive 1
  let := E.monoidalLinear 1
  have : ∀ X : E.Cell 1 1 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
    fun X ↦ (E.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
  have : ∀ X : E.Cell 1 1 le_rfl, PreservesFiniteColimits (tensorRight X) :=
    fun X ↦ (E.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
  let := E.leftAction 0 1 (by decide : (0 : Fin 2) ≤ 1)
  let := E.rightAction 0 1 (by decide : (0 : Fin 2) ≤ 1)
  let := E.bimoduleCategory 0 1 (by decide : (0 : Fin 2) ≤ 1)
  rw [eq_edge E]
  intro W₀ W₁
  let := W₀.monoidal 0
  let := W₀.monoidalPreadditive 0
  let := W₀.monoidalLinear 0
  have : ∀ X : W₀.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
    fun X ↦ (W₀.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
  have : ∀ X : W₀.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorRight X) :=
    fun X ↦ (W₀.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
  let := W₁.monoidal 0
  let := W₁.monoidalPreadditive 0
  let := W₁.monoidalLinear 0
  have : ∀ X : W₁.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
    fun X ↦ (W₁.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
  have : ∀ X : W₁.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorRight X) :=
    fun X ↦ (W₁.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
  rw [eq_point W₀, eq_point W₁]
  intro H₀ H₁
  have hH₀ := CollageHom.isEquivalence_of_point H₀
  have hH₁ := CollageHom.isEquivalence_of_point H₁
  obtain ⟨J, _, _, hJ, eJ⟩ := exists_eq_pointMap H₀.inverse
  obtain ⟨K, _, _, hK, eK⟩ := exists_eq_pointMap H₁.inverse
  let R := edgeRestrictMap (E.hom 0 1 _) J hJ K hK
  have hR := isEquivalence_edgeRestrictMap (E.hom 0 1 _) J hJ K hK
  refine ⟨_, R.inverse, inferInstance, ⟨rfl, _, HEq.rfl, ?_⟩, ⟨rfl, _, HEq.rfl, ?_⟩⟩
  · refine ⟨eqToIso ?_ ≪≫ H₀.inverseInverse⟩
    have h₀ : ∀ G : CollageHom (point (W₀.hom 0 0 le_rfl)) (point (E.hom 0 0 le_rfl)),
        G = pointMap J hJ → ∀ hG : ∀ i j h, (G.app i j h).IsEquivalence,
          R.inverse.pullback (SimplexCategory.const ⦋0⦌ _ 0) = G.inverse := by
      rintro G rfl hG
      rfl
    exact h₀ _ eJ _
  · refine ⟨eqToIso ?_ ≪≫ H₁.inverseInverse⟩
    have h₁ : ∀ G : CollageHom (point (W₁.hom 0 0 le_rfl)) (point (E.hom 1 1 le_rfl)),
        G = pointMap K hK → ∀ hG : ∀ i j h, (G.app i j h).IsEquivalence,
          R.inverse.pullback (SimplexCategory.const ⦋0⦌ _ 1) = G.inverse := by
      rintro G rfl hG
      rfl
    exact h₁ _ eK _

end Collage

end Canon

end
