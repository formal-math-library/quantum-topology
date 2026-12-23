import Canon.Bordism.Basic
import Canon.Kirby.Surgery
import Canon.Knot.Standard
import Canon.Knot.SurgerySignature
import Canon.Lyubashenko.SphereLink
import Canon.Manifold.OrientedHomeomorphic
import Canon.TensorCat.CoendAntipode
import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.CoendTwist
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.ThreeModular
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Lyubashenko's surgery invariant

The invariant of closed oriented 3-manifolds of a 3-modular category, and of a factorizable finite
ribbon category, computed on a surgery link with an integral of the coend inserted on every
component.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory MonoidalCategory

universe v v₁ u₁

namespace Lyubashenko

/-- **Lyubashenko's surgery invariant.** Every closed connected oriented 3-manifold comes from
surgery on a framed link `L` of `S³`. Let `C` be a ribbon category with the coend `F`.

* Let `C` be 3-modular, with the constant `λ` and a two-sided integral `σ` of `F` over `μ`. Then
  every framed link `L` has exactly one number `τ(L, σ)`, and `λ^(-s(L)) τ(L, σ)` is an invariant
  of the oriented manifold that surgery on `L` gives.
* Let `C` be finite over an algebraically closed field, with simple unit. Then `F` exists and is a
  Hopf algebra in `C`. If its Hopf pairing is non-degenerate, `F` has a two-sided integral `Λ ≠ 0`,
  unique up to a scalar; the values `δ₊`, `δ₋` at the unknots with framings `±1` are not zero; every
  framed link `L` has exactly one number `τ(L, Λ)`, the same whatever the orientations of its
  components; and `δ₊^(-n₊) δ₋^(-n₋) τ(L, Λ)` is an invariant of the oriented manifold. For
  `δ₊ δ₋ = 1`, which a rescaling of `Λ` achieves, it is `δ₊^(-s(L)) τ(L, Λ)`.

Catalogue: qt-thm-w-lyubashenko-s-surgery-invariant-of-closed-3-mani
First proved or stated (we believe): Lyubashenko (1995), Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity.
See more: lyubashenko-invariants-mcg p.55
Convention: the claim for 3-modular categories is that of p. 55, the one for finite categories the text's; `X∨` is `ᘁX`, evaluated by `X ⊗ X∨ ⟶ 𝟙`; manifolds are smooth (each topological one can be), homeomorphisms need only preserve orientation; objects in `Type (v + 1)`, the rest in `Type v`, no loss. -/
theorem surgery_invariant {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ M : BordismB.ClosedOrientedManifold 3,
        ConnectedSpace M.carrier ∧ Kirby.IsSurgery L M.carrier M.orientation) ∧
    (∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M.carrier M.orientation) ∧
    (∀ {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D] (ι : C ⥤ D) [ι.Monoidal]
      (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : ι.obj F ⊗ ι.obj F ⟶ 𝟙_ D) (f : D)
      (π : ι.obj F ⟶ f) (μ : 𝟙_ D ⟶ f) (l : kˣ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
      (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (σ : 𝟙_ C ⟶ F),
      TensorCat.IsThreeModular k ι θ (ι.obj F) (fun X => ι.map (i X)) w π μ l →
      TensorCat.IsDualCoendMul (𝟭 C) hF m → TensorCat.IsCoendCounit (𝟭 C) F i ε →
      TensorCat.IsTwoSidedIntegral m ε σ → Functor.LaxMonoidal.ε ι ≫ ι.map σ ≫ π = μ →
      ∃ Z : BordismB.ClosedOrientedManifold 3 → k,
        (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
          M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
        ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          ∃ τ : k, (∀ t : k, IsSphereLinkValue k hθ hF σ L t ↔ t = τ) ∧
            ∀ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation →
              Z M = (l : k) ^ (-L.surgerySignature) * τ) ∧
    (IsAlgClosed k → TensorCat.IsFiniteTensorCategory k C → Simple (𝟙_ C) →
      (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C),
        TensorCat.IsLeftCoendPairing F i w) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C)
        (hF : TensorCat.IsDualCoend (𝟭 C) F i),
        TensorCat.IsLeftCoendPairing F i w →
        ∃ (m : F ⊗ F ⟶ F) (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (ε : F ⟶ 𝟙_ C)
          (γ θF θF' : F ⟶ F),
          TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsCoendAntipode (𝟭 C) hm γ ∧
          (∃ _ : HopfObj F, MonObj.mul = m ∧ ComonObj.counit = ε ∧ HopfObj.antipode = γ ∧
            TensorCat.IsCoendComul (𝟭 C) F i ComonObj.comul) ∧
          TensorCat.IsCoendTwist θ hF θF ∧ TensorCat.IsCoendTwist θ.symm hF θF' ∧
          (TensorCat.IsNondegeneratePairing w →
            (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
            (∀ Λ Λ' : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
              TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
            ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
              ∃ dp dm : k, Λ ≫ θF ≫ ε = dp • 𝟙 (𝟙_ C) ∧ Λ ≫ θF' ≫ ε = dm • 𝟙 (𝟙_ C) ∧
                IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ dp ∧
                IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ dm ∧
                dp ≠ 0 ∧ dm ≠ 0 ∧ (∃ c : k, c ≠ 0 ∧ c * dp * (c * dm) = 1) ∧
                ∃ Z : BordismB.ClosedOrientedManifold 3 → k,
                  (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
                    M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
                  ∀ (n : ℕ)
                    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
                    ∃ τ : k, (∀ t : k, IsSphereLinkValue k hθ hF Λ L t ↔ t = τ) ∧
                      (∀ (flips : Fin n → Bool) (t : k),
                        IsSphereLinkValue k hθ hF Λ ⟨L.toLink.reorient flips, L.framing⟩ t ↔
                          t = τ) ∧
                      ∀ M : BordismB.ClosedOrientedManifold 3,
                        Kirby.IsSurgery L M.carrier M.orientation →
                        Z M = (dp ^ ((L.toLink.linkingMatrix L.framing).map
                            (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
                          (dm ^ ((L.toLink.linkingMatrix L.framing).map
                            (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * τ ∧
                        (dp * dm = 1 → Z M = dp ^ (-L.surgerySignature) * τ))) := by
  sorry

end Lyubashenko
