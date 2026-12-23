import Canon.Lemmas.CategoryTheory.Monoidal.DualOfRetract
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The dualising object of a closed section

Let `g` be pullback of sheaves along a map, with right adjoint `g'`, and let `h` be a right adjoint
of `g'`.  Then `h` commutes with tensor products with objects that have duals.  For a section of a
map, if the direct image `K` of the structure sheaf has a dual, then so has the dualising object
`h 𝟙`: it is a direct summand of the dual of `g K`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main results

* `SatakeTheory.MainEquivalence.rightAdjointTensorIso`
* `SatakeTheory.MainEquivalence.exists_exactPairing_rightAdjoint`
* `SatakeTheory.MainEquivalence.exists_exactPairing_of_section`
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [BraidedCategory A] [BraidedCategory C] {g : A ⥤ C} [g.Monoidal] {g' : C ⥤ A} (adj : g ⊣ g')

/-- The unit is a direct summand of the pullback of its direct image. -/
def unitRetract : Retract (𝟙_ C) (g.obj (g'.obj (𝟙_ C))) where
  i := Functor.LaxMonoidal.ε g ≫ g.map (adj.homEquiv _ _ (Functor.OplaxMonoidal.η g))
  r := adj.counit.app _
  retract := by
    rw [Category.assoc, ← adj.homEquiv_counit, Equiv.symm_apply_apply]
    exact Functor.Monoidal.ε_η g

variable {h : A ⥤ C} (adj' : g' ⊣ h)

/-- The right adjoint of the direct image and tensor products with an object that has a dual. -/
noncomputable def rightAdjointTensorIso (P d : A) [ExactPairing P d] :
    tensorLeft P ⋙ h ≅ h ⋙ tensorLeft (g.obj P) :=
  let _ : ExactPairing (g.obj P) (g.obj d) := Functor.Monoidal.mapExactPairing g P d
  let _ : ExactPairing d P := BraidedCategory.exactPairing_swap P d
  let _ : ExactPairing (g.obj d) (g.obj P) := BraidedCategory.exactPairing_swap _ _
  have := adj.isIso_projectionMap d P
  let i : g' ⋙ tensorLeft d ≅ tensorLeft (g.obj d) ⋙ g' :=
    NatIso.ofComponents (fun Y => asIso (adj.projectionMap d Y)) fun f =>
      adj.projectionMap_naturality_right d f
  ((adj'.comp (tensorLeftAdjunction P d)).ofNatIsoLeft i).rightAdjointUniq
    ((tensorLeftAdjunction (g.obj P) (g.obj d)).comp adj')

include adj adj' in
/-- **Values of the right adjoint of the direct image** at objects with duals have duals if its
value at the unit has one. -/
theorem exists_exactPairing_rightAdjoint (h₁ : ∃ Q, Nonempty (ExactPairing (h.obj (𝟙_ A)) Q))
    (P d : A) [ExactPairing P d] : ∃ Q, Nonempty (ExactPairing (h.obj P) Q) := by
  obtain ⟨Q, ⟨_⟩⟩ := h₁
  let _ : ExactPairing (g.obj P) (g.obj d) := Functor.Monoidal.mapExactPairing g P d
  let i : h.obj P ≅ g.obj P ⊗ h.obj (𝟙_ A) :=
    h.mapIso (ρ_ P).symm ≪≫ (rightAdjointTensorIso adj adj' P d).app (𝟙_ A)
  exact ⟨Q ⊗ g.obj d, ⟨exactPairingCongrLeft i⟩⟩

include adj adj' in
/-- **The dualising object of a closed section has a dual.** -/
theorem exists_exactPairing_of_section [IsIdempotentComplete C] {s : C ⥤ A} (σ : s ⋙ g ≅ 𝟭 C)
    (hp : ∀ X, IsIso (adj.projectionMap X (𝟙_ C))) (d : A) [ExactPairing (g'.obj (𝟙_ C)) d] :
    ∃ Q, Nonempty (ExactPairing (h.obj (𝟙_ A)) Q) := by
  let P := g'.obj (𝟙_ C)
  let K := g.obj P
  let K' := g.obj d
  let _ : ExactPairing K K' := Functor.Monoidal.mapExactPairing g P d
  -- pullback after direct image is the tensor product with `K`
  let p : tensorRight P ≅ g ⋙ g' :=
    NatIso.ofComponents (fun X => asIso (adj.projectionMap X (𝟙_ C)) ≪≫ g'.mapIso (ρ_ (g.obj X)))
      fun {X Y} f => by
        have h := adj.projectionMap_naturality_left f (𝟙_ C)
        dsimp at h ⊢
        rw [reassoc_of% h, Category.assoc, ← g'.map_comp, ← g'.map_comp, rightUnitor_naturality]
  let i₁ : g' ⋙ g ≅ tensorRight K :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight σ.symm g') g ≪≫
      Functor.isoWhiskerLeft s (Functor.isoWhiskerRight p.symm g ≪≫
        (Functor.Monoidal.commTensorRight g P).symm) ≪≫ Functor.isoWhiskerRight σ (tensorRight K)
  let _ : ExactPairing K' K := BraidedCategory.exactPairing_swap K K'
  let j₁ : g' ⋙ h ≅ tensorRight K' :=
    ((adj'.comp adj).ofNatIsoLeft i₁).rightAdjointUniq (tensorRightAdjunction K K')
  let e : K ⊗ h.obj (𝟙_ A) ≅ K' := ((rightAdjointTensorIso adj adj' P d).app (𝟙_ A)).symm ≪≫
    h.mapIso (ρ_ P) ≪≫ j₁.app (𝟙_ C) ≪≫ λ_ K'
  exact exists_exactPairing_of_retract (((Retract.ofIso (λ_ (h.obj (𝟙_ A))).symm).trans
    ((unitRetract adj).map (tensorRight (h.obj (𝟙_ A))))).trans (Retract.ofIso e)) K

end SatakeTheory.MainEquivalence
