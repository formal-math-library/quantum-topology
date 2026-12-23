import Canon.Lemmas.CategoryTheory.Triangulated.SummandFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# The functor of frames on half-twisted crystals

Half-twisted crystals are a summand of the monoidal category of crystals on the gerbe of square
roots.  So a crystal that arises from the unit by fibres of endomorphisms acts on them, and this
action is left adjoint to the direct image of the inverse image along a map if it is so for crystals
on the gerbe.

## Main results

* `SatakeTheory.MainEquivalence.exists_rightAdjoint_toGerbeCrystals`: the summand.
* `SatakeTheory.MainEquivalence.exists_tensorFunctor`: **the action**.
* `SatakeTheory.MainEquivalence.exists_directImage_of_tensorLeft`: **its right adjoint**.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Triangulated DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {L : StackLine V}

section Inclusion

variable (L)

/-- Half-twisted crystals in the monoidal category of crystals on the gerbe. -/
abbrev toGerbeCrystals : HoHalfTwisted L ⥤ Crystals (squareRootGerbe L) :=
  onGerbe L ⋙ Crystals.ofStable _

/-- Half-twisted crystals are a summand of the crystals on the gerbe: the inclusion has a right
adjoint, whose values are summands. -/
theorem exists_rightAdjoint_toGerbeCrystals :
    ∃ p : Crystals (squareRootGerbe L) ⥤ HoHalfTwisted L, Nonempty (toGerbeCrystals L ⊣ p) ∧
      ∀ F, Nonempty (Retract ((toGerbeCrystals L).obj (p.obj F)) F) := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨p, ⟨adj⟩, hp⟩ := exists_rightAdjoint_of_retract (onGerbe L) fun M => by
    obtain ⟨G, r, hG, h⟩ := exists_halfTwisted_summand L M.as.as
    exact ⟨SSet.hoObj ⟨G, hG⟩, r, fun Q => (h Q.as.as.1 Q.as.as.2).1⟩
  exact ⟨_, ⟨adj.comp (Crystals.stableAdjunction _)⟩, fun F =>
    (hp ((Crystals.toStable _).obj F)).map fun r => (r.map (Crystals.ofStable _)).trans
      (.ofIso ((Crystals.ofStable _).asEquivalence.counitIso.app F))⟩

/-- Half-twisted crystals are a full triangulated subcategory of the crystals on the gerbe. -/
theorem exists_isTriangulated_toGerbeCrystals : (toGerbeCrystals L).Full ∧
    (toGerbeCrystals L).Faithful ∧
      ∃ _ : (toGerbeCrystals L).CommShift ℤ, (toGerbeCrystals L).IsTriangulated := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : ∃ _ : (onGerbe L).CommShift ℤ, (onGerbe L).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1} (preservesSmallColimits_halfTwisted_ι L)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Inclusion

variable {D E : Crystals (squareRootGerbe L)}

/-- **Tensor products** with a crystal that arises from the unit by fibres of endomorphisms act on
half-twisted crystals. -/
theorem exists_tensorFunctor {b : ℤ} (i : E ≅ (𝟙_ (Crystals (squareRootGerbe L)))⟦b⟧)
    (hD : Relation.ReflTransGen IsEndFibre E D) :
    ∃ (Q : HoHalfTwisted L ⥤ HoHalfTwisted L) (_ : Q.CommShift ℤ) (_ : Q.IsTriangulated),
      Nonempty (Q ⋙ toGerbeCrystals L ≅ toGerbeCrystals L ⋙ tensorLeft D) ∧
      (∀ N, ∃ N', Nonempty (N' ≅ N⟦b⟧) ∧ Relation.ReflTransGen IsEndFibre N' (Q.obj N)) ∧
      (∀ (Φ : ObjectProperty (HoHalfTwisted L)) [Φ.IsTriangulated] [Φ.IsClosedUnderIsomorphisms]
        (F : HoHalfTwisted L), Φ F → Φ (Q.obj F)) ∧
      ∀ s : TStructure (HoHalfTwisted L), (∃ b₂ : ℤ, ∀ F, s.ge 0 F → s.ge (-b₂) (Q.obj F)) ∧
        ∃ b₃ : ℤ, ∀ (N F : HoHalfTwisted L) (i₀ : ℤ), (∀ i ≥ i₀, ∀ u : N ⟶ F⟦i⟧, u = 0) →
          ∀ i ≥ i₀ + b₃, ∀ u : Q.obj N ⟶ F⟦i⟧, u = 0 := by
  obtain ⟨_, _, _, _⟩ := exists_isTriangulated_toGerbeCrystals L
  obtain ⟨p, ⟨adj⟩, -⟩ := exists_rightAdjoint_toGerbeCrystals L
  exact exists_comp_iso_tensorLeft adj i hD

/-- **The right adjoint of the tensor product** on half-twisted crystals is the direct image of the
inverse image along each map for which this holds on the gerbe. -/
theorem exists_directImage_of_tensorLeft {Q : HoHalfTwisted L ⥤ HoHalfTwisted L}
    (e : Q ⋙ toGerbeCrystals L ≅ toGerbeCrystals L ⋙ tensorLeft D) {P : ClassicalPrestack k}
    (q : P.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    {Γ : Crystals P ⥤ Crystals (squareRootGerbe L)} (adj : Crystals.pull q ⊣ Γ)
    (adjD : tensorLeft D ⊣ Crystals.pull q ⋙ Γ) :
    ∃ qR : Crystals P ⥤ HoHalfTwisted L, Nonempty (toGerbeCrystals L ⋙ Crystals.pull q ⊣ qR) ∧
      Nonempty (Q ⊣ (toGerbeCrystals L ⋙ Crystals.pull q) ⋙ qR) ∧
      ∀ G, Nonempty (Retract ((toGerbeCrystals L).obj (qR.obj G)) (Γ.obj G)) := by
  obtain ⟨_, _, -⟩ := exists_isTriangulated_toGerbeCrystals L
  obtain ⟨p, ⟨adj'⟩, hp⟩ := exists_rightAdjoint_toGerbeCrystals L
  exact ⟨Γ ⋙ p, ⟨adj'.comp adj⟩, ⟨(adj'.comp adjD).restrictFullyFaithful (.id _)
    (.ofFullyFaithful (toGerbeCrystals L)) (Functor.leftUnitor _ ≪≫ e.symm)
      (Functor.rightUnitor _).symm⟩, fun G => hp _⟩

end SatakeTheory.MainEquivalence

end
