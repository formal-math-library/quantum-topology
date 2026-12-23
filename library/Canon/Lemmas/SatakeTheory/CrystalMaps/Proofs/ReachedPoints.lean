import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal

/-!
# Crystals on prestacks that reach points smooth locally

Let a morphism of prestacks in groupoids be fully faithful on morphisms into non-zero reduced
algebras, and let every point of the target over a reduced algebra come from the source smooth
locally.  Then crystals on the target are those on the source.

## Main results

* `SatakeTheory.isEquivalence_dmodPullback_of_reached`.
* `SatakeTheory.HasConstantFunctions.of_reached`: constant functions.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory (dmodPullback_comp_eq)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') → Nontrivial (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (y : X.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hff hG

/-- **Crystals are those on a prestack that reaches the points smooth locally.** -/
theorem isEquivalence_dmodPullback_of_reached : InfinityCat.IsEquivalence (dmodPullback G) := by
  let P : ObjectProperty X.obj := fun b => ∃ z, Nonempty (G.obj z ⟶ b)
  have hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b := fun φ ⟨z, ⟨ψ⟩⟩ => ⟨z, ⟨ψ ≫ φ⟩⟩
  let L := restrictPointsLift (P := P) (hP := hP) G fun z => ⟨z, ⟨𝟙 _⟩⟩
  have h₁ := OneLabel.isEquivalence_dmodPullback_restrictPointsι_of_isReduced hP hG
  have h₂ := isEquivalence_dmodPullback_of_clopen L (fun z z' h h' =>
      ⟨fun a b e => (hff z z' h h').1 (congrArg (·.hom) e), fun m =>
        let ⟨a, ha⟩ := (hff z z' h h').2 m.hom
        ⟨a, P.hom_ext ha⟩⟩) fun _ _ =>
    ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ =>
      let ⟨z, ⟨m⟩⟩ := b.property
      ⟨z, ⟨P.homMk m⟩⟩⟩
  rw [show G = L.comp (restrictPointsι X P hP) from rfl, dmodPullback_comp_eq]
  exact h₁.comp h₂

/-- **Functions on a prestack that reaches points smooth locally** are constant if they are so on
the target. -/
theorem HasConstantFunctions.of_reached (hX : HasConstantFunctions X.deRham) :
    HasConstantFunctions Z.deRham := by
  have : (Prestack.sheafPullback (deRhamMap G)).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_reached G hff hG)
  exact hX.of_fullyFaithful (deRhamMap G)

end SatakeTheory

end
