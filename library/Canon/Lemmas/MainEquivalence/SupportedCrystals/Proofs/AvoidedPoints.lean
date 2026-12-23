import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport

/-!
# Crystals that vanish at closed points off a cut-out locus

On a prestack whose crystals are seen at points over fields, a crystal vanishes off a cut-out locus
as soon as it does so at the points over algebraically closed fields outside this locus.

## Main results

* `MainEquivalence.mem_zeroCrystals_avoiding_of_isAlgClosed`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut avoiding zeroCrystals)
open SatakeTheory.OneLabel (mem_zeroCrystals_iff)

namespace MainEquivalence

/-- A field has an algebraically closed extension. -/
theorem exists_isAlgClosed_hom {k : Type u} [Field k] {A : CommAlgCat.{u} k} (hA : IsField A) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K),
      Nonempty (A ⟶ CommAlgCat.of k K) :=
  let _ := hA.toField
  ⟨AlgebraicClosure A, inferInstance, inferInstance, inferInstance,
    ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (AlgebraicClosure A))⟩⟩

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {S : Set P.obj}

/-- **Crystals vanish off a cut-out locus** if they do so at the points over algebraically closed
fields. -/
theorem mem_zeroCrystals_avoiding_of_isAlgClosed (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (h : CutOut P S (avoiding P S)) (hP : IsSeenAtFields P)
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {a : P.obj},
      (P.p.obj a ≅ CommAlgCat.of k K) → a ∉ S → VanishesAt (sheafClass M) a) :
    M ∈ zeroCrystals P (avoiding P S) := by
  let Φ := restrictPointsι P (· ∈ S) hS
  have hff : ∀ a b, IsReduced ((ClassicalPrestack.restrictPoints P (· ∈ S) hS).p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)) := fun a b _ =>
    ⟨fun f g h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
  have hle : avoiding P S ⊆ pointsOff Φ := fun a ha b hb => ⟨fun f =>
    ha _ f hb.nontrivial b.property⟩
  have hΦ := h.isUniversallyLeftAdjointable_deRhamMap Φ (fun b _ => b.property) hff
    fun b hb _ => ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩
  have hz : ∀ a ∈ pointsOff Φ, IsField (P.p.obj a) → VanishesAt (sheafClass M) a := by
    intro a ha ha'
    obtain ⟨K, _, _, _, ⟨f⟩⟩ := exists_isAlgClosed_hom ha'
    obtain ⟨b, m, hm⟩ := P.exists_lift a f
    have e : P.p.obj b = CommAlgCat.of k K := IsHomLift.codomain_eq P.p f m
    refine (hM (eqToIso e) fun hb => (ha ⟨b, hb⟩ ?_).false m).of_hom m
    change IsField (P.p.obj b)
    rw [e]
    exact Field.toIsField K
  have h₁ := mem_zeroCrystals_pointsOff_of_fields hff hΦ hP (isZeroAtFields_iff_vanishesAt.2 hz)
  exact (mem_zeroCrystals_iff (M := hoObj M)).2 fun y hy =>
    (mem_zeroCrystals_iff (M := hoObj M)).1 h₁ y (hle hy)

end MainEquivalence
