import Canon.Lemmas.MainEquivalence.AffineMaps.ComponentDescent

/-!
# Affine maps after an equivalence

Let `S` be a set of maps of algebras that is closed under composition and contains the invertible
ones.  An equivalence followed by an affine map with base changes in `S` is such a map, too, if its
source is a left fibration over the base.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.comp_isEquivalence`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {B X X' Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {S : Set (B _⦋1⦌)}

/-- **An equivalence followed by an affine map with base changes in `S`** is such a map, if its
source is a left fibration over the base. -/
theorem IsAffineMorphismWith.comp_isEquivalence
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) {e : X ⟶ X'} (he : InfinityCat.IsEquivalence e) {f : X' ⟶ Y}
    (hfq : leftFibrations ((e ≫ f) ≫ q))
    (hf : IsAffineMorphismWith q S f) : IsAffineMorphismWith q S (e ≫ f) := by
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  obtain ⟨_, _, G, -, hG⟩ := id he
  apply isAffineMorphismWith_of_forall <;> try assumption
  intro P
  obtain ⟨T, τ, s, hτ, hs, hP⟩ : ∃ (T : SSet.{u}) (τ : T ⟶ Y) (s : T _⦋0⦌),
      leftFibrations τ ∧ IsStronglyInitial s ∧ τ.app _ s = P := by
    have hτ : leftFibrations (altSlice.forget (const P : Δ[0] ⟶ Y)) :=
      altSlice.leftFibrations_forget _
    obtain ⟨s, hs, hP⟩ : ∃ s : (altSlice (const P : Δ[0] ⟶ Y)) _⦋0⦌, IsStronglyInitial s ∧
        (altSlice.forget (const P : Δ[0] ⟶ Y)).app _ s = P :=
      ⟨_, HomInitial.isStronglyInitial_identity P, SSet.yonedaEquiv_const P⟩
    exact ⟨_, _, s, hτ, hs, hP⟩
  obtain ⟨v, -, hv, -⟩ := hf.exists_edge_pullback hcomp hinv hq hτ hs
  have hsnd : leftFibrations (pullback.snd τ f) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) τ f hτ
  obtain ⟨ht, j, -, hj⟩ := hsnd.isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    (IsPullback.of_hasPullback (pullback.snd τ f) e) he hG.symm
  have hw := hj.isStronglyInitial_app hv
  let i := pullbackLeftPullbackSndIso τ f e
  obtain ⟨a⟩ := hs.nonempty_edge ((pullback.fst τ (e ≫ f)).app _ (i.hom.app _ (j.app _ v)))
  exact ⟨T, τ, s, i.hom.app _ (j.app _ v), a, hτ, hs, hP,
    (isStronglyInitial_app_iff_of_isIso i.hom _).2 hw, hf.mem hcomp hinv hq hτ hs
      (ht.isStronglyInitial_app hw) (a.ofEq rfl (congrArg (fun g => g.app _ (j.app _ v))
        (pullbackLeftPullbackSndIso_hom_fst τ f e)))⟩

end DerivedGeometry

end
