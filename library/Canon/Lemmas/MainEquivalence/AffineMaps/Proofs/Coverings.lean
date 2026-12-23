import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.AffineSmoothLocal
import Canon.Lemmas.MainEquivalence.AffineMaps.ComponentDescent
import Mathlib.RingTheory.Etale.Descent

/-!
# Affine maps of derived stacks are recognised on a covering

Over a field of characteristic zero a left fibration of derived stacks is affine as soon as, after
an étale covering, every point of the target lifts to a left fibration over the target along which
the base change of the map is affine.  The same holds for affine maps whose base changes have on
`π₀` a property that descends along faithfully flat maps, and for affine étale maps.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `DerivedGeometry.isAffineMorphism_of_covering`: affine maps.
* `DerivedGeometry.isAffineMorphismWith_piZeroMap_of_covering`: a property on `π₀`.
* `DerivedGeometry.isAffineMorphismWith_isEtale_of_covering`: affine étale maps.
* `DerivedGeometry.isAffineMorphismWith_of_isEtale`: an étale map of affines is one.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {V W : Over (animatedAlgebras k)} {f : V ⟶ W}

/-- **Affine maps of derived stacks are recognised on a covering** of the target. -/
theorem isAffineMorphism_of_covering (hf : leftFibrations f.left) (hV : IsDerivedStack V)
    (hW : IsDerivedStack W) (hloc : ∀ y : W.left _⦋0⦌, ∃ (y' : W.left _⦋0⦌) (e : Edge y y'),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ ∃ (T : SSet.{u + 1}) (π : T ⟶ W.left),
        leftFibrations π ∧ (∃ t : T _⦋0⦌, π.app _ t = y') ∧
          IsAffineMorphism (pullback.fst π f.left)) : IsAffineMorphism f.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW.1
  refine isAffineMorphism_of_locally (isEquivalence_toAnimated k)
    (fun p r => AffineDescent.exists_isStronglyInitial_of_etale (isEquivalence_toAnimated k) p r) hW
    f.left hf (by rwa [Over.w f]) fun y => ?_
  obtain ⟨y', e, he, T, π, hπ, ⟨t, rfl⟩, ha⟩ := hloc y
  have : Quasicategory T := quasicategory_of_leftFibrations hπ
  exact ⟨π.app _ t, e, he, (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (IsPullback.of_hasPullback π f.left).flip hπ t).1
      (isAffineMorphism_iff_forall_underObjects.1 ha t)⟩

/-- **A property on `π₀` of the base changes of a map of derived stacks** that descends along
faithfully flat maps is recognised on a covering of the target. -/
theorem isAffineMorphismWith_piZeroMap_of_covering
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} (hP : RingHom.RespectsIso P)
    (hc : RingHom.StableUnderComposition P) (hi : RingHom.ContainsIdentities P)
    (hd : RingHom.CodescendsAlong P RingHom.FaithfullyFlat) (hf : leftFibrations f.left)
    (hV : IsDerivedStack V) (hW : IsDerivedStack W)
    (hloc : ∀ y : W.left _⦋0⦌, ∃ (y' : W.left _⦋0⦌) (e : Edge y y'),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ ∃ (T : SSet.{u + 1}) (π : T ⟶ W.left),
        leftFibrations π ∧ (∃ t : T _⦋0⦌, π.app _ t = y') ∧
          IsAffineMorphismWith (π ≫ W.hom) {e | P (animatedAlgebras.piZeroMap e)}
            (pullback.fst π f.left)) :
    IsAffineMorphismWith W.hom {e | P (animatedAlgebras.piZeroMap e)} f.left := by
  refine isAffineMorphismWith_piZeroMap_of_locally hP hc hi hW.1 hf
    (isAffineMorphism_of_covering hf hV hW fun y => ?_) hd
    fun y => (hloc y).imp fun _ ⟨e, he, h⟩ => ⟨e, he.2.2, h⟩
  obtain ⟨y', e, he, T, π, hπ, ht, ha⟩ := hloc y
  exact ⟨y', e, he, T, π, hπ, ht, fun z => (ha.exists_initial z).imp fun _ h => h.1⟩

omit [CharZero k] in
/-- Affine maps with smooth base changes that are étale on `π₀` have étale base changes. -/
theorem isAffineMorphismWith_isEtale {X Y : SSet.{u + 1}} [Quasicategory X]
    {q : Y ⟶ animatedAlgebras k} (hq : leftFibrations q) {g : X ⟶ Y}
    (h₁ : IsAffineMorphismWith q {e | animatedAlgebras.IsSmooth e} g)
    (h₂ : IsAffineMorphismWith q {e | (animatedAlgebras.piZeroMap e).Etale} g) :
    IsAffineMorphismWith q {e | animatedAlgebras.IsEtale e} g := by
  have := animatedAlgebras.quasicategory k
  have h := h₁.inter Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
    (piZeroMap_δ_one (P := fun f => f.Etale) RingHom.Etale.respectsIso
      RingHom.Etale.stableUnderComposition)
    (piZeroMap_of_isInvertibleEdge (P := fun f => f.Etale) RingHom.Etale.respectsIso
      RingHom.Etale.containsIdentities) hq h₂
  exact { h with
    exists_initial := fun y => (h.exists_initial y).imp fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩ }

/-- **Affine étale maps of derived stacks are recognised on a covering** of the target. -/
theorem isAffineMorphismWith_isEtale_of_covering (hf : leftFibrations f.left)
    (hV : IsDerivedStack V) (hW : IsDerivedStack W)
    (hloc : ∀ y : W.left _⦋0⦌, ∃ (y' : W.left _⦋0⦌) (e : Edge y y'),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ ∃ (T : SSet.{u + 1}) (π : T ⟶ W.left),
        leftFibrations π ∧ (∃ t : T _⦋0⦌, π.app _ t = y') ∧
          IsAffineMorphismWith (π ≫ W.hom) {e | animatedAlgebras.IsEtale e}
            (pullback.fst π f.left)) :
    IsAffineMorphismWith W.hom {e | animatedAlgebras.IsEtale e} f.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory V.left := quasicategory_of_leftFibrations hV.1
  have h₁ := LanglandsSpectral.isAffineMorphismWith_isSmooth_of_covering f hf hV hW fun y => by
    obtain ⟨y', e, he, T, π, hπ, ht, ha⟩ := hloc y
    exact ⟨y', e, he, T, π, hπ, ht, { ha with
      exists_initial := fun z => (ha.exists_initial z).imp fun _ h =>
        ⟨h.1, animatedAlgebras.IsEtale.isSmooth h.2⟩ }⟩
  have h₂ := isAffineMorphismWith_piZeroMap_of_covering (P := fun f => f.Etale)
    RingHom.Etale.respectsIso RingHom.Etale.stableUnderComposition RingHom.Etale.containsIdentities
    RingHom.Etale.codescendsAlong_faithfullyFlat hf hV hW fun y => by
    obtain ⟨y', e, he, T, π, hπ, ht, ha⟩ := hloc y
    exact ⟨y', e, he, T, π, hπ, ht, { ha with
      exists_initial := fun z => (ha.exists_initial z).imp fun _ h => ⟨h.1, h.2.2⟩ }⟩
  exact isAffineMorphismWith_isEtale hW.1 h₁ h₂

/-- **An étale map of affines is affine with étale base changes.** -/
theorem isAffineMorphismWith_of_isEtale {X Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k}
    (hq : leftFibrations q) {g : X ⟶ Y} (hg : leftFibrations g) {y : Y _⦋0⦌}
    (hy : IsStronglyInitial y) {x : X _⦋0⦌} (hx : IsStronglyInitial x) (α : Edge y (g.app _ x))
    (hα : animatedAlgebras.IsEtale (q.app _ α.edge)) :
    IsAffineMorphismWith q {e | animatedAlgebras.IsEtale e} g := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory X := quasicategory_of_leftFibrations hg
  have h₁ := isAffineMorphismWith_of_isSmooth (isEquivalence_toAnimated k) hq hg hy hx α
    (animatedAlgebras.IsEtale.isSmooth hα)
  have h₂ := isAffineMorphismWith_piZeroMap_of_isStronglyInitial (P := fun f => f.Etale)
    RingHom.Etale.respectsIso RingHom.Etale.stableUnderComposition RingHom.Etale.containsIdentities
    hq hg (fun z => (h₁.exists_initial z).imp fun _ h => h.1)
    RingHom.Etale.isStableUnderBaseChange hy hx α hα.2
  exact isAffineMorphismWith_isEtale hq h₁ h₂

end DerivedGeometry

end
