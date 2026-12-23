import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints

/-!
# Crystals on the points with a property that holds smooth locally

A property of the points of a prestack in groupoids holds smooth locally when every point has it
after smooth maps of algebras that cover the spectrum.  Crystals on the prestack are then those on
the points with the property.

## Main definitions and results

* `SatakeTheory.OneLabel.HoldsSmoothLocally`: the condition, with `HoldsSmoothLocally.forall` for
  finitely many properties.
* `SatakeTheory.OneLabel.isEquivalence_dmodPullback_restrictPointsι`: the crystals.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory.OneLabel

section Local

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- Every point has the property after smooth maps of algebras that cover the spectrum. -/
def HoldsSmoothLocally (P : ObjectProperty X.obj) : Prop :=
  ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (y : X.obj) (m : x ⟶ y), P y ∧
    (X.p.map m).hom.toRingHom.Smooth ∧
    p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)

/-- Points have images along smooth maps of algebras. -/
theorem exists_smooth_map (x : X.obj) {S : CommAlgCat.{u} k} (f : X.p.obj x ⟶ S)
    (hf : f.hom.toRingHom.Smooth) (q : PrimeSpectrum S) :
    ∃ (y : X.obj) (m : x ⟶ y) (e : S = X.p.obj y), X.p.map m = f ≫ eqToHom e ∧
      (X.p.map m).hom.toRingHom.Smooth ∧ PrimeSpectrum.comap f.hom.toRingHom q ∈
        Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  obtain ⟨y, m, hm⟩ := X.exists_lift x f
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ m hm
  obtain rfl : f = X.p.map m := by
    rw [@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ f m hm]
    simp
  exact ⟨y, m, rfl, (Category.comp_id _).symm, hf, q, rfl⟩

theorem HoldsSmoothLocally.inf {P Q : ObjectProperty X.obj} (h : HoldsSmoothLocally P)
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) (h' : HoldsSmoothLocally Q) :
    HoldsSmoothLocally (P ⊓ Q) := fun x p => by
  obtain ⟨y, m, hy, hm, q, rfl⟩ := h x p
  obtain ⟨z, n, hz, hn, r, rfl⟩ := h' y q
  refine ⟨z, m ≫ n, ⟨hP n hy, hz⟩, ?_, r, ?_⟩
  · rw [X.p.map_comp]
    exact hm.comp hn
  · rw [X.p.map_comp]
    rfl

/-- **Finitely many properties that hold smooth locally do so together.** -/
theorem HoldsSmoothLocally.forall {I : Type*} [Finite I] {P : I → ObjectProperty X.obj}
    (h : ∀ i, HoldsSmoothLocally (P i)) (hP : ∀ i {a b : X.obj}, (a ⟶ b) → P i a → P i b) :
    HoldsSmoothLocally fun x => ∀ i, P i x := by
  have := Fintype.ofFinite I
  suffices H : ∀ s : Finset I, HoldsSmoothLocally fun x => ∀ i ∈ s, P i x by
    intro x p
    obtain ⟨y, m, hy, hm⟩ := H Finset.univ x p
    exact ⟨y, m, fun i => hy i (Finset.mem_univ i), hm⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine fun x p => ⟨x, 𝟙 x, fun i hi => (Finset.notMem_empty i hi).elim, ?_, p, ?_⟩
    · rw [X.p.map_id]
      exact RingHom.Smooth.id _
    · rw [X.p.map_id]
      rfl
  | insert a s _ ih =>
    intro x p
    obtain ⟨y, m, hy, hm⟩ := (h a).inf (hP a) ih x p
    exact ⟨y, m, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ hy.1) (hy.2 i), hm⟩

end Local

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {P : ObjectProperty X.obj}

/-- Crystals are those on the points with a property that the points over reduced algebras have
smooth locally. -/
theorem isEquivalence_dmodPullback_restrictPointsι_of_isReduced
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b)
    (h : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (y : X.obj) (m : x ⟶ y), P y ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) :
    InfinityCat.IsEquivalence (dmodPullback (restrictPointsι X P hP)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP))
  have : Mono di := mono_dgPointsMap_restrictPointsι P hP
  have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _
      (X.reachedPoints (fun a : {a : X.obj // P a} => a.1)) :=
    (range_dgPointsMap_restrictPointsι P hP).trans
      (congrArg _ (Set.ext fun y => ⟨fun hy => ⟨⟨_, hy⟩, ⟨𝟙 _⟩⟩, fun ⟨a, ⟨f⟩⟩ => hP f a.2⟩))
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 rfl (dgPointsMap_comp_baseAt _).symm
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 ?_
  rw [show Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP)) =
    (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact (X.descends_reachedPoints (fun a : {a : X.obj // P a} => a.1) fun x hx p => by
    obtain ⟨y, m, hy, hm⟩ := h x hx p
    exact ⟨⟨y, hy⟩, y, m, ⟨𝟙 y⟩, hm⟩).comp (MarkedPair.descends_of_isIso hq.1 _)

/-- **Crystals are those on the points with a property that holds smooth locally.** -/
theorem isEquivalence_dmodPullback_restrictPointsι
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) (h : HoldsSmoothLocally P) :
    InfinityCat.IsEquivalence (dmodPullback (restrictPointsι X P hP)) :=
  isEquivalence_dmodPullback_restrictPointsι_of_isReduced hP fun x _ => h x

end SatakeTheory.OneLabel

end
