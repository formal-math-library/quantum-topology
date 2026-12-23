import Canon.Lemmas.StatementNotions.Supercohomology.WittModPoint
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Endomorphism

/-!
# Reduced classes with coefficients in the spectrum `sW`

The superspace of degree four of the spectrum `sW` is the Witt space over `sVect`.  The classes of
degree five are the maps of superspaces to a superspace `W`, whose loops represent the classes of
degree four.  A reduced class of `BG` is a pair `(α, β)`: the anomaly `α` is a map from the point to
`W`, and `β` is a homotopy that trivialises its pullback to `BG`.  Two pairs give the same class if
a homotopy between their anomalies carries one trivialisation to the other.

## Main definitions

* `StatementNotions.Delooping.ReducedClass`: the reduced classes of `BG`.

## Main results

* `StatementNotions.Delooping.exists_equiv_anomalyFreeClass`: the supercohomology of `BG` modulo the
  point consists of the reduced classes with a trivial anomaly, naturally in the finite supergroup.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Simplicial Opposite HigherFusion FurtherProofs

namespace StatementNotions

section Pairs

variable {P : Type u₁} [Category.{v₁} P] {Q : Type u₂} [Category.{v₂} Q] (F : P ⥤ Q) (o : P)

/-- A pair `(α, β)` of an anomaly `α` and a trivialisation `β` of its image: an isomorphism with the
image of the trivial object `o`. -/
structure AnomalyPair where
  /-- The anomaly `α`. -/
  anomaly : P
  /-- The trivialisation `β`. -/
  trivialisation : F.obj anomaly ≅ F.obj o

/-- Two pairs are equivalent if an isomorphism of their anomalies carries one trivialisation to the
other. -/
instance AnomalyPair.setoid : Setoid (AnomalyPair F o) where
  r x y := ∃ a : x.anomaly ≅ y.anomaly, F.mapIso a ≪≫ y.trivialisation = x.trivialisation
  iseqv :=
    { refl := fun x => ⟨Iso.refl _, by simp⟩
      symm := fun {x y} ⟨a, h⟩ => ⟨a.symm, by rw [← h]; ext; simp⟩
      trans := fun {x y z} ⟨a, h⟩ ⟨b, h'⟩ => ⟨a ≪≫ b, by rw [← h, ← h']; ext; simp⟩ }

variable {F o}

/-- Two automorphisms of the trivial object give equivalent pairs exactly when they differ by the
image of an automorphism. -/
theorem AnomalyPair.mk_eq_mk_iff (g g' : Aut (F.obj o)) :
    (⟦⟨o, g⟩⟧ : Quotient (setoid F o)) = ⟦⟨o, g'⟩⟧ ↔ ∃ a : Aut o, g' * F.mapAut o a = g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The pairs with a trivial anomaly are given by automorphisms of the trivial object. -/
theorem AnomalyPair.exists_mk_eq (x : AnomalyPair F o) (h : Nonempty (x.anomaly ≅ o)) :
    ∃ g : Aut (F.obj o), (⟦⟨o, g⟩⟧ : Quotient (setoid F o)) = ⟦x⟧ :=
  h.elim fun a => ⟨F.mapIso a.symm ≪≫ x.trivialisation, Quotient.sound ⟨a.symm, rfl⟩⟩

end Pairs

/-- The category of the maps of superspaces from `X` to `Y`.  Its morphisms are the homotopy classes
of homotopies. -/
noncomputable abbrev MapCat (X Y : Superspace.{u}) [SSet.KanComplex Y.X] : Type u :=
  SSet.hoFunctor.obj (Superspace.mapSpace X Y)

/-- The pullback of maps and homotopies along a map of superspaces. -/
noncomputable abbrev mapCatPre {X X' : Superspace.{u}} (f : X ⟶ X') (Y : Superspace.{u})
    [SSet.KanComplex Y.X] : MapCat X' Y ⥤ MapCat X Y :=
  (SSet.hoFunctor.map (Superspace.mapSpacePre f Y)).toFunctor

theorem mapCatPre_map_map {X X' X'' Y : Superspace.{u}} [SSet.KanComplex Y.X] (f : X ⟶ X')
    (g : X' ⟶ X'') {x y : MapCat X'' Y} (a : x ⟶ y) :
    (mapCatPre (f ≫ g) Y).map a = (mapCatPre f Y).map ((mapCatPre g Y).map a) :=
  eq_of_heq (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
    (Superspace.mapSpacePre g Y) (Superspace.mapSpacePre f Y))) a)

/-- The map from `X` to `Y` that is constant at a fixed point of `Y`. -/
noncomputable def constMap {Y : Superspace.{1}} [SSet.KanComplex Y.X]
    (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ Y) (X : Superspace.{1}) :
    MapCat X Y :=
  (SSet.hoFunctor.obj.equiv _).symm (Superspace.toMapSpace (collapse X ≫ o))

/-- A superspace of degree five for the part `h` of degree four of a cohomology theory of
superspaces.  It has a trivial class, a point fixed by `Bℤ/2`, and for every superspace `X` the
elements of `h` are the homotopy classes of loops at the trivial map from `X`.  The Witt space with
its tensor product over `sVect` has one: `StatementNotions.exists_productDelooping_modPoint`. -/
structure Delooping (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) where
  /-- The superspace that represents the classes of degree five. -/
  space : Superspace.{1}
  /-- It is a Kan complex. -/
  [kan : SSet.KanComplex space.X]
  /-- The trivial class, a point fixed by `Bℤ/2`. -/
  zero : Superspace.lift.obj (classifyingSuperspace .point) ⟶ space
  /-- The classes of degree four are the loops at the trivial map. -/
  loops (X : Superspace.{0}) :
    h.obj (op X) ≃+ Additive (Aut (constMap zero (Superspace.lift.obj X)))
  /-- The identification is natural. -/
  loops_map {X Y : Superspace.{0}} (f : X ⟶ Y) (a : h.obj (op Y)) :
    loops X (h.map f.op a) =
      .ofMul ((mapCatPre (Superspace.lift.map f) space).mapAut (constMap zero _) (loops Y a).toMul)

namespace Delooping

variable {h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}} (W : Delooping h) (S : FiniteSupergroup.{0})

instance : SSet.KanComplex W.space.X := W.kan

/-- The pairs `(α, β)` of an anomaly and a trivialisation of its pullback to `BG`. -/
abbrev Pair : Type 1 :=
  AnomalyPair (mapCatPre (Superspace.lift.map (classifyingMap S.toPoint)) W.space)
    (constMap W.zero _)

/-- The reduced classes of degree four of `BG`: pairs of an anomaly and a trivialisation of its
pullback, up to homotopies of the anomalies. -/
abbrev ReducedClass : Type 1 :=
  Quotient (AnomalyPair.setoid (mapCatPre (Superspace.lift.map (classifyingMap S.toPoint)) W.space)
    (constMap W.zero _))

/-- The reduced classes `(α, β)` of degree four of `BG` whose anomaly `α` is trivial. -/
def AnomalyFreeClass : Type 1 :=
  {x : W.ReducedClass S // ∃ y : W.Pair S, ⟦y⟧ = x ∧ Nonempty (y.anomaly ≅ constMap W.zero _)}

variable {S}

/-- A class of degree four, as a reduced class with a trivial anomaly. -/
noncomputable def toReduced (a : h.obj (op (classifyingSuperspace S))) : W.ReducedClass S :=
  ⟦⟨constMap W.zero _, (W.loops _ a).toMul⟩⟧

theorem toReduced_eq_iff (a b : h.obj (op (classifyingSuperspace S))) :
    W.toReduced a = W.toReduced b ↔ ∃ w, b + h.map (classifyingMap S.toPoint).op w = a := by
  refine (AnomalyPair.mk_eq_mk_iff _ _).trans (Equiv.exists_congr
    ((W.loops _).toEquiv.trans Additive.toMul) fun w => ?_).symm
  rw [← (W.loops _).injective.eq_iff, map_add, W.loops_map]
  exact Additive.toMul.injective.eq_iff.symm

/-- The pullback of reduced classes: the anomaly stays, and its trivialisation is pulled back. -/
noncomputable def ReducedClass.pullback {R : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom R S) :
    W.ReducedClass S → W.ReducedClass R :=
  let F := mapCatPre (Superspace.lift.map (classifyingMap f)) W.space
  Quotient.map (fun x => ⟨x.anomaly, F.mapIso x.trivialisation⟩) fun x y ⟨a, h⟩ => ⟨a, by
    rw [← h, Functor.mapIso_trans]
    exact congrArg (· ≪≫ _) (Iso.ext (mapCatPre_map_map _ _ a.hom))⟩

theorem toReduced_pullback {R : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom R S)
    (a : h.obj (op (classifyingSuperspace S))) :
    W.toReduced (h.map (classifyingMap f).op a) = ReducedClass.pullback W f (W.toReduced a) :=
  congrArg (fun g => (⟦⟨_, Additive.toMul g⟩⟧ : W.ReducedClass R)) (W.loops_map _ a)

/-- **Supercohomology modulo the point consists of the reduced classes of `sW` with a trivial
anomaly**, naturally in the finite supergroup.  There are `h` and `W` as here, with the tensor
product over `sVect` as the sum of `h`, so this holds without an assumption:
`StatementNotions.exists_productDelooping_modPoint`.

The reduced classes are the pairs of Definition V.1, p. 24 of
johnson-freyd-classification-topological-orders.  The superspace of degree four of `sW` is the Witt
space over `sVect`: `h` is a functor to abelian groups whose elements are the classes of maps to a
Kan complex `K` equivalent to this space, and `W` is a superspace of degree five for it.  The
bijection carries the class `r a` of an element `a` to the trivial anomaly with the trivialisation
`a`. -/
theorem exists_equiv_anomalyFreeClass {K : Superspace.{1}} [SSet.KanComplex K.X]
    (i : h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses K)
    (hK : (witt ℂ).AreEquivalent K) :
    ∃ (r : ∀ S, h.obj (op (classifyingSuperspace S)) →+ SupercohomologyModPoint S)
      (b : ∀ S, SupercohomologyModPoint S ≃ W.AnomalyFreeClass S),
      (∀ S, Function.Surjective (r S)) ∧
      (∀ S a, (b S (r S a)).1 = W.toReduced a) ∧
      ∀ {S T : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S T) ω,
        (b S (SupercohomologyModPoint.pullback φ ω)).1 = ReducedClass.pullback W φ (b T ω).1 := by
  obtain ⟨r, hr, h0, hn⟩ := exists_surjective_modPoint h i hK
  have hw {S} (a b) : W.toReduced a = W.toReduced b ↔ r S a = r S b := by
    rw [W.toReduced_eq_iff, ← sub_eq_zero, ← map_sub]
    exact (exists_congr fun w => eq_sub_iff_add_eq').symm.trans (h0 S _).symm
  let s {S} := Function.surjInv (hr S)
  have hs {S} (ω) : r S (s ω) = ω := Function.surjInv_eq (hr S) ω
  refine ⟨r, fun S => .ofBijective (fun ω => ⟨W.toReduced (s ω), _, rfl, ⟨.refl _⟩⟩)
    ⟨fun x y hxy => ?_, fun ⟨x, y, hy, hy'⟩ => ?_⟩, hr, fun S a => (hw _ _).2 (hs _),
    fun {S T} φ ω => ?_⟩
  · rw [← hs x, ← hs y, ← hw]
    exact congrArg Subtype.val hxy
  · obtain ⟨g, hg⟩ := y.exists_mk_eq hy'
    obtain ⟨a, ha⟩ := (W.loops _).surjective (.ofMul g)
    refine ⟨r S a, Subtype.ext (((hw _ a).2 (hs _)).trans (Eq.trans ?_ (hg.trans hy)))⟩
    exact congrArg (fun g => (⟦⟨_, Additive.toMul g⟩⟧ : W.ReducedClass S)) ha
  · refine Eq.trans ((hw _ _).2 ?_) (W.toReduced_pullback φ (s ω))
    rw [hs, hn, hs]

end Delooping

end StatementNotions
