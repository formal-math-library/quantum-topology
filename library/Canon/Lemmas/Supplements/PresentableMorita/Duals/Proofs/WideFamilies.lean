import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleExact
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingRestriction

/-!
# The arrows of a Morita category as algebras of the shapes `([1], [k])`

For algebras with two multiplications the simplicial infinity-category of a Morita category consists
of the composite algebras of the shapes `([1], [k])`.  The underlying objects of an arrow are its
value at the identity and those of its two corners.

## Main results

* `Supplements.PointedMorita.wideIso`
* `Supplements.PointedMorita.isInvertibleEdge_underlyingObjects_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping ComparisonTheorems.CompositeAlgebra

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

/-- The shapes of the last two of three directions are `([1], [k])`. -/
theorem lastShape_two : lastShape 2 = lastShape 1 ⋙ wideShape 1 := by
  refine Functor.pi_ext _ _ fun i => (Functor.pi'_eval _ _).trans ?_
  fin_cases i
  · rfl
  · rfl

section Letters

/-- The letter of the shape `([1], [1])` that is `f` in the first direction and the identity in the
second. -/
def crossLetter (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) : DeltaN.corolla.{u} 2 ⟶
    DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋1⦌) :=
  fun i => Fin.cases (motive := fun i =>
    (⦋1⦌ : SimplexCategory) ⟶ (lastShape 1 ⋙ wideShape 1).obj ⦋1⦌ i) f (fun k =>
      Fin.cases (motive := fun k : Fin 1 => (⦋1⦌ : SimplexCategory) ⟶ (lastShape 1).obj ⦋1⦌ k)
        (𝟙 ⦋1⦌) (fun k => k.elim0) k) i

/-- The letters over neither end of the second direction. -/
theorem exists_eq_crossLetter {c : DeltaN.corolla.{u} 2 ⟶
    DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋1⦌)}
    (hc : ∀ (i : Fin 2) (c' : DeltaN.corolla.{u} 2 ⟶
      DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋0⦌)),
        c' ≫ (DeltaN.lift.{u} 2).map
          ((lastShape 1 ⋙ wideShape 1).map (SimplexCategory.δ i)) ≠ c) :
    ∃ f, c = crossLetter.{u} f := by
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ := c 1
  obtain ⟨v, hv⟩ | hv := hom_interval_cases g
  · refine (hc (Fin.rev v) (fun i => Fin.cases (motive := fun i =>
      (⦋1⦌ : SimplexCategory) ⟶ (lastShape 1 ⋙ wideShape 1).obj ⦋0⦌ i) (c 0) (fun k =>
        Fin.cases (motive := fun k : Fin 1 => (⦋1⦌ : SimplexCategory) ⟶ (lastShape 1).obj ⦋0⦌ k)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (fun k => k.elim0) k) i) (funext fun i => ?_)).elim
    refine Fin.cases (Category.comp_id (c 0)) (Fin.cases ?_ fun k => k.elim0) i
    refine Eq.trans ?_ hv.symm
    ext x : 3
    fin_cases v <;> rfl
  · exact ⟨c 0, funext (Fin.cases rfl (Fin.cases hv fun k => k.elim0))⟩

/-- These letters are over neither end. -/
theorem comp_ne_crossLetter (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) (i : Fin 2)
    (c' : DeltaN.corolla.{u} 2 ⟶ DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋0⦌)) :
    c' ≫ (DeltaN.lift.{u} 2).map ((lastShape 1 ⋙ wideShape 1).map (SimplexCategory.δ i)) ≠
      crossLetter.{u} f := by
  intro h
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := c' 1
  have h₁ : g ≫ SimplexCategory.δ i = 𝟙 ⦋1⦌ := congrFun h 1
  have h₂ : g.toOrderHom 0 = g.toOrderHom 1 := Subsingleton.elim (α := Fin 1) _ _
  have h₃ (x : Fin 2) : (SimplexCategory.δ i).toOrderHom (g.toOrderHom x) = x :=
    congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => f.toOrderHom x) h₁
  exact absurd ((h₃ 0).symm.trans ((congrArg _ h₂).trans (h₃ 1))) (by decide)

/-- The identity of the shape, as an object over the identity of the interval. -/
theorem middleOver_identityLetter : (middleOver.{u} ((lastShape 1).obj ⦋1⦌)).app (op ⦋0⦌)
    identityLetter = (corollaVertex (crossLetter.{u} (𝟙 ⦋1⦌))).1 := by
  refine ComposableArrows.ext₀ (congrArg op (DeltaN.over_ext (fun i => ?_) fun i => ?_))
  · exact Fin.cases rfl (Fin.cases rfl fun k => k.elim0) i
  · exact Fin.cases HEq.rfl (Fin.cases HEq.rfl fun k => k.elim0) i

/-- The letters that are constant in the first direction come from the collapse of the interval. -/
theorem overMap_crossLetter (v : Fin 2) :
    (overMap.{u} ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌))).app (op ⦋0⦌)
      ((overMap.{u} ((collapseShape 1).app ((lastShape 1).obj ⦋1⦌))).app (op ⦋0⦌)
        (corollaVertex (crossLetter.{u} (𝟙 ⦋1⦌))).1) =
          (corollaVertex (crossLetter.{u} (SimplexCategory.const ⦋1⦌ ⦋1⦌ v))).1 := by
  refine ComposableArrows.ext₀ (congrArg op (congrArg Over.mk (funext fun i => ?_)))
  exact Fin.cases rfl (Fin.cases rfl fun k => k.elim0) i

end Letters

section Values

/-- A map of bimodules is invertible on underlying objects exactly when its values at the crossing
letters are. -/
theorem isInvertibleEdge_underlyingObjects_iff {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaMonoidal n p)
    (e : (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) _⦋1⦌) :
    (∏ᶜ fun _ : CrossingLetter.{u} n => (deltaUnderlying n p : SSet.{u})).IsInvertibleEdge
      ((underlyingObjects p).app _ e) ↔ ∀ c : CrossingLetter.{u} n, C.IsInvertibleEdge
        ((valueAtObject p (DeltaAlg.IsComposite p) (corollaVertex c.1).1).app _ e) := by
  have := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory C := SSet.quasicategory_of_innerFibration p
  have : SSet.Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  refine ⟨fun h c => ?_, fun h => (isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_underlyingObjects hp fun c => h c)⟩
  have h₁ : underlyingObjects p ≫ Pi.π _ c = compositeValue p _ (corollaVertex c.1).1 :=
    Pi.lift_π _ _
  have h₂ := LocalizationExistence.isInvertibleEdge_app
    (Pi.π (fun _ : CrossingLetter.{u} n => (deltaUnderlying n p : SSet.{u})) c ≫
      (deltaUnderlying n p).ι) h
  exact (congrArg (fun x : (deltaUnderlying n p : SSet.{u}) _⦋1⦌ => C.IsInvertibleEdge x.1)
    (congrArg (fun φ => φ.app _ e) h₁)).mp h₂

/-- Equal shapes have the same algebras. -/
def shapeIso {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] {A : 𝒜 ⥤ ℬ} {B : ℬ ⥤ 𝒞}
    {S : 𝒜 ⥤ 𝒞} (hS : S = A ⋙ B) (R : 𝒞ᵒᵖ ⥤ SSet.{u}) : S.op ⋙ R ≅ A.op ⋙ B.op ⋙ R :=
  eqToIso (congrArg (fun S : 𝒜 ⥤ 𝒞 => S.op ⋙ R) hS)

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 2} (hP : PredStable p (DeltaAlg.IsComposite p))

/-- The value of an algebra with collapsed ends. -/
theorem toEnd_ofEnd_valueAtObject (v : Fin 2) : (restrictToEnd hP v ≫ ofEnd hP).app (op ⦋1⦌) ≫
    valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ identityLetter) =
      valueAtObject p (DeltaAlg.IsComposite p) (corollaVertex (crossLetter.{u}
        (SimplexCategory.const ⦋1⦌ ⦋1⦌ v))).1 := by
  have h₁ : restrAlg hP ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌)) ≫
      restrAlg hP ((collapseShape 1).app ((lastShape 1).obj ⦋1⦌)) ≫
        valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ identityLetter) =
          valueAtObject p (DeltaAlg.IsComposite p) (corollaVertex (crossLetter.{u}
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ v))).1 := by
    rw [restrAlg_valueAtObject, restrAlg_valueAtObject, middleOver_identityLetter,
      overMap_crossLetter]
  exact (Category.assoc _ _ _).trans h₁

/-- The crossing letters are the identity and its two corners. -/
theorem isInvertibleEdge_wide_iff (e : (wideFamily hP _⦋1⦌) _⦋1⦌) :
    (∀ c : DeltaN.corolla.{u} 2 ⟶ DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋1⦌),
      (∀ (i : Fin 2) (c' : DeltaN.corolla.{u} 2 ⟶
        DeltaN.of.{u} ((lastShape 1 ⋙ wideShape 1).obj ⦋0⦌)),
          c' ≫ (DeltaN.lift.{u} 2).map
            ((lastShape 1 ⋙ wideShape 1).map (SimplexCategory.δ i)) ≠ c) →
        C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
          (corollaVertex c).1).app _ e)) ↔
    C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
      ((middleOver.{u} _).app _ identityLetter)).app _ e) ∧
      ∀ v, C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
        ((middleOver.{u} _).app _ identityLetter)).app _
          (((restrictToEnd hP v ≫ ofEnd hP).app _).app _ e)) := by
  have key (v : Fin 2) : (valueAtObject p (DeltaAlg.IsComposite p)
      ((middleOver.{u} _).app _ identityLetter)).app _
        (((restrictToEnd hP v ≫ ofEnd hP).app (op ⦋1⦌)).app _ e) =
          (valueAtObject p (DeltaAlg.IsComposite p) (corollaVertex (crossLetter.{u}
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ v))).1).app _ e :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e) (toEnd_ofEnd_valueAtObject hP v)
  refine ⟨fun h => ⟨?_, fun v => ?_⟩, fun h c hc => ?_⟩
  · rw [middleOver_identityLetter]
    exact h _ (comp_ne_crossLetter _)
  · exact (congrArg C.IsInvertibleEdge (key v)).mpr (h _ (comp_ne_crossLetter _))
  · obtain ⟨f, rfl⟩ := exists_eq_crossLetter hc
    obtain ⟨v, rfl⟩ | rfl := hom_interval_cases f
    · exact (congrArg C.IsInvertibleEdge (key v)).mp (h.2 v)
    · rw [← middleOver_identityLetter]
      exact h.1

/-- The crossing letters of equal shapes. -/
theorem isInvertibleEdge_crossing_iff {S : SimplexCategory ⥤ (Fin 2 → SimplexCategory)}
    (hS : S = lastShape 1 ⋙ wideShape 1)
    (e : (predAlg p (DeltaAlg.IsComposite p) (S.obj ⦋1⦌) : SSet.{u}) _⦋1⦌)
    {e' : (wideFamily hP _⦋1⦌) _⦋1⦌} (he : e' = ((shapeIso hS (restrAlgFunctor hP)).hom.app
      (op ⦋1⦌)).app (op ⦋1⦌) e) :
    (∀ c : DeltaN.corolla.{u} 2 ⟶ DeltaN.of.{u} (S.obj ⦋1⦌),
      (∀ (i : Fin 2) (c' : DeltaN.corolla.{u} 2 ⟶ DeltaN.of.{u} (S.obj ⦋0⦌)),
        c' ≫ (DeltaN.lift.{u} 2).map (S.map (SimplexCategory.δ i)) ≠ c) →
          C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
            (corollaVertex c).1).app _ e)) ↔
    C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
      ((middleOver.{u} _).app _ identityLetter)).app _ e') ∧
      ∀ v, C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
        ((middleOver.{u} _).app _ identityLetter)).app _
          (((restrictToEnd hP v ≫ ofEnd hP).app _).app _ e')) := by
  subst hS
  obtain rfl : e' = e := he
  exact isInvertibleEdge_wide_iff hP e'

end Values

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w 2)
  (h : IsPointing q w) (hn : 1 ≤ 2)

/-- The arrows of a Morita category of algebras with two multiplications, as composite algebras of
the shapes `([1], [k])`. -/
def wideIso : lastFamily (P.plain.obj (1 : ℕ)) ≅ wideFamily ((exists_predStable_deltaPower
    h.isSymmetricMonoidal hn h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) :=
  P.familyIso h hn ≪≫ shapeIso lastShape_two _

/-- **The underlying objects** of an arrow are its value at the identity and those of its two
corners. -/
theorem isInvertibleEdge_underlyingObjects_iff
    (e : (lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌) _⦋1⦌) :
    (∏ᶜ fun _ : CrossingLetter.{u} 2 => (deltaUnderlying 2 (deltaPower.proj q 2 (1 : ℕ)) :
      SSet.{u})).IsInvertibleEdge ((P.underlyingObjects h hn).app _ e) ↔
    (deltaPower q 2 (1 : ℕ) : SSet.{u}).IsInvertibleEdge ((valueAtObject
      (deltaPower.proj q 2 (1 : ℕ)) (DeltaAlg.IsComposite _)
        ((middleOver.{u} _).app _ identityLetter)).app _ (((P.wideIso h hn).hom.app _).app _ e)) ∧
      ∀ v, (deltaPower q 2 (1 : ℕ) : SSet.{u}).IsInvertibleEdge ((valueAtObject
        (deltaPower.proj q 2 (1 : ℕ)) (DeltaAlg.IsComposite _)
          ((middleOver.{u} _).app _ identityLetter)).app _
          (((restrictToEnd _ v ≫ ofEnd _).app _).app _
            (((P.wideIso h hn).hom.app _).app _ e))) := by
  have hp := (hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts 2).1
  refine (Supplements.isInvertibleEdge_underlyingObjects_iff hp
    (((P.familyIso h hn).hom.app (op ⦋1⦌)).app _ e)).trans (Iff.trans ?_
      (isInvertibleEdge_crossing_iff _ lastShape_two
        (((P.familyIso h hn).hom.app (op ⦋1⦌)).app _ e) rfl))
  exact ⟨fun H c hc => H ⟨c, hc⟩, fun H c => H c.1 c.2⟩

end PointedMorita

end Supplements

end
