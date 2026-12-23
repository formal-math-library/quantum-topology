import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.HigherCat.BarAutomorphism
import Canon.Lemmas.HigherCat.BarGammaDuals
import Canon.Lemmas.Supplements.CobordismAction.Proofs.DeloopedEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RigidBraidedObjects
import Canon.Lemmas.Supplements.HigherCat.DiscreteComponent
import Canon.Lemmas.FurtherTheorems.NormalTangles.Delooping
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The natural numbers as a rigid braided category

The additive monoid of natural numbers is a rigid braided category with one object, and no groupoid.
Its delooping is a symmetric monoidal (∞,3)-category with duals and one object, whose
2-endomorphisms are the natural numbers again.  As this monoid has no automorphisms, the rigid
braided categories equivalent to it form a contractible space.  So they are the objects of the
delooping in the sense of `Supplements.AreObjectsOver`.

## Main results

* `Supplements.RigidBraided.naturalNumbers`
* `Supplements.exists_areObjectsOver_naturalNumbers`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherFusion CobordismLurie
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- The additive monoid of natural numbers as a rigid braided category with one object. -/
def RigidBraided.naturalNumbers : RigidBraided :=
  ⟨barSet 3 ℕ ⋙ discrete, ⟨⟨bar_isNFoldSegal ℕ, bar_kanComplex ℕ,
    fun i _ => (bar_isCompleteNFoldSegal fun _ _ h => by omega).2.2 i,
    fun i _ => SatisfiesSC.of_iso fun x => ⟨PUnit, ⟨bar_freeze_iso ℕ i x⟩⟩⟩,
    fun _ _ i _ x => isWeakEquivalence_toUnit_bar ℕ (freezeFunctor_len_self i _ x)⟩,
    FurtherTheorems.NormalTangles.hasAdjoints_bar 3 ℕ⟩

/-- The rigid braided categories that are equivalent to the natural numbers. -/
def IsNaturalNumbers : ObjectProperty RigidBraided := fun C =>
  Nonempty (C ⟶ RigidBraided.naturalNumbers)

/-- Each of them has exactly one equivalence to the natural numbers. -/
def toNaturalNumbers : CategoryOfElements.map (nerveMap IsNaturalNumbers.ι) ⋙
    firstObject RigidBraided ⟶ (Functor.const _).obj RigidBraided.naturalNumbers where
  app x := (Functor.obj x.2 0).property.some
  naturality _ _ _ := EquivalenceCategory.eq_of_discrete _
    (fun f _ => barSet.eq_id_of_isIso f) _ _

/-- A simplicial set with one simplex in each degree is a point. -/
def isTerminalOfSubsingleton {Z : SSet.{1}} (h : ∀ n, Subsingleton (Z.obj n)) (z : Z _⦋0⦌) :
    IsTerminal Z :=
  IsTerminal.ofUniqueHom (fun _ => SSet.const z) fun _ _ => by
    ext n x
    exact (h n).elim _ _

/-- A simplicial set with one simplex in each degree is contractible. -/
theorem isWeakEquivalence_toUnit_of_subsingleton {Z : SSet.{1}} (h : ∀ n, Subsingleton (Z.obj n))
    (z : Z _⦋0⦌) : IsWeakEquivalence (toUnit Z) :=
  @isWeakEquivalence_of_isIso _ _ _
    (isIso_of_isTerminal (isTerminalOfSubsingleton h z) isTerminalTensorUnit _)

section Delooping

variable (A : Type) [AddCommMonoid A]

/-- The delooping of a commutative monoid as a symmetric monoidal (∞,3)-category. -/
abbrev tripleBar : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3 :=
  liftGamma ((barGamma 3).obj (AddCommMonCat.of A))

/-- The delooping has one cell where some direction is constant. -/
theorem tripleBar.subsingleton {K : Fin 3 → SimplexCategory} {i : Fin 3} (h : K i = ⦋0⦌) (n) :
    Subsingleton ((((tripleBar A).obj (1 : ℕ)).obj (op K)).obj n) :=
  ⟨fun a b => congrArg ULift.up ((barGamma.subsingleton_obj (A := A) 1
    (congrArg SimplexCategory.len h)).elim a.down b.down)⟩

/-- The delooping is a symmetric monoidal (∞,3)-category with duals. -/
theorem tripleBar.isSymmetricMonoidalComplete (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsSymmetricMonoidalComplete (tripleBar A) ∧ HasDuals (tripleBar A) :=
  ⟨AnyUniverse.isSymmetricMonoidalComplete_liftGamma_iff.2
    (isSymmetricMonoidalComplete_barGamma A hA),
    AnyUniverse.hasDuals_liftGamma_iff.2 (hasDuals_barGamma A (by decide))⟩

end Delooping

/-- The natural numbers as a rigid braided category and as the value of a symmetric monoidal
(∞,3)-category. -/
def naturalNumbersIso : barSet 3 ℕ ⋙ discrete ≅
    ((barGamma 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ) :=
  NatIso.ofComponents (fun l => discrete.mapIso
    (Equiv.funUnique (Fin 1) (boxSubmonoid ℕ l.unop)).symm.toIso) fun _ => rfl

/-- **The natural numbers as objects of their delooping.**  The rigid braided categories equivalent
to the additive monoid of natural numbers are the objects of its delooping, over the trivial
(∞,3)-category. -/
theorem exists_areObjectsOver_naturalNumbers :
    ∃ (E D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3) (π : E ⟶ D)
      (θ : nerve IsNaturalNumbers.FullSubcategory ⟶ (E.obj (1 : ℕ)).core),
      AreObjectsOver π (nerveMap IsNaturalNumbers.ι) θ := by
  have hE := tripleBar.isSymmetricMonoidalComplete ℕ fun _ _ h => by omega
  have hD := tripleBar.isSymmetricMonoidalComplete PUnit fun _ _ _ => rfl
  let π : tripleBar ℕ ⟶ tripleBar PUnit :=
    Functor.whiskerRight ((barGamma 3).map (AddCommMonCat.ofHom 0)) _
  let θ : nerve IsNaturalNumbers.FullSubcategory ⟶ ((tripleBar ℕ).obj (1 : ℕ)).core :=
    SSet.const (ULift.up fun _ => 0)
  obtain ⟨M, a, b, ha, hb⟩ := exists_equivalence_twoEndomorphismFamilies
    (fun k => (hE.1.2 (1 : ℕ)).2.1 k.unop) (fun k => (hD.1.2 (1 : ℕ)).2.1 k.unop)
    (fun k hk => isWeakEquivalence_toUnit_of_subsingleton
      (hk.elim (tripleBar.subsingleton ℕ) (tripleBar.subsingleton ℕ)) (ULift.up fun _ => 0))
    (fun k => isWeakEquivalence_toUnit_of_subsingleton (fun _ => ⟨fun a b => congrArg ULift.up
      (Subsingleton.elim (α := Fin 1 → boxSubmonoid PUnit k.unop) a.down b.down)⟩)
        (ULift.up fun _ => 0)) (π.app (1 : ℕ))
  let t := Functor.whiskerRight toNaturalNumbers liftedDiagram ≫
    (Functor.const _).map (Functor.whiskerRight naturalNumbersIso.hom SSet.uliftFunctor.{1, 0})
  refine ⟨_, _, π, θ, hE, hD, EquivalenceCategory.isPathComponentInclusion_discrete _,
    ⟨_, θ, 𝟙 _, Category.comp_id _, EquivalenceCategory.isWeakEquivalence_discrete _
      (fun f _ => barSet.eq_id_of_isIso f) (isTerminalOfSubsingleton
        (tripleBar.subsingleton ℕ (i := 0) rfl) (ULift.up fun _ => 0)) θ,
      fun _ => Function.injective_id, fun s _ _ => ⟨s, rfl⟩⟩,
    CategoryOfElements.map θ ⋙ M, t ≫ Functor.whiskerLeft (CategoryOfElements.map θ) a,
    Functor.whiskerLeft _ b, fun x k => IsWeakEquivalence.comp ?_ (ha _ k), fun x k => hb _ k⟩
  exact SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map
    (((toNaturalNumbers.app x).2 k).comp (isWeakEquivalence_of_isIso (naturalNumbersIso.hom.app k)))

end Supplements

end
