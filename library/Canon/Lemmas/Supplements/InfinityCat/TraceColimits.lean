/-
The functor that exhibits a trace preserves colimits in each variable.
-/
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique

/-!
# The functor of a trace and colimits

The terms of the bar construction of a monoidal presentable infinity-category are products of
presentable infinity-categories.  On them the functor that exhibits the trace preserves small
colimits separately in each variable.

## Main result

* `Supplements.preservesColimitsSeparately_traceFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial Limits Opposite InfinityCat

noncomputable section

namespace Supplements

/-- The functor at an edge over the map that joins all points preserves small colimits separately in
each variable. -/
theorem exists_preservesColimitsSeparately {x z : PrLTensor.{w, u} _⦋0⦌} (f : Edge x z) {n : ℕ}
    (hf : PrLTensor.proj.{w, u}.app (op ⦋1⦌) f.edge = (NFin.fold.{u + 1} n).edge) :
    ∃ (X : Fin n → SSet.{u})
      (j : piSSet X ⟶ (CatInfty.obj ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ x)).obj),
      IsIso j ∧ PreservesColimitsSeparately.{w} (j ≫ (CatInfty.functor
        (f.map (PrLTensor.inclusion ≫ CatInftyTimes.product))).hom) := by
  obtain ⟨C, rfl⟩ := PrLTensor.exists_eq_object (n := n) (x := x) (by
    rw [← f.src_eq, δ_naturality_apply, hf]
    exact (NFin.fold n).src_eq)
  exact ⟨fun i => (C i).carrier, 𝟙 (piSSet fun i => (C i).carrier),
    ⟨𝟙 (piSSet fun i => (C i).carrier), Category.id_comp _, Category.id_comp _⟩,
    PrLTensor.preservesColimitsSeparately_functor C f hf⟩

/-- A map to a set with one point that forgets nothing joins all points. -/
theorem mk₁_eq_fold {a b : FinPtd.{u}} (g : a ⟶ b) (hb : b.card = 1) (hg : ∀ i, g i ≠ none) :
    ComposableArrows.mk₁ g = (NFin.fold.{u} a.card).edge := by
  obtain ⟨m⟩ := b
  obtain rfl : m = 1 := hb
  refine congrArg ComposableArrows.mk₁ (funext fun i => ?_)
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {S : assNerve.{u + 1} ⟶ V} {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {P : pullback r l ⟶ T}

/-- The legs of the cone of a trace preserve small colimits separately in each variable. -/
theorem exists_preservesColimitsSeparately_barLeg (hU : IsOperadMap q PrLTensor.proj U)
    {c : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ V} (hc : IsHochschildTrace q S c)
    (k : (DeltaN.{u} 1)ᵒᵖ) :
    ∃ (n : ℕ) (X : Fin n → SSet.{u}) (j : piSSet X ⟶ barValue (c ≫ U) (nerveEquiv.symm k)),
      IsIso j ∧ PreservesColimitsSeparately.{w} (j ≫ barLeg (c ≫ U) (barLegEdge k)) := by
  obtain ⟨γ, hγ, h1, h2⟩ := hc.exists_legs
  let e : Edge (X := SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))))
      (ULift.up (barInclusion.app _ (nerveEquiv.symm k))) (ULift.up barConeApex) :=
    Edge.mk (ULift.up (barLegEdge k).edge) (congrArg ULift.up (barLegEdge k).src_eq)
      (congrArg ULift.up (barLegEdge k).tgt_eq)
  let F := liftedNerveMap.{u} (Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 1)))
  obtain ⟨X, j, hj, h⟩ := exists_preservesColimitsSeparately (e.map (F ≫ c ≫ U))
    (n := (γ.obj (Join.left ((DeltaN.changeUniverse.{u + 1, u} 1).obj k))).card) (by
      refine (congrArg (fun φ => φ.app (op ⦋1⦌) ((F ≫ c).app _ e.edge)) hU.1).trans
        ((congrArg (fun φ => φ.app (op ⦋1⦌) (F.app _ e.edge)) hγ).trans ?_)
      refine Eq.trans ?_ (mk₁_eq_fold _ h1 (h2 _))
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact ⟨_, X, j, hj, h⟩

/-- **The functor that exhibits a trace preserves small colimits separately in each variable** on
each term of the bar construction. -/
theorem preservesColimitsSeparately_traceFunctor (hU : IsOperadMap q PrLTensor.proj U)
    {c : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ V} (hc : IsHochschildTrace q S c)
    (h : IsConeFunctor (c ≫ U) p r l P) (y : (NDelta.{u} 1) _⦋0⦌) :
    ∃ (n : ℕ) (X : Fin n → SSet.{u}) (j : piSSet X ⟶ (fibre (barToBase p r l) y : SSet.{u})),
      IsEquivalence j ∧ PreservesColimitsSeparately.{w} (j ≫ (fibre _ _).ι ≫ P) := by
  obtain ⟨e, he, H⟩ := h.exists_leg_of_areNaturallyEquivalent (areNaturallyEquivalent_refl _)
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨j, hj, H⟩ := H _ (barLegEdge k)
  obtain ⟨n, X, i, hi, hX⟩ := exists_preservesColimitsSeparately_barLeg hU hc k
  have := hj.1
  have : Quasicategory (piSSet X) := quasicategory_of_iso (asIso i).symm
  obtain ⟨hT, hT', G, h1, h2⟩ := id he
  have hG : IsEquivalence G := ⟨hT', hT, e, h2.symm, h1.symm⟩
  refine ⟨n, X, i ≫ j, (isEquivalence_of_isIso i).comp hj, fun m z => ?_⟩
  have key : AreNaturallyEquivalent (piSSetInsert m z ≫ (i ≫ j) ≫ (fibre _ _).ι ≫ P)
      ((piSSetInsert m z ≫ i ≫ barLeg (c ≫ U) (barLegEdge k)) ≫ G) := by
    have h3 := (H.comp_left (piSSetInsert m z ≫ i)).comp_right G
    have h4 := h1.comp_left (piSSetInsert m z ≫ i ≫ j ≫ (fibre _ _).ι ≫ P)
    simp only [Category.assoc, Category.comp_id] at h3 h4 ⊢
    exact h4.trans h3
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent key).2
    (PresentableObj.preservesSmallColimits_comp (hX m z) hG.preservesSmallColimits)

end Supplements
