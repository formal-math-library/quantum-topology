import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitFibres

/-!
# Objects of families

All families of objects of `R` over a map `m : K ⟶ C` form a simplicial set `S` with values
`K ⊗ S ⟶ R`, which is determined up to equivalence.

See more: Lurie, *Higher topos theory*, Sections 3.1.2 and 3.2.2.

## Main definitions and results

* `SatakeTheory.IsFamilyObject`: `S` consists of all families.
* `SatakeTheory.isFamilyObject_const`: families over a constant map are maps to a fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

/-- `S` with the values `ev` consists of all families of objects over `m`. -/
structure IsFamilyObject {R C K S : SSet.{u}} (r : R ⟶ C) (m : K ⟶ C) (ev : K ⊗ S ⟶ R) :
    Prop where
  /-- The values lie over `m`. -/
  comp : ev ≫ r = fst _ _ ≫ m
  /-- Families are given by maps. -/
  exists_map {L : SSet.{u}} (H : K ⊗ L ⟶ R) (hH : H ≫ r = fst _ _ ≫ m) :
    ∃ f : L ⟶ S, K ◁ f ≫ ev = H
  /-- Maps with equivalent values are equivalent. -/
  equivalent {L : SSet.{u}} {f g : L ⟶ S} (h : AreNaturallyEquivalentOver r (K ◁ f ≫ ev)
    (K ◁ g ≫ ev)) : AreNaturallyEquivalent f g

variable {R C K S : SSet.{u}} {r : R ⟶ C} {m : K ⟶ C} {ev : K ⊗ S ⟶ R}

/-- Families form an object when they are given by unique maps and an arrow with invertible values
is invertible. -/
theorem IsFamilyObject.of_edges (hm : ev ≫ r = fst _ _ ≫ m)
    (h : ∀ {L : SSet.{u}} (H : K ⊗ L ⟶ R), H ≫ r = fst _ _ ≫ m → ∃ f : L ⟶ S, K ◁ f ≫ ev = H)
    (hext : ∀ {L : SSet.{u}} {f g : L ⟶ S}, K ◁ f ≫ ev = K ◁ g ≫ ev → f = g)
    (he : ∀ {x y : S _⦋0⦌} (e : Edge x y),
      (∀ k, IsInvertibleEdge (Edge.mk' (ev.app _ (K.σ 0 k, e.edge)))) → IsInvertibleEdge e) :
    IsFamilyObject r m ev where
  comp := hm
  exists_map := h
  equivalent {L f g} hfg := by
    obtain ⟨H, h₀, h₁, hH, hh⟩ := hfg.exists_invertibleTransformation
    obtain ⟨φ, hφ⟩ := h ((α_ K L Δ[1]).inv ≫ H) (by
      rw [Category.assoc, hH, Category.assoc, hm]
      simp)
    have hι (i : (Δ[1] : SSet.{u}) _⦋0⦌) : K ◁ lift (𝟙 L) (SSet.const i) ≫ (α_ K L Δ[1]).inv =
        lift (𝟙 (K ⊗ L)) (SSet.const i) := by
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp
    refine ⟨φ, hext ?_, hext ?_, fun l => he _ fun k => ?_⟩
    · rw [whiskerLeft_comp, Category.assoc, hφ, ← h₀, ← Category.assoc]
      exact congrArg (· ≫ H) (hι _)
    · rw [whiskerLeft_comp, Category.assoc, hφ, ← h₁, ← Category.assoc]
      exact congrArg (· ≫ H) (hι _)
    · refine isInvertibleEdge_of_edge_eq ?_ (hh (k, l))
      let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
      let z : (K ⊗ (L ⊗ Δ[1]) : SSet.{u}) _⦋1⦌ :=
        ((SSet.const k : Δ[1] ⟶ K).app _ i, ((SSet.const l : Δ[1] ⟶ L).app _ i, i))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) z).symm.trans ?_
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => ev.app _ (K.map θ.op k, _)) (Subsingleton.elim _ _)

/-- **Families over a constant map** are maps to a fibre. -/
theorem isFamilyObject_const [Quasicategory C] [InnerFibration r] (c : C _⦋0⦌) :
    IsFamilyObject r (SSet.const c : K ⟶ C)
      ((ihom.ev K).app (fibre r c : SSet.{u}) ≫ (fibre r c).ι) := by
  have := quasicategory_fibre r c
  refine .of_edges ?_ (fun {L} H hH => ?_) (fun {L f g} h => ?_) fun e he => ?_
  · rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · refine ⟨MonoidalClosed.curry (Subcomplex.lift H (range_le_fibre _ _ _ (hH.trans ?_))), ?_⟩
    · rw [comp_const]
    · rw [← Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        Subcomplex.lift_ι]
  · refine MonoidalClosed.uncurry_injective ((cancel_mono (fibre r c).ι).1 ?_)
    rwa [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, Category.assoc, Category.assoc]
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components e fun k => ?_)
    have := quasicategory_of_innerFibration r
    have h : IsCoCartesianEdge r (e.map (evalAt _ k)).edge.1 :=
      cast (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge r
        (((ihom.ev K).app (fibre r c : SSet.{u})).app _ (K.map θ.op k, e.edge)).1)
          (Subsingleton.elim _ _)) (isCoCartesianEdge_of_isInvertibleEdge (p := r) ‹_› _
            ((isInvertibleEdge_iff_edge _).1 (he k)))
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (e.map (evalAt _ k)) h
    exact ⟨I.ofEq rfl⟩

end SatakeTheory
