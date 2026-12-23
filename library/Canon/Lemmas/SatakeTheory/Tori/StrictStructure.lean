import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.IntoSource

/-!
# Maps of families that keep a structure strictly

Let a family have a further structure over a second base, as scalars, which together with the first
base forms an isofibration.  A map of families that keeps the structure up to natural equivalence
is naturally equivalent to one that keeps it strictly.

See more: Lurie, *Higher topos theory*, Corollary 2.4.6.5.

## Main results

* `SatakeTheory.Tori.exists_strict_structure`: the strict map.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral LanglandsTheory

namespace SatakeTheory.Tori

/-- Maps into a fibre product with the same second component are naturally equivalent over it as
soon as their first components are over the base. -/
theorem areNaturallyEquivalentOver_of_fst {A B T Z : SSet.{u}} {p : A ⟶ T} [InnerFibration p]
    {m : B ⟶ T} {f g : Z ⟶ pullback p m}
    (h : AreNaturallyEquivalentOver p (f ≫ pullback.fst p m) (g ≫ pullback.fst p m))
    (hs : f ≫ pullback.snd p m = g ≫ pullback.snd p m) :
    AreNaturallyEquivalentOver (pullback.snd p m) f g := by
  have : InnerFibration (pullback.snd p m) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  obtain ⟨t, t₀, t₁, tq, ht⟩ := h.exists_invertibleTransformation
  let v : Z ⊗ Δ[1] ⟶ pullback p m := pullback.lift t (fst Z Δ[1] ≫ f ≫ pullback.snd p m)
    (by rw [tq, Category.assoc, Category.assoc, Category.assoc, pullback.condition])
  refine areNaturallyEquivalentOver_of_transformation v (pullback.hom_ext ?_ ?_)
    (pullback.hom_ext ?_ ?_) (pullback.lift_snd _ _ _) fun x => ?_
  · rw [Category.assoc, pullback.lift_fst, t₀]
  · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, pullback.lift_fst, t₁]
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, hs]
  · refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback p m) _
      (isInvertibleEdge_of_edge_eq ?_ (ht x)) (s := (f ≫ pullback.snd p m).app _ x) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_fst]
      rfl
    · change (pullback.snd p m).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd]
      exact component_fst_comp _ x

/-- **A map of families that keeps a structure up to natural equivalence is naturally equivalent
over the base to one that keeps it strictly**, when the structure and the base form an
isofibration. -/
theorem exists_strict_structure {A B K O T : SSet.{u}} {q : A ⟶ O} {r : A ⟶ K} {p : K ⟶ T}
    {m : O ⟶ T} [InnerFibration p] (w : r ≫ p = q ≫ m)
    (hr : InfinityCat.IsIsofibration (pullback.lift r q w : A ⟶ pullback p m)) (f : B ⟶ A)
    {s : B ⟶ K} (h : AreNaturallyEquivalentOver p (f ≫ r) s) :
    ∃ f' : B ⟶ A, AreNaturallyEquivalentOver q f f' ∧ f' ≫ q = f ≫ q ∧ f' ≫ r = s := by
  have hm : InnerFibration (pullback.snd p m) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  have hq : pullback.lift r q w ≫ pullback.snd p m = q := pullback.lift_snd _ _ _
  have : InnerFibration q := by
    rw [← hq]
    exact ⟨innerFibrations.comp_mem _ _ hr.2.2.1.mem hm.mem⟩
  have hs : s ≫ p = (f ≫ q) ≫ m := by
    obtain ⟨t, t₀, t₁, tq, -⟩ := h.exists_invertibleTransformation
    rw [← t₁, Category.assoc, tq, ι₁_fst_assoc, Category.assoc, w, Category.assoc]
  obtain ⟨f', h₁, h₂, h₃⟩ := FamilyTransform.exists_strict_map hr hq f
    (g := pullback.lift s (f ≫ q) hs) (areNaturallyEquivalentOver_of_fst (by
      rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst]) (by
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]))
  refine ⟨f', h₃, h₂, ?_⟩
  have := congrArg (· ≫ pullback.fst p m) h₁
  simpa only [Category.assoc, pullback.lift_fst] using this

end SatakeTheory.Tori

end
