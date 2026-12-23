import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Gluing weak equivalences

A map of pushouts along monomorphisms given by three weak equivalences is a weak equivalence: maps
into a Kan complex turn it into a map of fibre products along Kan fibrations. So a map is a weak
equivalence over a union of two subcomplexes if it is one over each and over their intersection.

## Main results

* `Canon.IsWeakEquivalence.pre_app`
* `Canon.IsWeakEquivalence.of_isPushout_map`
* `Canon.IsWeakEquivalence.fromPreimage_sup`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {A B C P Z : SSet.{u}}

/-- Restriction along a monomorphism of maps into a Kan complex is a Kan fibration. -/
theorem fibration_pre_app (i : A ⟶ B) [Mono i] [SSet.KanComplex Z] :
    Fibration ((MonoidalClosed.pre i).app Z) := by
  let : MonoidalClosed SSet.{u} := FunctorToTypes.monoidalClosed
  exact SSet.fibration_pullbackObjObjπ
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i (terminal.from Z)
      terminalIsTerminal)

/-- Restriction of maps into a fixed object turns pushouts into fibre products. -/
theorem isPullback_pre_app {f : A ⟶ C} {i : A ⟶ B} {g : C ⟶ P} {h : B ⟶ P}
    (sq : IsPushout f i g h) (Z : SSet.{u}) :
    IsPullback ((MonoidalClosed.pre g).app Z) ((MonoidalClosed.pre h).app Z)
      ((MonoidalClosed.pre f).app Z) ((MonoidalClosed.pre i).app Z) := by
  have w : (MonoidalClosed.pre g).app Z ≫ (MonoidalClosed.pre f).app Z =
      (MonoidalClosed.pre h).app Z ≫ (MonoidalClosed.pre i).app Z := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, sq.w]
  have ext : ∀ {K : SSet.{u}} {s t : K ⟶ (ihom P).obj Z},
      s ≫ (MonoidalClosed.pre g).app Z = t ≫ (MonoidalClosed.pre g).app Z →
      s ≫ (MonoidalClosed.pre h).app Z = t ≫ (MonoidalClosed.pre h).app Z → s = t := by
    intro K s t hg hh
    refine uncurry_injective ((sq.map (tensorRight K)).hom_ext ?_ ?_)
    · exact (uncurry_pre_app _ s g).symm.trans ((congrArg uncurry hg).trans (uncurry_pre_app _ t g))
    · exact (uncurry_pre_app _ s h).symm.trans ((congrArg uncurry hh).trans (uncurry_pre_app _ t h))
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s ↦ curry ((sq.map (tensorRight s.pt)).desc
    (uncurry s.fst) (uncurry s.snd) ?_)) ?_ ?_ ?_⟩⟩
  · change f ▷ s.pt ≫ _ = i ▷ s.pt ≫ _
    rw [← uncurry_pre_app, ← uncurry_pre_app, s.condition]
  · intro s
    refine uncurry_injective ((uncurry_pre_app _ _ g).trans ?_)
    rw [uncurry_curry]
    exact (sq.map (tensorRight s.pt)).inl_desc _ _ _
  · intro s
    refine uncurry_injective ((uncurry_pre_app _ _ h).trans ?_)
    rw [uncurry_curry]
    exact (sq.map (tensorRight s.pt)).inr_desc _ _ _
  · intro s m hm hm'
    refine ext (hm.trans (uncurry_injective (Eq.trans ?_ (uncurry_pre_app _ _ g).symm)))
      (hm'.trans (uncurry_injective (Eq.trans ?_ (uncurry_pre_app _ _ h).symm)))
    · rw [uncurry_curry]
      exact ((sq.map (tensorRight s.pt)).inl_desc _ _ _).symm
    · rw [uncurry_curry]
      exact ((sq.map (tensorRight s.pt)).inr_desc _ _ _).symm

namespace IsWeakEquivalence

/-- Restriction along a weak equivalence of maps into a Kan complex is a weak equivalence. -/
theorem pre_app {f : A ⟶ B} (hf : IsWeakEquivalence f) [SSet.KanComplex Z] :
    IsWeakEquivalence ((MonoidalClosed.pre f).app Z) := by
  let p := (MonoidalClosed.pre f).app Z
  obtain ⟨c, hc⟩ := ((hf.whiskerRight ((ihom A).obj Z)) Z inferInstance).2
    (SSet.π₀.mk (ihomVertex ((ihom.ev A).app Z)))
  induction c with | mk x =>
  obtain ⟨v, rfl⟩ := ihomVertex_surjective x
  rw [mapπ₀_pre_ihomVertex] at hc
  have hv : IsHomotopic (f ▷ _ ≫ v) ((ihom.ev A).app Z) := hc
  have hg : IsHomotopic (MonoidalClosed.curry v ≫ p) (𝟙 _) := by
    have h := hv.curry
    rw [← uncurry_id_eq_ev, curry_uncurry] at h
    refine (IsHomotopic.of_eq (uncurry_injective ?_)).trans h
    rw [uncurry_pre_app, uncurry_curry, uncurry_curry]
  have hh : IsHomotopic (MonoidalClosed.uncurry (p ≫ MonoidalClosed.curry v))
      ((ihom.ev B).app Z) := by
    refine (hf.whiskerRight ((ihom B).obj Z) Z inferInstance).1 ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, uncurry_natural_left, uncurry_curry,
      ← whisker_exchange_assoc]
    refine (hv.precomp _).trans (IsHomotopic.of_eq ?_)
    rw [← uncurry_eq]
    exact uncurry_pre f Z
  have h' := hh.curry
  rw [curry_uncurry, ← uncurry_id_eq_ev, curry_uncurry] at h'
  exact .of_isHomotopic h' hg

/-- A map of pushouts along monomorphisms given by three weak equivalences is a weak
equivalence. -/
theorem of_isPushout_map {A' B' C' P' : SSet.{u}} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {k' : B' ⟶ P'} {l' : C' ⟶ P'} (sq : IsPushout i j k l)
    (sq' : IsPushout i' j' k' l') [Mono i] [Mono i'] {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    {p : P ⟶ P'} (wi : i ≫ b = a ≫ i') (wj : j ≫ c = a ≫ j') (wk : k ≫ p = b ≫ k')
    (wl : l ≫ p = c ≫ l') (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (hc : IsWeakEquivalence c) : IsWeakEquivalence p := by
  intro Z hZ
  have := fibration_pre_app (Z := Z) i
  have := fibration_pre_app (Z := Z) i'
  have hsq := isPullback_pre_app sq Z
  have hsq' := isPullback_pre_app sq' Z
  have w : ∀ {S T S' T' : SSet.{u}} {s : S ⟶ T} {s' : S' ⟶ T'} {x : S ⟶ S'} {y : T ⟶ T'},
      s ≫ y = x ≫ s' → (MonoidalClosed.pre s').app Z ≫ (MonoidalClosed.pre x).app Z =
        (MonoidalClosed.pre y).app Z ≫ (MonoidalClosed.pre s).app Z := fun e ↦ by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, e]
  have hm := IsWeakEquivalence.pullback_map (f := (MonoidalClosed.pre i').app Z)
    (g := (MonoidalClosed.pre j').app Z) (f' := (MonoidalClosed.pre i).app Z)
    (g' := (MonoidalClosed.pre j).app Z) (a := (MonoidalClosed.pre b).app Z)
    (b := (MonoidalClosed.pre c).app Z) (c := (MonoidalClosed.pre a).app Z)
    (w wi) (w wj) hb.pre_app hc.pre_app ha.pre_app
  have e : (MonoidalClosed.pre p).app Z = hsq'.isoPullback.hom ≫
      pullback.map _ _ _ _ ((MonoidalClosed.pre b).app Z) ((MonoidalClosed.pre c).app Z)
        ((MonoidalClosed.pre a).app Z) (w wi) (w wj) ≫ hsq.isoPullback.inv := by
    refine hsq.hom_ext ?_ ?_
    · simp only [Category.assoc, IsPullback.isoPullback_inv_fst, pullback.map, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc]
      exact (w wk).symm
    · simp only [Category.assoc, IsPullback.isoPullback_inv_snd, pullback.map, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd_assoc]
      exact (w wl).symm
  rw [e]
  exact ((IsWeakEquivalence.of_isIso hsq'.isoPullback.hom).comp
    (hm.comp (IsWeakEquivalence.of_isIso hsq.isoPullback.inv))).bijective_mapπ₀

/-- A map is a weak equivalence over a union of two subcomplexes if it is one over each of them
and over their intersection. -/
theorem fromPreimage_sup {X Y : SSet.{u}} {f : X ⟶ Y} {S T : Y.Subcomplex}
    (hS : IsWeakEquivalence (S.fromPreimage f)) (hT : IsWeakEquivalence (T.fromPreimage f))
    (hST : IsWeakEquivalence ((S ⊓ T).fromPreimage f)) :
    IsWeakEquivalence ((S ⊔ T).fromPreimage f) :=
  of_isPushout_map
    (SSet.Subcomplex.BicartSq.isPushout (A₁ := S.preimage f ⊓ T.preimage f) (A₂ := S.preimage f)
      (A₃ := T.preimage f) (A₄ := S.preimage f ⊔ T.preimage f) ⟨rfl, rfl⟩)
    (SSet.Subcomplex.BicartSq.isPushout (A₁ := S ⊓ T) (A₂ := S) (A₃ := T) (A₄ := S ⊔ T) ⟨rfl, rfl⟩)
    rfl rfl rfl rfl hST hS hT

end IsWeakEquivalence

end Canon
