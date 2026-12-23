/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Columns

/-!
# Homotopy fibre products of Dwyer–Kan equivalences of Segal spaces

The spaces of arrows of a homotopy fibre product of Segal spaces are the homotopy fibre products of
the spaces of arrows.  So maps of the three corners that induce weak homotopy equivalences of the
spaces of arrows do so for the homotopy fibre products, too.  Objects are another matter: an object
of the second fibre product need not come from one of the first.

## Main results

* `HigherCat.isDwyerKanEquivalence_of_isHomotopyPullback_of_surjective`
-/

universe u

open CategoryTheory Opposite Simplicial AdditionalLemmas.Completion HigherCat.NUpleSimplicialSpace

namespace HigherCat

variable {F T B S F' T' B' S' : NUpleSimplicialSpace.{u} 1} {i : F ⟶ T} {j : F ⟶ B} {q : T ⟶ S}
  {s : B ⟶ S} {i' : F' ⟶ T'} {j' : F' ⟶ B'} {q' : T' ⟶ S'} {s' : B' ⟶ S'} {f : F ⟶ F'}
  {t : T ⟶ T'} {b : B ⟶ B'} {c : S ⟶ S'}

/-- **Homotopy fibre products of Dwyer–Kan equivalences.**  Let a levelwise homotopy pullback square
of simplicial spaces map to another one.  If the maps of the three other corners are Dwyer–Kan
equivalences and that of the homotopy fibre products meets every path component of objects, it is a
Dwyer–Kan equivalence, too. -/
theorem isDwyerKanEquivalence_of_isHomotopyPullback_of_surjective
    (sq : ∀ K, IsHomotopyPullback (i.app K) (j.app K) (q.app K) (s.app K))
    (sq' : ∀ K, IsHomotopyPullback (i'.app K) (j'.app K) (q'.app K) (s'.app K))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (kT : ∀ K, SSet.KanComplex (T.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kS : ∀ K, SSet.KanComplex (S.obj K))
    (kF' : ∀ K, SSet.KanComplex (F'.obj K)) (kT' : ∀ K, SSet.KanComplex (T'.obj K))
    (kB' : ∀ K, SSet.KanComplex (B'.obj K)) (kS' : ∀ K, SSet.KanComplex (S'.obj K))
    (hi : f ≫ i' = i ≫ t) (hj : f ≫ j' = j ≫ b) (hq : q ≫ c = t ≫ q') (hs : s ≫ c = b ≫ s')
    (ht : IsDwyerKanEquivalence t) (hb : IsDwyerKanEquivalence b) (hc : IsDwyerKanEquivalence c)
    (hf : Function.Surjective (SSet.mapπ₀ (f.app (op (zeroIndex 1))))) :
    IsDwyerKanEquivalence f := by
  have hf₀ : Function.Surjective (SSet.mapπ₀ (f.app (op ((consAt 0 ⦋0⦌).obj (zeroIndex 0))))) := by
    rwa [consAt_zeroIndex]
  refine isDwyerKanEquivalence_of_surjective kF' hf₀ fun x x' => ?_
  have eq : ∀ {V V₁ V₂ V₃ : NUpleSimplicialSpace.{u} 1} {p : V ⟶ V₁} {r : V₁ ⟶ V₃}
      {p' : V ⟶ V₂} {r' : V₂ ⟶ V₃}, p ≫ r = p' ≫ r' → ∀ v : V.Obj,
      objMap r (objMap p v) = objMap r' (objMap p' v) := fun w v =>
    congrArg (fun η => objMap η v) w
  have e : ∀ {V V₁ V₂ V₃ : NUpleSimplicialSpace.{u} 1} {p : V ⟶ V₁} {r : V₁ ⟶ V₃} {p' : V ⟶ V₂}
      {r' : V₂ ⟶ V₃} (w : p ≫ r = p' ≫ r') {v v' : V.Obj} {v₁ v₁' : V₁.Obj} {v₂ v₂' : V₂.Obj}
      {v₃ v₃' : V₃.Obj} (h₁ : objMap p v = v₁) (h₁' : objMap p v' = v₁') (h₂ : objMap p' v = v₂)
      (h₂' : objMap p' v' = v₂') (h₃ : objMap r v₁ = v₃) (h₃' : objMap r v₁' = v₃')
      (h₄ : objMap r' v₂ = v₃) (h₄' : objMap r' v₂' = v₃') (K),
      (homSpaceMapOfEq p h₁ h₁').app K ≫ (homSpaceMapOfEq r h₃ h₃').app K =
        (homSpaceMapOfEq p' h₂ h₂').app K ≫ (homSpaceMapOfEq r' h₄ h₄').app K := by
    rintro V V₁ V₂ V₃ p r p' r' w v v' _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl h₄ h₄' K
    rw [← NatTrans.comp_app, ← NatTrans.comp_app,
      ← homSpaceMapOfEq_comp p r rfl rfl rfl rfl rfl rfl,
      ← homSpaceMapOfEq_comp p' r' rfl rfl h₄ h₄' h₄ h₄']
    congr 2
  have w : i ≫ q = j ≫ s := NatTrans.ext (funext fun K => (sq K).w)
  have w' : i' ≫ q' = j' ≫ s' := NatTrans.ext (funext fun K => (sq' K).w)
  have hs' : ∀ v : F.Obj, objMap s (objMap j v) = objMap q (objMap i v) := fun v => (eq w v).symm
  have hi' : ∀ v : F.Obj, objMap i' (objMap f v) = objMap t (objMap i v) := eq hi
  have hj' : ∀ v : F.Obj, objMap j' (objMap f v) = objMap b (objMap j v) := eq hj
  have hq' : ∀ v : F.Obj, objMap q' (objMap t (objMap i v)) = objMap c (objMap q (objMap i v)) :=
    fun v => (eq hq _).symm
  have hc' : ∀ v : F.Obj, objMap s' (objMap b (objMap j v)) = objMap c (objMap q (objMap i v)) :=
    fun v => (eq hs _).symm.trans (congrArg (objMap c) (hs' v))
  exact (isHomotopyPullback_homSpaceMapOfEq_app sq kF kT kB kS rfl rfl rfl rfl rfl rfl (hs' x)
      (hs' x') _).isWeakEquivalence_of_map
    (isHomotopyPullback_homSpaceMapOfEq_app sq' kF' kT' kB' kS' (hi' x) (hi' x') (hj' x) (hj' x')
      (hq' x) (hq' x') (hc' x) (hc' x') _)
    (ht.2 _ _) (hb.2 _ _) (hc.2 _ _)
    (e hi.symm rfl rfl rfl rfl rfl rfl (hi' x) (hi' x') _)
    (e hj.symm rfl rfl rfl rfl rfl rfl (hj' x) (hj' x') _)
    (e hq rfl rfl rfl rfl rfl rfl (hq' x) (hq' x') _)
    (e hs (hs' x) (hs' x') rfl rfl rfl rfl (hc' x) (hc' x') _)

end HigherCat
