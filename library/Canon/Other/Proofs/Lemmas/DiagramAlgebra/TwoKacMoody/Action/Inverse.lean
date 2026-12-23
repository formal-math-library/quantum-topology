import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Inverting comparisons by their effect on morphisms

The comparison of index `n` at `M` sends a morphism to `E F M` and `(-n)₊` morphisms to `M` to a
morphism to `F E M` and `n₊` morphisms to `M`. If this is bijective for every source, entries that
invert the comparison exist.

## Main statements

* `Canon.TwoKacMoody.Action.exists_isInverse_of_bijective_comp`: entries of an inverse exist.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} (A : Action k C I)

/-- The effect of the comparison of index `n` on morphisms out of `L`. -/
def comparisonComp (n : ℤ) (i : I) (M L : C) :
    (L ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin (-n).toNat → (L ⟶ M)) →+
      (L ⟶ (A.G (neg i)).obj ((A.G (pos i)).obj M)) × (Fin n.toNat → (L ⟶ M)) :=
  AddMonoidHom.mk'
    (fun p => (p.1 ≫ A.sigma i i M + ∑ m, p.2 m ≫ A.dottedUnit i m M,
      fun m => p.1 ≫ A.dottedCounit i m M)) fun p q => by
    refine Prod.ext ?_ (funext fun m => Preadditive.add_comp _ _ _ _ _ _)
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Preadditive.add_comp,
      Finset.sum_add_distrib]
    abel

lemma comparisonComp_precomp (n : ℤ) (i : I) {M L L' : C} (f : L' ⟶ L)
    (p : (L ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin (-n).toNat → (L ⟶ M))) :
    A.comparisonComp n i M L' (f ≫ p.1, fun m => f ≫ p.2 m) =
      (f ≫ (A.comparisonComp n i M L p).1, fun m => f ≫ (A.comparisonComp n i M L p).2 m) := by
  simp [comparisonComp, Preadditive.comp_add, Preadditive.comp_sum]

/-- If the comparison is bijective on morphisms out of every object, some entries invert it. -/
theorem exists_isInverse_of_bijective_comp (n : ℤ) (i : I) (M : C)
    (h : ∀ L, Function.Bijective (A.comparisonComp n i M L)) :
    ∃ e : A.Entries i M, IsInverse n e := by
  classical
  obtain ⟨⟨ρ, cap⟩, hρ⟩ := (h ((A.G (neg i)).obj ((A.G (pos i)).obj M))).2 (𝟙 _, 0)
  choose cup hcup using fun m : Fin n.toNat => (h M).2 (0, Pi.single m (𝟙 M))
  obtain ⟨hρσ, hρc⟩ := Prod.ext_iff.1 hρ
  have hcupσ (m : Fin n.toNat) : (cup m).1 ≫ A.sigma i i M = 0 := by
    have : IsEmpty (Fin (-n).toNat) := ⟨fun l => by have := l.2; have := m.2; omega⟩
    simpa [comparisonComp] using congrArg Prod.fst (hcup m)
  have hcupc (m l : Fin n.toNat) :
      (cup m).1 ≫ A.dottedCounit i l M = Pi.single (M := fun _ => M ⟶ M) m (𝟙 M) l :=
    congrFun (congrArg Prod.snd (hcup m)) l
  let e : A.Entries i M :=
    { crossInv := ρ
      cupInv := fun m => if hm : m < n.toNat then (cup ⟨m, hm⟩).1 else 0
      capInv := fun m => if hm : m < (-n).toNat then cap ⟨m, hm⟩ else 0 }
  have ecup : ∀ m : Fin n.toNat, e.cupInv m = (cup m).1 := fun m => dif_pos m.2
  have ecap : ∀ m : Fin (-n).toNat, e.capInv m = cap m := fun m => dif_pos m.2
  -- the composites with the entries agree with the identity
  have hleft : (A.sigma i i M ≫ ρ + ∑ m : Fin n.toNat, A.dottedCounit i m M ≫ (cup m).1,
      fun l => A.sigma i i M ≫ cap l + ∑ m : Fin n.toNat, A.dottedCounit i m M ≫ (cup m).2 l) =
      ((𝟙 _, 0) : (_ ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin (-n).toNat → (_ ⟶ M))) := by
    refine (h _).1 ?_
    rw [show ((_, _) : (_ ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin (-n).toNat → (_ ⟶ M))) =
        (A.sigma i i M ≫ ρ, fun l => A.sigma i i M ≫ cap l) +
          ∑ m : Fin n.toNat, (A.dottedCounit i m M ≫ (cup m).1,
            fun l => A.dottedCounit i m M ≫ (cup m).2 l) from
      Prod.ext (by simp [Prod.fst_sum]) (funext fun l => by simp [Prod.snd_sum]),
      map_add, map_sum, A.comparisonComp_precomp n i (A.sigma i i M) (ρ, cap), hρ]
    simp only [fun m : Fin n.toNat =>
      A.comparisonComp_precomp n i (A.dottedCounit i m M) (cup m), hcup]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp [comparisonComp, Prod.fst_sum]
    · simp [comparisonComp, Prod.snd_sum, Pi.single_apply, comp_ite]
  have hright (m : Fin (-n).toNat) : (A.dottedUnit i m M ≫ ρ, fun l => A.dottedUnit i m M ≫ cap l) =
      ((0, Pi.single m (𝟙 M)) :
        (M ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin (-n).toNat → (M ⟶ M))) := by
    refine (h _).1 ?_
    rw [A.comparisonComp_precomp n i (A.dottedUnit i m M) (ρ, cap), hρ]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp [comparisonComp, Pi.single_apply, ite_comp]
    · simp [comparisonComp]
  refine ⟨e, ?_, ?_, fun m hm => congrFun hρc ⟨m, by omega⟩,
    fun m hm => ?_, fun m l hm hl => ?_, fun m hm => ?_, fun m hm => ?_, fun m l hm hl => ?_,
    fun m hm => dif_neg (by omega), fun m hm => dif_neg (by omega)⟩
  · rw [Finset.sum_range]
    simp only [ecup]
    exact congrArg Prod.fst hleft
  · rw [Finset.sum_range]
    simp only [ecap]
    exact hρσ
  · rw [show e.cupInv m = _ from ecup ⟨m, by omega⟩]
    exact hcupσ _
  · rw [show e.cupInv m = _ from ecup ⟨m, by omega⟩]
    refine (hcupc ⟨m, by omega⟩ ⟨l, by omega⟩).trans ?_
    simp [Pi.single_apply, eq_comm]
  · exact congrArg Prod.fst (hright ⟨m, by omega⟩)
  · rw [show e.capInv m = _ from ecap ⟨m, by omega⟩]
    have : IsEmpty (Fin n.toNat) := ⟨fun l => by have := l.2; omega⟩
    simpa using congrFun (congrArg Prod.snd hleft) ⟨m, by omega⟩
  · rw [show e.capInv l = _ from ecap ⟨l, by omega⟩]
    refine (congrFun (congrArg Prod.snd (hright ⟨m, by omega⟩)) ⟨l, by omega⟩).trans ?_
    simp [Pi.single_apply, eq_comm]

end Canon.TwoKacMoody.Action

end
