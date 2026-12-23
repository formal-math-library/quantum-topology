/-
Two-sided inverses of bimodule categories as units among the classes.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Inverses of bimodule categories and units among the classes

* `TensorCat.EquivClassCat.exists_inverse_iff_isUnit`: a bimodule category has a two-sided
  inverse exactly when its class is a unit.
* `TensorCat.EquivClassCat.exists_inverse_composite`: products of such have inverses.
* `TensorCat.FinBimodCat.Composite.IsAssociator.isEquivalence`: an associator of composites is
  an equivalence.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

/-- An associator of composites is an equivalence. -/
theorem FinBimodCat.Composite.IsAssociator.isEquivalence {M N K P Q X Y : FinBimodCat k C C}
    {cP : Composite M N P} {cX : Composite P K X} {cQ : Composite N K Q} {cY : Composite M Q Y}
    {a : X ⟶ Y} (ha : Composite.IsAssociator cP cX cQ cY a) : a.toFunctor.IsEquivalence := by
  obtain ⟨a₀, a', h₀, ⟨η⟩, ⟨ε⟩⟩ := Composite.exists_isAssociator cP cX cQ cY
  have : a₀.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' a'.toFunctor (toFunctorIso η).symm (toFunctorIso ε)
  obtain ⟨e⟩ := TensorCat.IsAssociator.nonempty_iso cP.isRelativeDeligneProduct
    cX.isRelativeDeligneProduct Y.isFiniteAbelian.abelian
    (fun γ => P.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
    (fun d => X.rightAction_bilinear.1 d) (fun α => Y.leftAction_bilinear.1 α)
    (fun d => Y.rightAction_bilinear.1 d) h₀ ha
  exact Functor.isEquivalence_of_iso (toFunctorIso e)

namespace EquivClassCat

/-- A presentation of `L` as a composite of `M` and `N` identifies it with their product. -/
theorem nonempty_iso_of_composite {M N L : EquivClassCat C C}
    (c : FinBimodCat.Composite M.as N.as L.as) : Nonempty (M ⊗ N ≅ L) := by
  obtain ⟨H, -, hH⟩ := (prod M N).exists_isInduced_isEquivalence c (𝟙 M.as) (𝟙 N.as)
    (inferInstanceAs (𝟭 M.as.carrier).IsEquivalence)
    (inferInstanceAs (𝟭 N.as.carrier).IsEquivalence)
  exact ⟨asIso (homMk (M := prodCat M N) (N := L) H hH)⟩

/-- An isomorphism out of a product presents its target as the composite. -/
def compositeOfIso {M N L : EquivClassCat C C} (e : M ⊗ N ≅ L) :
    FinBimodCat.Composite M.as N.as L.as :=
  (prod M N).postcomp (rep e.hom) (Class.rep_isEquivalence e.hom)

/-- A bimodule category has a two-sided inverse exactly when its class is a unit. -/
theorem exists_inverse_iff_isUnit (M : EquivClassCat C C) :
    (∃ N : FinBimodCat k C C, Nonempty (FinBimodCat.Composite M.as N (FinBimodCat.regular C)) ∧
      Nonempty (FinBimodCat.Composite N M.as (FinBimodCat.regular C))) ↔
        IsUnit (toSkeleton M) := by
  constructor
  · rintro ⟨N, ⟨c⟩, ⟨c'⟩⟩
    obtain ⟨e⟩ := nonempty_iso_of_composite (N := ⟨N⟩) (L := 𝟙_ (EquivClassCat C C)) c
    obtain ⟨e'⟩ :=
      nonempty_iso_of_composite (M := ⟨N⟩) (N := M) (L := 𝟙_ (EquivClassCat C C)) c'
    refine isUnit_iff_exists.2 ⟨toSkeleton ⟨N⟩, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e'⟩
  · rw [isUnit_iff_exists]
    rintro ⟨b, h, h'⟩
    obtain ⟨N, rfl⟩ : ∃ N, toSkeleton N = b := _root_.Quotient.exists_rep b
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h h'
    obtain ⟨e⟩ := _root_.Quotient.exact h
    obtain ⟨e'⟩ := _root_.Quotient.exact h'
    exact ⟨N.as, ⟨compositeOfIso e⟩, ⟨compositeOfIso e'⟩⟩

/-- A composite of two bimodule categories with two-sided inverses has one too. -/
theorem exists_inverse_composite {M N L : FinBimodCat k C C} (c : FinBimodCat.Composite M N L)
    (hM : ∃ M' : FinBimodCat k C C, Nonempty (FinBimodCat.Composite M M' (FinBimodCat.regular C)) ∧
      Nonempty (FinBimodCat.Composite M' M (FinBimodCat.regular C)))
    (hN : ∃ N' : FinBimodCat k C C, Nonempty (FinBimodCat.Composite N N' (FinBimodCat.regular C)) ∧
      Nonempty (FinBimodCat.Composite N' N (FinBimodCat.regular C))) :
    ∃ L' : FinBimodCat k C C, Nonempty (FinBimodCat.Composite L L' (FinBimodCat.regular C)) ∧
      Nonempty (FinBimodCat.Composite L' L (FinBimodCat.regular C)) := by
  obtain ⟨e⟩ := nonempty_iso_of_composite (M := ⟨M⟩) (N := ⟨N⟩) (L := ⟨L⟩) c
  refine (exists_inverse_iff_isUnit ⟨L⟩).2 ?_
  rw [← show toSkeleton ((⟨M⟩ : EquivClassCat C C) ⊗ ⟨N⟩) = toSkeleton ⟨L⟩ from
    _root_.Quotient.sound ⟨e⟩, Skeleton.toSkeleton_tensorObj]
  exact ((exists_inverse_iff_isUnit ⟨M⟩).1 hM).mul ((exists_inverse_iff_isUnit ⟨N⟩).1 hN)

end EquivClassCat

end TensorCat

end
