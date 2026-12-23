import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ObjectGenerator
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Recognition
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Legs
import Canon.Lemmas.StatementNotions.Supercohomology.Enlarged

/-!
# Enlarged contexts

The relative tensor product of a context of invertible bimodules with a constant one over super
vector spaces, completed by the summands of its objects and 1-morphisms.

## Main definitions

* `toEnlarged c V`: the inclusion `x ↦ (x, 1)`.

## Main results

* `isDenseEmbedding_toEnlarged`: the inclusion is a dense embedding if the constant context is that
  of super vector spaces.
* `invertibleContext_enlarged`: then the completed product of a context is a context.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat Limits
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.RelativeProduct

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {V : CentralCat.{w, u} k ι E}

/-- A context is a completed delooping if its objects are copies of the braided category. -/
theorem isCompletedDelooping (hV : InvertibleContext k V)
    (h : ∀ i, (V.central.fn i).IsEquivalence) : IsCompletedDelooping V where
  isEquivalence := h
  exists_retract i d := by
    obtain ⟨n, _, f, g, s, r, hsr⟩ :=
      ShortProofs.HigherFusion.WittInvertible.generates_unit hV i d
    have := (hV.isFiniteSemisimple i i d (V.toGrayCat.unit i)).1.toHasFiniteBiproducts
    have := (hV.isFiniteSemisimple i i (V.toGrayCat.unit i) d).1.toHasFiniteBiproducts
    exact ⟨_, _, Reduction.nonempty_retract_of_sum (k := k) s r hsr⟩

end FurtherProofs.RelativeProduct

namespace FurtherProofs.MultifusionClassification

open RelativeProduct
open GrayCategories (Summand)

variable {k : Type u} [Field k]

/-- The target of a dense embedding of a context is a context if idempotents split and it has
adjoints and duals. -/
theorem InvertibleContext.of_isDenseEmbedding {n : ℕ}
    {X Y : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1} (hX : InvertibleContext k X)
    (Φ : X ⟶ Y) (hΦ : IsDenseEmbedding Φ.functor)
    (h₁ : ∀ (i j : Fin (n + 1)) (x y : Y.toGrayCat.hom i j), IsIdempotentComplete (x ⟶ y))
    (h₂ : ∀ {i j : Fin (n + 1)} {x y : Y.toGrayCat.hom i j} (f : x ⟶ y), HasAdjoints f)
    (h₃ : Y.toGrayCat.HasDuals) : InvertibleContext k Y := by
  have h : IsWeakEquivalence Φ.functor := hΦ.isWeakEquivalence fun i j x y =>
    (hX.isFiniteSemisimple i j x y).1.toIsIdempotentComplete
  refine InvertibleContext.of_isWeakEquivalence_source hX Φ h (fun i j y y' => ?_) h₂ h₃
  obtain ⟨x, l, r, ⟨t⟩⟩ := hΦ.exists_retract_id y
  obtain ⟨x', l', r', ⟨t'⟩⟩ := hΦ.exists_retract_id y'
  have := h₁ i j y y'
  have := h.isEquivalence i j x x'
  obtain ⟨_, _⟩ := (Φ.functor.fn i j).linear x x'
  exact isFiniteSemisimple_hom_of_retracts (isFiniteSemisimple_of_isEquivalence
    ((Φ.functor.fn i j).map x x') (hX.isFiniteSemisimple i j x x')) t t'

variable [IsAlgClosed k] {ι κ : Type}

variable [Subsingleton κ] (c : ι → κ) (V : CentralCat.{u, u} k κ (SuperVec k).1)

/-- The inclusion `x ↦ (x, 1)` in the completed product with a constant category. -/
noncomputable def toEnlarged :
    𝟭 (CentralCat.{u, u} k ι (SuperVec k).1) ⟶ enlarged (V.reindex c) where
  app T := overLeg c T V ≫ summandsInclusion.app _
  naturality T T' Φ := by
    have h : overLeg c T V ≫ overMap Φ (𝟙 (V.reindex c)) = Φ ≫ overLeg c T' V :=
      overLeg_naturality c Φ (𝟙 V)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (overLeg c T V ≫ ·)
        (summandsInclusion.naturality (overMap Φ (𝟙 (V.reindex c))))).trans
          (Category.assoc _ _ _).symm)))

variable {V}

theorem isDenseEmbedding_toEnlarged (hV : IsCompletedDelooping V)
    (T : CentralCat.{u, u} k ι (SuperVec k).1) :
    IsDenseEmbedding ((toEnlarged c V).app T).functor :=
  (isDenseEmbedding_overLeg c T hV).comp (Summand.isDenseEmbedding_inclusion _)

/-- **The completed product of a context with super vector spaces is a context.** -/
theorem invertibleContext_enlarged {n : ℕ} {T : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
    (hT : InvertibleContext k T) (c : Fin (n + 1) → κ) (hV : InvertibleContext k V)
    (h : ∀ i, (V.central.fn i).IsEquivalence) :
    InvertibleContext k ((enlarged (V.reindex c)).obj T) := by
  have h₁ := isDenseEmbedding_toEnlarged c (isCompletedDelooping hV h) T
  have h₂ {i j : Fin (n + 1)} {P Q : (relativeProduct T (restricted (𝟭 _) (V.reindex c))).hom i j}
      (p : P ⟶ Q) : HasAdjoints p := hasAdjoints_pair (hT.hasAdjoints _) (hV.hasAdjoints _)
  have h₃ : (relativeProduct T (restricted (𝟭 _) (V.reindex c))).HasDuals :=
    hasDuals_relativeProduct hT.hasDuals fun x => hV.hasDuals x
  refine InvertibleContext.of_isDenseEmbedding hT ((toEnlarged c V).app T) h₁ ?_ ?_ ?_
  · exact fun _ _ P Q => Summand.isIdempotentComplete P Q
  · exact fun F => Summand.hasAdjoints_hom h₂ F
  · exact Summand.hasDuals h₃

end FurtherProofs.MultifusionClassification
