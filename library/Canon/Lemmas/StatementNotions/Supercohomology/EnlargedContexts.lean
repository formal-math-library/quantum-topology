import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Model
import Canon.Lemmas.StatementNotions.Supercohomology.Enlargement

/-!
# Enlarged contexts of super vector spaces

## Main definitions

* `BimoduleContext.enlarge hV h n`: the completed products with the constant context of `V`.
* `BimoduleContext.toEnlarge hV h n`: the inclusions, natural weak equivalences.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open RelativeProduct (isCompletedDelooping)

variable {k : Type u} [Field k]

theorem isWeakEquivalence_of_comp {n : ℕ} {X Y Z : BimoduleContext k n} (Φ : X ⟶ Y)
    {Ψ : Y.toCentralCat ⟶ Z.toCentralCat} {Θ : X ⟶ Z} (h : Φ.1 ≫ Ψ = Θ.1) :
    IsWeakEquivalence Ψ.functor := by
  refine MultifusionClassification.isWeakEquivalence_of_comp (fun i j x y => ?_) Φ.2 ?_
  · have h := (Y.isInvertible.isFiniteSemisimple i j x y).1
    exact ⟨h.toHasFiniteBiproducts, h.toIsIdempotentComplete⟩
  · exact (congrArg (fun Ψ : X.toCentralCat ⟶ _ => IsWeakEquivalence Ψ.functor) h).mpr Θ.2

variable [IsAlgClosed k] {V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  (hV : InvertibleContext k V) (h : ∀ i, (V.central.fn i).IsEquivalence)

include hV h in
theorem isWeakEquivalence_toEnlarged {n : ℕ} (T : BimoduleContext k n) :
    IsWeakEquivalence ((toEnlarged (fun _ => 0) V).app T.toCentralCat).functor :=
  (isDenseEmbedding_toEnlarged _ (isCompletedDelooping hV h) _).isWeakEquivalence
    fun i j x y => (T.isInvertible.isFiniteSemisimple i j x y).1.toIsIdempotentComplete

/-- The enlarged contexts: products with the constant context of `V`, completed by summands. -/
noncomputable def enlarge (n : ℕ) : BimoduleContext k n ⥤ BimoduleContext k n :=
  have hT (T : BimoduleContext k n) := invertibleContext_enlarged T.isInvertible (fun _ => 0) hV h
  let η (T : BimoduleContext k n) : T ⟶ ⟨_, hT T⟩ := ⟨_, isWeakEquivalence_toEnlarged hV h T⟩
  lift (forget ⋙ enlarged (V.reindex fun _ => 0)) hT fun {T T'} Φ => isWeakEquivalence_of_comp (η T)
    (Θ := Φ ≫ η T') ((toEnlarged (fun _ => 0) V).naturality Φ.1).symm

/-- The inclusion `x ↦ (x, 1)` of a context in the enlarged one. -/
noncomputable def toEnlarge (n : ℕ) : 𝟭 (BimoduleContext k n) ⟶ enlarge hV h n where
  app T := ⟨(toEnlarged (fun _ => 0) V).app T.toCentralCat, isWeakEquivalence_toEnlarged hV h T⟩
  naturality _ _ Φ := Subtype.ext ((toEnlarged (fun _ => 0) V).naturality Φ.1)

end FurtherProofs.MultifusionClassification.BimoduleContext
