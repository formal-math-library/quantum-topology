/-
Assembly of a 2-dualizability structure on a finite tensor category: ambidextrous adjunctions
from dual pairings of exact module categories, and the duality with the monoidal opposite.
-/
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwapLeft
import Canon.Lemmas.TensorCat.Dual.CompositeProjective
import Canon.Lemmas.TensorCat.Dual.DoubleDualOp
import Canon.Lemmas.TensorCat.Dual.DualOpProjective
import Canon.Lemmas.TensorCat.Dual.DualOpRightExact
import Canon.Lemmas.TensorCat.Dual.DualPairingAdjunction
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.EvaluationExact
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.ExternalProductEquivalence
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionExact
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimodule
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimoduleMirror
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Assembly of a 2-dualizability structure

Let `k` be a perfect field. In the 3-category of finite tensor categories over `k` the
evaluation and the coevaluation of a finite tensor category `C`, semisimple or not, are part
of infinite chains of adjunctions of 1-morphisms. This file assembles the proof.

* `TensorCat.FinBimodCat.DualPairing.nonempty_adjunction_and_adjunction`: let `M` be a finite
  bimodule category from `X` to `Vect` and `N` one from `Vect` to `X`, with a dual pairing
  (`TensorCat.FinBimodCat.DualPairing`), such that projective objects of `X` act on `M` and on
  `N` by projective objects. Then `N ⊣ M` and `M ⊣ N`. The first adjunction is that of the
  dual pairing; its unit is a right adjoint by construction, and its counit `M ⊠ N ⟶ X` is
  exact, hence has a left adjoint, because projective objects act on both sides of `M ⊠ N` by
  projective objects; the left adjoints of the unit and of the counit are the counit and the
  unit of the second adjunction.
* `TensorCat.FinBimodCat.DualPairing.nonempty_adjunctionChain_of_projective`: over any field,
  the same under the hypothesis that projective objects act from both sides of `M ⊠ N` by
  projective objects.
* `TensorCat.FinBimodCat.DualPairing.nonempty_adjunctionChain`: the resulting constant chains
  of adjunctions `⋯ ⊣ N ⊣ M ⊣ N ⊣ M ⊣ ⋯` through `M` and through `N`.
* `TensorCat.FinTensorCat.exists_zigzag_of_equivalence_coevaluation`: the monoidal opposite
  of `C` is a dual of `C`, with evaluation the category `C` acted on by `C ⊠ Cᵐᵒᵖ` and with
  coevaluation any 1-morphism equivalent to the category `C` acted on by `Cᵐᵒᵖ ⊠ C`: the two
  zigzag composites are equivalent to identity bimodule categories.
* `TensorCat.FinTensorCat.exists_adjunctionChain_evaluation_coevaluation`: for products
  `C ⊠ Cᵐᵒᵖ` and `Cᵐᵒᵖ ⊠ C`, the evaluation and a 1-morphism equivalent to the coevaluation
  are part of infinite chains of adjunctions. The evaluation is an exact module category
  over `C ⊠ Cᵐᵒᵖ`, paired with its dual, the opposite category with the actions twisted by
  left duals (`TensorCat.FinBimodCat.dualOp`). The coevaluation is equivalent to the dual of
  an exact module category over `Cᵐᵒᵖ ⊠ C`, its own opposite twisted by right duals
  (`TensorCat.FinBimodCat.dualOp'`).

The statements are about the cells of the 3-category only; the dualizability structures
themselves (`TensorCat.FinTensorCat.TwoDualizability`) are assembled from them where they
are needed.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat

variable {X : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k X (FinTensorCat.vect k)}
  {N : FinBimodCat k (FinTensorCat.vect k) X}

/-- A dual pairing gives adjunctions on both sides. Let `M` be a finite bimodule category from
`X` to the category of vector spaces and `N` one from the category of vector spaces to `X`,
with a dual pairing, and assume that on the composites of `M` and `N` projective objects of
`X` act from both sides by projective objects. Then there are adjunctions `N ⊣ M` and `M ⊣ N`
of 1-morphisms of the 3-category of finite tensor categories. -/
theorem DualPairing.nonempty_adjunction_and_adjunction_of_projective (D : DualPairing M N)
    (hMN : ∀ {Z : FinBimodCat k X X}, Composite M N Z → ∀ (P Q : X.carrier) (z : Z.carrier),
      Projective P → Projective Q → Projective ((P ⊙ₗ z) ⊙ᵣ Q)) :
    Nonempty (Adjunction N M) ∧ Nonempty (Adjunction M N) := by
  obtain ⟨GF, ⟨cGF⟩⟩ := exists_composite N M
  obtain ⟨FG, ⟨cFG⟩⟩ := exists_composite M N
  have : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨adj, u, -, -, hu⟩ := D.exists_adjunction_unit cGF cFG
  obtain ⟨c, hc⟩ := exists_leftAdjoint_of_projective adj.counit (hMN adj.compFG)
  obtain ⟨adj', -, -⟩ := adj.exists_swap_of_leftAdjoint hu hc
  exact ⟨⟨adj⟩, ⟨adj'⟩⟩

/-- A dual pairing of exact module categories gives adjunctions on both sides. Let `M` be a
finite bimodule category from `X` to the category of vector spaces and `N` one from the
category of vector spaces to `X`, over a perfect field, with a dual pairing, and assume that
projective objects of `X` act on `M` and on `N` by projective objects. Then there are
adjunctions `N ⊣ M` and `M ⊣ N` of 1-morphisms of the 3-category of finite tensor
categories. -/
theorem DualPairing.nonempty_adjunction_and_adjunction [PerfectField k] (D : DualPairing M N)
    (hM : ∀ (P : X.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m))
    (hN : ∀ (n : N.carrier) (P : X.carrier), Projective P → Projective (n ⊙ᵣ P)) :
    Nonempty (Adjunction N M) ∧ Nonempty (Adjunction M N) :=
  D.nonempty_adjunction_and_adjunction_of_projective fun c =>
    c.projective_action_of_vect hM hN

/-- A dual pairing whose composites carry projective two-sided actions gives infinite chains
of adjunctions: the constant chain `⋯ ⊣ N ⊣ M ⊣ N ⊣ M ⊣ ⋯`. -/
theorem DualPairing.nonempty_adjunctionChain_of_projective (D : DualPairing M N)
    (hMN : ∀ {Z : FinBimodCat k X X}, Composite M N Z → ∀ (P Q : X.carrier) (z : Z.carrier),
      Projective P → Projective Q → Projective ((P ⊙ₗ z) ⊙ᵣ Q)) :
    Nonempty (AdjunctionChain M) ∧ Nonempty (AdjunctionChain N) := by
  obtain ⟨⟨a⟩, ⟨a'⟩⟩ := D.nonempty_adjunction_and_adjunction_of_projective hMN
  exact ⟨⟨⟨fun _ => M, fun _ => N, rfl, fun _ => a', fun _ => a⟩⟩,
    ⟨⟨fun _ => N, fun _ => M, rfl, fun _ => a, fun _ => a'⟩⟩⟩

/-- A dual pairing of exact module categories gives infinite chains of adjunctions. Under the
hypotheses of `TensorCat.FinBimodCat.DualPairing.nonempty_adjunction_and_adjunction`, the
1-morphisms `M` and `N` are each part of an infinite chain of adjunctions, the constant
chain `⋯ ⊣ N ⊣ M ⊣ N ⊣ M ⊣ ⋯`. -/
theorem DualPairing.nonempty_adjunctionChain [PerfectField k] (D : DualPairing M N)
    (hM : ∀ (P : X.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m))
    (hN : ∀ (n : N.carrier) (P : X.carrier), Projective P → Projective (n ⊙ᵣ P)) :
    Nonempty (AdjunctionChain M) ∧ Nonempty (AdjunctionChain N) :=
  D.nonempty_adjunctionChain_of_projective fun c => c.projective_action_of_vect hM hN

end FinBimodCat

namespace FinTensorCat

variable {C : FinTensorCat.{w, w, w + 1} k}

/-- The two zigzags of the duality of a finite tensor category `C` over a perfect field with
its monoidal opposite. The evaluation is the category `C` acted on by a product `C ⊠ Cᵐᵒᵖ`,
and the coevaluation is any 1-morphism `coev` from `Vect` to a product `Cᵐᵒᵖ ⊠ C` that is
equivalent to the category `C` acted on by that product. Then the composite of
`id_C ⊠ coev` and `ev ⊠ id_C` is equivalent to the identity bimodule category of `C`, and the
composite of `coev ⊠ id` and `id ⊠ ev` to that of `Cᵐᵒᵖ`: the zigzag composites are identity
bimodule categories for the category `C` itself as coevaluation
(`TensorCat.FinTensorCat.nonempty_composite_zigzag`,
`TensorCat.FinTensorCat.nonempty_composite_zigzagMirror`), and an external product depends
on its factors only up to equivalence. -/
theorem exists_zigzag_of_equivalence_coevaluation [PerfectField k]
    {E E' : FinTensorCat.{w, w, w + 1} k} (P : Product C C.mop E) (P' : Product C.mop C E')
    {coev : FinBimodCat k (vect k) E'} (Ψ : Bicategory.Equivalence coev P'.coevaluation) :
    (∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
        (U : Product C (vect k) C) (U' : Product (vect k) C C)
        (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C) coev U T I) ∧
          Nonempty (FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) ∧
            Nonempty (FinBimodCat.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular C))) ∧
    ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C.mop E W) (T' : Product E' C.mop W)
        (U : Product C.mop (vect k) C.mop) (U' : Product (vect k) C.mop C.mop)
        (I : FinBimodCat k C.mop W) (J : FinBimodCat k W C.mop)
        (Z : FinBimodCat k C.mop C.mop),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (FinBimodCat.ExternalProduct coev (FinBimodCat.regular C.mop) U' T' I) ∧
          Nonempty
              (FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) ∧
            Nonempty (FinBimodCat.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular C.mop)) := by
  -- the first zigzag
  obtain ⟨W, ⟨T⟩⟩ := exists_product C E'
  obtain ⟨T', hT⟩ := Product.exists_isAssociative P P' T
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨I, ⟨eI⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C) P'.coevaluation U T
  obtain ⟨J, ⟨eJ⟩⟩ :=
    FinBimodCat.exists_externalProduct P.evaluation (FinBimodCat.regular C) T' U'
  have hZ := nonempty_composite_zigzag hT hU hU' eI eJ
  -- the second zigzag
  obtain ⟨W₂, ⟨S⟩⟩ := exists_product C.mop E
  obtain ⟨S', hS⟩ := Product.exists_isAssociative P' P S
  obtain ⟨V, hV₁⟩ := C.mop.exists_product_isRightUnit
  obtain ⟨V', hV₁'⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨I₂, ⟨eI₂⟩⟩ :=
    FinBimodCat.exists_externalProduct P'.coevaluation (FinBimodCat.regular C.mop) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C.mop) P.evaluation S V
  have hZ₂ := nonempty_composite_zigzagMirror hS hV₁ hV₁' eI₂ eJ₂
  exact ⟨⟨W, T, T', U, U', I, J, FinBimodCat.regular C, hT, hU, hU',
      eI.nonempty_of_equivalence_right Ψ, ⟨eJ⟩, hZ, ⟨Bicategory.Equivalence.id _⟩⟩,
    ⟨W₂, S, S', V, V', I₂, J₂, FinBimodCat.regular C.mop, hS, hV₁, hV₁',
      eI₂.nonempty_of_equivalence_left Ψ, ⟨eJ₂⟩, hZ₂, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- The evaluation and the coevaluation of a finite tensor category `C` over a perfect field
are part of infinite chains of adjunctions of 1-morphisms of the 3-category of finite tensor
categories. More precisely there are products `C ⊠ Cᵐᵒᵖ` and `Cᵐᵒᵖ ⊠ C` and a 1-morphism
`coev` from `Vect` to `Cᵐᵒᵖ ⊠ C`, equivalent to the category `C` acted on by `Cᵐᵒᵖ ⊠ C`, such
that the evaluation, the category `C` acted on by `C ⊠ Cᵐᵒᵖ`, and `coev` each have an
infinite chain of adjunctions through them. The category `C` need not be semisimple.

The evaluation is a module category over `C ⊠ Cᵐᵒᵖ` on which projective objects act by
projective objects, so it has a dual pairing with its dual and the pairing gives adjunctions
on both sides (`TensorCat.FinBimodCat.DualPairing.nonempty_adjunctionChain`). The 1-morphism
`coev` is the dual, twisted by left duals, of the opposite of the coevaluation twisted by
right duals; the latter is a module category over `Cᵐᵒᵖ ⊠ C` on which projective objects
act by projective objects. -/
theorem exists_adjunctionChain_evaluation_coevaluation [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (E E' : FinTensorCat.{w, w, w + 1} k) (P : Product C C.mop E) (P' : Product C.mop C E')
      (coev : FinBimodCat k (vect k) E'),
      Nonempty (Bicategory.Equivalence coev P'.coevaluation) ∧
        Nonempty (FinBimodCat.AdjunctionChain P.evaluation) ∧
          Nonempty (FinBimodCat.AdjunctionChain coev) := by
  obtain ⟨E, ⟨P⟩⟩ := exists_product C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product C.mop C
  have hev := P.projective_evaluation_actionObj
  have hcoev := P'.coevaluation.projective_dualOp'_actionObj
    P'.projective_coevaluation_actionObj
  obtain ⟨D⟩ := P.evaluation.nonempty_dualPairing_dualOp hev
  obtain ⟨D'⟩ := P'.coevaluation.dualOp'.nonempty_dualPairing_dualOp hcoev
  exact ⟨E, E', P, P', P'.coevaluation.dualOp'.dualOp,
    P'.coevaluation.nonempty_equivalence_dualOp_dualOp',
    (D.nonempty_adjunctionChain hev (P.evaluation.projective_dualOp_actionObj hev)).1,
    (D'.nonempty_adjunctionChain hcoev
      (P'.coevaluation.dualOp'.projective_dualOp_actionObj hcoev)).2⟩

end FinTensorCat

end TensorCat
