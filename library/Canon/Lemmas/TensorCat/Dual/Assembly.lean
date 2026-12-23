/-
Full dualizability of a separable tensor category from adjoints of the evaluation and of
the coevaluation.
-/
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.SemisimpleProduct
import Canon.Lemmas.TensorCat.Dual.SemisimpleVect
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimodule
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimoduleMirror
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.TC.Dualizable

/-!
# Assembly of a full dualizability structure

Let `C` be a separable tensor category over a perfect field. The dual of `C` in the
3-category of finite tensor categories is its monoidal opposite `Cᵐᵒᵖ`; the evaluation and
the coevaluation are the category `C` itself, acted on by `C ⊠ Cᵐᵒᵖ` and by `Cᵐᵒᵖ ⊠ C`
(`TensorCat.FinTensorCat.Product.evaluation`, `TensorCat.FinTensorCat.Product.coevaluation`).

* `TensorCat.FinTensorCat.nonempty_fullDualizability_of_adjunction`: if the evaluation and
  the coevaluation each have an adjoint 1-morphism with a semisimple underlying category,
  then `C` is fully dualizable.

The two zigzag composites are identity bimodule categories
(`TensorCat.FinTensorCat.nonempty_composite_zigzag`,
`TensorCat.FinTensorCat.nonempty_composite_zigzagMirror`). An adjunction between semisimple
bimodule categories whose composites are semisimple extends to an infinite chain of
adjunctions, the units and counits of which have all their adjoints
(`TensorCat.FinBimodCat.Adjunction.exists_adjunctionChain`); the composites that occur are
semisimple because `C` is separable
(`TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable`) or because they are taken
over the category of vector spaces (`TensorCat.FinBimodCat.Composite.isSemisimple_of_vect`).
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinBimodCat

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

/-- An adjunction of finite semisimple bimodule categories gives an infinite chain of
adjunctions with adjoints of all orders. Let `F ⊣ G` be an adjunction of 1-morphisms
`F : A → B` and `G : B → A` of the 3-category of finite tensor categories, and assume that
`A`, `B`, `F`, `G`, the composites `GF` and `FG` and every composite of `GF` with `F` on
either side are semisimple. Then `F` is part of an infinite chain of adjunctions of
1-morphisms, the constant chain `⋯ ⊣ F ⊣ G ⊣ F ⊣ G ⊣ ⋯` made of the given adjunction and of
the adjunction `G ⊣ F` of `Adjunction.exists_swap`, and the unit and the counit of every
adjunction of the chain are part of infinite chains of adjunctions of 2-morphisms
(Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder). This is the condition that full
dualizability asks of the evaluation and of the coevaluation. -/
theorem Adjunction.exists_adjunctionChain (adj : Adjunction F G) [IsSemisimple A.carrier]
    [IsSemisimple B.carrier] [IsSemisimple F.carrier] [IsSemisimple G.carrier]
    [IsSemisimple adj.GF.carrier] [IsSemisimple adj.FG.carrier]
    (hX : ∀ X : FinBimodCat k A B, Nonempty (Composite adj.GF F X) → IsSemisimple X.carrier)
    (hY : ∀ X : FinBimodCat k B A, Nonempty (Composite G adj.GF X) → IsSemisimple X.carrier) :
    ∃ e : AdjunctionChain F, ∀ n : ℤ,
      FinTensorCat.FullDualizability.HasAdjointChains (e.adjunction n) ∧
        FinTensorCat.FullDualizability.HasAdjointChains (e.adjunction' n) := by
  obtain ⟨adj', hGF, hFG⟩ := adj.exists_swap hX hY
  have : IsSemisimple adj'.GF.carrier := hGF ▸ ‹IsSemisimple adj.FG.carrier›
  have : IsSemisimple adj'.FG.carrier := hFG ▸ ‹IsSemisimple adj.GF.carrier›
  exact ⟨⟨fun _ => F, fun _ => G, rfl, fun _ => adj, fun _ => adj'⟩, fun _ =>
    ⟨⟨adj.hasAdjointChain_unit, adj.hasAdjointChain_counit⟩,
      adj'.hasAdjointChain_unit, adj'.hasAdjointChain_counit⟩⟩

end FinBimodCat

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- A separable tensor category `C` over a perfect field is a fully dualizable object of the
3-category of finite tensor categories as soon as its evaluation `C ⊠ Cᵐᵒᵖ → Vect` and its
coevaluation `Vect → Cᵐᵒᵖ ⊠ C` each have an adjoint 1-morphism whose underlying category is
semisimple. The dual is the monoidal opposite of `C`. -/
theorem nonempty_fullDualizability_of_adjunction [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsSeparable k C.carrier)
    {E E' : FinTensorCat.{w, w, w + 1} k} (P : Product C C.mop E) (P' : Product C.mop C E')
    {G : FinBimodCat k (vect k) E} (adj : FinBimodCat.Adjunction P.evaluation G)
    (hG : IsSemisimple G.carrier) {G' : FinBimodCat k E' (vect k)}
    (adj' : FinBimodCat.Adjunction P'.coevaluation G') (hG' : IsSemisimple G'.carrier) :
    Nonempty C.FullDualizability := by
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hD : IsSeparable k C.mop.carrier := C.isSeparable_mop hC
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  have hV : IsSemisimple (vect k).carrier := fgModuleCat_isSemisimple
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  -- the first zigzag
  obtain ⟨W, ⟨T⟩⟩ := exists_product_of_isSemisimple C E'
  obtain ⟨T', hT⟩ := Product.exists_isAssociative P P' T
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨I, ⟨eI⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C) P'.coevaluation U T
  obtain ⟨J, ⟨eJ⟩⟩ :=
    FinBimodCat.exists_externalProduct P.evaluation (FinBimodCat.regular C) T' U'
  have hZ := nonempty_composite_zigzag hT hU hU' eI eJ
  -- the second zigzag
  obtain ⟨W₂, ⟨S⟩⟩ := exists_product_of_isSemisimple C.mop E
  obtain ⟨S', hS⟩ := Product.exists_isAssociative P' P S
  obtain ⟨V, hV₁⟩ := C.mop.exists_product_isRightUnit
  obtain ⟨V', hV₁'⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨I₂, ⟨eI₂⟩⟩ :=
    FinBimodCat.exists_externalProduct P'.coevaluation (FinBimodCat.regular C.mop) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C.mop) P.evaluation S V
  have hZ₂ := nonempty_composite_zigzagMirror hS hV₁ hV₁' eI₂ eJ₂
  -- the chains of adjunctions
  have hev : IsSemisimple P.evaluation.carrier := hCs
  have hcoev : IsSemisimple P'.coevaluation.carrier := hCs
  have hGF : IsSemisimple adj.GF.carrier :=
    FinBimodCat.Composite.isSemisimple_of_vect adj.compGF
  have hFG : IsSemisimple adj.FG.carrier :=
    FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD adj.compFG
  have hGF' : IsSemisimple adj'.GF.carrier :=
    FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC adj'.compGF
  have hFG' : IsSemisimple adj'.FG.carrier :=
    FinBimodCat.Composite.isSemisimple_of_vect adj'.compFG
  exact ⟨
    { dual := C.mop
      duality :=
        { prod := E
          prodPresentation := P
          prod' := E'
          prodPresentation' := P'
          ev := P.evaluation
          coev := P'.coevaluation
          zigzag := ⟨W, T, T', U, U', I, J, FinBimodCat.regular C, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩,
            hZ, ⟨Bicategory.Equivalence.id _⟩⟩
          zigzag' := ⟨W₂, S, S', V, V', I₂, J₂, FinBimodCat.regular C.mop, hS, hV₁, hV₁',
            ⟨eI₂⟩, ⟨eJ₂⟩, hZ₂, ⟨Bicategory.Equivalence.id _⟩⟩ }
      ev_chain := adj.exists_adjunctionChain
        (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
        (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
      coev_chain := adj'.exists_adjunctionChain
        (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c)
        (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c) }⟩

end FinTensorCat

end TensorCat
