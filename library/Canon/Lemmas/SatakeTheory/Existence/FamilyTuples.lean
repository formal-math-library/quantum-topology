import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.LanglandsTheory.Family.PartsEdgeFills
import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition
import Canon.Lemmas.SatakeTheory.Existence.PositionSections
import Canon.Lemmas.SatakeTheory.Existence.ProductFibre

/-!
# Objects of a family over a tuple

Let operators select the positions of a tuple one by one, and let the spaces over the operations
lift backwards along the parts of these operators, as they do when forgetting positions changes
nothing at those that are left.  The fibre of the family on correspondences over the tuple is then,
by transport, the product of the fibres over the single positions.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main definitions and results

* `SatakeTheory.SelectsPosition f r`: the operator `f` forgets all positions but `r`.
* `SatakeTheory.hasProductFibre_family`: the fibre over the tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral
  (constantChain vertexBase vertexFamily vertexSections toFibre tupleFibre HasPartitionExtensions)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X Y : O}

variable (π) in
/-- An operator forgets all positions but one, which becomes the only position of its end. -/
structure SelectsPosition (f : X ⟶ Y) (r : Fin (π.obj X).card) : Prop where
  card_eq_one : (π.obj Y).card = 1
  eq_some_iff : ∀ {a s}, positionMap π f a = some s ↔ a = r

namespace SelectsPosition

variable {f : X ⟶ Y} {r : Fin (π.obj X).card} (h : SelectsPosition π f r)
include h

/-- The end has one position. -/
theorem eq (s s' : Fin (π.obj Y).card) : s = s' :=
  Fin.ext (by have := h.card_eq_one; omega)

/-- A part of the operator has one position at its level. -/
theorem card_leaves (x : SubOperation π (ComposableArrows.mk₁ f)) : x.leaves.card = 1 := by
  obtain ⟨i, l, b, hil, hlb, q⟩ := x
  refine Finset.card_eq_one.2 ?_
  rcases hlb.eq_or_lt with rfl | hlt
  · refine ⟨q, Finset.ext fun a => SubOperation.mem_leaves.trans ?_⟩
    rw [show (ComposableArrows.mk₁ f).map (homOfLE (le_refl l)) = 𝟙 _ from
      (ComposableArrows.mk₁ f).map_id l, positionMap_id, Option.some_inj, Finset.mem_singleton]
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ l b : Fin 2, l < b → l = 0 ∧ b = 1) l b hlt
    exact ⟨r, Finset.ext fun a => SubOperation.mem_leaves.trans
      (h.eq_some_iff.trans Finset.mem_singleton.symm)⟩

end SelectsPosition

variable {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  [Quasicategory B]

/-- The points over the parts of an operator that selects a position retract onto those over its
start, and the end becomes the position. -/
theorem SelectsPosition.exists_retraction {f : X ⟶ Y} {r : Fin (π.obj X).card}
    (h : SelectsPosition π f r) [InnerFibration p] (hW : leftFibrations (lift ω β))
    (hlow : LiftsAlongParts ω β (ComposableArrows.mk₁ f)) :
    ∃ (ret : partPoints ω (ComposableArrows.mk₁ f) ⟶
        partPoints ω (constantChain (levelTuple (ComposableArrows.mk₁ f) 0) 0))
      (g : partPoints ω (constantChain (levelTuple (ComposableArrows.mk₁ f) 1) 0) ⟶
        (positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0) (fun _ : PUnit.{1} => r) :
          SSet.{w})),
      ret ≫ vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0) =
          partPoints.base ω β (ComposableArrows.mk₁ f) ∧
        levelPoints ω (ComposableArrows.mk₁ f) 0 ≫ ret = 𝟙 _ ∧
        g ≫ (positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0)
            (fun _ : PUnit.{1} => r)).ι = levelPoints ω (ComposableArrows.mk₁ f) 1 ≫ ret ∧
        Descends p ((positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0)
            (fun _ : PUnit.{1} => r)).ι ≫
          vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0)) g := by
  have := quasicategory_tensor_NFin B
  let s : Fin (π.obj Y).card := ⟨0, by rw [h.card_eq_one]; exact one_pos⟩
  obtain ⟨ret, hret, hsect, hfst⟩ := exists_partRetraction h.card_leaves hW
    (hlow.lowering const_zero_le)
  obtain ⟨g, hg, hd⟩ := descends_retractedPosition (p := p) (r₀ := r) (r₁ := s) hret hfst
    inferInstance hW hsect (fun _ => h.eq _ _) (hlow.hasBackwardLifts _) (hlow.hasBackwardLifts _)
    (eq_startRoot h.card_leaves (x := levelPart 1 s) (h.eq_some_iff.2 rfl)).symm
  exact ⟨ret, g, hret, hsect, hg, hd⟩

/-- **Transport along an operator that selects a position restricts sections** to this position. -/
theorem SelectsPosition.exists_restriction {f : X ⟶ Y} {r : Fin (π.obj X).card}
    (h : SelectsPosition π f r) (hW : leftFibrations (lift ω β))
    (hlow : LiftsAlongParts ω β (ComposableArrows.mk₁ f)) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) [InnerFibration (correspondenceFamily.proj ω β p)]
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p)) :
    ∃ (g : partPoints ω (constantChain (nerveEquiv.symm Y) 0) ⟶
        (positionRegion ω (nerveEquiv.symm X) (fun _ : PUnit.{1} => r) : SSet.{w}))
      (hg : (g ≫ (positionRegion ω (nerveEquiv.symm X) fun _ : PUnit.{1} => r).ι) ≫
        vertexBase ω β (nerveEquiv.symm X) = vertexBase ω β (nerveEquiv.symm Y)),
      Descends p ((positionRegion ω (nerveEquiv.symm X) fun _ : PUnit.{1} => r).ι ≫
          vertexBase ω β (nerveEquiv.symm X)) g ∧
        ∀ F, IsAssociatedFunctor (correspondenceFamily.proj ω β p) (nerve.edgeMk f) F →
          AreNaturallyEquivalent (toFibre ω β p (nerveEquiv.symm X) ≫ F)
            (restriction p _ hg ≫ toFibre ω β p (nerveEquiv.symm Y)) := by
  have := hp.1
  have := quasicategory_tensor_NFin B
  obtain ⟨ret, g, hret, hsect, hg, hd⟩ := h.exists_retraction (p := p) hW hlow
  have hu : (g ≫ (positionRegion ω (nerveEquiv.symm X) fun _ : PUnit.{1} => r).ι) ≫
      vertexBase ω β (nerveEquiv.symm X) = vertexBase ω β (nerveEquiv.symm Y) := by
    refine (congrArg (· ≫ vertexBase ω β (nerveEquiv.symm X)) hg).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hret).trans ?_)
    exact partPoints.restrict_base ω β _ _
  refine ⟨g, hu, hd, fun F hF => ?_⟩
  have : ∀ σ₀ : ComposableArrows O 0, Quasicategory (tupleFibre ω β p σ₀) :=
    InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω β p)
  exact areNaturallyEquivalent_toFibre_transport ω β p ret hret hq hsect
    (fun e h he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (h ▸ hlow) he)))
    ((restriction_family _ _).trans
      (congrArg (fun j => j ▷ _ ≫ vertexFamily ω β p (nerveEquiv.symm X)) hg))
    (f := nerve.edgeMk f) rfl hF

/-- **The fibre of a family on correspondences over a tuple is the product of those over its
positions.** -/
theorem hasProductFibre_family {I : Type} {Y : I → O} {f : ∀ i, X ⟶ Y i}
    {r : I → Fin (π.obj X).card} (hr : Function.Bijective r)
    (hf : ∀ i, SelectsPosition π (f i) (r i)) (hW : leftFibrations (lift ω β))
    (hlow : ∀ i, LiftsAlongParts ω β (ComposableArrows.mk₁ (f i))) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) [InnerFibration (correspondenceFamily.proj ω β p)]
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p)) :
    HasProductFibre (correspondenceFamily.proj ω β p) f := by
  have := hp.1
  have := quasicategory_tensor_NFin B
  choose g hg hd ht using fun i => (hf i).exists_restriction hW (hlow i) hp hpart hq
  have : ∀ σ₀ : ComposableArrows O 0, Quasicategory (tupleFibre ω β p σ₀) :=
    InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω β p)
  exact HasProductFibre.of_model hq (V := vertexSections ω β p (nerveEquiv.symm X))
    (LevelFibre.isEquivalence_toFibre ω β p _ hp)
    (V' := fun i => vertexSections ω β p (nerveEquiv.symm (Y i)))
    (j' := fun i => toFibre ω β p (nerveEquiv.symm (Y i)))
    (fun i => LevelFibre.isEquivalence_toFibre ω β p _ hp)
    (isEquivalence_pi'_positions hr hd (fun _ => rfl) hg)
    fun i t => ht i _ ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩

end SatakeTheory

end
