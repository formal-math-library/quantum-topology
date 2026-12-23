import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps
import Canon.Lemmas.StatementNotions.Supercohomology.ProductPassage

/-!
# Morphisms of relative tensor products and passages

A relative tensor product of two morphisms keeps the passages of the second factors if the second
morphism does.
-/

universe v v₁ v'

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (restricted)
open UniversalMonoid (word)

variable {ι : Type}

namespace KappaPassage

section Product

variable {E : Type v} [Category.{0} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [IsMultifusion ℂ E] {E₁ : Type v₁} [Category.{0} E₁] [Preadditive E₁]
  [Linear ℂ E₁] [MonoidalCategory E₁] [BraidedCategory E₁] [IsMultifusion ℂ E₁] {E' : Type v'}
  [Category.{0} E'] [Preadditive E'] [Linear ℂ E'] [MonoidalCategory E'] [BraidedCategory E']
  {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear ℂ] {s : E ⥤ E₁} [s.Braided] [s.Additive]
  [s.Linear ℂ] {t₁ : E₁ ⥤ E'} [t₁.Braided] [t₁.Additive] [t₁.Linear ℂ]
  {X : CentralCat.{0, 0} ℂ ι E} {Y : CentralCat.{0, 0} ℂ ι E₁} {V W : CentralCat.{0, 0} ℂ ι E'}
  {F : FermionLines E'} {w : ℂ} {P : KappaPassage V F w} {Q : KappaPassage W F w}
  {q : ι → ZMod 2} {Ψ : V ⟶ W}

/-- The comparison of the lines of a relative tensor product of morphisms. -/
theorem word_lineMap (Ψ : V ⟶ W) (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom]
    (Φ : X ⟶ restricted s Y) {i j : ι} (x : (productOver X t V).toGrayCat.hom i j) (b : ZMod 2)
    (r : ℂ) : IsPairWord (X := Y) (D := restricted t₁ W)
      ((((mapOver f Φ Ψ).functor.fn i j).map x x).obj (lineAt (productOver X t V) F x b))
      (lineAt (productOver Y t₁ W) F ((mapOver f Φ Ψ).functor.obj i j x) b)
      (cell (r • (lineMap (mapOver f Φ Ψ) F x b).hom)) 1
      (cell (r • (lineMap Ψ F (secondObj x) b).hom)) := by
  refine ((((liesOver_mapOver f Φ Ψ j (F.line b)).actLeft
    ((mapOver f Φ Ψ).functor.obj i j x)).cast (Functor.congr_obj
      ((mapOver f Φ Ψ).functor.actLeft_comp_fn x) _).symm rfl).comp (word_smul_id _ r)).congr
        ?_ ?_ ?_
  · exact mul_smul_id (cell_lineMap (mapOver f Φ Ψ) x b).symm r rfl
  · rw [map_one, one_mul]
  · exact mul_smul_id (cell_lineMap Ψ (secondObj x) b).symm r (secondArrow_lineAt F _ b)

/-- Relative tensor products of morphisms keep the passages of the second factors. -/
theorem IsMap.product (h : IsMap q P Q Ψ) (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom]
    (Φ : X ⟶ restricted s Y) :
    IsMap q (P.product (X := X) (t := t)) (Q.product (X := Y) (t := t₁)) (mapOver f Φ Ψ) where
  kappa i := Pair.ext' (Φ.functor.obj_unit i) (h.kappa i)
  degree x := h.degree (secondObj x)
  pass {i j x y} p := by
    let Θ := mapOver f Φ Ψ
    have hk (i : ι) : Θ.functor.obj i i (P.toInvolutions.product.kappa i) =
        Q.toInvolutions.product.kappa i := Pair.ext' (Φ.functor.obj_unit i) (h.kappa i)
    have h₁ := ((P.word_passPair p).map Φ (spread f Ψ)).cast rfl (LinearTwoFun.map_comp _ _ _)
    have h₂ := (word_lineMap (F := F) Ψ f Φ ((productOver X t V).toGrayCat.tensor
      (P.toInvolutions.product.kappa i) y) (P.degree (secondObj x) + P.degree (secondObj y))
        (sign ((P.degree (secondObj x) + P.degree (secondObj y)) * q j))).whiskerLeft
          (((Θ.functor.fn i j).map _ _).obj (P.toInvolutions.product.before p))
    refine (Q.word_passPair (((Θ.functor.fn i j).map x y).obj p)).eq (pairWord_rename (h₁.comp h₂)
      (Involutions.obj_tensor_kappa hk x) (Involutions.obj_tensor_kappa hk y)
      (Involutions.word_map_after hk p) ?_) ?_ (h.pass (secondArrow p))
    · refine word_comp_congr (Involutions.word_map_before hk p) ?_
      exact word_lineAt_congr F (Involutions.obj_tensor_kappa hk y)
        (h.degree_add (secondObj x) (secondObj y)).symm
    · simp only [map_one, one_mul]

end Product

end KappaPassage

end StatementNotions
