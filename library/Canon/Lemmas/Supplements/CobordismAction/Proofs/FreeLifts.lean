import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FreeDiagram

/-!
# Lifts and free diagrams

Lifts of homotopy coherent transformations out of diagrams on `C × I` restrict to their values at an
object `c` of `C`, and further to a part of these.  This evaluation is a weak equivalence as soon as
restriction to the free diagrams on that part is one.

## Main results

* `Supplements.isWeakEquivalence_reindex_restrict_unit`: lifts on free diagrams.
* `Supplements.isWeakEquivalence_evaluation`: the evaluation of lifts.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace Supplements

variable {C I : Type} [SmallCategory C] [SmallCategory I] {c : C} {E D : C × I ⥤ SSet.{0}}
  (p : E ⟶ D) {S A B : I ⥤ SSet.{0}} (i : S ⟶ A) (r : A ⟶ B)

/-- Lifts on free diagrams are those on the generating parts. -/
theorem isWeakEquivalence_reindex_restrict_unit (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) {z : (coherentNat (freeAt c B) E) _⦋0⦌}
    {z' : (coherentNat B (CategoryTheory.Prod.sectR c I ⋙ E)) _⦋0⦌}
    (hz : (coherentNat.precomp (freeAt.unit c B) _).app _
      ((coherentNat.reindex (CategoryTheory.Prod.sectR c I) _ E).app _ z) = z') :
    IsWeakEquivalence (liftSpace.reindex (CategoryTheory.Prod.sectR c I) p (freeAt.map c i)
        (freeAt.map c r) z ≫
      liftSpace.restrict (Functor.whiskerLeft _ p) (i' := i) (r' := r) (freeAt.unit c S)
        (freeAt.unit c A) (freeAt.unit c B) rfl rfl hz) := by
  have hK {K : Type} [SmallCategory K] (F : K ⥤ SSet.{0}) {G : K ⥤ SSet.{0}}
      (hG : ∀ k, SSet.KanComplex (G.obj k)) : SSet.KanComplex (coherentNat F G) :=
    coherentNat.kanComplex_of_kanComplex hG
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hE' (k) : SSet.KanComplex ((CategoryTheory.Prod.sectR c I ⋙ E).obj k) := hE _
  have hD' (k) : SSet.KanComplex ((CategoryTheory.Prod.sectR c I ⋙ D).obj k) := hD _
  have := hK (freeAt c S) hE
  have := hK (freeAt c A) hE
  have := hK (freeAt c S) hD
  have := hK (freeAt c A) hD
  have := hK S hE'
  have := hK A hE'
  have := hK S hD'
  have := hK A hD'
  have := kanComplex_hoPullback (coherentNat.postcomp (freeAt c S) p)
    (coherentNat.precomp (freeAt.map c i) D)
  have := kanComplex_hoPullback
    (coherentNat.postcomp S (Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) p))
      (coherentNat.precomp i (CategoryTheory.Prod.sectR c I ⋙ D))
  have h (A : I ⥤ SSet.{0}) (G : C × I ⥤ SSet.{0}) : IsWeakEquivalence (coherentNat.reindex _ _ G ≫
      coherentNat.precomp (freeAt.unit c A) _) := freeAt.isWeakEquivalence_restrict c A G
  refine (congrArg IsWeakEquivalence (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)).mpr ?_
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (h A E) ?_ ?_ _ _
  · rw [Category.comp_id]
    exact isWeakEquivalence_id _
  · refine (congrArg IsWeakEquivalence (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)).mpr ?_
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (h S E) (h A D) (h S D) _ _

variable {p i r} {S₀ A₀ B₀ : C × I ⥤ SSet.{0}} {i₀ : S₀ ⟶ A₀} {r₀ : A₀ ⟶ B₀}
  {s : S ⟶ CategoryTheory.Prod.sectR c I ⋙ S₀} {a : A ⟶ CategoryTheory.Prod.sectR c I ⋙ A₀}
  {b : B ⟶ CategoryTheory.Prod.sectR c I ⋙ B₀}

/-- The evaluation of lifts on a part of the values at `c` is a weak equivalence if restriction to
the free diagrams on this part is. -/
theorem isWeakEquivalence_evaluation (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k))
    (h : i ≫ a = s ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) i₀)
    (h' : r ≫ b = a ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) r₀)
    {z : (coherentNat B₀ E) _⦋0⦌} {z' : (coherentNat B (CategoryTheory.Prod.sectR c I ⋙ E)) _⦋0⦌}
    (hz : (coherentNat.precomp b _).app _
      ((coherentNat.reindex (CategoryTheory.Prod.sectR c I) B₀ E).app _ z) = z')
    (k : freeAt.map c i ≫ freeAt.desc a = freeAt.desc s ≫ i₀)
    (k' : freeAt.map c r ≫ freeAt.desc b = freeAt.desc a ≫ r₀)
    (H : IsWeakEquivalence (liftSpace.restrict p (freeAt.desc s) (freeAt.desc a) (freeAt.desc b)
      k k' (z := z) rfl)) :
    IsWeakEquivalence (liftSpace.reindex (CategoryTheory.Prod.sectR c I) p i₀ r₀ z ≫
      liftSpace.restrict (Functor.whiskerLeft _ p) s a b h h' hz) := by
  have e := freeAt.unit_desc b
  have hz' : (coherentNat.precomp (freeAt.unit c B) _).app _
      ((coherentNat.reindex (CategoryTheory.Prod.sectR c I) _ E).app _
        ((coherentNat.precomp (freeAt.desc b) E).app _ z)) = z' := by
    rw [← hz]
    conv_rhs => rw [← e, coherentNat.precomp_comp]
    rfl
  refine (congrArg IsWeakEquivalence ?_).mp
    (H.comp (isWeakEquivalence_reindex_restrict_unit p i r hE hD hz'))
  let Φ := CategoryTheory.Prod.sectR c I
  have h₁ := liftSpace.restrict_reindex Φ p (freeAt.desc s) (freeAt.desc a) (freeAt.desc b) k k'
    (congrArg (Functor.whiskerLeft Φ) k) (congrArg (Functor.whiskerLeft Φ) k') (z := z) rfl rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ liftSpace.restrict
    (Functor.whiskerLeft Φ p) (freeAt.unit c S) (freeAt.unit c A) (freeAt.unit c B) rfl rfl hz')
      h₁).trans ((Category.assoc _ _ _).trans (congrArg _ ?_)))
  have l : i ≫ freeAt.unit c A ≫ Functor.whiskerLeft Φ (freeAt.desc a) =
      (freeAt.unit c S ≫ Functor.whiskerLeft Φ (freeAt.desc s)) ≫ Functor.whiskerLeft Φ i₀ := by
    rw [freeAt.unit_desc, freeAt.unit_desc, h]
  have l' : r ≫ freeAt.unit c B ≫ Functor.whiskerLeft Φ (freeAt.desc b) =
      (freeAt.unit c A ≫ Functor.whiskerLeft Φ (freeAt.desc a)) ≫ Functor.whiskerLeft Φ r₀ := by
    rw [freeAt.unit_desc, freeAt.unit_desc, h']
  have hz'' : (coherentNat.precomp (freeAt.unit c B ≫ Functor.whiskerLeft Φ (freeAt.desc b))
      (Φ ⋙ E)).app _ ((coherentNat.reindex Φ B₀ E).app _ z) = z' := by
    rw [e]
    exact hz
  exact (liftSpace.restrict_comp (Functor.whiskerLeft Φ p) _ _ _ _ _ _ _ _ _ _ l l' _ _
    hz'').symm.trans (liftSpace.restrict_congr _ (freeAt.unit_desc s) (freeAt.unit_desc a) e
      _ _ _ _ _ _)

end Supplements

end
