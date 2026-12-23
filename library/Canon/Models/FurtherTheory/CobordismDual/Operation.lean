/-
The dual of a planar composition of complexes.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Models.FurtherTheory.CobordismDual.Complexes
import Canon.Models.FurtherTheory.CobordismDual.Planar

/-!
# Duality and the operation of a planar arc diagram on complexes

The dual of the complex that a planar arc diagram makes of complexes in its holes is the complex
that it makes of their duals.

## Main results

* `FurtherTheory.CobordismDual.nonempty_dualComplex_aboveComplexOp_iso`: this isomorphism.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Opposite Limits

variable {k : ℕ} {R : Type} [CommRing R] {c : ComplexShape ℤ}

section Functor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
variable (D : ArcDiagram ι ks k) (hD : D.IsDrawable)

/-- The operation of a planar arc diagram on shifted smoothings commutes with duality. -/
theorem shiftedDotOp_dualObj (X : ∀ i, ShiftedDotted R (ks i)) :
    (D.shiftedDotOp hD).obj (fun i => dualObj (X i)) = dualObj ((D.shiftedDotOp hD).obj X) :=
  ShiftedDotted.eq_of_obj_eq rfl (Finset.sum_neg_distrib _)

/-- The operation of a planar arc diagram on morphisms of degree `0` commutes with duality. -/
theorem shiftedDotOp_dualMap {X Y : ∀ i, ShiftedDotted R (ks i)} (f : X ⟶ Y) :
    (D.shiftedDotOp hD).map ((fun i => dualMap (f i) : ∀ i, dualObj (Y i) ⟶ dualObj (X i)) :
        (fun i => dualObj (Y i)) ⟶ fun i => dualObj (X i)) ≫
        eqToHom (shiftedDotOp_dualObj D hD X) =
      eqToHom (shiftedDotOp_dualObj D hD Y) ≫ dualMap ((D.shiftedDotOp hD).map f) :=
  ShiftedDotted.eqToHom_square _ _ _ _
    (heq_of_eq (dualHom_dotlMap D hD fun i => (f i).hom).symm)

end Functor

/-- The dual of a multiple is the multiple of the dual. -/
theorem dualMap_zsmul {X Y : ShiftedDotted R k} (n : ℤ) (f : X ⟶ Y) :
    dualMap (n • f) = n • dualMap f :=
  map_zsmul (AddMonoidHom.mk' (dualMap (X := X) (Y := Y)) dualMap_add) n f

/-- The summand of a complex that a summand of its dual comes from. -/
def undual {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}
    (x : ComplexSummand (dualComplex K)) : ComplexSummand K :=
  ⟨⟨x.1.1, fun h => x.1.2 (isZero_dualMat h)⟩, x.2⟩

/-- Different summands of the dual come from different summands. -/
theorem undual_injective {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c} :
    Function.Injective (undual (K := K)) := by
  rintro ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : p = q := congrArg Subtype.val h1
  obtain rfl := eq_of_heq h2
  rfl

/-- The identities of the summands of a dual complex are the duals of the identities. -/
theorem summandId_dualComplex {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}
    (x y : ComplexSummand (dualComplex K)) :
    summandId (dualComplex K) x y = dualMap (summandId K (undual y) (undual x)) := by
  classical
  by_cases h : x = y
  · subst h
    rw [summandId, summandId, dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, dualMap_id]
    rfl
  · rw [summandId, summandId, dif_neg h, dif_neg fun e => h (undual_injective e.symm), dualMap_zero]
    rfl

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
variable (D : ArcDiagram ι ks k) (hD : D.IsDrawable)

/-- **The dual of a planar composition of complexes** is the composition of their duals. -/
theorem nonempty_dualComplex_aboveComplexOp_iso (hc : StepsByOne c) (hc' : StepsByOne c.symm)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) c) (hΩ : ∀ i, boundedAbove (Ω i)) :
    Nonempty (D.aboveComplexOp hD hc' (fun i => dualComplex (Ω i))
        (fun i => boundedAbove_dualComplex (hΩ i)) ≅
      dualComplex (D.aboveComplexOp hD hc Ω hΩ)) := by
  classical
  let F := D.shiftedDotOp (R := R) hD
  have hF : IsSlotAdditive F := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence (T := fun r => AboveIndex Ω r)
    (O := fun r t => dualObj (F.obj fun i => ((Ω i).X (t.1 i).1).X (t.1 i).2))
    (fun r b => ⟨fun i => undual (b.1 i), b.2⟩) (fun r t => t)
    (fun r x y h => Subtype.ext (funext fun i => undual_injective
      (congrFun (congrArg Subtype.val h) i)))
    (fun r => Function.injective_id)
    (fun r b => eqToIso (shiftedDotOp_dualObj D hD fun i => ((Ω i).X (b.1 i).1).X (b.1 i).2))
    (fun r t => Iso.refl _) (fun r t ht => ?_) (fun r t ht => absurd rfl (ht t))
    (fun r s t t' => dualMap (aboveEntry F Ω t'.1 t.1))
    (fun r s hrs x y => ?_) (fun r s hrs t t' => ?_)⟩
  · by_cases h : ∃ i, IsZero ((dualMat (ks i) R).obj (op ((Ω i).X (t.1 i).1)))
    · obtain ⟨i, hi⟩ := h
      refine IsZero.of_iso ?_ (eqToIso (shiftedDotOp_dualObj D hD _)).symm
      exact (IsZero.iff_id_eq_zero _).2 ((F.map_id _).symm.trans (hF.map_eq_zero _ i
        ((IsZero.iff_id_eq_zero _).1 (Mat_.isZero_summand hi (t.1 i).2))))
    · push Not at h
      exact absurd rfl (ht ⟨fun i => ⟨⟨(t.1 i).1, h i⟩, (t.1 i).2⟩, t.2⟩)
  · refine (congrArg (· ≫ _) (boundedAboveOperation_d_eq hF hc' _ x y)).trans
      ((Preadditive.sum_comp _ _ _).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) (dualMap_sum _ _)).trans (Preadditive.comp_sum _ _ _)).symm))
    refine Finset.sum_congr rfl fun i _ => ?_
    let g : ∀ l, ((Ω l).X (undual (y.1 l)).1).X (undual (y.1 l)).2 ⟶
        ((Ω l).X (undual (x.1 l)).1).X (undual (x.1 l)).2 := fun l =>
      if l = i then summandD (Ω l) (undual (y.1 l)) (undual (x.1 l))
      else summandId (Ω l) (undual (y.1 l)) (undual (x.1 l))
    have hg : ∀ l, (if l = i then summandD (dualComplex (Ω l)) (x.1 l) (y.1 l)
        else summandId (dualComplex (Ω l)) (x.1 l) (y.1 l)) = dualMap (g l) := fun l => by
      by_cases hl : l = i
      · subst hl
        exact (if_pos rfl).trans (congrArg dualMap (if_pos rfl).symm)
      · exact ((if_neg hl).trans (summandId_dualComplex _ _)).trans
          (congrArg dualMap (if_neg hl).symm)
    refine (Preadditive.zsmul_comp _ _ _).trans ((congrArg (_ • ·)
      ((congrArg (· ≫ _) (congrArg F.map (funext hg))).trans (shiftedDotOp_dualMap D hD g))).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (dualMap_zsmul _ _)).trans
        (Preadditive.comp_zsmul _ _ _)).symm))
    by_cases h : ∀ l, l ≠ i → undual (y.1 l) = undual (x.1 l)
    · refine congrArg (· • _) (congrArg (fun n : ℤ => (-1 : ℤ) ^ n.natAbs)
        (Finset.sum_congr rfl fun l hl => ?_))
      exact congrArg (fun w : ComplexSummand (Ω l) => (w.1 : ℤ))
        (h l (Finset.mem_filter.1 hl).2.ne).symm
    · push Not at h
      obtain ⟨l, hl, h⟩ := h
      have h0 : dualMap (F.map (g : (fun l => ((Ω l).X (undual (y.1 l)).1).X (undual (y.1 l)).2) ⟶
          fun l => ((Ω l).X (undual (x.1 l)).1).X (undual (x.1 l)).2)) = 0 :=
        (congrArg dualMap (hF.map_eq_zero _ l ((if_neg hl).trans (dif_neg h)))).trans
          (dualMap_zero _ _)
      have h1 := (congrArg ((eqToIso (shiftedDotOp_dualObj D hD fun l =>
        ((Ω l).X (undual (x.1 l)).1).X (undual (x.1 l)).2)).hom ≫ ·) h0).trans comp_zero
      exact (congrArg (_ • ·) h1).trans ((smul_zero _).trans ((smul_zero _).symm.trans
        (congrArg (_ • ·) h1).symm))
  · exact (Category.comp_id _).trans ((congrArg dualMap
      (boundedAboveOperation_d_eq hF hc hΩ t' t)).trans (Category.id_comp _).symm)

end CobordismDual

end FurtherTheory
