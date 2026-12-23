import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeForms
import Canon.Lemmas.MainEquivalence.CurveClasses.LoopClasses
import Canon.Lemmas.MainEquivalence.Regular.OppositeForms
import Canon.Lemmas.MainEquivalence.Transversality.RegularPoints

/-!
# Two degrees of a bundle differ by a sum of coroots

Let two rational reductions of a bundle on a curve to a Borel subgroup be given. Their points at the
places differ by one point of the group over the field of functions, up to integral points. The
classes of this point modulo coroots are those of a point of the torus, so their sum is zero.

## Main results

* `HopfAlgebra.CellDatum.BorelForm.loopClass_eq`, `HopfAlgebra.CellDatum.BorelForm.degree_sub_mem`
* `SatakeTheory.MainEquivalence.IsDegree.sub_mem`: **degrees are unique modulo coroots.**
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries AlgebraicSet CurveField

universe u

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Field F] [Algebra k F] [IsCurveField k F] {ι Y : Type*} {X : Type u}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- **The class of the point by which two forms differ at one place.** Let two forms over a Borel
subgroup differ by one point of the group over the function field, up to integral points away from a
place. Then the class at this place is the difference of the degrees. -/
theorem BorelForm.loopClass_eq (hsurj : Function.Surjective D.torus)
    {κ : LoopGroup k H k →* Multiplicative ((X →+ ℤ) ⧸
      AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom))}
    (h₁ : ∀ c ∈ (ArcGroup.toLoopGroup k H k).range, κ c = 1) (h₂ : ∀ i r, κ (D.x i r) = 1)
    (h₃ : ∀ y, κ (D.tpow (ofAdd y)) = ofAdd ↑(D.P.toLinearMap.flip y).toAddMonoidHom)
    {β β' : D.BorelForm F b} {g : Points k H F} {x : Place k F}
    (h : ∀ y ≠ x, (β.point y)⁻¹ * g * β'.point y ∈ integralPoints k H y) {e : F →ₐ[k] k⸨X⸩}
    (he : ∀ f ≠ 0, (e f).order = ord x f) :
    κ (pointsMap k H e ((β.point x)⁻¹ * g * β'.point x)) = ofAdd ↑(β.degree - β'.degree) := by
  let N := AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)
  obtain ⟨c, a, t', a', hg⟩ := D.exists_mul_constant_eq_cellPt g
  have hne (t : Multiplicative X →* F) (χ) : t χ ≠ 0 := (t.toHomUnits χ).ne_zero
  let o (x : Place k F) (t : Multiplicative X →* F) : X →+ ℤ :=
    { toFun χ := ord x (t (ofAdd χ))
      map_zero' := by simp
      map_add' χ χ' := by rw [ofAdd_add, map_mul, ord_mul _ (hne t _) (hne t _)] }
  have key (y : Place k F) {e : F →ₐ[k] k⸨X⸩} (he : ∀ f ≠ 0, (e f).order = ord y f) :
      κ (pointsMap k H e ((β.point y)⁻¹ * g * β'.point y)) =
        ofAdd ↑(o y t' + o y (β'.torus y) - o y (β.torus y)) := by
    let κ' := κ.comp (pointsMap k H e)
    have ht (t : Multiplicative X →* F) : κ' (D.tor t) = ofAdd ↑(o y t) := by
      obtain ⟨z, hz, c, hc, h⟩ := D.exists_coweight he t
      refine (congrArg κ h).trans ?_
      rw [map_mul, h₁ c (D.torusArcs_le_range hc), mul_one, h₃]
      exact congrArg (fun l : X →+ ℤ ↦ ofAdd (l : (X →+ ℤ) ⧸ N))
        (AddMonoidHom.ext fun χ ↦ (hz χ).symm)
    have hx (i : ι) (r : F) : κ' (D.x i r) = 1 := (congrArg κ (D.map_x e i r)).trans (h₂ i _)
    have hβ (β : D.BorelForm F b) : κ' (β.point y) = ofAdd ↑(o y (β.torus y)) := by
      have h : D.rootSubgroup {i | b.IsPos i} ≤ κ'.ker := (Subgroup.closure_le _).2 (by
        rintro _ ⟨i, -, r, rfl⟩
        exact hx i r)
      rw [BorelForm.point, map_mul, ht, show κ' (β.unipotent y) = 1 from h (β.unipotent_mem y),
        one_mul]
    have hg' : κ' g = ofAdd ↑(o y t') := by
      have hl (l : List ι) : κ' (l.map fun i ↦ D.x i (a' i)).prod = 1 := by
        rw [map_list_prod, List.map_map]
        exact List.prod_eq_one (by simp [hx])
      have hc : κ' (pointsMap k H (Algebra.ofId k F) (D.cellPt c a)) = 1 := by
        refine h₁ _ ?_
        rw [pointsMap_pointsMap_apply, Subsingleton.elim (e.comp _) (Algebra.ofId k _)]
        exact constant_mem_range _
      have h := congrArg κ' hg
      rw [map_mul, hc, mul_one] at h
      have h' : D.cellPt t' a' = (D.lneg.map fun i ↦ D.x i (a' i)).prod * D.tor t' *
        (D.lpos.map fun i ↦ D.x i (a' i)).prod := rfl
      rw [h, h', map_mul, map_mul, hl, hl, ht, one_mul, mul_one]
    change κ' _ = _
    rw [map_mul, map_mul, map_inv, hβ, hβ, hg', QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
      ofAdd_sub, ofAdd_add, div_eq_inv_mul, mul_assoc]
  have hN (y : Place k F) (hy : y ≠ x) : o y t' + o y (β'.torus y) - o y (β.torus y) ∈ N := by
    obtain ⟨e, he⟩ := exists_laurentExpansion y
    exact (QuotientAddGroup.eq_zero_iff _).1 (ofAdd.injective ((key y he).symm.trans
      (h₁ _ ((mem_integralPoints_iff he).1 (h y hy)))))
  have hfin : {x | o x t' ≠ 0}.Finite := by
    have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
      .of_surjective (D.torus : H →ₐ[k] AddMonoidAlgebra k X) hsurj
    refine (finite_setOf_exists_notMem (AddMonoidAlgebra.lift k F X t')).subset fun x hx ↦
      by_contra fun h ↦ hx (AddMonoidHom.ext fun χ ↦ ?_)
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at h
    have h₁ (χ : X) : 0 ≤ o x t' χ :=
      (mem_ring_iff x (hne t' _)).1 (by simpa using h (AddMonoidAlgebra.single χ 1))
    have h₂ := h₁ (-χ)
    rw [map_neg, Left.nonneg_neg_iff] at h₂
    exact le_antisymm h₂ (h₁ χ)
  have hfin' (β : D.BorelForm F b) : {x | o x (β.torus x) ≠ 0}.Finite :=
    β.finite_torus.subset fun x hx h ↦ hx (AddMonoidHom.ext fun χ ↦ by simp [o, h])
  have hβ (β : D.BorelForm F b) : ∑ᶠ x, o x (β.torus x) = -β.degree := by
    ext χ
    refine ((AddMonoidHom.eval χ).map_finsum (hfin' β)).trans ?_
    exact (neg_neg _).symm
  have ht : ∑ᶠ x, o x t' = 0 := by
    ext χ
    exact ((AddMonoidHom.eval χ).map_finsum hfin).trans (finsum_ord_eq_zero k _)
  have hsum : ∑ᶠ y, (o y t' + o y (β'.torus y) - o y (β.torus y)) = β.degree - β'.degree := by
    rw [finsum_sub_distrib (.fun_add hfin (hfin' β')) (hfin' β), finsum_add_distrib hfin (hfin' β'),
      hβ, hβ, ht]
    abel
  rw [key x he, ← hsum]
  exact congrArg ofAdd (((QuotientAddGroup.mk' N).map_finsum
    (.fun_sub (.fun_add hfin (hfin' β')) (hfin' β))).trans (finsum_eq_single _ x fun y hy ↦
      (QuotientAddGroup.eq_zero_iff _).2 (hN y hy))).symm

/-- **The degrees of forms of one bundle** over a Borel subgroup differ by a sum of coroots. -/
theorem BorelForm.degree_sub_mem [NeZero (2 : k)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]
    (hsurj : Function.Surjective D.torus) {β β' : D.BorelForm F b} {g : Points k H F}
    (h : ∀ x, (β.point x)⁻¹ * g * β'.point x ∈ integralPoints k H x) :
    β.degree - β'.degree ∈
      AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom) := by
  obtain ⟨κ, h₁, h₂, h₃⟩ := D.exists_loopClass b hsurj
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (Place k F)
  · have h : β.degree - β'.degree = 0 := by ext; simp [BorelForm.degree, finsum_of_isEmpty]
    exact h ▸ zero_mem _
  obtain ⟨e, he⟩ := exists_laurentExpansion x
  refine (QuotientAddGroup.eq_zero_iff _).1 (ofAdd.injective ?_)
  exact (loopClass_eq hsurj h₁ h₂ h₃ (fun y _ ↦ h y) he).symm.trans
    (h₁ _ ((mem_integralPoints_iff he).1 (h x)))

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement Opposite
open SatakeTheory.CoarseFunctor.Presentation (restriction)

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (2 : k)] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {ι Y : Type*}
  {Λ : Type u} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} [Finite ι]
  [D.P.IsReduced] [Module.Finite ℤ Λ] {d d' : Λ →+ ℤ}

/-- **Two degrees of a bundle** differ by a sum of coroots. -/
theorem IsDegree.sub_mem (hD : Function.Surjective D.torus) (h : IsDegree b T d)
    (h' : IsDegree b T d') :
    d - d' ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨β, rfl, hβ⟩ := h.exists_borelForm
  obtain ⟨β', rfl, hβ'⟩ := h'.exists_borelForm
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))
  obtain ⟨q, hq⟩ := hβ B
  obtain ⟨q', hq'⟩ := hβ' B
  obtain ⟨g, hg, -⟩ := B.family.P.existsUnique_act_eq q.eval q'.eval fun a ↦
    (q.eval_algebraMap a).trans (q'.eval_algebraMap a).symm
  refine CellDatum.BorelForm.degree_sub_mem hD (g := g) fun x ↦ (hq x).mem_integralPoints ?_
  have h : q.act g = q' := by
    obtain ⟨e, he⟩ := q'
    obtain rfl : _ = e := hg
    rfl
  rw [BunG.TwoChartTorsor.RationalPoint.act_act, mul_assoc, mul_inv_cancel_left,
    ← BunG.TwoChartTorsor.RationalPoint.act_act, h]
  exact hq' x

end SatakeTheory.MainEquivalence

end
