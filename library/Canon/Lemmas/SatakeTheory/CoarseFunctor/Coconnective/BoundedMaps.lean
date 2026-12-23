import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Objects that see an object as bounded below

An object `K` of a triangulated category sees `M` as bounded below if its suspensions of high order
have only zero maps to `M`. If a family of compact generators of `C` sees `R M` as bounded below,
for a conservative right adjoint `R : D ⥤ C` that preserves coproducts, then so does every compact
object of `D` for `M`.

## Main results

* `SatakeTheory.CoarseFunctor.boundedMapsTo`
* `SatakeTheory.CoarseFunctor.boundedMapsTo_of_adjunction`
-/

universe w

noncomputable section

open CategoryTheory Limits Pretriangulated Triangulated CompactThick ZeroObject

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasShift C ℤ]
  [HasShift D ℤ]

/-- The objects whose suspensions of high order have only zero maps to `M`. -/
def boundedMapsTo (M : C) : ObjectProperty C :=
  fun K => ∃ b : ℤ, ∀ n, b < n → ∀ f : K⟦n⟧ ⟶ M, f = 0

/-- The property does not change along isomorphisms of the target. -/
theorem boundedMapsTo_of_iso {M N K : C} (e : M ≅ N) (h : boundedMapsTo M K) : boundedMapsTo N K :=
  h.imp fun _ hb n hn _ => (cancel_mono e.inv).1 ((hb n hn _).trans zero_comp.symm)

instance (M : C) : (boundedMapsTo M).IsStableUnderRetracts where
  of_retract := by
    rintro K L r ⟨b, hb⟩
    refine ⟨b, fun n hn f => ?_⟩
    have h := hb n hn (r.r⟦n⟧' ≫ f)
    rw [← Category.id_comp f, ← (shiftFunctor C n).map_id, ← r.retract, Functor.map_comp,
      Category.assoc, h, comp_zero]

instance [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (M : C) :
    (boundedMapsTo M).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, 0, fun n _ _ =>
    ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _⟩
  isStableUnderShiftBy m := ⟨by
    rintro K ⟨b, hb⟩
    refine ⟨b - m, fun n hn f => ?_⟩
    exact (cancel_epi ((shiftFunctorAdd C m n).hom.app K)).1
      ((hb (m + n) (by lia) _).trans comp_zero.symm)⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨max a b, fun n hn f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ (Triangle.shift_distinguished _ hT n) f
      (ha n (by lia) _)
    exact (congrArg (_ ≫ ·) (hb n (by lia) g)).trans comp_zero

/-- Compact objects see a coproduct of copies of an object as bounded below if they do so for the
object. -/
theorem boundedMapsTo_of_isColimit [∀ n : ℤ, (shiftFunctor C n).Additive] {K N V : C}
    (hK : factorsFiniteSums.{w} C K) (h : boundedMapsTo N K) {B : Type w} [HasCoproducts.{w} C]
    {i : B → (N ⟶ V)} (hi : IsColimit (Cofan.mk V i)) : boundedMapsTo V K := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun n hn f => ?_⟩
  let e : V ≅ ∐ fun _ : B => N := hi.coconePointUniqueUpToIso (coproductIsCoproduct _)
  obtain ⟨s, hs⟩ := (factorsFiniteSums.{w} C).le_shift n K hK (fun _ : B => N) (f ≫ e.hom)
  refine (cancel_mono e.hom).1 (hs.symm.trans (Eq.trans ?_ zero_comp.symm))
  rw [sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← Category.assoc, hb n hn ((f ≫ e.hom) ≫ _), zero_comp]

variable {F : C ⥤ D} [F.CommShift ℤ] {R : D ⥤ C} (adj : F ⊣ R)

include adj in
/-- The property is compatible with adjunctions. -/
theorem boundedMapsTo_obj_iff {K : C} {M : D} :
    boundedMapsTo M (F.obj K) ↔ boundedMapsTo (R.obj M) K := by
  refine exists_congr fun b => forall₂_congr fun n _ => ?_
  let e := (((F.commShiftIso n).app K).homFromEquiv (Z := M)).symm.trans (adj.homEquiv (K⟦n⟧) M)
  refine ⟨fun h f => ?_, fun h f => e.injective ((h _).trans (h _).symm)⟩
  exact e.symm.injective ((h _).trans (h _).symm)

variable [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D] [LocallySmall.{w} D]
  [R.Additive] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]

include adj in
/-- **Compact objects see an object as bounded below** if the images of compact generators under a
left adjoint do. -/
theorem boundedMapsTo_of_adjunction (hR : ∀ X, IsZero (R.obj X) → IsZero X) {ι : Type w}
    {G : ι → C} (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {M : D}
    (h : ∀ i, boundedMapsTo (R.obj M) (G i)) {K : D} (hK : factorsFiniteSums.{w} D K) :
    boundedMapsTo M K := by
  refine prop_of_factorsFiniteSums (fun i => F.obj (G i)) (boundedMapsTo M)
    (fun i => factorsFiniteSums_obj adj (hG i)) (fun i => (boundedMapsTo_obj_iff adj).2 (h i))
    (fun X hX => hR X (hgen _ fun i n f => (adj.homEquiv _ _).symm.injective ?_)) hK
  refine (cancel_epi ((F.commShiftIso n).inv.app (G i))).1 ?_
  exact (hX i n _).trans (hX i n _).symm

end SatakeTheory.CoarseFunctor

end
