import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Functors that are right exact up to a shift

Let `R` have a left adjoint, and let it send each object of degrees at most zero to an object
bounded above.  Then it does so with one bound.  To be bounded above may be tested on maps from some
objects to the values of a family of functors.  Then it is enough that these functors come from
functors on the source whose values at objects of degrees at most zero have a part of positive
degrees that `R` kills.

## Main results

* `CategoryTheory.Triangulated.TStructure.exists_forall_le`: one bound for a class of objects.
* `CategoryTheory.Triangulated.TStructure.exists_forall_le_of_truncGT`: the criterion.
-/

universe w

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (T : TStructure D)

/-- Retracts of objects of degrees at most `n` are of degrees at most `n`. -/
theorem le_of_retract {X Y : D} (r : Retract X Y) {n : ℤ} (h : T.le n Y) : T.le n X := by
  refine (T.le_iff_isLE X n).2 ((T.isLE_iff_orthogonal n (n + 1) rfl X).2 fun Z f hZ => ?_)
  have : T.IsLE Y n := ⟨h⟩
  exact (cancel_epi r.r).1 ((T.zero (r.r ≫ f) n (n + 1)).trans comp_zero.symm)

/-- **One bound above for a class of objects.**  If a functor sends every object of a class closed
under countable coproducts to one bounded above, then it does so with one bound. -/
theorem exists_forall_le [HasZeroMorphisms C] [HasCoproducts.{w} C] {F : C ⥤ D}
    {P : ObjectProperty C} (hP : ∀ X : ULift.{w} ℕ → C, (∀ n, P (X n)) → P (∐ X))
    (h : ∀ X, P X → ∃ n, T.le n (F.obj X)) : ∃ n, ∀ X, P X → T.le n (F.obj X) := by
  by_contra! hn
  choose X hX hn using fun n : ℕ => hn n
  let G (n : ULift.{w} ℕ) : C := X n.down
  obtain ⟨n, hn'⟩ := h (∐ G) (hP G fun j => hX j.down)
  let m : ULift.{w} ℕ := ⟨n.toNat⟩
  let r : Retract (G m) (∐ G) := ⟨Sigma.ι G m, Sigma.π G m, Sigma.ι_π_eq_id G m⟩
  exact hn n.toNat (T.le_of_retract (r.map F) (T.le_monotone (by lia) _ hn'))

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- Coproducts of objects of degrees at most `n` are of degrees at most `n`. -/
theorem le_sigma {J : Type*} {n : ℤ} (X : J → C) [HasCoproduct X] (hX : ∀ j, t.le n (X j)) :
    t.le n (∐ X) := by
  refine (t.le_iff_isLE _ n).2 ((t.isLE_iff_orthogonal n (n + 1) rfl _).2 fun Z f hZ =>
    Sigma.hom_ext _ _ fun j => ?_)
  have : t.IsLE (X j) n := ⟨hX j⟩
  exact (t.zero (Sigma.ι X j ≫ f) n (n + 1)).trans comp_zero.symm

/-- **A criterion for right exactness up to a shift.**  Let `R` have a left adjoint `L`, let it
carry functors `Φ x j` to functors `W x j`, and let it kill the part of positive degrees of
`Φ x j F` for `F` of degrees at most zero.  Assume that there are no maps from `L K`, for certain
`K`, to objects of very low degrees, and that `M` is bounded above if, for each `x` and each such
`K`, the maps from `K` to the shifts of all `W x j M` vanish above one degree.  Then `R` raises
degrees by a bounded number. -/
theorem exists_forall_le_of_truncGT [HasCoproducts.{w} C] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
    [R.CommShift ℤ] [R.IsTriangulated] {P : ObjectProperty D}
    (hP : ∀ K, P K → ∃ a : ℤ, ∀ N, t.IsLE N a → ∀ f : L.obj K ⟶ N, f = 0) {ι : Type*}
    {J : ι → Type*} {Φ : ∀ x, J x → C ⥤ C} {W : ∀ x, J x → D ⥤ D}
    (e : ∀ x j F, Nonempty (R.obj ((Φ x j).obj F) ≅ (W x j).obj (R.obj F)))
    (hΦ : ∀ x j F, t.le 0 F → IsZero (R.obj ((t.truncGT 0).obj ((Φ x j).obj F))))
    (hT : ∀ M, (∀ x K, P K → ∃ b : ℤ, ∀ j, ∀ i > b, Subsingleton (K⟦-i⟧ ⟶ (W x j).obj M)) →
      ∃ n, T.le n M) :
    ∃ n : ℤ, ∀ F, t.le 0 F → T.le n (R.obj F) := by
  refine T.exists_forall_le (P := t.le 0) (fun X hX => t.le_sigma X hX) fun F hF =>
    hT _ fun x K hK => ?_
  obtain ⟨a, ha⟩ := hP K hK
  refine ⟨-a, fun j i hi => ?_⟩
  let G := (Φ x j).obj F
  have : IsIso (R.map ((t.truncLEι 0).app G)) := (Triangle.isZero₃_iff_isIso₁ _
    (R.map_distinguished _ (t.triangleLEGT_distinguished 0 G))).1 (hΦ x j F hF)
  have : t.IsLE (((t.truncLE 0).obj G)⟦i⟧) a :=
    have := t.isLE_shift ((t.truncLE 0).obj G) 0 i (-i)
    t.isLE_of_le _ (-i) a (by lia)
  have : Subsingleton (L.obj K ⟶ ((t.truncLE 0).obj G)⟦i⟧) :=
    ⟨fun f g => (ha _ this f).trans (ha _ this g).symm⟩
  exact ((((asIso (R.map ((t.truncLEι 0).app G)) ≪≫ (e x j F).some).homToEquiv.symm.trans
    ((shiftEquiv D i).symm.toAdjunction.homEquiv _ _)).trans
      ((R.commShiftIso i).app _).symm.homToEquiv).trans
        (adj.homEquiv _ _).symm).subsingleton_congr.2 this

end CategoryTheory.Triangulated.TStructure
