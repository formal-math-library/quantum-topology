import Canon.Lemmas.InfinityCat.KanExtension.Dual
import Canon.Lemmas.InfinityCat.LevelPushExtension
import Canon.Lemmas.SatakeTheory.Tori.Lift.Collapse

/-!
# Extension over inner horns of a fibred category

In the base change of a fibred category to a chain the chains that miss a level other than a given
inner one include into the nerve by an inner anodyne extension: the objects of the next level are
pulled back to the given one, and this is inserted in a chain.

## Main results

* `SatakeTheory.LevelCategory.innerAnodyneExtensions_missing`
-/

universe u

open CategoryTheory SSet Simplicial Opposite FieldTheoryResults InfinityCat.KanExtension InfinityCat

namespace SatakeTheory.LevelCategory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {n : ℕ} (c : ComposableArrows O n)
  (π : D ⥤ O) [π.IsFibered]

/-- The pullbacks between two adjacent levels, as pushes in the opposite category. -/
noncomputable def levelPush (j : Fin n) :
    LevelPush (fun x : (LevelCategory c π)ᵒᵖ => x.unop.fst.rev) j fun _ => False :=
  have hle (a : (LevelCategory c π)ᵒᵖ) (ha : a.unop.fst.rev = j.castSucc) :
      j.succ.rev ≤ a.unop.fst := by
    rw [← Fin.rev_rev a.unop.fst, ha]
    exact Fin.rev_le_rev.2 j.castSucc_le_succ
  { lev_mono := fun f => Fin.rev_le_rev.2 (fst_le f.unop)
    push := fun a ha => op (exists_pull a.unop (hle a ha)).choose
    unit := fun a ha => (exists_pull a.unop (hle a ha)).choose_spec.choose.op
    lev_push := fun a ha => by
      rw [(exists_pull a.unop (hle a ha)).choose_spec.choose_spec.1, Fin.rev_rev]
    existsUnique_desc := fun a ha {b} g hb => by
      have h := (exists_pull a.unop (hle a ha)).choose_spec.choose_spec
      have := h.2
      obtain ⟨k, hk, huniq⟩ := existsUnique_comp_eq
        (exists_pull a.unop (hle a ha)).choose_spec.choose g.unop (by
          rw [h.1, ← Fin.rev_rev b.unop.fst]
          exact Fin.rev_le_rev.2 hb)
      exact ⟨k.op, Quiver.Hom.unop_inj hk, fun k' hk' => Quiver.Hom.unop_inj
        (huniq _ (congrArg Quiver.Hom.unop hk'))⟩
    nullPush := fun _ _ h => h.elim
    collapse := fun _ _ h => h.elim
    lev_nullPush := fun _ _ h => h.elim
    null_nullPush := fun _ _ h => h.elim
    existsUnique_descNull := fun _ _ h => h.elim }

/-- **The chains that miss a level other than a given inner one are inner anodyne among all.** -/
theorem innerAnodyneExtensions_missing {i : Fin (n + 1)} (hi₀ : i ≠ 0) (hi : i ≠ Fin.last n) :
    innerAnodyneExtensions (missing c π i).ι := by
  intro X S q hq
  have : InnerFibration q := ⟨hq⟩
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine ⟨fun {f v} sq => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, i.rev = j.succ :=
    ⟨_, (Fin.succ_pred i.rev fun h => hi (Fin.rev_injective (h.trans (Fin.rev_last n).symm))).symm⟩
  have hj' : j.succ ≠ Fin.last n := fun h => hi₀ (Fin.rev_injective
    ((hj.trans h).trans (Fin.rev_zero n).symm))
  let R := LevelPush.given (fun x : (LevelCategory c π)ᵒᵖ => x.unop.fst.rev) j fun _ => False
  have hR : R ≤ reverseSubcomplex (𝟭 (LevelCategory c π)ᵒᵖ) (missing c π i) := by
    rintro d x (⟨l, hl, h⟩ | h)
    · refine mem_missing_iff.2 ⟨l.rev, fun e => hl (by rw [← hj, ← e, Fin.rev_rev]), fun t e => ?_⟩
      exact h t.rev ((congrArg Fin.rev e).trans (Fin.rev_rev l))
    · exact (h 0).elim
  have hR' : ∀ d (x : (nerve (LevelCategory c π)).obj d), x ∈ (missing c π i).obj d →
      (opObjEquiv ((nerveReverseAlong (opOp (LevelCategory c π))).app d x) :) ∈ R.obj d := by
    intro d x hx
    obtain ⟨l, hl, h⟩ := mem_missing_iff.1 hx
    refine Or.inl ⟨l.rev, fun e => hl (Fin.rev_injective (e.trans hj.symm)), fun t e => ?_⟩
    exact h t.rev (Fin.rev_injective e)
  have := (levelPush c π j).innerAnodyneExtensions_given hj' (opFunctor.map q)
    (mem_innerFibrations _)
  have sq' : CommSq (Subcomplex.homOfLE hR ≫ reverseRestrict (𝟭 (LevelCategory c π)ᵒᵖ)
      (missing c π i) ≫ opFunctor.map f) R.ι (opFunctor.map q)
        (dual (𝟭 (LevelCategory c π)ᵒᵖ) v) := ⟨by
    ext d x
    exact congrArg opObjEquiv.symm (congrArg (fun φ => φ.app d (opObjEquiv
      ((reverseRestrict (𝟭 (LevelCategory c π)ᵒᵖ) (missing c π i)).app d ⟨x.1, hR _ x.2⟩))) sq.w)⟩
  refine ⟨⟨{ l := nerveReverseAlong (opOp (LevelCategory c π)) ≫ opFunctor.map sq'.lift ≫
                opFunctorCompOpFunctorIso.hom.app X
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · ext d ⟨x, hx⟩
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d ⟨_, hR' d x hx⟩) sq'.fac_left)).trans ?_
    exact congrArg (f.app d) (Subtype.ext
      (reverse_reverse (𝟭 (LevelCategory c π)ᵒᵖ) (opOp (LevelCategory c π)) rfl d x))
  · ext d x
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d (opObjEquiv
      ((nerveReverseAlong (opOp (LevelCategory c π))).app d x))) sq'.fac_right)).trans ?_
    exact congrArg (v.app d)
      (reverse_reverse (𝟭 (LevelCategory c π)ᵒᵖ) (opOp (LevelCategory c π)) rfl d x)

end SatakeTheory.LevelCategory
