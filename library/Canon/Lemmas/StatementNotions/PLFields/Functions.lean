import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLManifold.Maps

/-!
# Functions as fields

All functions to a fixed set form a system of fields.

## Main definitions

* `PLBlob.functions n T`: the functions to `T`.
-/

open Set Function

noncomputable section

namespace PLBlob

/-- The functions to a nonempty set `T`, as fields. -/
def functions (n : ℕ) (T : Type) [Inhabited T] : SystemOfFields n where
  Field {k} X := {_x : X → T // k ≤ n}
  Restricts f x z := z.1 = x.1 ∘ f
  isEmpty_field X h := ⟨fun x => h.not_ge x.2⟩
  nonempty_field X h _ := ⟨⟨default, h⟩⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (h.trans h'.symm)
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_range_eq _ h hx hx' hz :=
    hz.trans (eqOn_range.1 ((eqOn_range.2 (hx.symm.trans hx')).mono h.subset))
  exists_restricts_homeo e x := ⟨⟨_, x.2⟩, rfl⟩
  exists_restricts_boundary x := ⟨⟨_, (Nat.le_succ _).trans x.2⟩, rfl⟩
  exists_restricts_summand _ z := ⟨⟨_, z.2⟩, rfl⟩
  exists_sum {k X Y Z i j} h x y := by
    refine ⟨⟨extend i x.1 (extend j y.1 default), x.2⟩,
      funext fun p => (h.injective_left.extend_apply _ _ p).symm,
      funext fun p => Eq.symm ((extend_apply' _ _ _ ?_).trans
        (h.injective_right.extend_apply _ _ p))⟩
    rintro ⟨q, hq⟩
    exact PLTopology.IsSum.left_ne_right h q p hq
  restricts_sum {_ _ _ _ _ _ i j f w x y z} h (hx : x.1 = z.1 ∘ i) (hy : y.1 = z.1 ∘ j)
      (hfx : x.1 = w.1 ∘ (f ∘ i)) (hfy : y.1 = w.1 ∘ (f ∘ j)) := by
    refine funext fun p => ?_
    rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrFun (hx.symm.trans hfx) q
    · exact congrFun (hy.symm.trans hfy) q
  existsUnique_glue g x y (hx : y.1 = _) (hy : y.1 = _) := by
    refine existsUnique_of_exists_of_unique ⟨⟨x.1 ∘ surjInv g.proj_surjective, x.2⟩,
      funext fun p => ?_⟩ fun w w' hw hw' =>
        Subtype.ext (g.proj_surjective.injective_comp_right (hw.symm.trans hw'))
    have h := congrFun (hx.symm.trans hy)
    rcases (g.proj_eq_iff _ _).1 (surjInv_eq g.proj_surjective (g.proj p)) with
      h' | ⟨q, ⟨h', h''⟩ | ⟨h', h''⟩⟩
    · exact (congrArg x.1 h').symm
    · exact (congrArg x.1 h'').trans ((h q).symm.trans (congrArg x.1 h').symm)
    · exact (congrArg x.1 h'').trans ((h q).trans (congrArg x.1 h').symm)
  exists_restricts_seam g w x h := ⟨⟨_, (Nat.le_succ _).trans x.2⟩, rfl⟩
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.injective_comp_right (hw.symm.trans hv)
  restricts_boundary_glue {k X W} g {w w' x x' b c} (hw : x.1 = _) (hw' : x'.1 = _)
      (hb : b.1 = _) (hb' : b.1 = _) hc := by
    rw [hw] at hb
    rw [hw'] at hb'
    exact hc.trans (eqOn_range.1 ((eqOn_range (f := g.proj ∘ X.incl).2
      (hb.symm.trans hb')).mono g.range_incl_subset))
  exists_productField hk _ _ _ _ y := ⟨⟨_, hk⟩, rfl⟩
  exists_splitting_near g w ε hε := ⟨.refl _, ⟨_, w.2⟩, fun p => (dist_self p).trans_lt hε, rfl⟩
  exists_isMeagre_restricts_sublevel h _ x := ⟨∅, .empty, fun t _ L i hi _ _ => ⟨⟨_, x.2⟩, rfl⟩⟩
  exists_eqvGen_glue g w R r _ _ _ _ := ⟨w, ⟨_, w.2⟩, rfl, Relation.EqvGen.refl _⟩

end PLBlob

end
