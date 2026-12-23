import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.StatementNotions.PLFields.PLPart

/-!
# Piecewise-linear maps as fields

The piecewise-linear maps to a fixed polyhedron form a system of fields.

## Main definitions

* `PLBlob.plMaps n Q`: the piecewise-linear maps to `Q`.
-/

open Set Function

noncomputable section

namespace PLBlob

/-- The piecewise-linear maps to a set `Q`, as fields. -/
def plMaps (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Set V) :
    SystemOfFields n where
  Field {k} X := {x : X → Q // IsPL x ∧ k ≤ n}
  Restricts f x z := z.1 = x.1 ∘ f
  isEmpty_field X h := ⟨fun x => h.not_ge x.2.2⟩
  nonempty_field X h hX := ⟨⟨fun x => hX.elim x,
    isPL_iff.2 ⟨continuous_of_const fun x => hX.elim x, fun x => hX.elim x⟩, h⟩⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (h.trans h'.symm)
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_range_eq _ h hx hx' hz :=
    hz.trans (eqOn_range.1 ((eqOn_range.2 (hx.symm.trans hx')).mono (by rw [h])))
  exists_restricts_homeo e x := ⟨⟨_, x.2.1.comp e.isPL, x.2.2⟩, rfl⟩
  exists_restricts_boundary {_ X} x :=
    ⟨⟨_, x.2.1.comp X.isPL_incl, (Nat.le_succ _).trans x.2.2⟩, rfl⟩
  exists_restricts_summand h z := ⟨⟨_, z.2.1.comp h.isPL_left, z.2.2⟩, rfl⟩
  exists_sum h x y := by
    obtain ⟨z, hz, hx, hy⟩ := PLTopology.IsSum.exists_desc h x.2.1 y.2.1
    exact ⟨⟨z, hz, x.2.2⟩, funext fun p => (hx p).symm, funext fun p => (hy p).symm⟩
  restricts_sum {_ _ _ _ _ _ i j f w x y z} h (hx : x.1 = z.1 ∘ i) (hy : y.1 = z.1 ∘ j)
      (hfx : x.1 = w.1 ∘ (f ∘ i)) (hfy : y.1 = w.1 ∘ (f ∘ j)) := by
    refine funext fun p => ?_
    rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrFun (hx.symm.trans hfx) q
    · exact congrFun (hy.symm.trans hfy) q
  existsUnique_glue g x y (hx : y.1 = _) (hy : y.1 = _) := by
    have h : (x.1 ∘ surjInv g.proj_surjective) ∘ g.proj = x.1 := funext fun p => by
      have h := congrFun (hx.symm.trans hy)
      rcases (g.proj_eq_iff _ _).1 (surjInv_eq g.proj_surjective (g.proj p)) with
        h' | ⟨q, ⟨h', h''⟩ | ⟨h', h''⟩⟩
      · exact congrArg x.1 h'
      · exact (congrArg x.1 h').trans ((h q).trans (congrArg x.1 h'').symm)
      · exact (congrArg x.1 h').trans ((h q).symm.trans (congrArg x.1 h'').symm)
    exact ⟨⟨_, g.isPL_of_comp_proj (h.symm ▸ x.2.1), x.2.2⟩, h.symm, fun w hw =>
      Subtype.ext (g.proj_surjective.injective_comp_right (hw.symm.trans h.symm))⟩
  exists_restricts_seam {_ X _} g w x h :=
    ⟨⟨_, x.2.1.comp (X.isPL_incl.comp g.isPL_fst), (Nat.le_succ _).trans x.2.2⟩, rfl⟩
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.injective_comp_right (hw.symm.trans hv)
  restricts_boundary_glue {k X W} g {w w' x x' b c} (hw : x.1 = _) (hw' : x'.1 = _)
      (hb : b.1 = _) (hb' : b.1 = _) hc := by
    rw [hw] at hb
    rw [hw'] at hb'
    exact hc.trans (eqOn_range.1 ((eqOn_range (f := g.proj ∘ X.incl).2
      (hb.symm.trans hb')).mono g.range_incl_subset))
  exists_productField hk h _ _ _ y := ⟨⟨_, y.2.1.comp h.isPL, hk⟩, rfl⟩
  exists_splitting_near g w ε hε :=
    ⟨.refl _, ⟨_, w.2.1.comp g.isPL_proj, w.2.2⟩, fun p => (dist_self p).trans_lt hε, rfl⟩
  exists_isMeagre_restricts_sublevel h _ x :=
    ⟨∅, .empty, fun t _ L i hi _ _ => ⟨⟨_, x.2.1.comp hi, x.2.2⟩, rfl⟩⟩
  exists_eqvGen_glue g w R r _ _ _ _ :=
    ⟨w, ⟨_, w.2.1.comp g.isPL_proj, w.2.2⟩, rfl, Relation.EqvGen.refl _⟩

end PLBlob

end
