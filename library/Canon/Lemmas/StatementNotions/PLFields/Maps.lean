import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.StatementNotions.PLFields.PLPart

/-!
# Maps as fields

The continuous maps to a fixed space and the piecewise-linear maps to a fixed polyhedron form
systems of fields: continuity can be checked on the parts of a disjoint union and before a gluing,
and composites with piecewise-linear maps inherit it.

## Main definitions

* `PLBlob.IsLocal P`: the property `P` of maps can be checked in this way.
* `PLBlob.localMaps n`: the maps with such a property.
* `PLBlob.continuousMaps n T`: the continuous maps to `T`.
* `PLBlob.plMaps n Q`: the piecewise-linear maps to `Q`.
-/

open Set Function

noncomputable section

namespace PLBlob

variable {T : Type}

/-- The property `P` of maps to `T` is **local**: composites with piecewise-linear maps inherit it,
and it can be checked on the parts of a disjoint union and before a gluing. -/
structure IsLocal (P : ∀ {k : ℕ} {X : Manifold k}, (X → T) → Prop) : Prop where
  of_isEmpty : ∀ {k : ℕ} {X : Manifold k} (x : X → T), IsEmpty X → P x
  comp : ∀ {k l : ℕ} {X : Manifold k} {Z : Manifold l} {x : X → T} {f : Z → X}, P x → IsPL f →
    P (x ∘ f)
  of_isSum : ∀ {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} {z : Z → T},
    Manifold.IsSum i j → P (z ∘ i) → P (z ∘ j) → P z
  of_comp_proj : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {w : W → T},
    P (w ∘ g.proj) → P w

/-- The maps to `T` with a local property, as fields. -/
def localMaps (n : ℕ) {P : ∀ {k : ℕ} {X : Manifold k}, (X → T) → Prop} (hP : IsLocal P) :
    SystemOfFields n where
  Field {k} X := {x : X → T // P x ∧ k ≤ n}
  Restricts f x z := z.1 = x.1 ∘ f
  isEmpty_field X h := ⟨fun x => h.not_ge x.2.2⟩
  nonempty_field X h hX := ⟨⟨fun x => hX.elim x, hP.of_isEmpty _ hX, h⟩⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (h.trans h'.symm)
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : z.1 = _) (h' : w.1 = _) := by rw [h', h]; rfl
  restricts_of_range_eq _ h hx hx' hz :=
    hz.trans (eqOn_range.1 ((eqOn_range.2 (hx.symm.trans hx')).mono h.subset))
  exists_restricts_homeo e x := ⟨⟨_, hP.comp x.2.1 e.isPL, x.2.2⟩, rfl⟩
  exists_restricts_boundary {_ X} x :=
    ⟨⟨_, hP.comp x.2.1 X.isPL_incl, (Nat.le_succ _).trans x.2.2⟩, rfl⟩
  exists_restricts_summand h z := ⟨⟨_, hP.comp z.2.1 h.isPL_left, z.2.2⟩, rfl⟩
  exists_sum {_ _ _ _ i j} h x y := by
    have hi : (Sum.elim x.1 y.1 ∘ h.homeomorph.symm) ∘ i = x.1 :=
      funext fun p => congrArg (Sum.elim x.1 y.1) (h.homeomorph.symm_apply_apply (.inl p))
    have hj : (Sum.elim x.1 y.1 ∘ h.homeomorph.symm) ∘ j = y.1 :=
      funext fun p => congrArg (Sum.elim x.1 y.1) (h.homeomorph.symm_apply_apply (.inr p))
    exact ⟨⟨_, hP.of_isSum h (hi.symm ▸ x.2.1) (hj.symm ▸ y.2.1), x.2.2⟩, hi.symm, hj.symm⟩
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
    exact ⟨⟨_, hP.of_comp_proj g (h.symm ▸ x.2.1), x.2.2⟩, h.symm, fun w hw =>
      Subtype.ext (g.proj_surjective.injective_comp_right (hw.symm.trans h.symm))⟩
  exists_restricts_seam {_ X _} g w x h :=
    ⟨⟨_, hP.comp x.2.1 (X.isPL_incl.comp g.isPL_fst), (Nat.le_succ _).trans x.2.2⟩, rfl⟩
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.injective_comp_right (hw.symm.trans hv)
  restricts_boundary_glue {k X W} g {w w' x x' b c} (hw : x.1 = _) (hw' : x'.1 = _)
      (hb : b.1 = _) (hb' : b.1 = _) hc := by
    rw [hw] at hb
    rw [hw'] at hb'
    exact hc.trans (eqOn_range.1 ((eqOn_range (f := g.proj ∘ X.incl).2
      (hb.symm.trans hb')).mono g.range_incl_subset))
  exists_productField hk h _ _ _ y := ⟨⟨_, hP.comp y.2.1 h.isPL, hk⟩, rfl⟩
  exists_splitting_near g w ε hε :=
    ⟨.refl _, ⟨_, hP.comp w.2.1 g.isPL_proj, w.2.2⟩, fun p => (dist_self p).trans_lt hε, rfl⟩
  exists_isMeagre_restricts_sublevel h _ x :=
    ⟨∅, .empty, fun t _ L i hi _ _ => ⟨⟨_, hP.comp x.2.1 hi, x.2.2⟩, rfl⟩⟩
  exists_eqvGen_glue g w R r _ _ _ _ :=
    ⟨w, ⟨_, hP.comp w.2.1 g.isPL_proj, w.2.2⟩, rfl, Relation.EqvGen.refl _⟩

/-- The continuous maps to a space `T`, as fields.

See more: morrison-walker-blob-complex p.14 -/
def continuousMaps (n : ℕ) (T : Type) [TopologicalSpace T] : SystemOfFields n :=
  localMaps n (P := Continuous (Y := T)) {
    of_isEmpty _ h := continuous_of_const fun p => h.elim p
    comp hx hf := hx.comp hf.continuous
    of_isSum {_ _ _ _ i j z} h hi hj := by
      obtain ⟨z', hi', hj'⟩ := h.exists_continuousMap ⟨_, hi⟩ ⟨_, hj⟩
      convert z'.continuous
      ext p
      rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      exacts [(hi' q).symm, (hj' q).symm]
    of_comp_proj g _ hw := g.isQuotientMap_proj.continuous_iff.2 hw }

/-- The piecewise-linear maps to a set `Q`, as fields. -/
def plMaps (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Set V) :
    SystemOfFields n :=
  localMaps n (P := IsPL (Q := Q)) {
    of_isEmpty _ h := isPL_iff.2 ⟨continuous_of_const fun x => h.elim x, fun x => h.elim x⟩
    comp hx hf := hx.comp hf
    of_isSum h hi hj := PLTopology.IsSum.isPL_of_comp h hi hj
    of_comp_proj g _ hw := g.isPL_of_comp_proj hw }

end PLBlob

end
