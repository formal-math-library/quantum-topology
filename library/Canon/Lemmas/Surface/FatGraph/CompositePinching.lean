/-
The turns which a composite of fat maps folds.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.Pinching

/-!
# Pinched turns of composites

Two darts have first strands in one bundle of a composite when they are pinched by the first map
or when the second map pinches the turn of their images.

* `Surface.FatGraph.FatMap.lt_comp_first`: the order of the first strands.
* `Surface.FatGraph.FatMap.Adjacent.comp`, `PinchedDarts.comp`: what the first map folds is
  folded by the composite.
* `Surface.FatGraph.FatMap.pinchedDarts_comp`: where a pinched turn of a composite comes from.
-/

noncomputable section

namespace Surface

namespace FatGraph

namespace FatMap

variable {G H K : FatGraph} {g : FatMap H K} {f : FatMap G H}

/-- The first strand of a composite is the first one in the image of the first one. -/
theorem comp_first (g : FatMap H K) (f : FatMap G H) (d : G.Dart) :
    (g.comp f).first d = g.liftFirst f (f.first d) := by
  have h := g.outer_inner_eq f (s := (g.comp f).first d) (a := f.first d)
    (b := g.first (Strand.over (f.first d))) rfl rfl rfl
  exact g.split_ext f (h.1.trans (g.outer_liftFirst f _).symm)
    (h.2.trans (g.inner_liftFirst f _).symm)

/-- The order of the first strands of a composite. -/
theorem lt_comp_first (g : FatMap H K) (f : FatMap G H) (a b : G.Dart) :
    (g.comp f).lt ((g.comp f).first a) ((g.comp f).first b) ↔
      g.lt (g.first (f.base a)) (g.first (f.base b)) ∨
        (f.base a = f.base b ∧ f.lt (f.first a) (f.first b)) := by
  rw [comp_first, comp_first, lt_liftFirst_iff, over_first, over_first]

/-- A strand between two first strands of a composite over one dart runs between those of the
first map. -/
theorem outer_lt_lt_of_lt_lt {a b : G.Dart} {u : (g.comp f).Strands} (e : f.base a = f.base b)
    (h₁ : (g.comp f).lt ((g.comp f).first a) u) (h₂ : (g.comp f).lt u ((g.comp f).first b)) :
    f.lt (f.first a) (g.outer f u) ∧ f.lt (g.outer f u) (f.first b) := by
  rw [comp_first] at h₁ h₂
  replace h₁ := (comp_lt_iff (g := g) (f := f) _ _).1 h₁
  replace h₂ := (comp_lt_iff (g := g) (f := f) _ _).1 h₂
  rw [outer_liftFirst, inner_liftFirst, over_first] at h₁ h₂
  rw [← e] at h₂
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact absurd h₂ (g.lt_asymm h₁)
  · exact absurd (e₂ ▸ h₁) (g.lt_irrefl _)
  · exact absurd (e₁ ▸ h₂) (g.lt_irrefl _)
  · exact ⟨h₁, h₂⟩

/-- What the first map can fold, the composite can fold. -/
theorem Adjacent.comp {a : G.Dart} (h : f.Adjacent a) (g : FatMap H K) :
    (g.comp f).Adjacent a := by
  have e : f.base a = f.base (G.σ a) := by
    rw [← f.over_first, ← f.over_first]
    exact f.lt_over _ _ h.1
  exact ⟨(lt_comp_first g f _ _).2 (Or.inr ⟨e, h.1⟩), fun _ ⟨h₁, h₂⟩ =>
    h.2 _ (outer_lt_lt_of_lt_lt e h₁ h₂)⟩

/-- What the first map pinches, the composite pinches. -/
theorem PinchedDarts.comp {a b : G.Dart} (h : f.PinchedDarts a b) (g : FatMap H K) :
    (g.comp f).PinchedDarts a b := by
  have key : ∀ {a b : G.Dart}, f.Pinched (f.first a) (f.first b) →
      (g.comp f).Pinched ((g.comp f).first a) ((g.comp f).first b) := by
    rintro a b ⟨hv, hlt, hm⟩
    have e : f.base a = f.base b := by
      rw [← f.over_first, ← f.over_first]
      exact f.lt_over _ _ hlt
    refine ⟨sameVertex_first_iff.2 ⟨rfl, (sameVertex_first_iff.1 hv).2⟩,
      (lt_comp_first g f _ _).2 (Or.inr ⟨e, hlt⟩), fun u hu h₁ h₂ => ?_⟩
    obtain ⟨k₁, k₂⟩ := outer_lt_lt_of_lt_lt e h₁ h₂
    exact hm _ ((g.isMarked_comp_iff f u).1 hu).1 k₁ k₂
  exact h.imp key key

/-- The identity pinches no turn of two darts. -/
theorem not_pinchedDarts_id {a b : G.Dart} (h : a ≠ b) :
    ¬ (FatMap.id G).PinchedDarts a b := by
  rintro (hp | hp)
  · exact h (by simpa [over_first] using (FatMap.id G).lt_over _ _ hp.2.1)
  · exact h (by simpa [over_first] using ((FatMap.id G).lt_over _ _ hp.2.1).symm)

/-- A turn pinched by a composite is pinched by the first map, or its image turn by the second
map, where the marked strands between may start at the vertex of the image turn. -/
theorem pinchedDarts_comp {a b : G.Dart} (h : (g.comp f).PinchedDarts a b) :
    (f.base a = f.base b ∧ f.PinchedDarts a b) ∨ (f.base a ≠ f.base b ∧
      (g.PinchedRun (f.base a) (f.base b) ∨ g.PinchedRun (f.base b) (f.base a))) := by
  have key : ∀ {a b : G.Dart}, (g.comp f).Pinched ((g.comp f).first a) ((g.comp f).first b) →
      (f.base a = f.base b ∧ f.Pinched (f.first a) (f.first b)) ∨
      (f.base a ≠ f.base b ∧ g.PinchedRun (f.base a) (f.base b)) := by
    rintro a b ⟨hv, hlt, hm⟩
    have hab := (sameVertex_first_iff.1 hv).2
    have hmark : ∀ w : f.Strands, w.IsMarked →
        (g.comp f).lt ((g.comp f).first a) (g.liftFirst f w) →
          ¬ (g.comp f).lt (g.liftFirst f w) ((g.comp f).first b) :=
      fun w hw => hm _ ((g.isMarked_liftFirst f w).2 hw)
    rcases (lt_comp_first g f a b).1 hlt with h | ⟨e, h⟩
    · refine Or.inr ⟨fun e => g.lt_irrefl _ (e ▸ h), f.toWalkMap.sameVertex_base hab, h,
        fun u hu h₁ h₂ => ?_⟩
      by_contra hne
      obtain ⟨d, hd, hdu⟩ := f.exists_marked_over u.1 hu.2
      have hfu : Strand.SameVertex u (g.first (f.base d)) := Or.inl ⟨hu.1, rfl, hdu.symm⟩
      have hab' : (g.first (f.base a)).SameVertex (g.first (f.base b)) :=
        sameVertex_first_iff.2 ⟨rfl, f.toWalkMap.sameVertex_base hab⟩
      -- the other strands of the vertex of `u` lie between the two as well
      obtain ⟨k₁, k₂⟩ := lt_lt_of_sameVertex hab'
        (fun k => hne (sameVertex_first_iff.1 k).2.symm) h₁ h₂ hfu
      refine hmark (f.first d) ⟨rfl, hd⟩ ?_ ?_ <;> rw [comp_first, lt_liftFirst_iff] <;>
        refine Or.inl ?_ <;> rw [over_first, over_first]
      exacts [k₁, k₂]
    · refine Or.inl ⟨e, sameVertex_first_iff.2 ⟨rfl, hab⟩, h, fun w hw h₁ h₂ => ?_⟩
      refine hmark w hw ?_ ?_ <;> rw [comp_first, lt_liftFirst_iff]
      exacts [Or.inr ⟨f.lt_over _ _ h₁, h₁⟩, Or.inr ⟨f.lt_over _ _ h₂, h₂⟩]
  rcases h with h | h
  · exact (key h).imp (fun k => ⟨k.1, Or.inl k.2⟩) fun k => ⟨k.1, Or.inl k.2⟩
  · exact (key h).imp (fun k => ⟨k.1.symm, Or.inr k.2⟩) fun k => ⟨k.1.symm, Or.inr k.2⟩

end FatMap

end FatGraph

end Surface

end
