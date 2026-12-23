/-
Merging two neighbouring edges is induced by a homeomorphism of the thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Slide

/-!
# Merging neighbouring edges

Two edges which start one after the other at a vertex and end at two different vertices are
merged by sliding the second along the first and collapsing it; so the merging is induced by a
homeomorphism of the thickenings.

* `Surface.FatGraph.WalkMap.IsEdgeMerge`: maps of graphs which merge two such edges.
* `Surface.FatGraph.WalkMap.IsEdgeMerge.exists_isInducedBy`: they are induced.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace WalkMap

/-- The map of graphs merges the edge of `a` with the next one at its vertex, the heads becoming
one vertex: all images are single darts, every dart is an image, only the darts of the two edges
have one image, and along the boundary the two darts of the edges which follow each other are
passed. -/
structure IsEdgeMerge (w : WalkMap G H) (a : G.Dart) : Prop where
  /-- The two edges can be slid over each other. -/
  canSlide : G.CanSlide a
  /-- The heads are different vertices. -/
  heads : ¬ G.SameVertex (G.τ a) (G.τ (G.σ a))
  /-- The images are single darts. -/
  word_eq : ∀ d, w.word d = [w.base d]
  /-- The two edges have one image. -/
  base_next : w.base (G.σ a) = w.base a
  /-- Every dart is an image. -/
  surjective : Function.Surjective w.base
  /-- Only the darts of the two edges have a common image. -/
  injective : ∀ u v, w.base u = w.base v → u ≠ G.σ a → u ≠ G.τ (G.σ a) → v ≠ G.σ a →
    v ≠ G.τ (G.σ a) → u = v
  /-- Along the boundary the two darts are passed. -/
  next_eq : ∀ d, d ≠ G.τ a → d ≠ G.σ a → H.next (w.base d) =
    if G.next d = G.τ a then w.base (G.next (G.σ a)) else w.base (G.next d)

namespace IsEdgeMerge

variable {w : WalkMap G H} {a : G.Dart} (h : w.IsEdgeMerge a)

include h

/-- Images respect reversal. -/
theorem base_τ (d : G.Dart) : w.base (G.τ d) = H.τ (w.base d) := by
  have e := w.word_τ d
  rw [h.word_eq, h.word_eq] at e
  exact List.singleton_inj.1 e

/-- The heads have one image. -/
theorem base_τ_next : w.base (G.τ (G.σ a)) = w.base (G.τ a) := by
  rw [h.base_τ, h.base_τ, h.base_next]

/-- A dart not on the second edge. -/
theorem kept_self : ¬ (a = G.σ a ∨ a = G.τ (G.σ a)) :=
  not_or.2 ⟨h.canSlide.σ_ne.symm, h.canSlide.ne_τ_next⟩

/-- The head of the first edge is not on the second edge. -/
theorem kept_head : ¬ (G.τ a = G.σ a ∨ G.τ a = G.τ (G.σ a)) :=
  not_or.2 ⟨h.canSlide.τ_ne_next, fun e => h.heads (e ▸ SameVertex.refl G _)⟩

omit h in
/-- The image of a dart of the slid graph: the second edge is dropped. -/
def dropWord (w : WalkMap G H) (a d : G.Dart) : List H.Dart :=
  if d = G.σ a ∨ d = G.τ (G.σ a) then [] else [w.base d]

omit h in
/-- The image of a tail in the slid graph. -/
def dropBase (w : WalkMap G H) (a d : G.Dart) : H.Dart :=
  if d = G.σ a then w.base (G.τ a) else w.base d

/-- The map of the slid graph. -/
theorem exists_drop : ∃ v : WalkMap (slideGraph G a) H,
    v.base = dropBase (G := G) w a ∧ v.word = dropWord (G := G) w a := by
  have ha := h.canSlide
  refine ⟨⟨dropBase (G := G) w a, dropWord (G := G) w a, ?_, ?_, ?_⟩, rfl, rfl⟩
  · have hb : ∀ {d : G.Dart}, d ≠ G.σ a → dropBase w a d = w.base d := fun k => if_neg k
    have hb' : dropBase w a (G.σ a) = w.base (G.τ a) := if_pos rfl
    have key : ∀ d : G.Dart,
        H.SameVertex (dropBase w a d) (dropBase w a ((slideGraph G a).σ d)) := by
      intro d
      by_cases h₁ : d = G.σ a
      · subst h₁
        rw [ha.slide_σ_next, hb', hb ha.τ_ne_next]
      by_cases h₂ : d = a
      · subst h₂
        rw [ha.slide_σ_self, hb h₁, hb fun e => ha.σ_ne (G.σ.injective e)]
        exact w.sameVertex_base ((sameVertex_σ d).trans (sameVertex_σ _))
      by_cases h₃ : d = G.σ⁻¹ (G.τ a)
      · subst h₃
        rw [CanSlide.slide_σ_pred, hb', hb h₁]
        simpa using w.base_σ (G.σ⁻¹ (G.τ a))
      rw [CanSlide.slide_σ_other h₂ h₁ h₃, hb h₁, hb fun e => h₂ (G.σ.injective e)]
      exact w.base_σ d
    exact key
  · intro d
    show dropWord w a (G.τ d) = H.revWalk (dropWord w a d)
    unfold dropWord
    by_cases k : d = G.σ a ∨ d = G.τ (G.σ a)
    · rw [if_pos k, if_pos ?_]
      · rfl
      · exact k.elim (fun e => Or.inr (congrArg G.τ e)) fun e => Or.inl (by rw [e, G.τ_τ])
    · rw [if_neg k, if_neg ?_, h.base_τ]
      · rfl
      · rintro (e | e)
        · exact k (Or.inr (by rw [← e, G.τ_τ]))
        · exact k (Or.inl (by rw [← G.τ_τ d, e, G.τ_τ]))
  · intro d
    show H.IsWalk (dropBase w a d) (dropWord w a d) (dropBase w a (G.τ d))
    unfold dropWord
    by_cases k : d = G.σ a ∨ d = G.τ (G.σ a)
    · rw [if_pos k]
      rcases k with rfl | rfl
      · simp [dropBase, G.τ_ne, h.base_τ_next, SameVertex.refl]
      · simp [dropBase, G.τ_ne, G.τ_τ, h.base_τ_next, SameVertex.refl]
    · rw [if_neg k, dropBase, if_neg fun e => k (Or.inl e), dropBase,
        if_neg fun e => k (Or.inr (by rw [← e, G.τ_τ])), h.base_τ]
      exact isWalk_singleton _

omit h in
/-- The class in the graph of a vertex of the slid graph. -/
theorem sameVertex_of_slide (ha : G.CanSlide a) {x y : G.Dart}
    (k : (slideGraph G a).SameVertex x y) :
    G.SameVertex (if x = G.σ a then G.τ a else x) (if y = G.σ a then G.τ a else y) := by
  obtain ⟨n, rfl⟩ := k.exists_nat_pow_eq
  clear k
  have key : ∀ d : G.Dart, G.SameVertex (if d = G.σ a then G.τ a else d)
      (if (slideGraph G a).σ d = G.σ a then G.τ a else (slideGraph G a).σ d) := by
    intro d
    by_cases h₁ : d = G.σ a
    · subst h₁
      rw [ha.slide_σ_next, if_pos rfl, if_neg ha.τ_ne_next]
    by_cases h₂ : d = a
    · subst h₂
      rw [ha.slide_σ_self, if_neg h₁, if_neg fun e => ha.σ_ne (G.σ.injective e)]
      exact (sameVertex_σ d).trans (sameVertex_σ _)
    by_cases h₃ : d = G.σ⁻¹ (G.τ a)
    · subst h₃
      rw [CanSlide.slide_σ_pred, if_neg h₁, if_pos rfl]
      simpa using sameVertex_σ (G.σ⁻¹ (G.τ a))
    rw [CanSlide.slide_σ_other h₂ h₁ h₃, if_neg h₁, if_neg fun e => h₂ (G.σ.injective e)]
    exact sameVertex_σ d
  induction n with
  | zero => exact SameVertex.refl G _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (key _)

/-- The slid edge is collapsed. -/
theorem isEdgeCollapse_drop {v : WalkMap (slideGraph G a) H} (hw : v.word = dropWord w a) :
    v.IsEdgeCollapse (G.σ a) := by
  have ha := h.canSlide
  have hnil : ∀ {d : G.Dart}, d = G.σ a ∨ d = G.τ (G.σ a) → v.word d = [] := fun k => by
    rw [hw]
    exact if_pos k
  have hone : ∀ {d : G.Dart}, ¬ (d = G.σ a ∨ d = G.τ (G.σ a)) → v.word d = [w.base d] :=
    fun k => by
      rw [hw]
      exact if_neg k
  have hkept : ∀ {d : G.Dart} {d'}, v.word d = [d'] →
      ¬ (d = G.σ a ∨ d = G.τ (G.σ a)) ∧ w.base d = d' := fun {d d'} e => by
    have k : ¬ (d = G.σ a ∨ d = G.τ (G.σ a)) := fun k => by
      rw [hnil k] at e
      cases e
    exact ⟨k, List.singleton_inj.1 ((hone k).symm.trans e)⟩
  refine ⟨fun k => ?_, Or.inl ?_, fun d => ?_, fun d => ?_, fun y => ?_, ?_,
    WalkMap.next_eq_of_chain ?_⟩
  · have k' := sameVertex_of_slide ha k
    rw [if_pos rfl, if_neg (G.τ_ne _)] at k'
    exact h.heads k'
  · show (slideGraph G a).σ (G.σ a) ≠ G.σ a
    rw [ha.slide_σ_next]
    exact ha.τ_ne_next
  · by_cases k : d = G.σ a ∨ d = G.τ (G.σ a)
    · exact iff_of_true (hnil k) k
    · exact iff_of_false (by rw [hone k]; exact List.cons_ne_nil _ _) k
  · by_cases k : d = G.σ a ∨ d = G.τ (G.σ a)
    · rw [hnil k]
      exact Nat.zero_le _
    · rw [hone k]
      exact le_rfl
  · obtain ⟨d, rfl⟩ := h.surjective y
    by_cases k₁ : d = G.σ a
    · exact ⟨a, by rw [hone h.kept_self, k₁, h.base_next]⟩
    by_cases k₂ : d = G.τ (G.σ a)
    · exact ⟨G.τ a, by rw [hone h.kept_head, k₂, h.base_τ_next]⟩
    · exact ⟨d, hone (not_or.2 ⟨k₁, k₂⟩)⟩
  · intro x y z hx hy
    obtain ⟨kx, ex⟩ := hkept hx
    obtain ⟨ky, ey⟩ := hkept hy
    exact h.injective x y (ex.trans ey.symm) (not_or.1 kx).1 (not_or.1 kx).2 (not_or.1 ky).1
      (not_or.1 ky).2
  intro d d' hd
  obtain ⟨hk, rfl⟩ := hkept hd
  obtain ⟨hk₁, hk₂⟩ := not_or.1 hk
  have step : ∀ n y z, (slideGraph G a).next^[n] d = y →
      (slideGraph G a).σ (G.τ y) = z → (slideGraph G a).next^[n + 1] d = z := fun n y z e e' => by
    rw [Function.iterate_succ_apply', e]
    exact e'
  have hτd : G.τ d ≠ G.σ a := fun e => hk₂ (by rw [← e, G.τ_τ])
  by_cases h₁ : G.τ d = a
  · have e₁ := step 0 _ _ rfl ((congrArg _ h₁).trans ha.slide_σ_self)
    refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
    have hd' : d = G.τ a := by rw [← h₁, G.τ_τ]
    have hne : G.σ (G.σ a) ≠ G.τ a := fun e =>
      ha.not_loop ((sameVertex_σ a).trans (e ▸ sameVertex_σ (G.σ a)))
    have hnext : G.next (G.τ (G.σ a)) = G.σ (G.σ a) := by rw [next, G.τ_τ]
    have hH := h.next_eq (G.τ (G.σ a)) (fun e => h.kept_head (Or.inr e.symm)) (G.τ_ne _)
    rw [hnext, if_neg hne, h.base_τ_next, ← hd'] at hH
    rw [e₁, hone (not_or.2 ⟨fun e => ha.σ_ne (G.σ.injective e),
      fun e => ha.not_loop_next (e ▸ sameVertex_σ (G.σ a))⟩), hH]
  have hne₁ : d ≠ G.τ a := fun e => h₁ (by rw [e, G.τ_τ])
  have hH := h.next_eq d hne₁ hk₁
  by_cases h₂ : G.τ d = G.σ⁻¹ (G.τ a)
  · have hnd : G.next d = G.τ a := by
      rw [next, h₂]
      simp
    rw [if_pos hnd] at hH
    have hp : G.τ (G.σ a) ≠ G.σ⁻¹ (G.τ a) := fun e => h.heads (by
      rw [e]
      simpa using (sameVertex_σ (G.σ⁻¹ (G.τ a))).symm)
    have e₁ := step 0 _ _ rfl ((congrArg _ h₂).trans CanSlide.slide_σ_pred)
    have e₂ := step 1 _ _ e₁ (CanSlide.slide_σ_other ha.ne_τ_next.symm (G.τ_ne _) hp)
    by_cases h₃ : G.σ (G.τ (G.σ a)) = G.τ (G.σ a)
    · rw [h₃] at e₂
      have e₃ := step 2 _ (G.τ a) e₂ (by rw [G.τ_τ]; exact ha.slide_σ_next)
      refine ⟨3, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        · rw [e₁]; exact hnil (Or.inl rfl)
        · rw [e₂]; exact hnil (Or.inr rfl)
      · rw [e₃, hone h.kept_head, hH, next, h₃, h.base_τ_next]
    · refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        rw [e₁]; exact hnil (Or.inl rfl)
      · rw [e₂, hone (not_or.2 ⟨fun e => ha.not_loop_next
          (e ▸ sameVertex_σ (G.τ (G.σ a))).symm, h₃⟩), hH]
        rfl
  have hnd : G.next d ≠ G.τ a := fun e => h₂ (by rw [← e, next]; simp)
  rw [if_neg hnd] at hH
  have e₁ := step 0 d _ rfl (CanSlide.slide_σ_other h₁ hτd h₂)
  by_cases h₃ : G.next d = G.τ (G.σ a)
  · rw [show G.σ (G.τ d) = G.τ (G.σ a) from h₃] at e₁
    have e₂ := step 1 _ (G.τ a) e₁ (by rw [G.τ_τ]; exact ha.slide_σ_next)
    refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
    · interval_cases i
      rw [e₁]; exact hnil (Or.inr rfl)
    · rw [e₂, hone h.kept_head, hH, h₃, h.base_τ_next]
  · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
    rw [e₁, hone (not_or.2 ⟨fun e => h₁ (G.σ.injective e), h₃⟩), hH]
    rfl

/-- **Merging two neighbouring edges is induced by a homeomorphism of the thickenings.** -/
theorem exists_isInducedBy : ∃ Φ, w.IsInducedBy Φ := by
  have ha := h.canSlide
  obtain ⟨v, hvb, hvw⟩ := h.exists_drop
  obtain ⟨Φ₁, h₁⟩ := ha.isInducedBy_expandNew
  obtain ⟨Φ₂, h₂⟩ := ha.isEdgeCollapse_collapseOld.exists_isInducedBy
  obtain ⟨Φ₃, h₃⟩ := (h.isEdgeCollapse_drop hvw).exists_isInducedBy
  obtain ⟨F₁, hF₁⟩ := ha.expandNew.exists_isSpaceMap
  obtain ⟨F₂, hF₂⟩ := ha.collapseOld.exists_isSpaceMap
  obtain ⟨F₃, hF₃⟩ := v.exists_isSpaceMap
  obtain ⟨M, hM⟩ := (v.comp ha.collapseOld).exists_isSpaceMap
  obtain ⟨N, hN⟩ := ((v.comp ha.collapseOld).comp ha.expandNew).exists_isSpaceMap
  have h₂₃ := h₂.comp h₃ hF₂ hF₃ hM (homotopic_comp (g := ha.collapseOld) (g' := v)
    (w := v.comp ha.collapseOld) (fun _ => SameVertex.refl _ _) (fun _ => PathEquiv.refl _)
    hF₂ hF₃ hM)
  have hall := h₁.comp h₂₃ hF₁ hM hN (homotopic_comp (g := ha.expandNew)
    (g' := v.comp ha.collapseOld) (w := (v.comp ha.collapseOld).comp ha.expandNew)
    (fun _ => SameVertex.refl _ _) (fun _ => PathEquiv.refl _) hF₁ hM hN)
  obtain ⟨W, hW⟩ := w.exists_isSpaceMap
  refine ⟨_, hall.congr hN hW (homotopic_of_pathEquiv (g := w)
    (g' := (v.comp ha.collapseOld).comp ha.expandNew) (fun d => ?_) (fun d => ?_) hW hN)⟩
  · show H.SameVertex (w.base d) (v.base (CanSlide.slideBase G a (CanSlide.splitBase G a d)))
    rw [hvb, CanSlide.splitBase]
    split_ifs with k
    · show H.SameVertex (w.base d) (dropBase w a a)
      rw [dropBase, if_neg ha.σ_ne.symm]
      rcases k with rfl | rfl
      · exact SameVertex.refl _ _
      · rw [h.base_next]
    · rw [CanSlide.slideBase, if_neg (not_or.1 k).1, dropBase, if_neg (not_or.1 k).2]
  · show H.PathEquiv (w.word d)
      ((v.comp ha.collapseOld).wordImage (CanSlide.farPath G a d ++ [Sum.inl d] ++
      (splitVertexGraph G a).revWalk (CanSlide.farPath G a (G.τ d))))
    refine PathEquiv.of_eq ?_
    rw [h.word_eq, wordImage_append, wordImage_append, wordImage_revWalk]
    have hk : (v.comp ha.collapseOld).wordImage [(Sum.inr true : (splitVertexGraph G a).Dart)] =
        [w.base a] := by
      simp only [wordImage, List.flatMap_singleton]
      show v.wordImage [a] = _
      simp only [wordImage, List.flatMap_singleton, hvw]
      exact if_neg h.kept_self
    have hfar : ∀ x, (v.comp ha.collapseOld).wordImage (CanSlide.farPath G a x) =
        if x = a ∨ x = G.σ a then [w.base a] else [] := fun x => by
      unfold CanSlide.farPath
      split_ifs
      · exact hk
      · rfl
    have hinl : (v.comp ha.collapseOld).wordImage [(Sum.inl d : (splitVertexGraph G a).Dart)] =
        if d = a ∨ d = G.τ a then [] else dropWord w a d := by
      simp only [wordImage, List.flatMap_singleton]
      show v.wordImage (CanSlide.slideWord G a (.inl d)) = _
      rw [CanSlide.slideWord]
      split_ifs
      · rfl
      · simp only [wordImage, List.flatMap_singleton, hvw]
    rw [hfar, hfar, hinl]
    by_cases k₁ : d = a
    · subst k₁
      have k : ¬ (G.τ d = d ∨ G.τ d = G.σ d) := not_or.2 ⟨G.τ_ne d, ha.τ_ne_next⟩
      simp [k]
    by_cases k₂ : d = G.σ a
    · subst k₂
      have k : ¬ (G.τ (G.σ a) = a ∨ G.τ (G.σ a) = G.σ a) :=
        not_or.2 ⟨ha.ne_τ_next.symm, G.τ_ne _⟩
      simp [dropWord, h.base_next, k]
    by_cases k₃ : d = G.τ a
    · subst k₃
      simp [G.τ_τ, k₁, k₂, h.base_τ, revWalk]
    by_cases k₄ : d = G.τ (G.σ a)
    · subst k₄
      simp [G.τ_τ, k₁, k₂, k₃, h.base_τ, h.base_next, revWalk, dropWord]
    have k₅ : ¬ (G.τ d = a ∨ G.τ d = G.σ a) := not_or.2
      ⟨fun e => k₃ (by rw [← e, G.τ_τ]), fun e => k₄ (by rw [← e, G.τ_τ])⟩
    simp [k₁, k₂, k₃, k₄, k₅, dropWord]

end IsEdgeMerge

end WalkMap

end FatGraph

end Surface

end
