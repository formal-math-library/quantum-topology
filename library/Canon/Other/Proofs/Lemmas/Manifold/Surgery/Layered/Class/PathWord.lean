import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Lower
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.SlidePair

/-!
# Words of paths of cut systems

A step of the graph of cut systems has a word: for a neutral step one which may be dropped after
every word reaching its source, for a simple step the twist along the new curve followed by that
along the old one. Any two words of a path may replace one another after a word reaching its
first system.

## Main definitions

* `CutVertex.IsEdgeWord`, `CutVertex.IsPathWord`: words of steps and of paths.

## Main results

* `CutVertex.IsDisjointStepAt.exists_annulusPair`: disjoint steps come from opposite twists along
  two meridian curves;
* `CutVertex.exists_isPathWord`: paths have words;
* `CutVertex.IsPathWord.lowerEquivalent`: any two of them are equivalent below.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SignedBand (Positive)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {n : ℕ}

namespace CutVertex

/-- The same curves in another order. -/
def reindex (x : CutVertex n F) (σ : Equiv.Perm (Fin n)) : CutVertex n F where
  curve i := x.curve (σ i)
  isCutSystem := ⟨fun i j h => x.isCutSystem.1 fun e => h (σ.injective e), by
    rw [σ.surjective.iUnion_comp fun i => (x.curve i).range]
    exact x.isCutSystem.2⟩
  maximal γ hγ := by
    rw [σ.surjective.iUnion_comp fun i => (x.curve i).range]
    exact x.maximal γ fun i => by simpa using hγ (σ.symm i)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A reordered system is an isotopy step away. -/
theorem isIsotopyStep_reindex (x : CutVertex n F) (σ : Equiv.Perm (Fin n)) :
    (x.reindex σ).IsIsotopyStep x :=
  .of_range_eq σ fun _ => rfl

variable {x y z : CutVertex n F} {i : Fin n}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The old curve of a simple step is no curve of the new system. -/
theorem IsSimpleStepAt.range_ne (h : IsSimpleStepAt i x y) (j : Fin n) :
    (x.curve i).range ≠ (y.curve j).range := by
  by_cases hj : j = i
  · exact hj ▸ h.1.range_ne
  · rw [← h.2 j hj]
    intro e
    have hd : Disjoint (x.curve i).range (x.curve j).range :=
      x.isCutSystem.1 fun e' => hj e'.symm
    rw [← e] at hd
    exact Set.disjoint_left.1 hd (mem_range_self 0) (mem_range_self 0)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The place of a simple step is determined by it. -/
theorem IsSimpleStepAt.place_unique {k : Fin n} (h : IsSimpleStepAt i x y)
    (h' : IsSimpleStepAt k x y) : k = i := by
  by_contra hne
  exact h.range_ne i (h'.2 i fun e => hne e.symm)

/-- Disjoint steps come from opposite twists along two disjoint curves which cross the replaced
curve once and miss the others. -/
theorem IsDisjointStepAt.exists_annulusPair [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsDisjointStepAt i x y) :
    ∃ a b : Positive o, a.1.sign = b.1.sign ∧ Disjoint a.1.core.range b.1.core.range ∧
      ((x.curve i).MeetsOnce a.1.core ∧ ∀ j, j ≠ i → Disjoint (x.curve j).range a.1.core.range) ∧
      ((x.curve i).MeetsOnce b.1.core ∧ ∀ j, j ≠ i → Disjoint (x.curve j).range b.1.core.range) ∧
      (x.map (Positive.twists [a, b.inverse])).IsIsotopyStep y := by
  obtain ⟨-, a, b, -, -, ha, hb, -, -, -, hs, hd, -, -, hma, hmb, haU, hbU, hstep⟩ :=
    h.exists_slidePair o
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hs, hd, ⟨hma, subset_complExcept_iff.1 haU⟩,
    ⟨hmb, subset_complExcept_iff.1 hbU⟩, hstep⟩

/-- The word of a simple step: the positive twist along the new curve, then along the old one. -/
def IsTurn (i : Fin n) (x y : CutVertex n F) (s : List (Positive o)) : Prop :=
  ∃ e a : Positive o, s = [e, a] ∧ e.1.sign = 1 ∧ a.1.sign = 1 ∧
    e.1.core.range = (y.curve i).range ∧ a.1.core.range = (x.curve i).range

/-- The curves of a turn cross once. -/
theorem IsSimpleStepAt.meetsOnce_core (h : IsSimpleStepAt i x y) {e a : Positive o}
    (he : e.1.core.range = (y.curve i).range) (ha : a.1.core.range = (x.curve i).range) :
    a.1.core.MeetsOnce e.1.core :=
  ((h.1.of_range_eq ha.symm).symm.of_range_eq he.symm).symm

/-- A simple step is the image under a turn, up to isotopy. -/
theorem IsSimpleStepAt.exists_turn [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (h : IsSimpleStepAt i x y) :
    ∃ s : List (Positive o), IsTurn i x y s ∧
      (x.map (Positive.twists s)).IsIsotopyStep y := by
  have hy : (y.curve i).range ⊆ x.complExcept i := subset_complExcept_iff.2 fun l hl => by
    rw [h.2 l hl]
    exact y.isCutSystem.1 hl
  obtain ⟨e, hes, he, hefix⟩ := Positive.exists_of_subset o (x.isOpen_complExcept i) hy 1
  obtain ⟨a, has, ha, hafix⟩ := Positive.exists_of_subset o (x.isOpen_complExcept i)
    (x.range_subset_complExcept i) 1
  refine ⟨[e, a], ⟨e, a, rfl, hes, has, he, ha⟩, ?_⟩
  obtain ⟨g, hg, hgU, him⟩ := a.2.exists_isotopy_image_eq e.2 (has.trans hes.symm)
    (h.meetsOnce_core he ha) (x.isOpen_complExcept i) (ha.le.trans (x.range_subset_complExcept i))
    (he.le.trans hy) hafix hefix
  refine ⟨g, Equiv.refl _, hg, fun j => ?_⟩
  rw [range_map_curve, Equiv.refl_apply,
    show Positive.twists [e, a] '' (x.curve j).range =
      a.1.twist '' (e.1.twist '' (x.curve j).range) by rw [image_image]; rfl]
  by_cases hj : j = i
  · subst hj
    rw [← ha, him, he]
  · have hout : ∀ p ∈ (x.curve j).range, p ∉ x.complExcept i := fun p hp hc =>
      hc (mem_biUnion (mem_compl_singleton_iff.2 hj) hp)
    rw [image_congr fun p hp => hefix p (hout p hp), image_id',
      image_congr fun p hp => hafix p (hout p hp), image_id',
      image_congr (g := fun p => p) fun p hp => hgU (hout p hp), image_id', h.2 j hj]

variable {c : LayerCollar F} (hm : c.HasTwistMoves o) (x₀ : CutVertex n F)

/-- After every word reaching the system the word may be dropped. -/
def IsNullWord (x : CutVertex n F) (s : List (Positive o)) : Prop :=
  ∀ w, x₀.IsReached w x → hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w)

/-- A word of a step: one which may be dropped for a neutral step, a turn for a simple one,
carrying the first system to the second up to isotopy. -/
def IsEdgeWord (x y : CutVertex n F) (s : List (Positive o)) : Prop :=
  (x.map (Positive.twists s)).IsIsotopyStep y ∧
    (x.IsNeutralStep y ∧ IsNullWord hm x₀ x s ∨ ∃ i, IsSimpleStepAt i x y ∧ IsTurn i x y s)

/-- A word of a path: the words of its steps, one after another. -/
inductive IsPathWord : List (CutVertex n F) → List (Positive o) → Prop
  /-- A single system has the empty word. -/
  | single (x : CutVertex n F) : IsPathWord [x] []
  /-- The word of the first step comes first. -/
  | cons {x y : CutVertex n F} {p : List (CutVertex n F)} {s t : List (Positive o)} :
      IsEdgeWord hm x₀ x y s → IsPathWord (y :: p) t → IsPathWord (x :: y :: p) (s ++ t)

variable {hm x₀} {w : List (Positive o)} {s s' : List (Positive o)}

/-- The empty word is a null word. -/
theorem isNullWord_nil (x : CutVertex n F) : IsNullWord hm x₀ x [] :=
  fun w _ => by rw [hm.word_nil, mul_one]; exact LayerCollar.HasTwistMoves.LowerEquivalent.refl hm _

/-- An isotopy step has the empty word. -/
theorem IsIsotopyStep.isEdgeWord_nil (h : x.IsIsotopyStep y) : IsEdgeWord hm x₀ x y [] :=
  ⟨IsIsotopyStep.trans (.of_range_eq (Equiv.refl _) fun i => (range_map_curve _ _ i).trans
    (image_id _)) h, .inl ⟨.inl h, isNullWord_nil x⟩⟩

/-- A word reaching the first system of a step, continued by a word of it, reaches the second. -/
theorem IsEdgeWord.isReached (h : IsEdgeWord hm x₀ x y s) (hw : x₀.IsReached w x) :
    x₀.IsReached (w ++ s) y :=
  hw.append h.1

/-- A simple step has a turn as word. -/
theorem IsSimpleStepAt.exists_edgeWord [CompactSpace F] (h : IsSimpleStepAt i x y) :
    ∃ s, IsEdgeWord hm x₀ x y s ∧ IsTurn i x y s := by
  obtain ⟨s, hs, hmove⟩ := h.exists_turn o
  exact ⟨s, ⟨hmove, .inr ⟨i, h, hs⟩⟩, hs⟩

/-- A neutral step has a word which may be dropped. -/
theorem IsNeutralStep.exists_edgeWord [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (h : x.IsNeutralStep y) : ∃ s, IsEdgeWord hm x₀ x y s ∧ IsNullWord hm x₀ x s := by
  rcases h with h | ⟨k, σ, hd, hk⟩
  · exact ⟨[], h.isEdgeWord_nil, isNullWord_nil x⟩
  · obtain ⟨a, b, hs, hab, ha, hb, hmove⟩ :=
      IsDisjointStepAt.exists_annulusPair (y := y.reindex σ) o ⟨hd, hk⟩
    have hnull : IsNullWord hm x₀ x [a, b.inverse] := fun w hw => by
      rw [hm.word_cons, show hm.word [b.inverse] = (hm.letter b)⁻¹ from hm.letter_inverse b]
      exact hm.lowerEquivalent_pair hx₀ hw hs hab ha.1 hb.1 ha.2 hb.2
    exact ⟨_, ⟨hmove.trans (y.isIsotopyStep_reindex σ), .inl ⟨.inr ⟨k, σ, hd, hk⟩, hnull⟩⟩, hnull⟩

/-- Every step has a word. -/
theorem IsStep.exists_edgeWord [CompactSpace F] (hx₀ : c.IsLowerSystem x₀) (h : x.IsStep y) :
    ∃ s, IsEdgeWord hm x₀ x y s := by
  rcases h with h | ⟨i, h⟩
  · exact (h.exists_edgeWord hx₀).imp fun _ h => h.1
  · exact h.exists_edgeWord.imp fun _ h => h.1

/-- Two turns of one step give one element. -/
theorem IsTurn.word_eq (h : IsTurn i x y s) (h' : IsTurn i x y s') : hm.word s = hm.word s' := by
  obtain ⟨e, a, rfl, hes, has, he, ha⟩ := h
  obtain ⟨e', a', rfl, hes', has', he', ha'⟩ := h'
  rw [hm.word_cons, hm.word_cons e',
    hm.letter_eq_of_range (he.trans he'.symm) (hes.trans hes'.symm)]
  exact congrArg (hm.letter e' * ·)
    (hm.letter_eq_of_range (ha.trans ha'.symm) (has.trans has'.symm))

/-- The turn of a simple step which is also neutral may be dropped. -/
theorem IsSimpleStepAt.isNullWord_turn (hx₀ : c.IsLowerSystem x₀) (h : IsSimpleStepAt i x y)
    (hn : x.IsNeutralStep y) (hs : IsTurn i x y s) : IsNullWord hm x₀ x s := by
  intro w hw
  obtain ⟨e, a, rfl, -, -, he, ha⟩ := hs
  rcases hn with ⟨g, σ, hg, him⟩ | ⟨k, σ, hd, hk⟩
  · have h1 := hm.lowerEquivalent_absorb hx₀ hw hg (a := e) (i := σ.symm i)
      ((him _).trans (by rw [σ.apply_symm_apply, he]))
    have h2 := hm.lowerEquivalent_absorb hx₀ hw (IsIsotopicToIdIn.id (U := univ)
      ).isCompactlyIsotopicToId (a := a) (i := i) (by rw [image_id, ha])
    rw [hm.word_cons, ← mul_assoc]
    exact (h1.mul_right _).trans h2
  · obtain rfl : i = k := by
      by_contra hne
      exact h.range_ne _ (hk i hne)
    by_cases hσ : σ i = i
    · rw [hσ] at hd
      exact absurd hd h.1.not_disjoint
    · have hj : σ.symm i ≠ i := fun e => hσ (by conv_lhs => rw [← e, σ.apply_symm_apply])
      have := hk _ hj
      rw [σ.apply_symm_apply] at this
      exact absurd this.symm (h.symm.range_ne _)

/-- Two words of one step are equivalent below after a word reaching its source. -/
theorem IsEdgeWord.lowerEquivalent (hx₀ : c.IsLowerSystem x₀) (h : IsEdgeWord hm x₀ x y s)
    (h' : IsEdgeWord hm x₀ x y s') (hw : x₀.IsReached w x) :
    hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w * hm.word s') := by
  rcases h.2 with ⟨hn, hs⟩ | ⟨i, hi, hs⟩ <;> rcases h'.2 with ⟨hn', hs'⟩ | ⟨k, hk, hs'⟩
  · exact (hs w hw).trans (hs' w hw).symm
  · exact (hs w hw).trans (hk.isNullWord_turn hx₀ hn hs' w hw).symm
  · exact (hi.isNullWord_turn hx₀ hn' hs w hw).trans (hs' w hw).symm
  · obtain rfl := hi.place_unique hk
    rw [hs.word_eq hs']
    exact LayerCollar.HasTwistMoves.LowerEquivalent.refl hm _

/-- Every path has a word. -/
theorem exists_isPathWord [CompactSpace F] (hx₀ : c.IsLowerSystem x₀) :
    ∀ (x : CutVertex n F) (p : List (CutVertex n F)), IsPath (x :: p) →
      ∃ s, IsPathWord hm x₀ (x :: p) s
  | x, [], _ => ⟨[], .single x⟩
  | x, y :: p, hp => by
    obtain ⟨hxy, hp⟩ := List.isChain_cons_cons.1 hp
    obtain ⟨s, hs⟩ := hxy.exists_edgeWord hx₀
    obtain ⟨t, ht⟩ := exists_isPathWord hx₀ y p hp
    exact ⟨s ++ t, .cons hs ht⟩

/-- A word reaching the first system of a path, continued by a word of it, reaches the last. -/
theorem IsPathWord.isReached {p : List (CutVertex n F)} (h : IsPathWord hm x₀ p s)
    (hw : ∀ x ∈ p.head?, x₀.IsReached w x) : ∀ y ∈ p.getLast?, x₀.IsReached (w ++ s) y := by
  induction h generalizing w with
  | single x => simpa using hw
  | @cons x y p s t h _ ih =>
    rw [← List.append_assoc, List.getLast?_cons_cons]
    exact ih (by simpa using h.isReached (hw x rfl))

/-- Two words of one path are equivalent below after a word reaching its first system. -/
theorem IsPathWord.lowerEquivalent (hx₀ : c.IsLowerSystem x₀) {p : List (CutVertex n F)}
    (h : IsPathWord hm x₀ p s) (h' : IsPathWord hm x₀ p s')
    (hw : ∀ x ∈ p.head?, x₀.IsReached w x) :
    hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w * hm.word s') := by
  induction h generalizing w s' with
  | single x =>
    cases h'
    exact LayerCollar.HasTwistMoves.LowerEquivalent.refl hm _
  | @cons x y p s t hs _ ih =>
    cases h' with
    | @cons _ _ _ s₁ t₁ hs₁ ht₁ =>
      rw [hm.word_append, hm.word_append, ← mul_assoc, ← mul_assoc]
      refine ((hs.lowerEquivalent hx₀ hs₁ (hw x rfl)).mul_right _).trans ?_
      rw [← hm.word_append w s₁]
      exact ih ht₁ (by simpa using hs₁.isReached (hw x rfl))

/-- A word of two paths joined at a system is that of the first followed by that of the second. -/
theorem IsPathWord.split : ∀ (u : List (CutVertex n F)) {x : CutVertex n F}
    {v : List (CutVertex n F)} {s : List (Positive o)}, IsPathWord hm x₀ (u ++ x :: v) s →
      ∃ s₁ s₂, s = s₁ ++ s₂ ∧ IsPathWord hm x₀ (u ++ [x]) s₁ ∧ IsPathWord hm x₀ (x :: v) s₂
  | [], x, _, s, h => ⟨[], s, rfl, .single x, h⟩
  | [a], x, v, s, h => by
    cases h with
    | @cons _ _ _ s₁ t₁ hs ht => exact ⟨s₁ ++ [], t₁, by simp, .cons hs (.single x), ht⟩
  | a :: b :: u, x, v, s, h => by
    cases h with
    | @cons _ _ _ s₁ t₁ hs ht =>
      obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := IsPathWord.split (b :: u) ht
      exact ⟨s₁ ++ r₁, r₂, (List.append_assoc _ _ _).symm, .cons hs h₁, h₂⟩

/-- Words of two paths joined at a system give one of the joined path. -/
theorem IsPathWord.join : ∀ (u : List (CutVertex n F)) {x : CutVertex n F}
    {v : List (CutVertex n F)} {s₁ s₂ : List (Positive o)}, IsPathWord hm x₀ (u ++ [x]) s₁ →
      IsPathWord hm x₀ (x :: v) s₂ → IsPathWord hm x₀ (u ++ x :: v) (s₁ ++ s₂)
  | [], _, _, _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | [a], x, v, _, _, h₁, h₂ => by
    cases h₁ with
    | @cons _ _ _ s t hs ht =>
      cases ht
      simpa using IsPathWord.cons hs h₂
  | a :: b :: u, x, v, _, _, h₁, h₂ => by
    cases h₁ with
    | @cons _ _ _ s t hs ht =>
      rw [List.append_assoc]
      exact .cons hs (IsPathWord.join (b :: u) ht h₂)

end CutVertex

end Canon
