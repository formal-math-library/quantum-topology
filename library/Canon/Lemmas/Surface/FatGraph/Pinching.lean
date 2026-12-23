/-
Turns which a fat map folds.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Subdivide

/-!
# Pinched turns

A turn is pinched when a fat map sends both of its darts into one bundle of strands.  In a tight
map the strands inside such a bundle all start at the vertex of the turn, so neighbouring darts
inside it can be folded.

* `Surface.FatGraph.IsTwoValent`: a dart at an unmarked vertex of valence two.
* `Surface.FatGraph.FatMap.PinchedDarts`, `PinchedRun`, `Adjacent`: the turns.
* `Surface.FatGraph.FatMap.PinchedRun.adjacent`: the pieces of a pinched turn can be folded.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- A dart at an unmarked vertex of valence two. -/
def IsTwoValent (G : FatGraph) (d : G.Dart) : Prop :=
  d ∉ G.marked ∧ G.σ d ≠ d ∧ G.σ (G.σ d) = d

/-- A vertex of valence two has two darts. -/
theorem IsTwoValent.eq_or_eq {d z : G.Dart} (hd : IsTwoValent G d) (h : G.SameVertex d z) :
    z = d ∨ z = G.σ d := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e <;> rw [e]
    exacts [Or.inr rfl, Or.inl hd.2.2]

/-- The next dart at a vertex of valence two has the same valence. -/
theorem IsTwoValent.σ {d : G.Dart} (hd : IsTwoValent G d) : IsTwoValent G (G.σ d) :=
  ⟨fun h => hd.1 ((G.σ_mem_marked d).1 h), fun h => hd.2.1 (by rwa [hd.2.2, eq_comm] at h),
    congrArg G.σ hd.2.2⟩

/-- No dart lies between a dart and the next one. -/
theorem not_btw_σ (a z : G.Dart) : ¬ G.Btw a z (G.σ a) := by
  intro h
  have h1 : G.steps a (G.σ a) ≤ 1 := steps_le one_pos (by simp)
  have h2 := steps_pos h.1
  have := h.2.2.2.2
  omega

/-- Between a dart and a third one comes the next dart, unless it is that one. -/
theorem btw_σ {a c : G.Dart} (h : G.SameVertex a c) (hne : a ≠ c) (hσ : G.σ a ≠ c) :
    G.Btw a (G.σ a) c := by
  have hs : G.SameVertex a (G.σ a) :=
    Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hne' : a ≠ G.σ a := fun e => hne (h.eq_of_left e.symm)
  refine (btw_or_btw hs h hne' hne hσ).resolve_right fun hb => not_btw_σ a c hb

namespace FatMap

variable (g : FatMap G H)

/-- The first strands of two darts are pinched, in one of the two orders. -/
def PinchedDarts (a b : G.Dart) : Prop :=
  g.Pinched (g.first a) (g.first b) ∨ g.Pinched (g.first b) (g.first a)

/-- The turn from `x` forward to `y` goes into one bundle, in which all marked strands belong to
its own vertex. -/
def PinchedRun (x y : G.Dart) : Prop :=
  G.SameVertex x y ∧ g.lt (g.first x) (g.first y) ∧
    ∀ u : g.Strands, u.IsMarked → g.lt (g.first x) u → g.lt u (g.first y) → G.SameVertex u.1 x

/-- The first strands of a dart and of the next one are neighbours in one bundle. -/
def Adjacent (a : G.Dart) : Prop :=
  g.lt (g.first a) (g.first (G.σ a)) ∧
    ∀ u : g.Strands, ¬ (g.lt (g.first a) u ∧ g.lt u (g.first (G.σ a)))

variable {g}

/-- The darts of a vertex of a strand. -/
theorem sameVertex_first_iff {x : G.Dart} {u : g.Strands} :
    Strand.SameVertex (g.first x) u ↔ (u.2 : ℕ) = 0 ∧ G.SameVertex x u.1 := by
  constructor
  · rintro (⟨-, h₁, h₂⟩ | ⟨h, -⟩)
    exacts [⟨h₁, h₂⟩, absurd rfl h]
  · exact fun ⟨h₁, h₂⟩ => Or.inl ⟨rfl, h₁, h₂⟩

/-- A strand at place zero is a first strand. -/
theorem eq_first_of_eq_zero {u : g.Strands} (h : (u.2 : ℕ) = 0) : u = g.first u.1 := by
  obtain ⟨d, i⟩ := u
  exact congrArg (Sigma.mk d) (Fin.ext h)

/-- Being marked depends on the vertex of the strand. -/
theorem isMarked_of_sameVertex {s t : g.Strands} (h : s.SameVertex t) (hs : s.IsMarked) :
    t.IsMarked := by
  rcases h with ⟨-, h₁, h₂⟩ | ⟨h₁, -⟩
  · refine ⟨h₁, ?_⟩
    obtain ⟨i, hi⟩ := h₂.exists_nat_pow_eq
    have : ∀ i, (G.σ ^ i) s.1 ∈ G.marked := by
      intro i
      induction i with
      | zero => exact hs.2
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, G.σ_mem_marked]; exact ih
    exact hi ▸ this i
  · exact absurd hs.1 h₁

/-- Starting at one vertex is symmetric. -/
theorem strandSameVertex_symm {s t : g.Strands} (h : s.SameVertex t) : t.SameVertex s :=
  (g.subdivision_sameVertex t s).1 ((g.subdivision_sameVertex s t).2 h).symm

/-- Starting at one vertex is transitive. -/
theorem strandSameVertex_trans {s t u : g.Strands} (h : s.SameVertex t) (h' : t.SameVertex u) :
    s.SameVertex u :=
  (g.subdivision_sameVertex s u).1
    (((g.subdivision_sameVertex s t).2 h).trans ((g.subdivision_sameVertex t u).2 h'))

/-- Strands in cyclic order between two ordered strands of one bundle lie in that bundle,
between them. -/
theorem lt_lt_of_cycBtw {x u y : g.Strands} (h : g.lt x y) (hc : CycBtw g.lt x u y) :
    g.lt x u ∧ g.lt u y := by
  have e := g.lt_over _ _ h
  rcases hc with hb | ⟨e₁, n, -, -⟩ | ⟨e₁, n, -, -⟩ | ⟨-, -, -, h'⟩ |
    ⟨-, -, hh | ⟨-, h'⟩ | ⟨h', -⟩⟩
  · exact absurd e hb.ne.2.2
  · exact absurd e n
  · exact absurd (e₁.trans e.symm).symm n
  · exact absurd h' (g.lt_asymm h)
  · exact hh
  · exact absurd h' (g.lt_asymm h)
  · exact absurd h' (g.lt_asymm h)

/-- Strands between two others in one bundle are in cyclic order between them. -/
theorem cycBtw_of_lt_of_lt {x u y : g.Strands} (h₁ : g.lt x u) (h₂ : g.lt u y) :
    CycBtw g.lt x u y :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨g.lt_over _ _ h₁, g.lt_over _ _ h₂, Or.inl ⟨h₁, h₂⟩⟩)))

/-- A vertex of which one strand lies inside a turn in one bundle, and which is not the vertex
of the turn, lies inside it with all its strands. -/
theorem lt_lt_of_sameVertex {x y u t : g.Strands} (hxy : x.SameVertex y) (hu : ¬ x.SameVertex u)
    (h₁ : g.lt x u) (h₂ : g.lt u y) (hut : u.SameVertex t) : g.lt x t ∧ g.lt t y := by
  have e : H.SameVertex (Strand.over x) (Strand.over t) :=
    (g.lt_over _ _ h₁).symm ▸ g.sameVertex_over hut
  have n₁ : x ≠ t := fun h => hu (by rw [h]; exact strandSameVertex_symm hut)
  have n₂ : t ≠ y := fun h => hu
    (strandSameVertex_trans hxy (strandSameVertex_symm (h ▸ hut)))
  have hlt := g.lt_trans _ _ _ h₁ h₂
  rcases g.cycBtw_or_cycBtw e (g.sameVertex_over hxy) n₁ (g.ne_of_lt hlt) n₂ with hc | hc
  · exact lt_lt_of_cycBtw hlt hc
  · exact absurd (g.cycBtw_rotate hc)
      (g.noncrossing _ _ _ _ hxy hut hu (cycBtw_of_lt_of_lt h₁ h₂))

/-- **In a tight map everything inside a pinched turn starts at its vertex.** -/
theorem PinchedRun.btw_of_lt (ht : g.IsTight) {x y : G.Dart} (hr : g.PinchedRun x y)
    {u : g.Strands} (h₁ : g.lt (g.first x) u) (h₂ : g.lt u (g.first y)) :
    (u.2 : ℕ) = 0 ∧ G.Btw x u.1 y := by
  obtain ⟨hv, hlt, hm⟩ := hr
  have hxy : (g.first x).SameVertex (g.first y) := Or.inl ⟨rfl, rfl, hv⟩
  by_cases hu : Strand.SameVertex (g.first x) u
  · obtain ⟨hu₀, hu₁⟩ := sameVertex_first_iff.1 hu
    refine ⟨hu₀, ?_⟩
    have hne₁ : x ≠ u.1 := fun e => g.ne_of_lt h₁ (by rw [e]; exact (eq_first_of_eq_zero hu₀).symm)
    have hne₂ : u.1 ≠ y := fun e => g.ne_of_lt h₂ (by rw [← e]; exact eq_first_of_eq_zero hu₀)
    have hne₃ : x ≠ y := fun e => g.ne_of_lt hlt (by rw [e])
    refine (btw_or_btw hu₁ hv hne₁ hne₃ hne₂).resolve_right fun hb => ?_
    have := g.ordered (g.first x) (g.first y) u rfl rfl hu₀ hb
    exact g.cycBtw_asymm this (cycBtw_of_lt_of_lt h₁ h₂)
  · exfalso
    -- every strand at the vertex of `u` is inside the turn
    have hin : ∀ t : g.Strands, u.SameVertex t →
        g.lt (g.first x) t ∧ g.lt t (g.first y) :=
      fun t hut => lt_lt_of_sameVertex hxy hu h₁ h₂ hut
    have humk : ¬ u.IsMarked := fun hmk => hu <| by
      have h0 : (u.2 : ℕ) = 0 := hmk.1
      exact sameVertex_first_iff.2 ⟨h0, (hm u hmk h₁ h₂).symm⟩
    obtain ⟨t, hut, hne | ⟨w, hwm, hw⟩⟩ := ht u humk
    · exact hne ((g.lt_over _ _ (hin t hut).1).symm.trans (g.lt_over _ _ h₁))
    · -- a marked strand between them is at the vertex of the turn, and the chords cross
      obtain ⟨p, q, hp, hq, hpq, hpw, hwq⟩ : ∃ p q : g.Strands,
          (g.lt (g.first x) p ∧ g.lt p (g.first y)) ∧ (g.lt (g.first x) q ∧ g.lt q (g.first y)) ∧
          (p.SameVertex q ∧ u.SameVertex p) ∧ g.lt p w ∧ g.lt w q := by
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨u, t, ⟨h₁, h₂⟩, hin t hut, ⟨hut,
            (g.subdivision_sameVertex u u).1 (Equiv.Perm.SameCycle.refl _ _)⟩, a, b⟩
        · exact ⟨t, u, hin t hut, ⟨h₁, h₂⟩, ⟨strandSameVertex_symm hut, hut⟩, a, b⟩
      have hxw : g.lt (g.first x) w := g.lt_trans _ _ _ hp.1 hpw
      have hwy : g.lt w (g.first y) := g.lt_trans _ _ _ hwq hq.2
      have hxw' : (g.first x).SameVertex w :=
        sameVertex_first_iff.2 ⟨hwm.1, (hm w hwm hxw hwy).symm⟩
      refine g.noncrossing (g.first x) p w q hxw' hpq.1
        (fun h => hu (strandSameVertex_trans h (strandSameVertex_symm hpq.2)))
        (cycBtw_of_lt_of_lt hp.1 hpw) ?_
      exact g.cycBtw_rotate (cycBtw_of_lt_of_lt hxw hwq)

/-- The first piece of a pinched turn can be folded. -/
theorem PinchedRun.adjacent (ht : g.IsTight) {x y : G.Dart} (hr : g.PinchedRun x y) :
    g.Adjacent x := by
  obtain ⟨hv, hlt, hm⟩ := id hr
  have hne : x ≠ y := fun e => g.ne_of_lt hlt (by rw [e])
  by_cases hσ : G.σ x = y
  · refine ⟨hσ.symm ▸ hlt, fun u ⟨h₁, h₂⟩ => ?_⟩
    rw [hσ] at h₂
    have := (hr.btw_of_lt ht h₁ h₂).2
    rw [← hσ] at this
    exact not_btw_σ x _ this
  · have hlt' := lt_lt_of_cycBtw hlt (g.ordered (g.first x) (g.first (G.σ x)) (g.first y)
      rfl rfl rfl (btw_σ hv hne hσ))
    refine ⟨hlt'.1, fun u ⟨h₁, h₂⟩ => ?_⟩
    obtain ⟨hu₀, hb⟩ := hr.btw_of_lt ht h₁ (g.lt_trans _ _ _ h₂ hlt'.2)
    have hu := eq_first_of_eq_zero hu₀
    have n₁ : u.1 ≠ G.σ x := fun e => g.ne_of_lt h₂ (by rw [← e]; exact hu)
    rcases btw_or_btw hb.1 (sameVertex_σ x) hb.2.2.1
      (fun e => g.ne_of_lt hlt'.1 (congrArg g.first e)) n₁ with h | h
    · exact not_btw_σ x _ h
    · exact g.cycBtw_asymm (g.ordered (g.first x) (g.first (G.σ x)) u rfl rfl hu₀ h)
        (cycBtw_of_lt_of_lt h₁ h₂)

/-- What remains of a pinched turn after its first piece is pinched. -/
theorem PinchedRun.tail {x y : G.Dart} (hr : g.PinchedRun x y)
    (hσ : G.σ x ≠ y) : g.PinchedRun (G.σ x) y := by
  obtain ⟨hv, hlt, hm⟩ := id hr
  have hne : x ≠ y := fun e => g.ne_of_lt hlt (by rw [e])
  have hlt' := lt_lt_of_cycBtw hlt (g.ordered (g.first x) (g.first (G.σ x)) (g.first y)
    rfl rfl rfl (btw_σ hv hne hσ))
  exact ⟨Equiv.Perm.sameCycle_apply_left.2 hv, hlt'.2, fun u h h₁ h₂ =>
    Equiv.Perm.sameCycle_apply_right.2 (hm u h (g.lt_trans _ _ _ hlt'.1 h₁) h₂)⟩

/-- A tight map pinches no vertex of valence two. -/
theorem not_isTight_of_pinchedDarts {d : G.Dart} (hd : IsTwoValent G d)
    (h : g.PinchedDarts d (G.σ d)) : ¬ g.IsTight := by
  intro ht
  have key : ∀ a b : G.Dart, IsTwoValent G a → b = G.σ a →
      g.Pinched (g.first a) (g.first b) ∨ g.Pinched (g.first b) (g.first a) → False := by
    rintro a b ha rfl hp
    obtain ⟨t, ht, hne⟩ := ht (g.first a) fun hm => ha.1 hm.2
    obtain ⟨ht₀, ht₁⟩ := sameVertex_first_iff.1 ht
    have htt := eq_first_of_eq_zero ht₀
    rcases ha.eq_or_eq ht₁ with e | e <;> rw [e] at htt <;> subst htt
    · rcases hne with h | ⟨u, -, h | h⟩
      · exact h rfl
      · exact g.lt_asymm h.1 h.2
      · exact g.lt_asymm h.1 h.2
    · rcases hne with h | ⟨u, hu, h⟩
      · rcases hp with hp | hp
        · exact h (g.lt_over _ _ hp.2.1).symm
        · exact h (g.lt_over _ _ hp.2.1)
      · rcases hp with hp | hp <;> rcases h with h | h
        · exact hp.2.2 u hu h.1 h.2
        · exact g.lt_asymm hp.2.1 (g.lt_trans _ _ _ h.1 h.2)
        · exact g.lt_asymm hp.2.1 (g.lt_trans _ _ _ h.1 h.2)
        · exact hp.2.2 u hu h.1 h.2
  exact key d (G.σ d) hd rfl h

/-- A tight map pinches no interior point. -/
theorem IsTight.isImmersed (ht : g.IsTight) : g.IsImmersed := by
  intro s t hs hp
  obtain ⟨hst, hlt, hm⟩ := hp
  obtain ⟨u, hu, hne⟩ := ht s fun h => hs h.1
  have two : ∀ v : g.Strands, s.SameVertex v → v = s ∨ v = t := by
    rintro v (⟨h, -⟩ | ⟨-, h | ⟨h₁, h₂⟩⟩)
    · exact absurd h hs
    · exact Or.inl h.symm
    · rcases hst with ⟨h, -⟩ | ⟨-, h | ⟨h₃, h₄⟩⟩
      · exact absurd h hs
      · exact absurd h (g.ne_of_lt hlt)
      · refine Or.inr ?_
        obtain ⟨d, i⟩ := v
        obtain ⟨e, j⟩ := t
        dsimp only at h₁ h₂ h₃ h₄
        subst h₁ h₃
        exact congrArg (Sigma.mk _) (Fin.ext (by omega))
  rcases two u hu with rfl | rfl
  · rcases hne with h | ⟨w, -, h | h⟩
    · exact h rfl
    · exact g.lt_asymm h.1 h.2
    · exact g.lt_asymm h.1 h.2
  · rcases hne with h | ⟨w, hw, h | h⟩
    · exact h (g.lt_over _ _ hlt).symm
    · exact hm w hw h.1 h.2
    · exact g.lt_asymm hlt (g.lt_trans _ _ _ h.1 h.2)

end FatMap

end FatGraph

end Surface

end
