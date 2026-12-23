/-
What is constant on the components of a diagram.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingComponent
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SelectCircles

/-!
# Functions on the components of a diagram

The two ends of a maximum lie on one component, and so do those of a minimum.  Conversely a
function of the points of the cuts that is constant along strands through levels and on the ends
of every maximum and minimum is constant on every component.  The components may be numbered
afresh, and the tangle drawn by the diagram then has its closed curves numbered in the same way.

* `SkeinStructure.LoopExpansion.componentOf_eq_of_isCapEnd`, `componentOf_eq_of_isCupEnd`.
* `SkeinStructure.LoopExpansion.eq_of_componentOf_eq`: a function constant on components.
* `SkeinStructure.LoopExpansion.exists_renumber`: the components numbered afresh.
-/

open StrandChord (Plat.isUp Plat.partner)

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The partner of a place that is even. -/
private theorem partner_eq_of_val {n : ℕ} {x y : Fin (2 * n)} (hx : x.val % 2 = 0)
    (hy : y.val = x.val + 1) : Plat.partner x = y := by
  unfold StrandChord.Plat.partner
  rw [if_pos hx]
  exact Fin.ext (by rw [StrandChord.Plat.val_odd, StrandChord.Plat.val_slot]; omega)

/-- **The two ends of a maximum lie on one component.** -/
theorem componentOf_eq_of_isCapEnd {j : ℕ} (hj : j < D.levels.length) {s t : D.Strand}
    (hs : s.1.1 = j + 1) (ht : t.1.1 = j + 1) (hcs : D.levels[j].IsCapEnd s.1.2)
    (hct : D.levels[j].IsCapEnd t.1.2) : D.componentOf s = D.componentOf t := by
  by_cases hpq : s.1.2 = t.1.2
  · rw [Subtype.ext (Prod.ext (hs.trans ht.symm) hpq) (a1 := s) (a2 := t)]
  have hud := isUp_ne_of_isCapEnd D hj hcs hct hpq
  rw [show (j + 1, s.1.2) = s.1 from Prod.ext hs.symm rfl,
    show (j + 1, t.1.2) = t.1 from Prod.ext ht.symm rfl] at hud
  have e := D.edge_capEnd hs hj hcs
  have e' := D.edge_capEnd ht hj hct
  have := (D.chained.count 0 hj.le).1
  cases hu : D.isUp s.1
  · rw [hu, Bool.not_false] at hud
    rw [hud, if_pos rfl] at e'
    rw [hu, if_neg Bool.false_ne_true] at e
    exact D.componentOf_partner hud (partner_eq_of_val (by omega) (by omega)).symm
  · rw [hu, Bool.not_true] at hud
    rw [hud, if_neg Bool.false_ne_true] at e'
    rw [hu, if_pos rfl] at e
    exact (D.componentOf_partner hu (partner_eq_of_val (by omega) (by omega)).symm).symm

/-- **The two ends of a minimum lie on one component.** -/
theorem componentOf_eq_of_isCupEnd {j : ℕ} (hj : j < D.levels.length) {s t : D.Strand}
    (hs : s.1.1 = j) (ht : t.1.1 = j) (hcs : D.levels[j].IsCupEnd s.1.2)
    (hct : D.levels[j].IsCupEnd t.1.2) : D.componentOf s = D.componentOf t := by
  by_cases hpq : s.1.2 = t.1.2
  · rw [Subtype.ext (Prod.ext (hs.trans ht.symm) hpq) (a1 := s) (a2 := t)]
  obtain ⟨-, -, -, -, hcup⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  have hud : D.isUp t.1 = !D.isUp s.1 := by
    generalize D.levels[j] = l at hcs hct hcup
    cases l with
    | @cup u i hi =>
      have hfl := hcup u i _ rfl
      simp only [Level.Shape.IsCupEnd] at hcs hct
      simp only [isUp, hs, ht]
      rcases hcs with h | h <;> rcases hct with h' | h'
      · exact absurd (h.trans h'.symm) hpq
      · rw [h, h', hfl]
      · rw [h, h', hfl, Bool.not_not]
      · exact absurd (h.trans h'.symm) hpq
    | crossing => exact hcs.elim
    | cap => exact hcs.elim
    | move => exact hcs.elim
  subst hs
  obtain ⟨⟨x, hx, hxe⟩, -⟩ := D.edge_cupEnd hj hcs
  obtain ⟨⟨y, hy, hye⟩, -⟩ := D.edge_cupEnd (s := t) (by omega) (by simpa [ht] using hct)
  rw [ht] at hy
  cases hu : D.isUp s.1
  · rw [hu, Bool.not_false] at hud
    rw [hud, if_pos rfl] at hy
    rw [hu, if_neg Bool.false_ne_true] at hx
    refine (D.componentOf_cupPartner hu ?_).symm
    rw [hxe, hye, Equiv.symm_apply_apply,
      ← partner_eq_of_val (x := y) (y := x) (by omega) (by omega),
      StrandChord.Plat.partner_partner]
  · rw [hu, Bool.not_true] at hud
    rw [hud, if_neg Bool.false_ne_true] at hy
    rw [hu, if_pos rfl] at hx
    refine D.componentOf_cupPartner hud ?_
    rw [hxe, hye, Equiv.symm_apply_apply,
      ← partner_eq_of_val (x := x) (y := y) (by omega) (by omega),
      StrandChord.Plat.partner_partner]

/-- Points of one edge at neighbouring cuts are joined through the level between them. -/
theorem thru_eq_of_edge_eq_succ {s t : D.Strand} (he : D.edge t = D.edge s)
    (hl : t.1.1 = s.1.1 + 1) (hj : s.1.1 < D.levels.length) :
    ¬ D.levels[s.1.1].IsCupEnd s.1.2 ∧ t.1.2 = D.levels[s.1.1].thru s.1.2 := by
  have hne : ¬ D.levels[s.1.1].IsCupEnd s.1.2 := fun h => by
    have := (D.edge_cupEnd hj h).2 t he
    omega
  refine ⟨hne, ?_⟩
  have hs := (D.mem_cutPoints_iff.1 s.2).2
  have ht := (D.mem_cutPoints_iff.1 t.2).1
  obtain ⟨-, hq, -⟩ := Level.Shape.simpleThrough_row (Level.Shape.cutWidth_eq hj ▸ hs) hne
  obtain ⟨u, hu⟩ : ∃ u : D.Strand, u.1 = (s.1.1 + 1, D.levels[s.1.1].thru s.1.2) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨show s.1.1 + 1 < D.levels.length by omega,
      D.chained.below_eq hj ▸ hq⟩⟩, rfl⟩
  have heu := D.edge_thru hj hne (s' := u) (by rw [hu]) (by rw [hu])
  rw [D.edge_injective_level (s := t) (s' := u) (by rw [hu, hl]) (he.trans heu.symm), hu]

/-- A point with no point above it on its edge is an end of a maximum. -/
theorem isCapEnd_of_forall_le {s : D.Strand}
    (h : ∀ z, D.edge z = D.edge s → s.1.1 ≤ z.1.1) :
    ∃ (j : ℕ) (hj : j < D.levels.length), s.1.1 = j + 1 ∧ D.levels[j].IsCapEnd s.1.2 := by
  obtain ⟨h1, h2⟩ := D.mem_cutPoints_iff.1 s.2
  have h0 : s.1.1 ≠ 0 := fun e => by
    rw [e, D.chained.cutWidth_zero, NonAssocWord.length_one] at h2
    omega
  have hj : s.1.1 - 1 < D.levels.length := by omega
  refine ⟨s.1.1 - 1, hj, by omega, ?_⟩
  by_contra hne
  have hb : s.1.2 < D.levels[s.1.1 - 1].below.length := by
    rw [D.chained.below_eq hj, show s.1.1 - 1 + 1 = s.1.1 by omega]
    exact h2
  obtain ⟨q, hq, hq', hqp⟩ := Level.Shape.exists_thru_eq hb hne
  obtain ⟨u, hu⟩ : ∃ u : D.Strand, u.1 = (s.1.1 - 1, q) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj, Level.Shape.cutWidth_eq hj ▸ hq⟩⟩, rfl⟩
  have := h u (D.edge_thru (s := u) (s' := s) (by rw [hu]; exact hj) (by simpa [hu] using hq')
    (by simp [hu]; omega) (by simp [hu, hqp])).symm
  rw [hu] at this
  simp only at this
  omega

/-- A point with no point below it on its edge is an end of a minimum. -/
theorem isCupEnd_of_forall_le {s : D.Strand}
    (h : ∀ z, D.edge z = D.edge s → z.1.1 ≤ s.1.1) :
    ∃ hj : s.1.1 < D.levels.length, D.levels[s.1.1].IsCupEnd s.1.2 := by
  obtain ⟨hj, h2⟩ := D.mem_cutPoints_iff.1 s.2
  refine ⟨hj, ?_⟩
  by_contra hne
  obtain ⟨-, hq, -⟩ := Level.Shape.simpleThrough_row (Level.Shape.cutWidth_eq hj ▸ h2) hne
  rw [D.chained.below_eq hj] at hq
  have hj' : s.1.1 + 1 < D.levels.length := by
    by_contra hn
    rw [Level.Shape.cutWidth_of_le (by omega)] at hq
    exact Nat.not_lt_zero _ hq
  obtain ⟨u, hu⟩ : ∃ u : D.Strand, u.1 = (s.1.1 + 1, D.levels[s.1.1].thru s.1.2) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj', hq⟩⟩, rfl⟩
  have := h u (D.edge_thru hj hne (by rw [hu]) (by rw [hu]))
  rw [hu] at this
  simp only at this
  omega

/-- **A function constant on the components.**  A function of the points of the cuts that is
constant along strands through levels and on the two ends of every maximum and minimum is
constant on every component. -/
theorem eq_of_componentOf_eq {α : Type*} (f : D.Strand → α)
    (hthru : ∀ (s t : D.Strand) (hj : s.1.1 < D.levels.length),
      ¬ D.levels[s.1.1].IsCupEnd s.1.2 → t.1.1 = s.1.1 + 1 →
      t.1.2 = D.levels[s.1.1].thru s.1.2 → f t = f s)
    (hcap : ∀ (j : ℕ) (hj : j < D.levels.length) (s t : D.Strand), s.1.1 = j + 1 →
      t.1.1 = j + 1 → D.levels[j].IsCapEnd s.1.2 → D.levels[j].IsCapEnd t.1.2 → f s = f t)
    (hcup : ∀ (j : ℕ) (hj : j < D.levels.length) (s t : D.Strand), s.1.1 = j → t.1.1 = j →
      D.levels[j].IsCupEnd s.1.2 → D.levels[j].IsCupEnd t.1.2 → f s = f t)
    {s t : D.Strand} (h : D.componentOf s = D.componentOf t) : f s = f t := by
  have hfol : ∀ a b : D.Strand, D.Follows a b → f b = f a := by
    intro a b hab
    rcases hab with ⟨h1, -, h3⟩ | ⟨-, -, hl, -, hall⟩ | ⟨-, -, hl, -, hall⟩
    · obtain ⟨hj, -⟩ := D.mem_cutPoints_iff.1 a.2
      obtain ⟨hj', -⟩ := D.mem_cutPoints_iff.1 b.2
      split at h3
      · obtain ⟨hne, hth⟩ := thru_eq_of_edge_eq_succ D h1.symm h3 hj'
        exact (hthru b a hj' hne h3 hth).symm
      · obtain ⟨hne, hth⟩ := thru_eq_of_edge_eq_succ D h1 h3 hj
        exact hthru a b hj hne h3 hth
    · obtain ⟨j, hj, ha, hca⟩ := isCapEnd_of_forall_le D fun z hz => hall z (Or.inl hz)
      obtain ⟨j', hj', hb, hcb⟩ :=
        isCapEnd_of_forall_le D (s := b) fun z hz => hl ▸ hall z (Or.inr hz)
      obtain rfl : j = j' := by omega
      exact hcap j hj b a hb ha hcb hca
    · obtain ⟨hj, hca⟩ := isCupEnd_of_forall_le D fun z hz => hall z (Or.inl hz)
      obtain ⟨hj', hcb⟩ := isCupEnd_of_forall_le D (s := b) fun z hz => hl ▸ hall z (Or.inr hz)
      exact hcup a.1.1 hj b a hl rfl (by simpa [hl] using hcb) hca
  set c := D.componentOf s
  obtain ⟨i₀, hi₀, hsi⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff s c).2 rfl)
  have hall : ∀ n, f ((D.strandsAlong c)[(i₀ + n) % (D.strandsAlong c).length]'(
      Nat.mod_lt _ (by omega))) = f s := by
    intro n
    induction n with
    | zero => simp [Nat.mod_eq_of_lt hi₀, hsi]
    | succ n ih =>
      have hf := hfol _ _ (D.follows_strandsAlong c _ (Nat.mod_lt (i₀ + n) (by omega)))
      rw [← ih, ← hf]
      simp [Nat.add_assoc]
  obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff t c).2 h.symm)
  have hm : (i₀ + (i + (D.strandsAlong c).length - i₀)) % (D.strandsAlong c).length = i := by
    rw [show i₀ + (i + (D.strandsAlong c).length - i₀) = i + (D.strandsAlong c).length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [← hti]
  simpa only [hm] using (hall (i + (D.strandsAlong c).length - i₀)).symm

/-- **The components numbered afresh.**  The diagram with the components numbered by `e` draws
the tangle with the closed curves numbered in the same way. -/
theorem exists_renumber {k' : ℕ} (e : Fin k' ≃ Fin k) {T : TangleB 0 k} (hT : D.Draws T) :
    ∃ D' : ParenthesizedDiagram k', D'.levels = D.levels ∧ D'.dirs = D.dirs ∧
      (∀ c, D'.walk c = D.walk (e c)) ∧
      D'.Draws (SkeinStructure.LoopExpansion.selectCircles T e.toEmbedding) := by
  refine ⟨{
      slices := D.slices
      walk := fun c => D.walk (e c)
      joins := D.joins
      walk_follows := fun c => D.walk_follows (e c)
      exhausts := ?_
      walk_ne_nil := fun c => D.walk_ne_nil (e c)
      walk_start := fun c => D.walk_start (e c) }, rfl, rfl, fun _ => rfl, ?_⟩
  · refine (List.Perm.flatten ?_).trans D.exhausts
    rw [List.ofFn_eq_map, List.ofFn_eq_map, show (List.finRange k').map (fun c => D.walk (e c)) =
      ((List.finRange k').map e).map D.walk by rw [List.map_map]; rfl]
    refine List.Perm.map _ ?_
    exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
      (List.nodup_finRange _)).2 fun x => by simpa using e.surjective x
  · have hjets : (SkeinStructure.LoopExpansion.selectCircles T e.toEmbedding).jets = T.jets := by
      refine Set.Subset.antisymm (SkeinStructure.LoopExpansion.jets_selectCircles_subset T _) ?_
      rintro j (⟨i, -⟩ | ⟨κ, t, rfl⟩)
      · exact i.elim0
      · exact Or.inr ⟨e.symm κ, t, by simp⟩
    obtain ⟨z, h1, h2, h3⟩ := hT
    refine ⟨z, h1, fun p hp => h2 p ?_, fun j => ?_⟩
    · rw [TangleB.carrier_eq_image_jets] at hp ⊢
      rwa [hjets] at hp
    · obtain ⟨hl, hw, hon⟩ := h3 j
      have hcar : (SkeinStructure.LoopExpansion.selectCircles T e.toEmbedding).carrier =
          T.carrier := by
        rw [TangleB.carrier_eq_image_jets, TangleB.carrier_eq_image_jets, hjets]
      refine ⟨?_, ?_, fun c i hi => ?_⟩
      · exact ⟨fun j hj => hl.1 j (hjets ▸ hj), by
          simpa [TangleB.IsStrandWord, TangleB.levelJets, hjets, signs, dirs] using hl.2⟩
      · obtain ⟨zs, ws, hzs, hin, hws, hfl, hreg⟩ := hw
        refine ⟨zs, ws, hzs, hin, hws.imp ?_, hfl, fun z hz hnot => ?_⟩
        · rintro z w (⟨-, s, ⟨hclear, x, hx0, hx1, hn, hL, hR⟩, rfl⟩ | ⟨m, hm, -⟩)
          · exact Or.inl ⟨by simp, s, ⟨fun j hj => hclear j (hjets ▸ hj), x, hx0, hx1,
              SkeinStructure.LoopExpansion.isNode_selectCircles _ hn fun j hj _ => hjets ▸ hj,
              by simpa [TangleB.IsStrandWord, TangleB.levelJets, hjets] using hL,
              by simpa [TangleB.IsStrandWord, TangleB.levelJets, hjets] using hR⟩, rfl⟩
          · simp at hm
        · obtain ⟨⟨l, hc, hst⟩, -⟩ := hreg z hz hnot
          exact ⟨⟨l, fun j hj => hc j (hjets ▸ hj), by
            simpa [TangleB.IsStrandWord, TangleB.levelJets, hjets] using hst⟩, by simp⟩
      · obtain ⟨p, hp, hpz, hpc⟩ := hon (e c) i hi
        exact ⟨p, hp, hpz, by rw [hcar]; exact hpc⟩

end SkeinStructure.LoopExpansion
