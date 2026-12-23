/-
The partially ordered set of filling systems of arcs of a surface is acyclic.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Acyclic
import Canon.Lemmas.StatementNotions.OpenModuli.NerveMorse
import Mathlib.Data.Set.Card
import Mathlib.Order.Cover

/-!
# The poset of filling systems

The filling systems of a surface are ordered by inclusion. If their numbers of arcs are bounded, the
chains of filling systems form an acyclic complex: the gradient field of the cells is one of the
poset, and its punctured stars have gradient fields of the same kind.

## Main definitions

* `StatementNotions.OpenModuli.arcs`: the arcs of a cell, as orbits of pairs.

## Main results

* `StatementNotions.OpenModuli.isFace_iff`: faces are the cells next above.
* `StatementNotions.OpenModuli.isAcyclicSet_univ`: the poset of cells is acyclic.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {ι : Type*} {G C : ι → Type*} [∀ i, Group (G i)] [∀ i, CircularOrder (C i)]
  [∀ i, MulAction (G i) (C i)]

/-- The arcs of a cell: the orbits of its pairs. -/
def arcs (b : FillingCell G C) : Set (Σ i, Set (Sym2 (C i))) :=
  {o | ∃ i p q, s(p, q) ∈ b.1 i ∧ o = ⟨i, translates (G i) p q⟩}

variable {b x : FillingCell G C}

theorem mem_arcs_iff {i : ι} {p q : C i} :
    (⟨i, translates (G i) p q⟩ : Σ i, Set (Sym2 (C i))) ∈ arcs b ↔ s(p, q) ∈ b.1 i := by
  refine ⟨fun ⟨i', p', q', h, e⟩ => ?_, fun h => ⟨i, p, q, h, rfl⟩⟩
  obtain rfl : i = i' := congrArg Sigma.fst e
  obtain ⟨g, hg⟩ : s(p, q) ∈ translates (G i) p' q' :=
    eq_of_heq (Sigma.mk.inj e).2 ▸ mem_translates_self p q
  rw [hg]
  exact (b.2 i).smul_mem g _ _ h

theorem arcs_subset_iff : arcs b ⊆ arcs x ↔ b ≤ x := by
  refine ⟨fun h i s hs => ?_, ?_⟩
  · induction s using Sym2.ind with
    | _ p q => exact mem_arcs_iff.1 (h (mem_arcs_iff.2 hs))
  · rintro h _ ⟨i, p, q, hs, rfl⟩
    exact ⟨i, p, q, h i hs, rfl⟩

theorem arcs_injective : Function.Injective (arcs (G := G) (C := C)) := fun _ _ h =>
  le_antisymm (arcs_subset_iff.1 h.subset) (arcs_subset_iff.1 h.symm.subset)

theorem arcs_ssubset_iff : arcs b ⊂ arcs x ↔ b < x := by
  rw [Set.ssubset_iff_subset_ne, arcs_subset_iff, arcs_injective.ne_iff, lt_iff_le_and_ne]

/-- The faces of a cell are the cells with one more arc. -/
theorem isFace_iff : IsFace b x ↔ ∃ o ∉ arcs b, arcs x = insert o (arcs b) := by
  constructor
  · rintro ⟨i, p, q, hpq, hi, hi'⟩
    refine ⟨⟨i, translates (G i) p q⟩, fun h => hpq (mem_arcs_iff.1 h), Set.Subset.antisymm ?_
      (Set.insert_subset ?_ (arcs_subset_iff.2 fun j => ?_))⟩
    · rintro _ ⟨j, p', q', h, rfl⟩
      by_cases hj : j = i
      · subst hj
        rw [hi] at h
        rcases h with h | h
        · exact Or.inr (mem_arcs_iff.2 h)
        · exact Or.inl (by rw [translates_eq_of_mem h])
      · rw [hi' j hj] at h
        exact Or.inr (mem_arcs_iff.2 h)
    · rw [mem_arcs_iff, hi]
      exact Or.inr (mem_translates_self p q)
    · by_cases hj : j = i
      · subst hj
        rw [hi]
        exact Set.subset_union_left
      · exact (hi' j hj).ge
  · rintro ⟨o, ho, h⟩
    obtain ⟨i, p, q, hpq, rfl⟩ : o ∈ arcs x := h ▸ Or.inl rfl
    have hbx : b ≤ x := arcs_subset_iff.1 (h ▸ Set.subset_insert _ _)
    have hx (j : ι) (p' q' : C j) (hs : s(p', q') ∈ x.1 j) : s(p', q') ∈ b.1 j ∨
        (⟨j, translates (G j) p' q'⟩ : Σ i, Set (Sym2 (C i))) = ⟨i, translates (G i) p q⟩ := by
      have := mem_arcs_iff.2 hs
      rw [h] at this
      exact this.symm.imp_left mem_arcs_iff.1
    refine ⟨i, p, q, fun hs => ho (mem_arcs_iff.2 hs), Set.Subset.antisymm (fun s hs => ?_)
      (Set.union_subset (hbx i) ?_), fun j hj => Set.Subset.antisymm (fun s hs => ?_) (hbx j)⟩
    · induction s using Sym2.ind with
      | _ p' q' =>
        refine (hx i p' q' hs).imp_right fun e => ?_
        rw [← eq_of_heq (Sigma.mk.inj e).2]
        exact mem_translates_self p' q'
    · rintro _ ⟨g, rfl⟩
      exact (x.2 i).smul_mem g _ _ hpq
    · induction s using Sym2.ind with
      | _ p' q' => exact (hx j p' q' hs).resolve_right fun e => hj (congrArg Sigma.fst e)

section Stage

variable {N : ℕ} {e : Fin N → Σ i, C i × C i} {c : ∀ i, Set (Sym2 (C i))} {j j' : Fin N}
  {u v : C (e j).1} {u' v' : C (e j').1}

theorem IsStage.mem_iff (h : IsStage e c j u v) (h' : IsStage e c j' u' v') :
    s(u, v) ∈ c (e j).1 ↔ s(u', v') ∈ c (e j').1 := by
  obtain ⟨rfl, rfl, rfl⟩ := h.unique h'
  rfl

open Classical in
theorem IsStage.update_eq (h : IsStage e c j u v) (h' : IsStage e c j' u' v') :
    Function.update c (e j).1 (c (e j).1 \ translates (G (e j).1) u v) =
      Function.update c (e j').1 (c (e j').1 \ translates (G (e j').1) u' v') := by
  obtain ⟨rfl, rfl, rfl⟩ := h.unique h'
  rfl

end Stage

namespace GradientPair

variable [∀ i, IsFareyAction (G i) (C i)] {N : ℕ} {e : Fin N → Σ i, C i × C i} {t : FillingCell G C}

theorem isFace (a : GradientPair (G := G) e) : IsFace a.upper a.lower :=
  ⟨(e a.stage).1, a.left, a.right, a.notMem, a.lower_self, fun _ => a.lower_of_ne⟩

theorem upper_lt_lower (a : GradientPair (G := G) e) : a.upper < a.lower := by
  obtain ⟨o, ho, h⟩ := isFace_iff.1 a.isFace
  rw [← arcs_ssubset_iff, h]
  exact Set.ssubset_insert ho

theorem mem_lower (a : GradientPair (G := G) e) : s(a.left, a.right) ∈ a.lower.1 (e a.stage).1 := by
  rw [a.lower_self]
  exact Or.inr (mem_translates_self _ _)

open Classical in
theorem upper_eq (a : GradientPair (G := G) e) : a.upper.1 = Function.update a.lower.1 (e a.stage).1
    (a.lower.1 (e a.stage).1 \ translates (G (e a.stage).1) a.left a.right) := by
  ext1 i
  by_cases hi : i = (e a.stage).1
  · subst hi
    rw [Function.update_self, a.lower_self, Set.union_sdiff_right]
    refine (sdiff_eq_left.2 (Set.disjoint_left.2 ?_)).symm
    rintro _ hs ⟨g, rfl⟩
    exact a.notMem (by simpa using (a.upper.2 _).smul_mem g⁻¹ _ _ hs)
  · rw [Function.update_of_ne hi, a.lower_of_ne hi]

section List

variable (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1)

include he

/-- A cell is not both the upper cell of a pair and the lower cell of a pair. -/
theorem upper_ne_lower (a a' : GradientPair (G := G) e) : a.upper ≠ a'.lower := fun h =>
  a.notMem ((a.isStage.mem_iff (h ▸ a'.isStage_lower he)).2 (h ▸ a'.mem_lower))

/-- The lower cell determines the pair. -/
theorem ext_lower {a a' : GradientPair (G := G) e} (h : a.lower = a'.lower) : a = a' := by
  refine ext_upper (Subtype.ext ?_)
  have h₁ := a.isStage_lower he
  rw [h] at h₁
  rw [a.upper_eq, a'.upper_eq, h, h₁.update_eq (a'.isStage_lower he)]

omit [∀ i, IsFareyAction (G i) (C i)] in
theorem upper_ne (a : GradientPair (G := G) e) : a.upper ≠ t := fun h =>
  a.isStage.notMem (h ▸ he _)

theorem lower_ne (a : GradientPair (G := G) e) : a.lower ≠ t := fun h =>
  (a.isStage_lower he).notMem (h ▸ he _)

end List

end GradientPair

section Acyclic

variable {M : ℕ} (hM : ∀ b : FillingCell G C, (arcs b).encard ≤ M)

include hM

theorem ncard_arcs_le (b : FillingCell G C) : (arcs b).ncard ≤ M := by
  have h := hM b
  rwa [← (Set.finite_of_encard_le_coe h).cast_ncard_eq, Nat.cast_le] at h

theorem ncard_arcs_lt (h : b < x) : (arcs b).ncard < (arcs x).ncard :=
  Set.ncard_lt_ncard (arcs_ssubset_iff.2 h) (Set.finite_of_encard_le_coe (hM x))

theorem ncard_arcs_of_isFace (h : IsFace b x) : (arcs x).ncard = (arcs b).ncard + 1 := by
  obtain ⟨o, ho, h⟩ := isFace_iff.1 h
  rw [h, Set.ncard_insert_of_notMem ho (Set.finite_of_encard_le_coe (hM b))]

theorem isFace_of_lt (h : b < x) (h' : (arcs x).ncard ≤ (arcs b).ncard + 1) : IsFace b x := by
  have hb := Set.finite_of_encard_le_coe (hM b)
  obtain ⟨hs, o, hox, ho⟩ := Set.ssubset_iff_exists.1 (arcs_ssubset_iff.2 h)
  refine isFace_iff.2 ⟨o, ho, (Set.eq_of_subset_of_ncard_le (Set.insert_subset hox hs) ?_
    (Set.finite_of_encard_le_coe (hM x))).symm⟩
  rwa [Set.ncard_insert_of_notMem ho hb]

/-- Every cell lies in a cell to which no arc can be added, and this has finitely many arcs. -/
theorem exists_top (b : FillingCell G C) :
    ∃ (t : FillingCell G C) (N : ℕ) (e : Fin N → Σ i, C i × C i), b ≤ t ∧
      (∀ x, t ≤ x → x = t) ∧ (∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1) ∧
      ∀ i, ∀ s ∈ t.1 i, ∃ j q, e j = ⟨i, q⟩ ∧ s ∈ translates (G i) q.1 q.2 := by
  obtain ⟨t, ht, hmax⟩ := (measure fun x : FillingCell G C => M - (arcs x).ncard).wf.has_min
    {x | b ≤ x} ⟨b, le_refl b⟩
  have hfin := Set.finite_of_encard_le_coe (hM t)
  have : Finite (arcs t) := hfin
  obtain ⟨N, ⟨f⟩⟩ := Finite.exists_equiv_fin (arcs t)
  choose i p q h h' using fun j => (f.symm j).2
  refine ⟨t, N, fun j => ⟨i j, p j, q j⟩, ht, fun x hx => ?_, h, fun k s hs => ?_⟩
  · by_contra hne
    have hlt : t < x := lt_of_le_of_ne hx fun e => hne e.symm
    have := ncard_arcs_lt hM hlt
    have := ncard_arcs_le hM x
    exact hmax x (ht.trans hx) (show M - (arcs x).ncard < M - (arcs t).ncard by omega)
  · induction s using Sym2.ind with
    | _ x y =>
      have hj := h' (f ⟨_, mem_arcs_iff.2 hs⟩)
      rw [Equiv.symm_apply_apply] at hj
      refine ⟨f ⟨_, mem_arcs_iff.2 hs⟩, ?_⟩
      generalize f ⟨_, mem_arcs_iff.2 hs⟩ = j at hj ⊢
      obtain rfl : k = i j := congrArg Sigma.fst hj
      exact ⟨(p j, q j), rfl, eq_of_heq (Sigma.mk.inj hj).2 ▸ mem_translates_self x y⟩

/-- A set of cells is acyclic if the gradient field preserves it and its punctured stars are
acyclic. -/
theorem isAcyclicSet_of_gradient {K : Type*} [CommRing K] [∀ i, IsFareyAction (G i) (C i)]
    (hC : ∀ i x, IsFreePart (G i) (x : C i)) {t : FillingCell G C} (ht : ∀ x, t ≤ x → x = t)
    {N : ℕ} {e : Fin N → Σ i, C i × C i} (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1)
    (het : ∀ i, ∀ s ∈ t.1 i, ∃ j q, e j = ⟨i, q⟩ ∧ s ∈ translates (G i) q.1 q.2)
    {X : Set (FillingCell G C)} (hX : t ∈ X)
    (hX' : ∀ a : GradientPair (G := G) e, a.upper ∈ X ↔ a.lower ∈ X)
    (hac : ∀ a : GradientPair (G := G) e, a.upper ∈ X →
      IsAcyclicSet K {x ∈ X | a.upper < x ∧ x ≠ a.lower}) : IsAcyclicSet K X := by
  refine isAcyclicSet_of_pairs (A := {a : GradientPair (G := G) e // a.upper ∈ X})
    (Λ := ℕ ×ₗ ℕ ×ₗ ℕ) (up := fun a => a.1.upper) (low := fun a => a.1.lower)
    (v := fun a => toLex (M - (arcs a.1.upper).ncard, a.1.rank)) hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x _ h
    exact h.ne' (ht x h.le)
  · exact fun a => a.2
  · exact fun a => (hX' a.1).1 a.2
  · exact fun a => a.1.upper_lt_lower
  · intro x hx
    by_cases hxt : x = t
    · exact Or.inl hxt
    · rcases exists_gradientPair hC ht he het hxt with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inr ⟨⟨a, (hX' a).2 hx⟩, Or.inr rfl⟩
      · exact Or.inr ⟨⟨a, hx⟩, Or.inl rfl⟩
  · rintro a x (rfl | rfl)
    · refine ⟨a.1.upper_ne he, ?_⟩
      rintro a' (h | h)
      · exact Subtype.ext (GradientPair.ext_upper h.symm)
      · exact (a.1.upper_ne_lower he a'.1 h).elim
    · refine ⟨a.1.lower_ne he, ?_⟩
      rintro a' (h | h)
      · exact (a'.1.upper_ne_lower he a.1 h.symm).elim
      · exact Subtype.ext (GradientPair.ext_lower he h.symm)
  · intro a x hx hax hxa
    by_cases hxt : x = t
    · exact Or.inl hxt
    refine Or.inr ?_
    have h₁ := ncard_arcs_lt hM hax
    have h₂ := ncard_arcs_le hM x
    rcases exists_gradientPair hC ht he het hxt with ⟨a', rfl⟩ | ⟨a', rfl⟩
    · refine ⟨⟨a', (hX' a').2 hx⟩, Or.inr rfl, Prod.Lex.toLex_lt_toLex.2 ?_⟩
      have h₃ := ncard_arcs_of_isFace hM a'.isFace
      rcases (Nat.lt_succ_iff.1 (h₃ ▸ h₁)).lt_or_eq with h | h
      · left
        simp only
        omega
      · refine Or.inr ⟨by simp only [h], GradientPair.rank_lt he ?_ (isFace_of_lt hM hax ?_)⟩
        · rintro rfl
          exact hxa rfl
        · rw [h₃, h]
    · refine ⟨⟨a', hx⟩, Or.inl rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩
      simp only
      omega
  · exact fun a => hac a.1 a.2

omit hM in
/-- A third side of a wedge that is not in a cell `b` is crossed by an arc of a cell above `b`. -/
theorem exists_ge_mem [∀ i, IsFareyAction (G i) (C i)] (hC : ∀ i x, IsFreePart (G i) (x : C i))
    {i : ι} {p y u v : C i} (hw : IsWedge (b.1 i) p y u v) (huv : s(u, v) ∉ b.1 i) :
    ∃ (b' : FillingCell G C) (z : C i), b ≤ b' ∧ sbtw u z v ∧ s(p, z) ∈ b'.1 i := by
  classical
  have hc := hw.cyclic
  obtain ⟨z, w, hz⟩ := (b.2 i).exists_isWedge (hC i u) (y := v) (by
    rintro rfl
    exact sbtw_irrefl_right hc) huv
  obtain rfl : w = p := by
    have h₁ := hz.left
    have h₂ := hz.right
    have h₃ := hz.not_mem p (by rw [Sym2.eq_swap]; exact hw.left_mem)
    have h₄ := (b.2 i).not_crosses _ hz.right_mem _ hw.right_mem
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p
    simp only [crosses_iff, hL] at *
    grind
  let b' : FillingCell G C := ⟨Function.update b.1 i (b.1 i ∪ translates (G i) z w), fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hz.isFilling_union (b.2 j)
    · rw [Function.update_of_ne hj]
      exact b.2 j⟩
  have h₁ : b'.1 i = b.1 i ∪ translates (G i) z w := by simp [b']
  refine ⟨b', z, fun j => ?_, hz.left, ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact Set.subset_union_left.trans h₁.ge
    · exact (by simp [b', hj] : b'.1 j = b.1 j).ge
  · rw [h₁, Sym2.eq_swap]
    exact Or.inr (mem_translates_self z w)

/-- The cells above `b` other than the one with the third side of a wedge form an acyclic set. -/
theorem isAcyclicSet_star {K : Type*} [CommRing K] [∀ i, IsFareyAction (G i) (C i)]
    (hC : ∀ i x, IsFreePart (G i) (x : C i)) {b c : FillingCell G C} {i : ι} {p y u v : C i}
    (hw : IsWedge (b.1 i) p y u v) (huv : s(u, v) ∉ b.1 i)
    (hc : c.1 i = b.1 i ∪ translates (G i) u v) (hc' : ∀ j ≠ i, c.1 j = b.1 j) :
    IsAcyclicSet K {x | b < x ∧ x ≠ c} := by
  induction hn : M - (arcs b).ncard using Nat.strong_induction_on generalizing b c i with
  | _ n ih =>
    subst hn
    obtain ⟨b', z, hbb', hz, hpz⟩ := exists_ge_mem hC hw huv
    obtain ⟨t, N, e, hbt, ht, he, het⟩ := exists_top hM b'
    have hpz' : s(p, z) ∉ b.1 i := fun h => hw.not_mem z h hz
    let e' : Fin (N + 1) → Σ i, C i × C i := Fin.cons ⟨i, p, z⟩ e
    have he' : ∀ j, s((e' j).2.1, (e' j).2.2) ∈ t.1 (e' j).1 := Fin.cases (hbt i hpz) he
    have het' : ∀ i, ∀ s ∈ t.1 i, ∃ j q, e' j = ⟨i, q⟩ ∧ s ∈ translates (G i) q.1 q.2 :=
      fun i s hs => by
        obtain ⟨j, q, h⟩ := het i s hs
        exact ⟨j.succ, q, h⟩
    let a₀ : GradientPair (G := G) e' := ⟨b, 0, u, v,
      ⟨hpz', fun k hk => (Fin.not_lt_zero k hk).elim, hw.of_sbtw hz⟩, huv⟩
    have ha₀ : a₀.lower = c := Subtype.ext (funext fun j => by
      by_cases hj : j = i
      · subst hj
        exact a₀.lower_self.trans hc.symm
      · exact (a₀.lower_of_ne hj).trans (hc' j hj).symm)
    refine isAcyclicSet_of_gradient hM hC ht he' het' ⟨lt_of_le_of_ne (hbb'.trans hbt) ?_, ?_⟩
      (fun a => ⟨fun h => ⟨h.1.trans a.upper_lt_lower, ?_⟩, fun h => ⟨lt_of_le_of_ne ?_ ?_, ?_⟩⟩)
      fun a ha => ?_
    · rintro rfl
      exact hpz' (hbt i hpz)
    · exact ha₀ ▸ (a₀.lower_ne he').symm
    · rintro h'
      obtain rfl := GradientPair.ext_lower he' (h'.trans ha₀.symm)
      exact lt_irrefl _ h.1
    · exact subset_of_crosses (hbb'.trans hbt) h.1.le a.lower_self (fun _ => a.lower_of_ne)
        ⟨_, he' a.stage, a.isStage.wedge.crosses⟩
    · rintro h'
      obtain rfl : a₀ = a := GradientPair.ext_upper h'
      exact h.2 ha₀
    · exact ha₀ ▸ a.upper_ne_lower he' a₀
    · have h₁ := ncard_arcs_lt hM ha.1
      have h₂ := ncard_arcs_le hM a.upper
      have h₃ := ncard_arcs_of_isFace hM a₀.isFace
      have hX : {x ∈ {x | b < x ∧ x ≠ c} | a.upper < x ∧ x ≠ a.lower} =
          {x | a.upper < x ∧ x ≠ a.lower} := by
        refine Set.ext fun x => ⟨fun h => h.2, fun h => ⟨⟨ha.1.trans h.1, ?_⟩, h⟩⟩
        rintro rfl
        have h₄ := ncard_arcs_lt hM h.1
        rw [← ha₀, h₃] at h₄
        change _ < (arcs b).ncard + 1 at h₄
        omega
      rw [hX]
      exact ih _ (by omega) a.isStage.wedge a.notMem a.lower_self (fun _ => a.lower_of_ne) rfl

/-- **The poset of filling systems is acyclic** if the numbers of arcs are bounded. -/
theorem isAcyclicSet_univ (K : Type*) [CommRing K] [∀ i, IsFareyAction (G i) (C i)]
    (hC : ∀ i x, IsFreePart (G i) (x : C i)) [Nonempty (FillingCell G C)] :
    IsAcyclicSet K (Set.univ : Set (FillingCell G C)) := by
  obtain ⟨t, N, e, -, ht, he, het⟩ := exists_top hM (Classical.arbitrary (FillingCell G C))
  refine isAcyclicSet_of_gradient hM hC ht he het trivial (fun _ => Iff.rfl) fun a _ => ?_
  have := isAcyclicSet_star (K := K) hM hC a.isStage.wedge a.notMem a.lower_self
    fun _ => a.lower_of_ne
  simpa using this

end Acyclic

end StatementNotions.OpenModuli
