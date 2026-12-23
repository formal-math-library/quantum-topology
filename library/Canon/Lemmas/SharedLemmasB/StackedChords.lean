/-
Stacking chord diagrams on tangles and stacking Jacobi diagrams on strands.
-/
import Canon.Tangle.QTangleChord
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.AttachingPoints
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Stacking chords on a tangle and stacking Jacobi diagrams

A chord diagram whose support is a tangle of `m` intervals is a Jacobi diagram on `m` strands
without trivalent vertices: its legs are the feet of the chords, in the order in which they are met
along the strands (`SharedLemmasB.StackedChords.IsReading`). Every chord diagram has such a reading
(`SharedLemmasB.StackedChords.exists_isReading`), and all of them have the same class
(`SharedLemmasB.StackedChords.IsReading.of_eq`). When the strands run downwards, putting the chords
on one tangle above those on another one is the stacking product of the Jacobi diagrams
(`SharedLemmasB.StackedChords.stack_eq`).
-/

namespace SharedLemmasB.StackedChords

open Set TangleB Jacobi

variable {m : ℕ}

/-- The point `x` is met before the point `y` along the strand `i` of the tangle `T`. -/
def IsBefore (T : TangleB m 0) (i : Fin m) (x y : ℝ × ℝ × ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, t < u ∧ T.arc i t = x ∧ T.arc i u = y

/-- The Jacobi diagram `J` on `m` strands is the chord diagram `C` on the tangle `T`: it has no
trivalent vertices, its legs are the feet of the chords, the two feet of a chord are joined by an
edge, and the legs on a strand are met along the tangle in their order. -/
def IsReading (T : TangleB m 0) (C : T.ChordDiagram) (J : TangleDiagram (Fin m)) : Prop :=
  IsEmpty J.V ∧ ∃ p : J.L → ℝ × ℝ × ℝ, Function.Injective p ∧
    (∀ s ∈ C.1, ∀ x ∈ s, ∃ l, p l = x) ∧
    (∀ l l', J.graph.pair (Sum.inr l) = Sum.inr l' → s(p l, p l') ∈ C.1) ∧
    ∀ i, (∀ l ∈ J.legs i, p l ∈ T.arc i '' Icc 0 1) ∧
      (J.legs i).Pairwise fun l l' => IsBefore T i (p l) (p l')

/-- The strands of the tangle `T` run downwards. -/
def RunsDown (T : TangleB m 0) : Prop :=
  ∀ i, StrictAntiOn (fun t => (T.arc i t).2.2) (Icc 0 1)

/-- Along a strand that runs downwards the higher points are met first. -/
theorem RunsDown.isBefore_iff {T : TangleB m 0} (hT : RunsDown T) {i : Fin m}
    {x y : ℝ × ℝ × ℝ} (hx : x ∈ T.arc i '' Icc 0 1) (hy : y ∈ T.arc i '' Icc 0 1) :
    IsBefore T i x y ↔ y.2.2 < x.2.2 := by
  constructor
  · rintro ⟨t, ht, u, hu, htu, rfl, rfl⟩
    exact hT i ht hu htu
  · obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hy
    exact fun h => ⟨t, ht, u, hu, ((hT i).lt_iff_gt hu ht).1 h, rfl, rfl⟩

/-- In a Jacobi diagram without trivalent vertices every leg is joined to a leg. -/
theorem exists_pair {J : TangleDiagram (Fin m)} (hV : IsEmpty J.V) (l : J.L) :
    ∃ l', J.graph.pair (Sum.inr l) = Sum.inr l' := by
  rcases h : J.graph.pair (Sum.inr l) with ⟨v, _⟩ | l'
  · exact hV.elim v
  · exact ⟨l', rfl⟩

/-- Putting chords above chords is putting one Jacobi diagram before the other along the strands,
for tangles whose strands run downwards, each strand of the upper tangle being continued by the
strand of the lower tangle with the same number. -/
theorem IsReading.stack {T₁ T₂ T : TangleB m 0} (h : TangleB.IsProduct T₁ T₂ T)
    (h₁ : RunsDown T₁) (h₂ : RunsDown T₂) (h₃ : RunsDown T)
    (hs : ∀ i, T.arc i '' Icc 0 1 =
      T₂.arc i '' Icc 0 1 ∪ (· + (0, 0, T₂.height)) '' (T₁.arc i '' Icc 0 1))
    {C₁ : T₁.ChordDiagram} {C₂ : T₂.ChordDiagram} {J₁ J₂ : TangleDiagram (Fin m)}
    (r₁ : IsReading T₁ C₁ J₁) (r₂ : IsReading T₂ C₂ J₂) :
    IsReading T (C₁.stack h C₂) (J₁.stack J₂) := by
  obtain ⟨e₁, p₁, i₁, f₁, c₁, s₁⟩ := r₁
  obtain ⟨e₂, p₂, i₂, f₂, c₂, s₂⟩ := r₂
  have low : ∀ l, (p₂ l).2.2 < T₂.height := fun l => by
    obtain ⟨l', hl⟩ := exists_pair e₂ l
    exact ((C₂.2.1 _ (c₂ l l' hl)).2 _ (Sym2.mem_mk_left _ _)).2.2
  have high : ∀ l, 0 < (p₁ l).2.2 := fun l => by
    obtain ⟨l', hl⟩ := exists_pair e₁ l
    exact ((C₁.2.1 _ (c₁ l l' hl)).2 _ (Sym2.mem_mk_left _ _)).2.1
  have hlt : ∀ l l', (p₂ l').2.2 < (p₁ l + (0, 0, T₂.height)).2.2 := fun l l' => by
    have := high l
    have := low l'
    change (p₂ l').2.2 < (p₁ l).2.2 + T₂.height
    linarith
  refine ⟨inferInstanceAs (IsEmpty (J₁.V ⊕ J₂.V)),
    Sum.elim (fun l => p₁ l + (0, 0, T₂.height)) p₂, ?_, ?_, ?_, fun i => ?_⟩
  · rintro (l | l) (l' | l') e
    · exact congrArg Sum.inl (i₁ (add_left_injective _ e))
    · exact absurd (hlt l l') (not_lt_of_ge (congrArg (fun x => x.2.2) e).le)
    · exact absurd (hlt l' l) (not_lt_of_ge (congrArg (fun x => x.2.2) e).ge)
    · exact congrArg Sum.inr (i₂ e)
  · intro s hs x hx
    rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
    · obtain ⟨l, rfl⟩ := f₂ s hs x hx
      exact ⟨Sum.inr l, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨l, rfl⟩ := f₁ s₁ hs₁ y hy
      exact ⟨Sum.inl l, rfl⟩
  · rintro (l | l) l' hl
    · obtain ⟨l₁, hl₁⟩ := exists_pair e₁ l
      have e := Diagram.sum_pair_inl J₁.graph J₂.graph (Sum.inr l)
      rw [hl₁] at e
      obtain rfl : Sum.inl l₁ = l' := Sum.inr_injective (e.symm.trans hl)
      exact mem_stackChords.2 (Or.inr ⟨_, c₁ l l₁ hl₁, rfl⟩)
    · obtain ⟨l₁, hl₁⟩ := exists_pair e₂ l
      have e := Diagram.sum_pair_inr J₁.graph J₂.graph (Sum.inr l)
      rw [hl₁] at e
      obtain rfl : Sum.inr l₁ = l' := Sum.inr_injective (e.symm.trans hl)
      exact mem_stackChords.2 (Or.inl (c₂ l l₁ hl₁))
  · have m₁ : ∀ l ∈ J₁.legs i, p₁ l + (0, 0, T₂.height) ∈ T.arc i '' Icc 0 1 := fun l hl => by
      rw [hs i]
      exact Or.inr ⟨_, (s₁ i).1 l hl, rfl⟩
    have m₂ : ∀ l ∈ J₂.legs i, p₂ l ∈ T.arc i '' Icc 0 1 := fun l hl => by
      rw [hs i]
      exact Or.inl ((s₂ i).1 l hl)
    refine ⟨fun l hl => ?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩⟩
    · rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
      exacts [m₁ l hl', m₂ l hl']
    · refine List.pairwise_map.2 ((s₁ i).2.imp_of_mem fun {l l'} hl hl' hb => ?_)
      refine (h₃.isBefore_iff (m₁ l hl) (m₁ l' hl')).2 ?_
      exact add_lt_add_left ((h₁.isBefore_iff ((s₁ i).1 l hl) ((s₁ i).1 l' hl')).1 hb) _
    · refine List.pairwise_map.2 ((s₂ i).2.imp_of_mem fun {l l'} hl hl' hb => ?_)
      refine (h₃.isBefore_iff (m₂ l hl) (m₂ l' hl')).2 ?_
      exact (h₂.isBefore_iff ((s₂ i).1 l hl) ((s₂ i).1 l' hl')).1 hb
    · intro a ha b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hb
      exact (h₃.isBefore_iff (m₁ l hl) (m₂ l' hl')).2 (hlt l l')

/-- The class of a reading depends only on the chord diagram. -/
theorem IsReading.of_eq (k : Type*) [CommRing k] {T : TangleB m 0} {C : T.ChordDiagram}
    {J J' : TangleDiagram (Fin m)} (r : IsReading T C J) (r' : IsReading T C J') :
    TangleSpace.of k (fun _ => SiteKind.interval) J =
      TangleSpace.of k (fun _ => SiteKind.interval) J' := by
  obtain ⟨e, p, inj, f, c, s⟩ := r
  obtain ⟨e', p', inj', f', c', s'⟩ := r'
  have hr : ∀ l, ∃ l', p' l' = p l := fun l => by
    obtain ⟨l₁, hl⟩ := exists_pair e l
    exact f' _ (c l l₁ hl) _ (Sym2.mem_mk_left _ _)
  have hr' : ∀ l', ∃ l, p l = p' l' := fun l => by
    obtain ⟨l₁, hl⟩ := exists_pair e' l
    exact f _ (c' l l₁ hl) _ (Sym2.mem_mk_left _ _)
  choose g hg using hr
  have hgb : Function.Bijective g := by
    refine ⟨fun a b hab => inj ?_, fun l' => ?_⟩
    · rw [← hg, ← hg, hab]
    · obtain ⟨l, hl⟩ := hr' l'
      exact ⟨l, inj' ((hg l).trans hl)⟩
  -- a leg lies on the strand on which its foot lies
  have key : ∀ {J : TangleDiagram (Fin m)} {p : J.L → ℝ × ℝ × ℝ},
      (∀ i, ∀ l ∈ J.legs i, p l ∈ T.arc i '' Icc 0 1) →
      ∀ i l, l ∈ J.legs i ↔ p l ∈ T.arc i '' Icc 0 1 := fun {J p} hp i l => by
    refine ⟨hp i l, fun hl => ?_⟩
    obtain ⟨i', hi'⟩ := J.legs_cover l
    obtain ⟨t, ht, et⟩ := hl
    obtain ⟨u, hu, eu⟩ := hp i' l hi'
    rwa [(T.arc_injective i i' t ht u hu (et.trans eu.symm)).1]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.equivOfIsEmpty J.V J'.V)
    (Equiv.ofBijective g hgb) ?_ fun i => SiteKind.SameLegs.of_eq _ ?_).symm
  · rintro (⟨v, _⟩ | l)
    · exact e.elim v
    · obtain ⟨l₁, hl₁⟩ := exists_pair e l
      obtain ⟨l₂, hl₂⟩ := exists_pair e' (g l)
      have h := C.2.2 _ (c l l₁ hl₁) _ (c' _ _ hl₂) (p l) (Sym2.mem_mk_left _ _)
        (hg l ▸ Sym2.mem_mk_left _ _)
      rw [hg l, Sym2.congr_right, ← hg l₁] at h
      rw [hl₁]
      change J'.graph.pair (Sum.inr (g l)) = Sum.inr (g l₁)
      rw [hl₂, inj' h]
  · refine List.Perm.eq_of_pairwise (le := fun a b => IsBefore T i (p' a) (p' b)) ?_ (s' i).2 ?_ ?_
    · rintro a b - - ⟨t, ht, u, hu, htu, ea, eb⟩ ⟨t', ht', u', hu', htu', eb', ea'⟩
      have h₁ := (T.arc_injective i i t ht u' hu' (ea.trans ea'.symm)).2
      have h₂ := (T.arc_injective i i u hu t' ht' (eb.trans eb'.symm)).2
      linarith
    · refine List.pairwise_map.2 ((s i).2.imp fun {a b} hab => ?_)
      change IsBefore T i (p' (g a)) (p' (g b))
      rwa [hg, hg]
    · refine (List.perm_ext_iff_of_nodup (J'.legs_nodup i)
        ((J.legs_nodup i).map hgb.1)).2 fun l' => ?_
      obtain ⟨l, rfl⟩ := hgb.2 l'
      rw [key (fun i => (s' i).1), hg, ← key (fun i => (s i).1)]
      exact ⟨fun hl => List.mem_map.2 ⟨l, hl, rfl⟩, fun hl => by
        obtain ⟨a, ha, e⟩ := List.mem_map.1 hl
        rwa [← hgb.1 e]⟩

/-- Every chord diagram on a tangle of intervals has a reading. -/
theorem exists_isReading (T : TangleB m 0) (C : T.ChordDiagram) : ∃ J, IsReading T C J := by
  classical
  let F : Finset (ℝ × ℝ × ℝ) := C.1.biUnion Sym2.toFinset
  have hF : ∀ x, x ∈ F ↔ ∃ s ∈ C.1, x ∈ s := fun x => by simp [F]
  have ho : ∀ x : F, ∃ y : F, s(x.1, y.1) ∈ C.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := (hF x).1 hx
    obtain ⟨y, rfl⟩ := hxs
    exact ⟨⟨y, (hF y).2 ⟨_, hs, Sym2.mem_mk_right _ _⟩⟩, hs⟩
  choose o ho using ho
  have hoo : Function.Involutive o := fun x => Subtype.ext <| by
    have h := C.2.2 _ (ho (o x)) _ (ho x) (o x).1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    rwa [Sym2.eq_swap (a := x.1), Sym2.congr_right] at h
  have hne : ∀ x, o x ≠ x := fun x h =>
    (C.2.1 _ (ho x)).1 (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hp : ∀ x : F, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, T.arc i t = x.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := (hF x).1 hx
    rcases ((C.2.1 s hs).2 x hxs).1 with h | h
    · simpa using h
    · simp at h
  choose site t ht hst using hp
  have hinj : Function.Injective fun x => (site x, t x) := fun x y h => Subtype.ext <| by
    obtain ⟨e, e'⟩ := Prod.mk.inj h
    rw [← hst x, ← hst y, e, e']
  obtain ⟨legs, hlegs, -⟩ := TangleDiagram.existsUnique_legs site t hinj
  refine ⟨{ V := Fin 0
            L := F
            graph :=
              { pair := Equiv.sumCongr (Equiv.refl _) hoo.toPerm
                pair_pair := ?_
                pair_ne := ?_ }
            legs := legs
            legs_nodup := fun i => (hlegs i).1.imp fun h => fun e => absurd (e ▸ h) (lt_irrefl _)
            legs_disjoint := fun i j hij l hi hj =>
              hij ((((hlegs i).2 l).1 hi).symm.trans (((hlegs j).2 l).1 hj))
            legs_cover := fun l => ⟨site l, ((hlegs _).2 l).2 rfl⟩
            linked_leg := fun v => v.elim0 }, ⟨fun v => Fin.elim0 v⟩,
    Subtype.val, Subtype.val_injective, fun s hs x hx => ⟨⟨x, (hF x).2 ⟨s, hs, hx⟩⟩, rfl⟩,
    ?_, fun i => ⟨fun l hl => ?_, (hlegs i).1.imp_of_mem fun {l l'} hl hl' h => ?_⟩⟩
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · exact congrArg Sum.inr (hoo l)
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · exact fun h => hne l (Sum.inr_injective h)
  · rintro l l' h
    rw [← Sum.inr_injective h]
    exact ho l
  · rw [← ((hlegs i).2 l).1 hl]
    exact ⟨t l, ht l, hst l⟩
  · have e := ((hlegs i).2 l).1 hl
    have e' := ((hlegs i).2 l').1 hl'
    exact ⟨t l, ht l, t l', ht l', h, e ▸ hst l, e' ▸ hst l'⟩

/-- The stacking product of the classes of two chord diagrams, as Jacobi diagrams on strands that
run downwards, is the class of the chords on the upper tangle put above those on the lower one. -/
theorem stack_eq (k : Type*) [CommRing k] {T₁ T₂ T : TangleB m 0}
    (h : TangleB.IsProduct T₁ T₂ T) (h₁ : RunsDown T₁) (h₂ : RunsDown T₂) (h₃ : RunsDown T)
    (hs : ∀ i, T.arc i '' Icc 0 1 =
      T₂.arc i '' Icc 0 1 ∪ (· + (0, 0, T₂.height)) '' (T₁.arc i '' Icc 0 1))
    {C₁ : T₁.ChordDiagram} {C₂ : T₂.ChordDiagram} {J₁ J₂ J : TangleDiagram (Fin m)}
    (r₁ : IsReading T₁ C₁ J₁) (r₂ : IsReading T₂ C₂ J₂) (r : IsReading T (C₁.stack h C₂) J) :
    TangleSpace.stack k (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (TangleSpace.of k _ J₁) (TangleSpace.of k _ J₂) = TangleSpace.of k _ J := by
  rw [TangleSpace.stack_of_of]
  exact (r₁.stack h h₁ h₂ h₃ hs r₂).of_eq k r

end SharedLemmasB.StackedChords
