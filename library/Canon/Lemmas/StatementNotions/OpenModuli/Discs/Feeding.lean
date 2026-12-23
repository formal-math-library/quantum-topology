/-
Feeding surfaces with flags of filling systems into others.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagCone
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamFlags
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Feeding

/-!
# Feeding discs into discs

A disc with one outgoing boundary that is fed into another one gives a disc. The least filling
systems are glued to the least one and the seam. If one of the two discs has few open boundaries,
then the seam belongs to the least filling system.

## Main results

* `StatementNotions.OpenModuli.exists_feeding`: the surface that is glued.
-/

open CategoryTheory Simplicial ChainFactorization Set DerivedExtension
open scoped Manifold Prod

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet Universal

variable {L : Type u} {T : OrientationTheory L} {α β γ δ : OpenBoundary L} {n : ℕ}

theorem strip_eq_flagClass {e : BoundaryIso α.1 β.1} {x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))}
    (h : FlaggedFamily.IsStrip e x) : (fillingFlags T).strip n e = flagClass x :=
  ((flagSystem T).components.restrict simplexPreord).strip_eq (α := α) (β := β) (n := n) h

theorem comp_flagClass {x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))}
    {y : FlaggedFamily T β.1 γ.1 0 (Fin (n + 1))} {z : FlaggedFamily T α.1 γ.1 0 (Fin (n + 1))}
    {i j}
    (h : FlaggedFamily.IsComposite x y z i j) :
    ((fillingFlags T).comp α β γ).toFun n (flagClass y) (flagClass x) = flagClass z :=
  ((flagSystem T).components.restrict simplexPreord).comp_cls (α := α) (β := β) (γ := γ) (n := n)
    ⟨i, j, h⟩

theorem union_flagClass {α' β' : OpenBoundary L} {x : FlaggedFamily T α.1 α'.1 0 (Fin (n + 1))}
    {y : FlaggedFamily T β.1 β'.1 0 (Fin (n + 1))}
    {z : FlaggedFamily T (α.union β).1 (α'.union β').1 0 (Fin (n + 1))} {i j}
    (h : FlaggedFamily.IsUnion x y z i j) :
    ((fillingFlags T).union α α' β β').toFun n (flagClass x) (flagClass y) = flagClass z :=
  ((flagSystem T).components.restrict simplexPreord).union_cls (α := α) (α' := α') (β := β)
    (β' := β') (n := n) ⟨i, j, h⟩

/-- Strips glued to the incoming boundaries. -/
theorem exists_before (e : BoundaryIso α.1 β.1) (x : FlaggedFamily T β.1 γ.1 0 (Fin (n + 1))) :
    ∃ z : FlaggedFamily T α.1 γ.1 0 (Fin (n + 1)),
      ((fillingFlags T).before e γ).toFun n (flagClass x) = flagClass z ∧
        T.degree z.surface = T.degree x.surface ∧ (∀ k, x.IsLeastAt k → z.IsLeastAt k) ∧
          ∀ v : Fin β.1.numOpen ⊕ Fin γ.1.numOpen → Bool → ℕ,
            (x.surface.IsPolygon v → z.surface.IsPolygon fun k => v (k.map e.intervals id)) ∧
            ∀ k m m', x.HasSeam k v m m' →
              z.HasSeam k (fun k => v (k.map e.intervals id)) m m' := by
  obtain ⟨s, hs⟩ := FlaggedFamily.exists_isStrip T (Fin (n + 1)) 0 e α.2
  obtain ⟨z, i, j, h⟩ := s.exists_isComposite x
  refine ⟨z, (congrArg _ (strip_eq_flagClass hs)).trans (comp_flagClass h), ?_,
    fun k hk => hk.strip_comp hs h, fun v => ⟨fun hv => h.1.isPolygon_right hs.1 hv,
      fun k m m' hk => hk.strip_comp hs h⟩⟩
  rw [T.degree_isComposite h.1 s.orientation x.orientation, T.degree_isStrip hs.1, add_zero]

/-- A surface with one outgoing boundary beside strips, fed into another one. -/
theorem exists_feed {β : OpenBoundary L} (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1)))
    (y : FlaggedFamily T (γ.union β).1 δ.1 0 (Fin (n + 1))) (o : Fin β.1.numOpen)
    (ho : ∀ k, k = o) : ∃ z : FlaggedFamily T (γ.union α).1 δ.1 0 (Fin (n + 1)),
      ((fillingFlags T).comp _ _ _).toFun n (flagClass y)
        (((fillingFlags T).unionLeft γ α β).toFun n (flagClass x)) = flagClass z ∧
        T.degree z.surface = T.degree y.surface + T.degree x.surface ∧
          (∀ k, x.IsLeastAt k → y.IsLeastAt k →
            (x.surface.side (.inr o) false = x.surface.side (.inr o) true ∨
              ∃ q ≠ .inl (Fin.natAdd γ.1.numOpen o), ∀ t,
                y.surface.side q t = y.surface.side (.inl (Fin.natAdd γ.1.numOpen o)) !t) →
              z.IsLeastAt k) ∧
            ∀ (v : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → ℕ) w, x.surface.IsPolygon v →
              y.surface.IsPolygon w → (∀ e s e' s', v e s = w e' s' → ∃ t,
                v (.inr o) t = v e s ∧ w (.inl (Fin.natAdd γ.1.numOpen o)) t = v e s) →
                (z.surface.IsPolygon fun e =>
                  (SurfaceFamily.fedEnds α.1 β.1 γ.1 δ.1 e).elim v w) ∧
                ∀ k, x.IsLeastAt k → y.IsLeastAt k → z.HasSeam k (fun e =>
                  (SurfaceFamily.fedEnds α.1 β.1 γ.1 δ.1 e).elim v w) (v (.inr o) true)
                    (v (.inr o) false) := by
  obtain ⟨s, hs⟩ := FlaggedFamily.exists_isStrip T (Fin (n + 1)) 0 (BoundaryIso.refl γ.1) γ.2
  obtain ⟨u, i₁, j₁, h⟩ := s.exists_isUnion x
  obtain ⟨z, i, j, h'⟩ := u.exists_isComposite y
  refine ⟨z, ?_, ?_, fun k hx hy hq => hx.feed hy hs h h' o ho hq, fun v w hv hw hvw =>
    ⟨hv.glue hw (h.1.isGluedAt hs.1 h'.1 o ho) hvw, fun k hx hy =>
      hx.hasSeam hy hs h h' o ho hv hw hvw⟩⟩
  · refine (congrArg (((fillingFlags T).comp _ _ _).toFun n (flagClass y)) ?_).trans
      (comp_flagClass (α := γ.union α) (β := γ.union β) h')
    exact (congrArg (fun s => ((fillingFlags T).union _ _ _ _).toFun n s (flagClass x))
      (strip_eq_flagClass hs)).trans (union_flagClass h)
  · rw [T.degree_isComposite h'.1 u.orientation y.orientation,
      T.degree_isUnion h.1 s.orientation x.orientation, T.degree_isStrip hs.1, zero_add]

theorem SurfaceFamily.IsPolygon.congr {α β : OpenClosedBoundary L} {X : SurfaceFamily α β n}
    {V W : Type*} {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
    {w : Fin α.numOpen ⊕ Fin β.numOpen → Bool → W} (h : X.IsPolygon v)
    (hw : ∀ e s e' s', w e s = w e' s' → v e s = v e' s') : X.IsPolygon w :=
  ⟨h.simplyConnectedSpace, fun he => h.side_eq (hw _ _ _ _ he)⟩

/-- The labels of a disc whose interval with number `c` is replaced by `a` intervals. -/
def shiftMark (c a m : ℕ) : ℕ := if m ≤ c then m else m + a - 1

theorem elim_fedEnds (c a e b : List (L × L)) (p : L × L) (ha : a ≠ []) (h : e ≠ [] ∨ b ≠ [])
    (k : Fin (openBoundary ((c ++ a) ++ e)).numOpen ⊕ Fin (openBoundary b).numOpen) (s : Bool) :
    Sum.elim (fun k s => c.length + sideMark k s)
      (fun k s => shiftMark c.length a.length (sideMark
        ((k.map (appendIso (c ++ e) [p]).intervals id).map
          (IntervalPerm.swapLast c e [p]).boundaryIso.intervals id) s))
      (SurfaceFamily.fedEnds (openBoundary a) (openBoundary [p]) (openBoundary (c ++ e))
        (openBoundary b) ((k.map (IntervalPerm.swapLast c a e).boundaryIso.intervals id).map
          (appendIso (c ++ e) a).symm.intervals id)) s = sideMark k s := by
  have ha' := List.length_pos_iff.2 ha
  set v : Fin (openBoundary a).numOpen ⊕ Fin (openBoundary [p]).numOpen → Bool → ℕ :=
    fun k s => c.length + sideMark k s with hv
  set w : Fin ((openBoundary (c ++ e)).union (openBoundary [p])).numOpen ⊕
      Fin (openBoundary b).numOpen → Bool → ℕ := fun k s => shiftMark c.length a.length (sideMark
    ((k.map (appendIso (c ++ e) [p]).intervals id).map
      (IntervalPerm.swapLast c e [p]).boundaryIso.intervals id) s) with hw
  have hN' : ((c ++ a) ++ e).length = c.length + a.length + e.length := by
    simp only [List.length_append]
  have hN : ((c ++ [p]) ++ e).length = c.length + 1 + e.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
  have hc : (c ++ e).length = c.length + e.length := List.length_append
  have hb : b.length = 0 → 0 < e.length := fun hb => List.length_pos_iff.2
    (h.resolve_right fun h => h (List.length_eq_zero_iff.1 hb))
  rcases k with k | k
  · have hk : k.1 < ((c ++ a) ++ e).length := k.2
    set j := (IntervalPerm.swapLast c a e).boundaryIso.intervals k with hj
    have hj' : j.1 = if k.1 < c.length then k.1 else
      if k.1 < c.length + a.length then k.1 + e.length else k.1 - a.length :=
      IntervalPerm.pos_swapLast c a e k
    have h₀ : (sideMark (.inl k : Fin (openBoundary ((c ++ a) ++ e)).numOpen ⊕
        Fin (openBoundary b).numOpen) s) = if s then if b.length = 0 ∧ k.1 + 1 =
          ((c ++ a) ++ e).length then 0 else k.1 + 1 else k.1 := rfl
    rw [h₀]
    by_cases hlt : j.1 < (c ++ e).length
    · let q : Fin ((openBoundary (c ++ e)).union (openBoundary [p])).numOpen :=
        ⟨j.1, hlt.trans_le (Nat.le_add_right _ _)⟩
      have h₁ : SurfaceFamily.fedEnds (openBoundary a) (openBoundary [p]) (openBoundary (c ++ e))
          (openBoundary b) (.inl ((appendIso (c ++ e) a).symm.intervals j)) = .inr (.inl q) :=
        dif_pos hlt
      have h₂ : ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals
          ((appendIso (c ++ e) [p]).intervals q)).1 = if j.1 < c.length then j.1 else
            if j.1 < c.length + e.length then j.1 + 1 else j.1 - e.length :=
        IntervalPerm.pos_swapLast c e [p] _
      have h₃ : w (.inl q) s = shiftMark c.length a.length (if s then if b.length = 0 ∧
          ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals
            ((appendIso (c ++ e) [p]).intervals q)).1 + 1 = ((c ++ [p]) ++ e).length then 0 else
            ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals
              ((appendIso (c ++ e) [p]).intervals q)).1 + 1 else
              ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals
                ((appendIso (c ++ e) [p]).intervals q)).1) := rfl
      refine (congrFun (congrArg (Sum.elim v w) h₁) s).trans (h₃.trans ?_)
      rw [h₂]
      unfold shiftMark
      cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> split_ifs at hj' ⊢ <;> omega
    · let q : Fin (openBoundary a).numOpen := ⟨j.1 - (c ++ e).length, by
        have : j.1 < ((c ++ e) ++ a).length := j.2
        have : ((c ++ e) ++ a).length = (c ++ e).length + a.length := List.length_append
        show j.1 - (c ++ e).length < a.length
        omega⟩
      have h₁ : SurfaceFamily.fedEnds (openBoundary a) (openBoundary [p]) (openBoundary (c ++ e))
          (openBoundary b) (.inl ((appendIso (c ++ e) a).symm.intervals j)) = .inl (.inl q) :=
        dif_neg hlt
      have h₃ : v (.inl q) s = c.length + (if s then if (1 : ℕ) = 0 ∧ j.1 - (c ++ e).length + 1 =
          a.length then 0 else j.1 - (c ++ e).length + 1 else j.1 - (c ++ e).length) := rfl
      refine (congrFun (congrArg (Sum.elim v w) h₁) s).trans (h₃.trans ?_)
      have hj₂ : j.1 = k.1 + e.length ∧ c.length ≤ k.1 ∧ k.1 < c.length + a.length := by
        split_ifs at hj' <;> omega
      rw [hj₂.1]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, one_ne_zero, false_and]
        split_ifs <;> omega
  · show shiftMark c.length a.length (if s then ((c ++ [p]) ++ e).length else 0) =
      if s then ((c ++ a) ++ e).length else 0
    unfold shiftMark
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> split_ifs <;> omega

theorem shiftMark_injective {c a : ℕ} (ha : 0 < a) : Function.Injective (shiftMark c a) :=
  fun m m' h => by
    unfold shiftMark at h
    split_ifs at h <;> omega

theorem exists_feeding (c a e b : List (L × L)) (p : L × L)
    (x : FlaggedFamily T (openBoundary a) (openBoundary [p]) 0 (Fin (n + 1)))
    (y : FlaggedFamily T (openBoundary ((c ++ [p]) ++ e)) (openBoundary b) 0 (Fin (n + 1))) :
    ∃ z : FlaggedFamily T (openBoundary ((c ++ a) ++ e)) (openBoundary b) 0 (Fin (n + 1)),
      (feeding (fillingFlags T) c a [p] e b).toFun n
        (flagClass (α := seqBoundary _) (β := seqBoundary _) y)
        (flagClass (α := seqBoundary _) (β := seqBoundary _) x) =
          flagClass (α := seqBoundary _) (β := seqBoundary _) z ∧
        T.degree z.surface = T.degree y.surface + T.degree x.surface ∧
          (a ≠ [] → (e ≠ [] ∨ b ≠ []) → x.surface.IsPolygon sideMark →
            y.surface.IsPolygon sideMark → z.surface.IsPolygon sideMark ∧
              ∀ k, x.IsLeastAt k → y.IsLeastAt k →
                z.HasSeam k sideMark (c.length + a.length) c.length) ∧
          ∀ k, x.IsLeastAt k → y.IsLeastAt k → (a = [] ∨ b = [] ∧ c.length + e.length = 1 ∧
            y.surface.IsPolygon sideMark) → z.IsLeastAt k := by
  obtain ⟨y₁, hy₁, dy₁, ly₁, py₁⟩ := exists_before (T := T) (n := n)
    (α := seqBoundary ((c ++ e) ++ [p])) (β := seqBoundary ((c ++ [p]) ++ e)) (γ := seqBoundary b)
    (IntervalPerm.swapLast c e [p]).boundaryIso y
  obtain ⟨y₂, hy₂, dy₂, ly₂, py₂⟩ := exists_before (T := T) (n := n)
    (α := (seqBoundary (c ++ e)).union (seqBoundary [p])) (β := seqBoundary ((c ++ e) ++ [p]))
    (γ := seqBoundary b) (appendIso (c ++ e) [p]) y₁
  obtain ⟨z₀, hz₀, dz₀, lz₀, pz₀⟩ := exists_feed (T := T) (n := n) (α := seqBoundary a)
    (β := seqBoundary [p]) (γ := seqBoundary (c ++ e)) (δ := seqBoundary b) x y₂ (0 : Fin 1)
    fun k => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨z₁, hz₁, dz₁, lz₁, pz₁⟩ := exists_before (T := T) (n := n)
    (α := seqBoundary ((c ++ e) ++ a)) (β := (seqBoundary (c ++ e)).union (seqBoundary a))
    (γ := seqBoundary b) (appendIso (c ++ e) a).symm z₀
  obtain ⟨z, hz, dz, lz, pz⟩ := exists_before (T := T) (n := n)
    (α := seqBoundary ((c ++ a) ++ e)) (β := seqBoundary ((c ++ e) ++ a)) (γ := seqBoundary b)
    (IntervalPerm.swapLast c a e).boundaryIso z₁
  have hN : ((c ++ [p]) ++ e).length = c.length + 1 + e.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
  have hc : (c ++ e).length = c.length + e.length := List.length_append
  have hq : ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals ((appendIso (c ++ e)
      [p]).intervals (Fin.natAdd (seqBoundary (c ++ e)).1.numOpen (0 : Fin 1)))).1 = c.length := by
    refine (IntervalPerm.pos_swapLast c e [p] _).trans ?_
    show (if (c ++ e).length + 0 < c.length then (c ++ e).length + 0 else
      if (c ++ e).length + 0 < c.length + e.length then (c ++ e).length + 0 + 1 else
        (c ++ e).length + 0 - e.length) = c.length
    split_ifs <;> omega
  refine ⟨z, ?_, ?_, fun ha h hx hy => ?_, fun k hx hy h => ?_⟩
  · rw [← hz, ← hz₁, ← hz₀, ← hy₂, ← hy₁]
    rfl
  · rw [dz, dz₁, dz₀, dy₂, dy₁]
  · have ha' := List.length_pos_iff.2 ha
    have hx' := hx.congr (w := fun k s => c.length + sideMark k s) fun _ _ _ _ h =>
      Nat.add_left_cancel h
    have hy' := hy.congr (w := fun k s => shiftMark c.length a.length (sideMark k s))
      fun _ _ _ _ h => shiftMark_injective ha' h
    have hz' := pz₀ _ _ hx' ((py₂ _).1 ((py₁ _).1 hy')) ?_
    · refine ⟨((pz _).1 ((pz₁ _).1 hz'.1)).congr fun k s k' s' h' => (elim_fedEnds c a e b p ha h k
        s).trans (h'.trans (elim_fedEnds c a e b p ha h k' s').symm), fun k hx hy => ?_⟩
      have hk := (pz _).2 k _ _ ((pz₁ _).2 k _ _ (hz'.2 k hx (ly₂ k (ly₁ k hy))))
      exact ⟨hk.simplyConnectedSpace, fun {l t l' t'} hl hl' => hk.flag_eq ((elim_fedEnds c a e b p
        ha h l t).trans hl) ((elim_fedEnds c a e b p ha h l' t').trans hl')⟩
    · intro k s k' s' hk
      have h₁ : sideMark k s ≤ a.length := by
        rcases k with k | k
        · have hk : k.1 < a.length := k.2
          show (if s then if 1 = 0 ∧ k.1 + 1 = a.length then 0 else k.1 + 1 else k.1) ≤ a.length
          split_ifs <;> omega
        · show (if s then a.length else 0) ≤ a.length
          split_ifs <;> omega
      have h₂ : c.length + sideMark k s = c.length ∨
          c.length + sideMark k s = c.length + a.length := by
        simp only [shiftMark] at hk
        split_ifs at hk <;> omega
      have hb : b.length = 0 → 0 < e.length := fun hb => List.length_pos_iff.2
        (h.resolve_right fun h => h (List.length_eq_zero_iff.1 hb))
      rcases h₂ with h₂ | h₂
      · refine ⟨false, h₂.symm, ?_⟩
        refine (congrArg (shiftMark c.length a.length) hq).trans (Eq.trans ?_ h₂.symm)
        exact if_pos le_rfl
      · refine ⟨true, h₂.symm, Eq.trans ?_ h₂.symm⟩
        refine (congrArg (fun m => shiftMark c.length a.length (if b.length = 0 ∧ m + 1 =
          ((c ++ [p]) ++ e).length then 0 else m + 1)) hq).trans ?_
        show shiftMark _ _ (if b.length = 0 ∧ c.length + 1 = ((c ++ [p]) ++ e).length then 0 else
          c.length + 1) = _
        rw [if_neg (by omega), shiftMark, if_neg (by omega)]
        omega
  · refine lz k (lz₁ k (lz₀ k hx (ly₂ k (ly₁ k hy)) ?_))
    refine h.imp (fun ha => ?_) fun ⟨hb, hce, hy⟩ => ?_
    · subst ha
      have : Subsingleton (Fin (openBoundary ([] : List (L × L))).numOpen ⊕
          Fin (openBoundary [p]).numOpen) := by
        refine ⟨fun i j => ?_⟩
        obtain i | i := i
        · exact i.elim0
        obtain j | j := j
        · exact j.elim0
        · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) i j)
      exact (SurfaceFamily.next_eq_iff.1 (Subsingleton.elim (x.surface.next (.inr (0 : Fin 1)))
        (.inr (0 : Fin 1)))).symm
    · let q : Fin ((seqBoundary (c ++ e)).union (seqBoundary [p])).1.numOpen :=
        ⟨0, Nat.zero_lt_succ _⟩
      have hq' : ((IntervalPerm.swapLast c e [p]).boundaryIso.intervals ((appendIso (c ++ e)
          [p]).intervals q)).1 = if 0 < c.length then 0 else if 0 < c.length + e.length then 0 + 1
            else 0 - e.length := IntervalPerm.pos_swapLast c e [p] _
      refine ⟨.inl q, fun h => ?_, fun t => ((py₂ _).1 ((py₁ _).1 hy)).side_eq ?_⟩
      · have h' : 0 = (c ++ e).length + 0 := congrArg Fin.val (Sum.inl_injective h)
        omega
      · have h₁ : ∀ (i : Fin ((c ++ [p]) ++ e).length) s, sideMark (.inl i : Fin (openBoundary
            ((c ++ [p]) ++ e)).numOpen ⊕ Fin (openBoundary b).numOpen) s =
              if s then if b.length = 0 ∧ i.1 + 1 = ((c ++ [p]) ++ e).length then 0 else i.1 + 1
                else i.1 := fun i s => rfl
        refine (h₁ _ _).trans (Eq.trans ?_ (h₁ _ _).symm)
        rw [hq, hq', hb, hN]
        cases t <;> simp only [List.length_nil, true_and, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

end StatementNotions.OpenModuli

end
