/-
Gluing annular Temperley–Lieb tangles respects isotopy of the outer annulus.
-/
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# Gluing and isotopy of annular Temperley–Lieb tangles

The slices of a glued tangle are those of the outer tangle with the slices of the inner tangle put
in place of the hole. An exchange of heights of a slice with the hole becomes a chain of exchanges
of that slice with all slices of the inner tangle, each again the list of slices of a tangle.

## Main results

* `PlanarAlgebraB.AnnularTLTangle.exists_word_eq`: the valid lists with one hole are the lists of
  slices of tangles, and `PlanarAlgebraB.AnnularTLTangle.word_injective`: each of one tangle only.
* `PlanarAlgebraB.AnnularTLTangle.isIsotopic_comp_of_isotopyMove`: an isotopy move of the outer
  tangle gives an isotopy of the glued tangles.
-/

namespace PlanarAlgebraB

open AnnularTL

/-- A slice of an annular Temperley–Lieb tangle: a cup, a cap or the hole. -/
private abbrev HSlice : Type := Slice (Holed fun _ => Empty)

namespace AnnularTLTangle

variable {a b c : ShadedObj}

/-- The slices `t` put in place of the hole of a slice. -/
private def plugSlice (t : List HSlice) : HSlice → List HSlice
  | (i, Sum.inl e) => [(i, Sum.inl e)]
  | (i, Sum.inr _) => t.map (Slice.shift i)

/-- The slices `t` put in place of each hole of a list of slices. -/
private def plug (t : List HSlice) (w : List HSlice) : List HSlice :=
  w.flatMap (plugSlice t)

private theorem plug_plainWord (t : List HSlice) (p : List (ℕ × Bool)) :
    plug t (plainWord p) = plainWord p := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    show plugSlice t (plainSlice g) ++ plug t (plainWord p) = _
    rw [ih]
    rfl

private theorem holes_plainWord (p : List (ℕ × Bool)) :
    holes (plainWord p : List HSlice) = [] := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    show holes (plainSlice g :: plainWord p) = []
    rw [holes_cons, ih]
    rfl

/-- The glued tangle has the slices of the outer one with those of the inner one in the hole. -/
private theorem word_comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) :
    (S.comp T).word = plug T.word S.word := by
  have h := plug_plainWord T.word
  unfold plug at h ⊢
  rw [show S.word = plainWord S.above ++ (S.left, Sum.inr ⟨b.weight, none⟩) :: plainWord S.below
    from rfl, List.flatMap_append, List.flatMap_cons, h, h]
  simp [word, comp, plugSlice, plainWord_append, plainWord_plainShift, Slice.shift]

private theorem holes_word (T : AnnularTLTangle a b) : holes T.word = [a.weight] := by
  rw [word, holes_append, holes_cons, holes_plainWord, holes_plainWord]
  rfl

private theorem exists_plainWord {w : List HSlice} (h : holes w = []) :
    ∃ p : List (ℕ × Bool), w = plainWord p := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at h
    obtain ⟨p, rfl⟩ := ih h.2
    rcases g with ⟨i, e | ⟨n, _ | x⟩⟩
    · exact ⟨(i, e) :: p, rfl⟩
    · simp [Slice.hole] at h
    · exact x.elim

private theorem exists_split {w : List HSlice} {m : ℕ} (h : holes w = [m]) :
    ∃ (p : List (ℕ × Bool)) (i : ℕ) (q : List (ℕ × Bool)),
      w = plainWord p ++ (i, Sum.inr ⟨m, none⟩) :: plainWord q := by
  induction w with
  | nil => simp [holes] at h
  | cons g w ih =>
    rw [holes_cons] at h
    rcases g with ⟨i, e | ⟨n, _ | x⟩⟩
    · obtain ⟨p, j, q, rfl⟩ := ih h
      exact ⟨(i, e) :: p, j, q, rfl⟩
    · rw [show Slice.hole ((i, Sum.inr ⟨n, none⟩) : HSlice) = [n] from rfl, List.singleton_append,
        List.cons.injEq] at h
      obtain ⟨rfl, hw⟩ := h
      obtain ⟨q, rfl⟩ := exists_plainWord hw
      exact ⟨[], i, q, rfl⟩
    · exact x.elim

private theorem plainValid_of_valid {s : Bool} {m n : ℕ} {p : List (ℕ × Bool)}
    (h : Valid s m (plainWord p : List HSlice) n) : PlainValid m p n := by
  induction p generalizing m with
  | nil => exact h
  | cons g p ih =>
    obtain ⟨i, _ | _⟩ := g
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, ih h.2⟩

/-- The shading that makes the left edge of the hole unshaded. -/
private def holeShade (a b : ShadedObj) : Bool :=
  bif markShade a then !markShade b else markShade b

private theorem shade_holeShade_iff (n : ℕ) :
    shade (holeShade a b) n = false ↔ shade (markShade b) n = markShade a := by
  unfold holeShade
  cases markShade a <;> simp [shade_not]

/-- The slices of a tangle fit between the rows of its outer rectangle. -/
private theorem valid_word (T : AnnularTLTangle a b) :
    Valid (holeShade a b) b.weight T.word b.weight := by
  refine (T.above_valid.valid _).append ⟨⟨?_, ?_⟩, ?_⟩
  · show T.left + a.weight ≤ T.left + a.weight + T.right
    omega
  · exact (shade_holeShade_iff _).2 T.shade_left
  · show Valid _ (T.left + a.weight + T.right - a.weight + a.weight) _ _
    rw [show T.left + a.weight + T.right - a.weight + a.weight = T.left + a.weight + T.right by
      omega]
    exact T.below_valid.valid _

/-- A list of slices with one hole of the inner size that fits is the list of a tangle. -/
theorem exists_word_eq {w : List (Slice (Holed fun _ => Empty))}
    (hv : Valid (bif markShade a then !markShade b else markShade b) b.weight w b.weight)
    (hh : holes w = [a.weight]) : ∃ T : AnnularTLTangle a b, T.word = w := by
  obtain ⟨p, i, q, rfl⟩ := exists_split hh
  obtain ⟨m, hp, ⟨hfit, hshade⟩, hq⟩ := hv.of_append
  have hfit' : i + a.weight ≤ m := hfit
  have hp' := plainValid_of_valid hp
  have hq' := plainValid_of_valid hq
  exact ⟨⟨i, m - (i + a.weight), p, q, hp'.cast rfl (by omega),
    hq'.cast (by simp only [Slice.top, Slice.bot]; omega) rfl,
    (shade_holeShade_iff i).1 hshade⟩, rfl⟩

private theorem plainWord_injective {p q : List (ℕ × Bool)}
    (h : (plainWord p : List HSlice) = plainWord q) : p = q :=
  List.map_injective_iff.2 (fun x y hxy => by
    simpa [plainSlice, Prod.ext_iff] using hxy) h

private theorem split_unique {p p' q q' : List (ℕ × Bool)} {i i' m : ℕ}
    (h : plainWord p ++ ((i, Sum.inr ⟨m, none⟩) : HSlice) :: plainWord q =
      plainWord p' ++ ((i', Sum.inr ⟨m, none⟩) : HSlice) :: plainWord q') :
    p = p' ∧ i = i' ∧ q = q' := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil =>
      simp only [plainWord, List.map_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.1, plainWord_injective h.2⟩
    | cons g p' => simp [plainWord, plainSlice] at h
  | cons g p ih =>
    cases p' with
    | nil => simp [plainWord, plainSlice] at h
    | cons g' p' =>
      simp only [plainWord, List.map_cons, List.cons_append, List.cons.injEq] at h
      have hg : g = g' := by simpa [plainSlice, Prod.ext_iff] using h.1
      obtain ⟨h₁, h₂, h₃⟩ := ih h.2
      exact ⟨by rw [hg, h₁], h₂, h₃⟩

private theorem valid_unique {s : Bool} {m : ℕ} {w : List HSlice} {n n' : ℕ}
    (h : Valid s m w n) (h' : Valid s m w n') : n = n' := by
  induction w generalizing m with
  | nil => exact h.symm.trans h'
  | cons g w ih => exact ih h.2 h'.2

/-- A tangle is determined by its slices. -/
theorem word_injective : Function.Injective (word : AnnularTLTangle a b → _) := by
  intro T T' h
  obtain ⟨h₁, h₂, h₃⟩ := split_unique h
  have e := valid_unique (T.above_valid.valid (L := Holed fun _ => Empty) false)
    (h₁ ▸ T'.above_valid.valid false)
  cases T
  cases T'
  simp only [mk.injEq] at *
  subst h₁ h₂ h₃
  exact ⟨rfl, by omega, rfl, rfl⟩

/-- One exchange of heights inside a list of slices, read forwards. -/
private def ExchangeStep (w w' : List HSlice) : Prop :=
  ∃ u v l l' : List HSlice, w = u ++ l ++ v ∧ w' = u ++ l' ++ v ∧ Exchange l l'

/-- Exchanging heights in the slices of a tangle leads through tangles isotopic to it. -/
private theorem exists_isIsotopic_of_exchanges (T : AnnularTLTangle a b) {w : List HSlice}
    (h : Relation.ReflTransGen ExchangeStep T.word w) :
    ∃ U : AnnularTLTangle a b, U.word = w ∧ T.IsIsotopic U := by
  induction h with
  | refl => exact ⟨T, rfl, Relation.EqvGen.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨U, hU, hTU⟩ := ih
    obtain ⟨u, v, l, l', hw, hw', hl⟩ := hstep
    have hval : Valid (holeShade a b) b.weight (u ++ l' ++ v) b.weight :=
      Valid.context (fun _ _ => hl.valid) (hw ▸ hU ▸ U.valid_word)
    have hholes : holes (u ++ l' ++ v) = [a.weight] := by
      have h₀ : holes (u ++ l ++ v) = [a.weight] := hw ▸ hU ▸ U.holes_word
      obtain ⟨g, t, d, rfl, rfl⟩ := hl
      simp only [holes_append] at h₀ ⊢
      rcases g with ⟨i, e | ⟨n, _ | x⟩⟩ <;> rcases t with e' | ⟨n', _ | x'⟩
      all_goals first
        | exact x.elim
        | exact x'.elim
        | (simp only [holes, List.flatMap_cons, List.flatMap_nil, Slice.hole, List.nil_append,
            List.append_nil] at h₀ ⊢
           exact h₀)
        | exact absurd (congrArg List.length h₀) (by simp [holes, Slice.hole]; omega)
    obtain ⟨V, hV⟩ := exists_word_eq hval hholes
    refine ⟨V, hV.trans hw'.symm, Relation.EqvGen.trans _ _ _ hTU (Relation.EqvGen.rel _ _ ?_)⟩
    show Step _ U.word V.word
    exact ⟨u, v, l, l', hU.trans hw, hV, Or.inr (Or.inl hl)⟩

/-- A slice on the left of a block moves from above it to below it. -/
private theorem exchanges_down (t : List HSlice) (g : HSlice) (d : ℕ) (u v : List HSlice) :
    Relation.ReflTransGen ExchangeStep
      (u ++ (g :: t.map (Slice.shift (g.pos + g.bot + d))) ++ v)
      (u ++ (t.map (Slice.shift (g.pos + g.top + d)) ++ [g]) ++ v) := by
  induction t generalizing u with
  | nil => exact Relation.ReflTransGen.refl
  | cons τ t ih =>
    have h₁ : ExchangeStep (u ++ (g :: (τ :: t).map (Slice.shift (g.pos + g.bot + d))) ++ v)
        ((u ++ [τ.shift (g.pos + g.top + d)]) ++
          (g :: t.map (Slice.shift (g.pos + g.bot + d))) ++ v) := by
      refine ⟨u, t.map (Slice.shift (g.pos + g.bot + d)) ++ v,
        [g, τ.shift (g.pos + g.bot + d)], [τ.shift (g.pos + g.top + d), g],
        by simp, by simp, ?_⟩
      rcases τ with ⟨q, κ⟩
      exact ⟨g, κ, d + q, by simp [Slice.shift, Nat.add_assoc],
        by simp [Slice.shift, Nat.add_assoc]⟩
    refine Relation.ReflTransGen.head h₁ ?_
    have h₂ := ih (u ++ [τ.shift (g.pos + g.top + d)])
    simpa using h₂

/-- A slice on the right of a block moves from below it to above it. -/
private theorem exchanges_up {s : Bool} {m m' : ℕ} (t : List HSlice) (ht : Valid s m t m')
    (i d : ℕ) (κ : Bool ⊕ Sigma (Holed fun _ => Empty)) (u v : List HSlice) :
    Relation.ReflTransGen ExchangeStep
      (u ++ (t.map (Slice.shift i) ++ [(i + m' + d, κ)]) ++ v)
      (u ++ ((i + m + d, κ) :: t.map (Slice.shift i)) ++ v) := by
  induction t generalizing u m with
  | nil =>
    have e : m = m' := ht
    subst e
    exact Relation.ReflTransGen.refl
  | cons τ t ih =>
    obtain ⟨hτ, ht⟩ := ht
    have hle := hτ.pos_add_top_le
    have h₁ := ih ht (u ++ [τ.shift i])
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at h₁ ⊢
    refine h₁.tail ⟨u, t.map (Slice.shift i) ++ v,
      [τ.shift i, (i + (m - τ.top + τ.bot) + d, κ)], [(i + m + d, κ), τ.shift i],
      by simp, by simp, τ.shift i, κ, m - τ.top - τ.pos + d, ?_, ?_⟩
    · rw [Slice.pos_shift, Slice.bot_shift]
      simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and]
      omega
    · rw [Slice.pos_shift, Slice.top_shift]
      simp only [List.cons.injEq, Prod.mk.injEq, and_true]
      omega

/-- An isotopy move of the outer tangle gives isotopic glued tangles. -/
theorem isIsotopic_comp_of_isotopyMove {S S' : AnnularTLTangle b c} (h : S.IsIsotopyMove S')
    (T : AnnularTLTangle a b) : (S.comp T).IsIsotopic (S'.comp T) := by
  obtain ⟨u, v, l, l', hu, hu', h⟩ := h
  have e : ∀ x, plug T.word (u ++ x ++ v) = plug T.word u ++ plug T.word x ++ plug T.word v :=
    fun x => by simp [plug]
  have hw : (S.comp T).word = plug T.word u ++ plug T.word l ++ plug T.word v := by
    rw [word_comp, hu, e]
  have hw' : (S'.comp T).word = plug T.word u ++ plug T.word l' ++ plug T.word v := by
    rw [word_comp, hu', e]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, n, x, hx, -⟩
  · exact Relation.EqvGen.rel _ _ ⟨_, _, _, _, hw, hw', Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
  · exact Relation.EqvGen.rel _ _ ⟨_, _, _, _, hw, hw', Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
  · have hh : holes (u ++ [g, (g.pos + g.bot + d, t)] ++ v) = [b.weight] :=
      hu ▸ S.holes_word
    have chain : Relation.ReflTransGen ExchangeStep
        (plug T.word u ++ plug T.word [g, (g.pos + g.bot + d, t)] ++ plug T.word v)
        (plug T.word u ++ plug T.word [(g.pos + g.top + d, t), g] ++ plug T.word v) := by
      rcases g with ⟨i, ei | ⟨n, _ | x⟩⟩ <;> rcases t with ej | ⟨n', _ | x'⟩
      all_goals first | exact x.elim | exact x'.elim | skip
      · exact .single ⟨_, _, _, _, rfl, rfl, (i, Sum.inl ei), Sum.inl ej, d, rfl, rfl⟩
      · have := exchanges_down T.word ((i, Sum.inl ei) : HSlice) d (plug T.word u) (plug T.word v)
        simpa [plug, plugSlice, Slice.pos, List.append_assoc] using this
      · have hn : n = b.weight := by
          have hm : n ∈ [b.weight] := hh ▸ (by simp [holes, Slice.hole])
          simpa using hm
        subst hn
        have := exchanges_up T.word T.valid_word i d (Sum.inl ej) (plug T.word u) (plug T.word v)
        simpa [plug, plugSlice, Slice.pos, Slice.top, Slice.bot, List.append_assoc] using this
      · exact absurd (congrArg List.length hh) (by simp [holes, Slice.hole]; omega)
    obtain ⟨U, hU, hiso⟩ := exists_isIsotopic_of_exchanges (S.comp T) (hw ▸ chain)
    obtain rfl : U = S'.comp T := word_injective (hU.trans hw'.symm)
    exact hiso
  · cases x with
    | none => cases hx
    | some x => exact x.elim

end AnnularTLTangle

end PlanarAlgebraB
