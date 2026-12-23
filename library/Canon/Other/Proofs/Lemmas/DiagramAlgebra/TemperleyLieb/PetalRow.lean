import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalMerge

/-!
# A row with strands at a petal as a combination of rows of bundles

The vector of a row of bundles with `m` strands on both sides of a petal is a combination of the
vectors of rows in which the petal is a pair of bundles, of a colour that differs from the old one
by at most `m`, with coefficients that are uniform in the algebra, the parameter and the point.

## Main results

* `Canon.StrandPoint.exists_merge`
-/

noncomputable section

namespace Canon.StrandPoint

open ForkLabel AffineForm StrandShift

variable {ι : Type*} [Fintype ι]

/-- An operator meets the idempotent of the bundle behind a part of a path. -/
theorem sh_projection_mul_pathElement {P : StrandPoint ι} {w : ℕ} {p : AffineForm ι}
    {st : List (ForkLabel ι)} (hst : IsPath p st) (h : ∀ T ∈ st, P.IsInside (w + 1) T)
    {l₁ l₂ : List (AffineForm ι × (ι → ℤ))} {s : AffineForm ι × (ι → ℤ)}
    (hl : st.map slot = l₁ ++ s :: l₂) :
    P.S.sh (P.natValue p + P.slotWidth l₁) (P.S.projection (P.A ^ 2) (P.natValue s.1)) *
      P.pathElement st = P.pathElement st := by
  obtain ⟨st₁, st₂, rfl, hl₁, hl₂⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨T, st₃, rfl, hT, -⟩ := List.map_eq_cons_iff.1 hl₂
  obtain ⟨hst₁, hT', -⟩ := isPath_append.1 hst
  have h₁ : ∀ U ∈ st₁, P.IsInside (w + 1) U := fun U hU => h U (by simp [hU])
  obtain ⟨hp', hb', -, -, -, hs⟩ := (h T (by simp)).values hT' (b := T.y + T.z) rfl
  rw [pathElement_append, ← mul_assoc, ← hl₁, sh_mul_pathElement hst₁ h₁, mul_assoc]
  congr 1
  rw [pathElement, forkElement, ← mul_assoc, ← hT,
    P.S.sh_projection_mul_fork P.hδ P.hq hp' (show P.natValue T.y + P.natValue T.z =
      P.natValue T.slot.1 from hb') (by simp only [slot, ← hb']; omega)]

/-- A term, a path and the colour of the petal. -/
abbrev MergeTerm (ι : Type*) := QuantumTerm ι × List (ForkLabel ι) × AffineForm ι

variable {j g : ℕ} (i : Fin g) (colour : StrandPoint ι → Fin g → ℕ)
  (pre post : List (AffineForm ι × (ι → ℤ))) (u' v : ι → ℤ)

/-- The slots of a row with `m` strands on both sides of the petal of colour `b`. -/
def petalRow (m : ℕ) (b : AffineForm ι) : List (AffineForm ι × (ι → ℤ)) :=
  pre ++ strands m (slotEnd 0 pre) ++ [(b, u'), (b, v)] ++ strands m v ++ post

/-- The merged rows are closed paths with the petal a pair of bundles of the linear part `c`. -/
def IsMerged (j : ℕ) (c : ι → ℤ) (L : List (MergeTerm ι)) : Prop :=
  ∀ x ∈ L, IsPath (ofInt j) x.2.1 ∧ pathEnd (ofInt j) x.2.1 = 0 ∧
    x.2.1.map slot = petalRow pre post u' v 0 x.2.2 ∧ x.2.2.2 = c

/-- The value of a combination of merged rows in a petal model. -/
def mergedValue (P : StrandPoint ι) {V : Type} [AddCommGroup V] [Module P.K V]
    (M : P.S.PetalModel j g V) (L : List (MergeTerm ι)) : V :=
  (L.map fun x => x.1.eval P.A P.σ •
    M.v (Function.update (colour P) i (P.natValue x.2.2)) (P.pathElement x.2.1)).sum

/-- The vector of the path, with the colour `n` at the petal, is one of merged rows. -/
def Merges (k : ℕ) (c : ι → ℤ) (n : StrandPoint ι → ℕ) (st : List (ForkLabel ι)) : Prop :=
  ∃ L, IsMerged pre post u' v j c L ∧ ∀ (P : StrandPoint ι) (w : ℕ),
    (∀ T ∈ st, P.IsInside (w + k) T) →
      (∀ x ∈ L, x.1.IsRegularAt P.r P.σ ∧ ∀ T ∈ x.2.1, P.IsInside w T) ∧
      ∀ (V : Type) [AddCommGroup V] [Module P.K V] (M : P.S.PetalModel j g V),
        M.v (Function.update (colour P) i (n P)) (P.pathElement st) = mergedValue i colour P M L

variable {i colour pre post u' v}

theorem mergedValue_append (P : StrandPoint ι) {V : Type} [AddCommGroup V] [Module P.K V]
    (M : P.S.PetalModel j g V) (L L' : List (MergeTerm ι)) :
    mergedValue i colour P M (L ++ L') =
      mergedValue i colour P M L + mergedValue i colour P M L' := by
  simp [mergedValue]

theorem mergedValue_flatMap (P : StrandPoint ι) {V : Type} [AddCommGroup V] [Module P.K V]
    (M : P.S.PetalModel j g V) {α : Type*} (f : α → List (MergeTerm ι)) : ∀ L : List α,
    mergedValue i colour P M (L.flatMap f) = (L.map fun x => mergedValue i colour P M (f x)).sum
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, mergedValue_append, mergedValue_flatMap P M f L, List.map_cons,
      List.sum_cons]

/-- A combination of paths that merge merges. -/
theorem exists_merged_combination {k : ℕ} {c : ι → ℤ} {n : StrandPoint ι → ℕ}
    (q : QuantumTerm ι) : ∀ L : List (PathTerm ι),
    (∀ x ∈ L, Merges (j := j) i colour pre post u' v k c n x.2) →
    ∃ L', IsMerged pre post u' v j c L' ∧ ∀ (P : StrandPoint ι) (w : ℕ),
      P.IsRegular (w + k) L → q.IsRegularAt P.r P.σ →
        (∀ x ∈ L', x.1.IsRegularAt P.r P.σ ∧ ∀ T ∈ x.2.1, P.IsInside w T) ∧
        ∀ (V : Type) [AddCommGroup V] [Module P.K V] (M : P.S.PetalModel j g V),
          q.eval P.A P.σ • M.v (Function.update (colour P) i (n P)) (P.combination L) =
            mergedValue i colour P M L'
  | [], _ => ⟨[], fun _ hx => absurd hx (List.not_mem_nil), fun P w _ _ =>
      ⟨fun _ hx => absurd hx (List.not_mem_nil), fun V _ _ M => by
        simp [combination, mergedValue]⟩⟩
  | t :: L, h => by
    obtain ⟨L₁, hs₁, hv₁⟩ := h t (List.mem_cons_self ..)
    obtain ⟨L₂, hs₂, hv₂⟩ := exists_merged_combination q L
        fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨L₁.map (fun x => (q * t.1 * x.1, x.2)) ++ L₂, fun x hx => ?_, fun P w hr hq => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact hs₁ y hy
      · exact hs₂ x hx
    · obtain ⟨hr₁, he₁⟩ := hv₁ P w (hr t (List.mem_cons_self ..)).2
      obtain ⟨hr₂, he₂⟩ := hv₂ P w (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hq
      refine ⟨fun x hx => ?_, fun V _ _ M => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨(hq.mul (hr t (List.mem_cons_self ..)).1).mul (hr₁ y hy).1, (hr₁ y hy).2⟩
        · exact hr₂ x hx
      · rw [mergedValue_append, ← he₂, combination, List.map_cons, List.sum_cons, map_add,
          smul_add, map_smul, he₁, ← combination, smul_smul]
        congr 1
        simp [mergedValue, List.smul_sum, List.map_map, Function.comp_def, QuantumTerm.eval_mul,
          smul_smul, mul_assoc]

/-- The strands at a petal merge with its bundles. -/
theorem exists_merge (hcolour : ∀ P : StrandPoint ι, (∀ s ∈ pre ++ post, 0 ≤ eval P.σ s.1) →
      rowOffset (colour P) i = P.slotWidth pre ∧
      rowOffset (Function.update (colour P) i 0) g = P.slotWidth pre + P.slotWidth post) :
    ∀ (m : ℕ) (b : AffineForm ι), b.2 ≠ 0 → ∃ k, ∀ st, IsPath (ofInt j)
        st → pathEnd (ofInt j) st = 0 →
      st.map slot = petalRow pre post u' v m b →
      Merges (j := j) i colour pre post u' v k b.2 (fun P => P.natValue b + m) st
  | 0, b, _ => ⟨0, fun st hst he hl => ⟨[(⟨1, 0, [], []⟩, st, b)],
      by simp [IsMerged, hst, he, hl], fun P w hw => ⟨by
        simpa [QuantumTerm.IsRegularAt] using hw, fun V _ _ M => by
        simp [mergedValue, QuantumTerm.eval, QuantumTerm.qProduct]⟩⟩⟩
  | m + 1, b, hb => by
    have hbp : (b + ofInt 1).2 ≠ 0 := by simpa [ofInt] using hb
    have hbm : (b - ofInt 1).2 ≠ 0 := by simpa [ofInt] using hb
    obtain ⟨kp, ihp⟩ := exists_merge hcolour m _ hbp
    obtain ⟨km, ihm⟩ := exists_merge hcolour m _ hbm
    refine ⟨kp + km + 6 + 6 + 1, fun st hst he hl => ?_⟩
    set u := slotEnd 0 pre with hu
    set rest := (ofInt 1, v) :: strands m v ++ post
    set pre₁ := pre ++ strands m u with hpre₁
    have hpre : slotEnd 0 pre₁ = u := by rw [hpre₁, slotEnd_append, ← hu, slotEnd_strands]
    have hrow : petalRow pre post u' v (m + 1) b =
        pre₁ ++ [(ofInt 1, u), (b, u')] ++ ((b, v) :: rest) := by
      simp [petalRow, pre₁, rest, ← hu, strands, List.replicate_succ' (n := m) (a := (ofInt 1, u)),
        List.replicate_succ (n := m) (a := (ofInt 1, v))]
    obtain ⟨L₁, L₂, hs₁, hs₂, hv⟩ :=
      ((show Splits 6 (slotEnd 0 pre₁) _ _ _ _ by
        rw [hpre]; exact splits_joinLeft u u' (.inl hb)).lift pre₁ ((b, v) :: rest))
            (ofInt (j : ℤ)) rfl st hst
          (hl.trans hrow)
    have hright : ∀ (b' : AffineForm ι), Splits 6 0
        (pre₁ ++ [(b', u')] ++ ((b, v) :: rest))
        (pre₁ ++ [(b', u')] ++ [(b + ofInt 1, v)] ++ (strands m v ++ post))
        (pre₁ ++ [(b', u')] ++ [(b - ofInt 1, v)] ++ (strands m v ++ post))
        fun P => P.S.sh (P.slotWidth (pre₁ ++ [(b', u')]))
          (P.S.fork (P.A ^ 2) (P.natValue (b - ofInt 1)) 1 0) := fun b' => by
      have h := (show Splits 6 (slotEnd 0 (pre₁ ++ [(b', u')])) _ _ _ _ from
        splits_joinRight _ v (.inl hb)).lift (pre₁ ++ [(b', u')]) (strands m v ++ post)
      simpa [rest] using h
    have hmid : ∀ b' b'' : AffineForm ι, pre₁ ++ [(b', u')] ++ [(b'', v)] ++ (strands m v ++ post) =
        pre ++ strands m u ++ [(b', u'), (b'', v)] ++ strands m v ++ post := fun _ _ => by
      simp [pre₁]
    choose L₁₁ L₁₂ hs₁₁ hs₁₂ hv₁ using fun x : {x // x ∈ L₁} =>
      hright _ (ofInt (j : ℤ)) rfl x.1.2 (hs₁ x.1 x.2).1 (hs₁ x.1 x.2).2.1
    choose L₂₁ L₂₂ hs₂₁ hs₂₂ hv₂ using fun x : {x // x ∈ L₂} =>
      hright _ (ofInt (j : ℤ)) rfl x.1.2 (hs₂ x.1 x.2).1 (hs₂ x.1 x.2).2.1
    choose A₁ hA₁ hvA₁ using fun x : {x // x ∈ L₁} =>
      exists_merged_combination (c := b.2) (n := fun P => P.natValue (b + ofInt 1) + m) x.1.1
        (L₁₁ x) fun y hy => by
          obtain ⟨h₁, h₂, h₃⟩ := hs₁₁ x y hy
          simpa [ofInt] using ihp y.2 h₁ (by rw [h₃, (hs₁ x.1 x.2).2.2, he])
            (h₂.trans (hmid _ _))
    choose A₂ hA₂ hvA₂ using fun x : {x // x ∈ L₂} =>
      exists_merged_combination (c := b.2) (n := fun P => P.natValue (b - ofInt 1) + m)
        (x.1.1 * ⟨-1, 0, [b + ofInt 1], [b]⟩) (L₂₂ x) fun y hy => by
          obtain ⟨h₁, h₂, h₃⟩ := hs₂₂ x y hy
          simpa [ofInt] using ihm y.2 h₁ (by rw [h₃, (hs₂ x.1 x.2).2.2, he])
            (h₂.trans (hmid _ _))
    refine ⟨L₁.attach.flatMap A₁ ++ L₂.attach.flatMap A₂, fun x hx => ?_, fun P w hw => ?_⟩
    · simp only [List.mem_append, List.mem_flatMap] at hx
      rcases hx with ⟨y, -, hy⟩ | ⟨y, -, hy⟩
      · exact hA₁ y x hy
      · exact hA₂ y x hy
    obtain ⟨hr₁, hr₂, hel⟩ := hv P (w + (kp + km + 1) + 6) fun T hT =>
      (hw T hT).mono (by omega)
    have g₁ := fun x : {x // x ∈ L₁} => hv₁ x P (w + (kp + km + 1)) (hr₁ x.1 x.2).2
    have g₂ := fun x : {x // x ∈ L₂} => hv₂ x P (w + (kp + km + 1)) (hr₂ x.1 x.2).2
    -- the slots at the point
    have hnn := hl ▸ eval_slot_nonneg hw
    obtain ⟨hoff, htot⟩ := hcolour P fun s hs => hnn s (by
      simp only [List.mem_append, petalRow] at hs ⊢; tauto)
    obtain ⟨T, hTst, hT⟩ : ∃ T ∈ st, (T.slot).1 = b := by
      obtain ⟨T, hT, hT'⟩ := List.mem_map.1 (show (b, u') ∈ st.map slot by simp [hl, petalRow])
      exact ⟨T, hT, congrArg Prod.fst hT'⟩
    obtain ⟨-, hy, hz, -⟩ := hw T hTst
    have hb' : P.IsAbove (w + (kp + km + 6 + 6 + 1)) b := hT ▸ hy.add hz
    obtain ⟨hb1, eb⟩ : 1 ≤ P.natValue b ∧ (P.natValue b : ℤ) = eval P.σ b :=
      ⟨IsInside.one_le_slot (w := w + (kp + km + 6 + 6)) (hw T hTst) hT (.inl hb),
        hb'.natValue_cast⟩
    have hbr : P.natValue b + (w + (kp + km + 6 + 6 + 1)) ≤ P.r := by
      have := (hw T hTst).sum_add_le
      have e : P.natValue b = P.natValue T.y + P.natValue T.z := hT ▸ natValue_add hy hz
      omega
    obtain ⟨c, hc⟩ : ∃ c, P.natValue b = c + 1 := ⟨P.natValue b - 1, by omega⟩
    have ep : P.natValue (b + ofInt 1) = c + 2 := by
      simp only [natValue, map_add, eval_ofInt] at hc ⊢; omega
    have em : P.natValue (b - ofInt 1) = c := by
      simp only [natValue, map_sub, eval_ofInt] at hc ⊢; omega
    have reg₁ : ∀ x, P.IsRegular (w + kp) (L₁₁ x) := fun x y hy =>
      ⟨((g₁ x).1 y hy).1, fun U hU => (((g₁ x).1 y hy).2 U hU).mono (by omega)⟩
    have reg₂ : ∀ x, P.IsRegular (w + km) (L₂₂ x) := fun x y hy =>
      ⟨((g₂ x).2.1 y hy).1, fun U hU => (((g₂ x).2.1 y hy).2 U hU).mono (by omega)⟩
    have hscal : QuantumTerm.IsRegularAt P.r P.σ (⟨-1, 0, [b + ofInt 1], [b]⟩ : QuantumTerm ι) :=
      isRegularAt_iff.2 fun f hf => by
        obtain rfl := List.mem_singleton.1 hf
        omega
    have v₁ := fun x : {x // x ∈ L₁} => hvA₁ x P w (reg₁ x) (hr₁ x.1 x.2).1
    have v₂ := fun x : {x // x ∈ L₂} => hvA₂ x P w (reg₂ x) ((hr₂ x.1 x.2).1.mul hscal)
    refine ⟨fun x hx => ?_, fun V _ _ M => ?_⟩
    · simp only [List.mem_append, List.mem_flatMap] at hx
      rcases hx with ⟨y, -, hy⟩ | ⟨y, -, hy⟩
      · exact (v₁ y).1 x hy
      · exact (v₂ y).1 x hy
    -- the shape of a row with both bundles given
    have width : ∀ {l : List (ForkLabel ι)} {w' : ℕ}, IsPath (ofInt j) l → pathEnd (ofInt j) l = 0 →
        (∀ U ∈ l, P.IsInside (w' + 1) U) → ∀ b' b'' : AffineForm ι,
        l.map slot = pre ++ strands m u ++ [(b', u'), (b'', v)] ++ strands m v ++ post →
        P.S.IsHom 0 (j + rowOffset (Function.update (colour P) i 0) g + (P.natValue b' + m) +
          (P.natValue b'' + m)) (P.pathElement l) ∧
        P.S.sh (j + rowOffset (colour P) i + m) (P.S.projection (P.A ^ 2) (P.natValue b')) *
          P.pathElement l = P.pathElement l ∧
        P.S.sh (j + rowOffset (colour P) i + (P.natValue b' + m))
          (P.S.projection (P.A ^ 2) (P.natValue b'')) * P.pathElement l = P.pathElement l := by
      intro l w' hl₀ hle hlw b' b'' hls
      have hom := isHom_pathElement hl₀ hlw
      have h0 : P.natValue (0 : AffineForm ι) = 0 := by simp [natValue]
      rw [hle, h0, hls, natValue_ofInt, Int.toNat_natCast] at hom
      have p₁ := sh_projection_mul_pathElement hl₀ hlw (l₁ := pre ++ strands m u) (s := (b', u'))
        (l₂ := (b'', v) :: (strands m v ++ post)) (by simp [hls])
      have p₂ := sh_projection_mul_pathElement hl₀ hlw (l₁ := pre ++ strands m u ++ [(b', u')])
        (s := (b'', v)) (l₂ := strands m v ++ post) (by simp [hls])
      have one : ∀ x : AffineForm ι × (ι → ℤ), P.slotWidth [x] = P.natValue x.1 := fun x => by
        simp [slotWidth]
      have two : P.slotWidth [(b', u'), (b'', v)] = P.natValue b' + P.natValue b'' := by
        simp [slotWidth]
      simp only [natValue_ofInt, Int.toNat_natCast, slotWidth_append, slotWidth_strands, one, two,
        ← add_assoc] at p₁ p₂ hom ⊢
      refine ⟨?_, by rwa [hoff], by
        rw [hoff, show j + P.slotWidth pre + P.natValue b' + m =
          j + P.slotWidth pre + m + P.natValue b' by omega]
        exact p₂⟩
      convert hom using 1
      omega
    have hv₀ : P.natValue (ofInt (j : ℤ) : AffineForm ι) = j := by simp
    have wm : j + P.slotWidth pre₁ = j + rowOffset (colour P) i + m := by
      rw [hpre₁, slotWidth_append, slotWidth_strands, hoff, add_assoc]
    have wr : ∀ b' : AffineForm ι, j + P.slotWidth (pre₁ ++ [(b', u')]) =
        j + rowOffset (colour P) i + (P.natValue b' + m) := fun b' => by
      rw [slotWidth_append, ← add_assoc, wm]; simp [slotWidth]; omega
    have hn : P.natValue b + (m + 1) = c + 2 + m := by omega
    -- the four combinations
    have main₁ : ∀ x : {x // x ∈ L₁}, x.1.1.eval P.A P.σ •
        M.v (Function.update (colour P) i (c + 2 + m)) (P.pathElement x.1.2) =
          mergedValue i colour P M (A₁ x) := fun x => by
      rw [← (v₁ x).2 V M, ep, (g₁ x).2.2, map_add, smul_add, add_eq_left]
      refine (congrArg _ ?_).trans (smul_zero _)
      rw [combination, ← List.sum_map_mul_left, map_list_sum, List.map_map]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h₁, h₂, h₃⟩ := hs₁₂ x z hz
      obtain ⟨hom, p₁, -⟩ := width (l := z.2) (w' := w + (kp + km)) h₁
        (by rw [h₃, (hs₁ x.1 x.2).2.2, he]) (((g₁ x).2.1 z hz).2) _ _ (h₂.trans (hmid _ _))
      rw [ep, em] at hom; rw [ep] at p₁
      simp only [Function.comp_apply, mul_smul_comm, map_smul, hv₀, P.S.sh_sh rfl, wr, ep, em,
        M.arcRight_eq_zero P.hδ P.hq (colour P) i (b := c) (m := m) (by omega)
          (by rwa [add_right_comm _ (c + 2 + m) (c + m)] at hom) p₁, smul_zero]
    have main₂ : ∀ x : {x // x ∈ L₂}, x.1.1.eval P.A P.σ •
        M.v (Function.update (colour P) i (c + 2 + m))
          (P.S.sh (j + P.slotWidth pre₁) (P.S.fork (P.A ^ 2) 0 1 c) * P.pathElement x.1.2) =
          mergedValue i colour P M (A₂ x) := fun x => by
      rw [← (v₂ x).2 V M, em, QuantumTerm.eval_mul, mul_smul, (g₂ x).2.2, mul_add, map_add,
        hv₀]
      simp only [P.S.sh_sh rfl, wm, wr]
      congr 1
      refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
      · rw [combination, ← List.sum_map_mul_left, map_list_sum, List.map_map]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨h₁, h₂, h₃⟩ := hs₂₁ x z hz
        obtain ⟨hom, -, p₂⟩ := width (l := z.2) (w' := w + (kp + km)) h₁
          (by rw [h₃, (hs₂ x.1 x.2).2.2, he]) (((g₂ x).1 z hz).2) _ _ (h₂.trans (hmid _ _))
        rw [ep, em] at hom p₂
        simp only [Function.comp_apply, mul_smul_comm, map_smul,
          M.arcLeft_eq_zero P.hδ P.hq (colour P) i (b := c) (m := m) (by omega) hom p₂, smul_zero]
      · rw [combination, ← List.sum_map_mul_left, ← List.sum_map_mul_left, map_list_sum,
          map_list_sum, List.smul_sum, List.map_map, List.map_map, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
        obtain ⟨h₁, h₂, h₃⟩ := hs₂₂ x z hz
        obtain ⟨hom, -, p₂⟩ := width (l := z.2) (w' := w + (kp + km)) h₁
          (by rw [h₃, (hs₂ x.1 x.2).2.2, he]) (((g₂ x).2.1 z hz).2) _ _ (h₂.trans (hmid _ _))
        rw [em] at hom p₂
        simp only [Function.comp_apply, mul_smul_comm, map_smul, wr, em,
          M.arcs_eq_smul P.hδ P.hq (colour P) i (b := c) (m := m) (by omega) hom p₂]
        rw [smul_comm]
        congr 1
        rw [QuantumTerm.eval]
        simp only [QuantumTerm.qProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          map_add, eval_ofInt, ← eb, hc]
        simp [neg_div, add_assoc]
    simp only [hn, hel, hv₀, em, P.S.sh_sh rfl, map_add, mergedValue_append]
    rw [mergedValue_flatMap, mergedValue_flatMap]
    congr 1
    · rw [combination, map_list_sum, List.map_map]
      conv_lhs => rw [← L₁.attach_map_subtype_val, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simpa using main₁ x
    · rw [combination, ← List.sum_map_mul_left, map_list_sum, List.map_map]
      conv_lhs => rw [← L₂.attach_map_subtype_val, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simpa [mul_smul_comm] using main₂ x

end Canon.StrandPoint

end
