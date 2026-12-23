import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ForkPath

/-!
# A strand moves along a path of forks

A strand crossing a bundle of a path of forks with affine colours expands in paths with the strand
and the bundle exchanged, uniformly in the algebra, the parameter and the point. So does a block
of strands crossing a run of bundles.

## Main results

* `Canon.StrandPoint.expands_strandOver`, `Canon.StrandPoint.expands_strandBack`
-/

noncomputable section

namespace Canon.StrandPoint

open ForkLabel AffineForm

variable {ι : Type*} [Fintype ι] {P : StrandPoint ι}

theorem IsAbove.sub_one {w : ℕ} {f : AffineForm ι} (h : P.IsAbove (w + 1) f) (hf : f ≠ 0) :
    P.IsAbove w (f - ofInt 1) := by
  rcases h with ⟨h₂, h₁⟩ | h
  · have : f.1 ≠ 0 := fun e => hf (Prod.ext e h₂)
    exact .inl ⟨by simp [ofInt, h₂], by simp [ofInt]; omega⟩
  · exact .inr (by simp only [map_sub, eval_ofInt]; omega)

theorem IsAbove.add_one {w : ℕ} {f : AffineForm ι} (h : P.IsAbove w f) :
    P.IsAbove w (f + ofInt 1) := by
  rcases h with ⟨h₂, h₁⟩ | h
  · exact .inl ⟨by simp [ofInt, h₂], by simp [ofInt]; omega⟩
  · exact .inr (by simp only [map_add, eval_ofInt]; omega)

theorem IsAbove.add {w : ℕ} {f g : AffineForm ι} (hf : P.IsAbove w f) (hg : P.IsAbove w g) :
    P.IsAbove w (f + g) := by
  have := hf.nonneg; have := hg.nonneg
  rcases hf with ⟨f₂, f₁⟩ | hf
  · rcases hg with ⟨g₂, g₁⟩ | hg
    · exact .inl ⟨by simp [f₂, g₂], by simp; omega⟩
    · exact .inr (by simp only [map_add]; omega)
  · exact .inr (by simp only [map_add]; omega)

theorem isAbove_ofInt (w : ℕ) {c : ℤ} (hc : 0 ≤ c) : P.IsAbove w (ofInt c : AffineForm ι) :=
  .inl ⟨rfl, hc⟩

@[simp] theorem natValue_ofInt (c : ℤ) : P.natValue (ofInt c : AffineForm ι) = c.toNat := by
  simp [natValue]

/-- A bundle that is not empty. -/
def IsPositive (b : AffineForm ι) : Prop := b.2 ≠ 0 ∨ 1 ≤ b.1

theorem IsInside.one_le_slot {w : ℕ} {T : ForkLabel ι} (h : P.IsInside (w + 1) T) {b : AffineForm ι}
    (hb : T.y + T.z = b) (hb0 : IsPositive b) : 1 ≤ P.natValue b := by
  obtain ⟨-, hy, hz, -⟩ := h
  subst hb
  have hy0 := hy.nonneg; have hz0 := hz.nonneg
  have : 1 ≤ AffineForm.eval P.σ (T.y + T.z) := by
    simp only [map_add]
    rcases hy with ⟨y₂, y₁⟩ | hy
    · rcases hz with ⟨z₂, z₁⟩ | hz
      · rcases hb0 with h | h
        · simp [y₂, z₂] at h
        · simp [AffineForm.eval_apply, y₂, z₂] at h ⊢; omega
      · omega
    · omega
  simp only [natValue]; omega

/-- A fork whose right bundle is a strand raises or lowers the colour, or is nowhere inside. -/
theorem strand_cases (T : ForkLabel ι) (h : T.y + T.z = ofInt 1) :
    (T.y = 0 ∧ T.z = ofInt 1) ∨ (T.y = ofInt 1 ∧ T.z = 0) ∨
      ∀ (P : StrandPoint ι) (w : ℕ), ¬ P.IsInside (w + 2) T := by
  have h₁ : T.y.1 + T.z.1 = 1 := congrArg Prod.fst h
  have h₂ : T.y.2 + T.z.2 = 0 := congrArg Prod.snd h
  by_cases hy : T.y.2 = 0
  · have hz : T.z.2 = 0 := by simpa [hy] using h₂
    by_cases h0 : T.y.1 = 0
    · exact .inl ⟨Prod.ext h0 hy, Prod.ext (by simp [ofInt]; omega) hz⟩
    · by_cases h1 : T.y.1 = 1
      · exact .inr (.inl ⟨Prod.ext h1 hy, Prod.ext (by simp; omega) hz⟩)
      · refine .inr (.inr fun P w hP => ?_)
        have := hP.2.1.nonneg; have := hP.2.2.1.nonneg
        simp [AffineForm.eval_apply, hy, hz] at *
        omega
  · refine .inr (.inr fun P w hP => ?_)
    have hz := hP.2.2.1.nonneg
    have hs : AffineForm.eval P.σ T.y + AffineForm.eval P.σ T.z = 1 := by
      rw [← map_add, h, eval_ofInt]
    rcases hP.2.1 with ⟨h', -⟩ | h'
    · exact hy h'
    · omega

/-- The natural numbers of the forms of a fork. -/
theorem IsInside.values {w : ℕ} {T : ForkLabel ι} (h : P.IsInside w T) {p b : AffineForm ι}
    (hp : T.x + T.y = p) (hb : T.y + T.z = b) :
    P.natValue T.x + P.natValue T.y = P.natValue p ∧
      P.natValue T.y + P.natValue T.z = P.natValue b ∧
      (P.natValue T.x : ℤ) = AffineForm.eval P.σ T.x ∧
      (P.natValue T.y : ℤ) = AffineForm.eval P.σ T.y ∧
      (P.natValue T.z : ℤ) = AffineForm.eval P.σ T.z ∧
      P.natValue T.x + P.natValue T.y + P.natValue T.z + w ≤ P.r :=
  ⟨hp ▸ (natValue_add h.1 h.2.1).symm, hb ▸ (natValue_add h.2.1 h.2.2.1).symm,
    h.1.natValue_cast, h.2.1.natValue_cast, h.2.2.1.natValue_cast, h.sum_add_le⟩

/-- Nothing, if the form is zero, and otherwise the given terms. -/
def guarded (f : AffineForm ι) (L : List (PathTerm ι)) : List (PathTerm ι) :=
  if f = 0 then [] else L

theorem combination_append (L L' : List (PathTerm ι)) :
    P.combination (L ++ L') = P.combination L + P.combination L' := by
  simp [combination]

theorem combination_guarded {f : AffineForm ι} {L : List (PathTerm ι)}
    (h : f = 0 → P.combination L = 0) : P.combination (guarded f L) = P.combination L := by
  unfold guarded
  split_ifs with hf
  · rw [h hf]; simp [combination]
  · rfl

theorem mem_guarded {f : AffineForm ι} {L : List (PathTerm ι)} {u : PathTerm ι}
    (h : u ∈ guarded f L) : f ≠ 0 ∧ u ∈ L := by
  unfold guarded at h
  split_ifs at h with hf
  · simp at h
  · exact ⟨hf, h⟩

/-- Two terms with the same path of two forks. -/
def pairTerms (u v : QuantumTerm ι) (T U : ForkLabel ι) : List (PathTerm ι) :=
  [(u, [T, U]), (v, [T, U])]

theorem combination_pairTerms (u v : QuantumTerm ι) (T U : ForkLabel ι) :
    P.combination (pairTerms u v T U) =
      (u.eval P.A P.σ + v.eval P.A P.σ) • (P.forkElement T * P.forkElement U) := by
  simp [combination, pairTerms, pathElement, add_smul]

omit [Fintype ι] in
theorem HasShape.append {l : List (AffineForm ι × (ι → ℤ))} {p : AffineForm ι}
    {st : List (ForkLabel ι)} {L L' : List (PathTerm ι)} (h : HasShape l p st L)
    (h' : HasShape l p st L') : HasShape l p st (L ++ L') := fun u hu =>
  (List.mem_append.1 hu).elim (h u) (h' u)

omit [Fintype ι] in
theorem hasShape_pairTerms {p e : AffineForm ι} {st : List (ForkLabel ι)} {T U : ForkLabel ι}
    {s s' : AffineForm ι × (ι → ℤ)} {u v : QuantumTerm ι} (he : pathEnd p st = e)
    (h₁ : T.x + T.y = p) (h₂ : U.x + U.y = T.x + T.z) (h₃ : U.x + U.z = e)
    (h₄ : T.slot = s) (h₅ : U.slot = s') : HasShape [s, s'] p st (pairTerms u v T U) := by
  intro x hx
  simp only [pairTerms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨⟨h₁, h₂, trivial⟩, by simp [h₄, h₅], h₃.trans he.symm⟩

theorem hasShape_guarded {f : AffineForm ι} {l : List (AffineForm ι × (ι → ℤ))} {p : AffineForm ι}
    {st : List (ForkLabel ι)} {L : List (PathTerm ι)} (h : HasShape l p st L) :
    HasShape l p st (guarded f L) := fun u hu => h u (mem_guarded hu).2

theorem IsRegular.append {w : ℕ} {L L' : List (PathTerm ι)} (h : P.IsRegular w L)
    (h' : P.IsRegular w L') : P.IsRegular w (L ++ L') := fun u hu =>
  (List.mem_append.1 hu).elim (h u) (h' u)

theorem isRegular_guarded {w : ℕ} {f : AffineForm ι} {L : List (PathTerm ι)}
    (h : f ≠ 0 → P.IsRegular w L) : P.IsRegular w (guarded f L) := fun u hu =>
  h (mem_guarded hu).1 u (mem_guarded hu).2

theorem isRegular_pairTerms {w : ℕ} {u v : QuantumTerm ι} {T U : ForkLabel ι}
    (hu : u.IsRegularAt P.r P.σ) (hv : v.IsRegularAt P.r P.σ) (hT : P.IsInside w T)
    (hU : P.IsInside w U) : P.IsRegular w (pairTerms u v T U) := by
  intro x hx
  simp only [pairTerms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hu, by simp [hT, hU]⟩
  · exact ⟨hv, by simp [hT, hU]⟩

theorem isRegularAt_iff {c : ℤ} {e : AffineForm ι} {l d : List (AffineForm ι)} :
    (⟨c, e, l, d⟩ : QuantumTerm ι).IsRegularAt P.r P.σ ↔
      ∀ f ∈ d, 0 < AffineForm.eval P.σ f ∧ AffineForm.eval P.σ f < P.r := Iff.rfl

/-- The terms of a crossing of a strand over the bundle `F` behind a strand that rises. -/
def overRise (p : AffineForm ι) (F : ForkLabel ι) : List (PathTerm ι) :=
  let b := F.y + F.z
  let s := F.x + F.y + F.z + ofInt 1
  let e := F.x + F.z
  guarded F.x (pairTerms ⟨1, b, [F.x, F.z + ofInt 1, s], [p + ofInt 1, e + ofInt 1, b + ofInt 1]⟩
      ⟨1, -(b + ofInt 2), [F.x, F.y, s], [p + ofInt 1, e + ofInt 1, b + ofInt 1]⟩
      ⟨F.x - ofInt 1, F.y, F.z⟩ ⟨e - ofInt 1, 0, ofInt 1⟩) ++
    guarded F.y (pairTerms ⟨1, b, [F.x, F.y], [p + ofInt 1, b + ofInt 1]⟩
      ⟨-1, -(b + ofInt 2), [F.y, s], [p + ofInt 1, b + ofInt 1]⟩
      ⟨F.x, F.y - ofInt 1, F.z + ofInt 1⟩ ⟨e, ofInt 1, 0⟩)

/-- The terms of a crossing of a strand over the bundle `F` behind a strand that falls. -/
def overFall (F : ForkLabel ι) : List (PathTerm ι) :=
  let b := F.y + F.z
  let e := F.x + F.z
  guarded F.z (pairTerms ⟨1, b, [F.z, F.x + F.y + F.z + ofInt 2], [e + ofInt 1, b + ofInt 1]⟩
      ⟨-1, -(b + ofInt 2), [F.z, F.x + ofInt 1], [e + ofInt 1, b + ofInt 1]⟩
      ⟨F.x, F.y + ofInt 1, F.z - ofInt 1⟩ ⟨e - ofInt 1, 0, ofInt 1⟩) ++
    pairTerms ⟨1, b, [F.y + ofInt 1], [b + ofInt 1]⟩ ⟨1, -(b + ofInt 2), [F.z], [b + ofInt 1]⟩
      ⟨F.x + ofInt 1, F.y, F.z⟩ ⟨e, ofInt 1, 0⟩

/-- A strand crosses the bundle after it. -/
theorem expands_strandOver (a v : ι → ℤ) {b : AffineForm ι} (hb : IsPositive b) :
    Expands 6 a [(ofInt 1, a), (b, v)] [(b, v), (ofInt 1, v)]
      fun P => P.S.strandOver P.A 0 (P.natValue b) := by
  intro p _ st hst hl
  obtain ⟨T, l₁, rfl, hT₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain ⟨F, l₂, rfl, hF₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain ⟨hT, hF, -⟩ := hst
  simp only [slot, Prod.mk.injEq] at hT₀ hF₀
  obtain ⟨hT₁, -⟩ := hT₀
  obtain ⟨hF₁, hF₂⟩ := hF₀
  have he : pathEnd p [T, F] = F.x + F.z := rfl
  rcases strand_cases T hT₁ with ⟨ty, tz⟩ | ⟨ty, tz⟩ | none
  · rw [ty, add_zero] at hT
    rw [hT, tz] at hF
    refine ⟨overRise p F, .append (hasShape_guarded ?_) (hasShape_guarded ?_), fun P w hw => ?_⟩
    iterate 2
      · refine hasShape_pairTerms he ?_ ?_ ?_ ?_ ?_
        · exact add_right_cancel (b := ofInt 1) (by rw [← hF]; dsimp only; abel)
        · dsimp only; abel
        · dsimp only; abel
        · simp [slot, ← hF₁, ← hF₂, ofInt, sub_add_eq_add_sub, ← add_assoc]
        · simp [slot, ← hF₂, ofInt]
    have hiF := hw F (by simp); have hiT := (hw T (by simp)).1
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := hiF.values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hiF
    rw [hT] at hiT
    rw [natValue_add hiT (isAbove_ofInt _ zero_le_one), natValue_ofInt, Int.toNat_one] at hp'
    have e₀ := hiT.natValue_cast
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    refine ⟨?_, ?_⟩
    · refine .append (isRegular_guarded fun hne => ?_) (isRegular_guarded fun hne => ?_)
      all_goals
        refine isRegular_pairTerms (isRegularAt_iff.2 ?_) (isRegularAt_iff.2 ?_) ⟨?_, ?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (try dsimp only)
        first
        | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            map_add, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃, and_true]; omega)
        | (simp only [map_add, map_sub, map_zero, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
        | exact (hx.mono (by omega)).sub_one hne
        | exact (hy.mono (by omega)).sub_one hne
        | exact (hz.mono (by omega)).add_one
        | exact hx.mono (by omega)
        | exact hy.mono (by omega)
        | exact hz.mono (by omega)
        | exact isAbove_ofInt w le_rfl
        | exact isAbove_ofInt w zero_le_one
        | exact (hx.mono (by omega)).add (hz.mono (by omega))
        | (rw [add_sub_right_comm]; exact ((hx.mono (by omega)).sub_one hne).add
            (hz.mono (by omega)))
    · have h := P.S.strandOver_mul_fork_rise P.hδ P.hq rfl (A := P.A) hp' hb' (by omega) (by omega)
      simp only [pathElement, forkElement, ty, tz, hT, mul_one, natValue_ofInt,
        Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
      rw [h, overRise, combination_append, combination_guarded, combination_guarded,
        combination_pairTerms, combination_pairTerms]
      · simp only [forkElement, natValue_ofInt, Int.toNat_one, QuantumTerm.eval,
          QuantumTerm.qProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          map_add, map_neg, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃,
          show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
        rw [show P.natValue (F.x - ofInt 1) = P.natValue F.x - 1 by simp [natValue],
          show P.natValue (F.y - ofInt 1) = P.natValue F.y - 1 by simp [natValue],
          show P.natValue (F.z + ofInt 1) = P.natValue F.z + 1 by simp [natValue]; omega,
          show P.natValue (F.x + F.z) = P.natValue F.x + P.natValue F.z by simp [natValue]; omega,
          show P.natValue (F.x + F.z - ofInt 1) = P.natValue F.x + P.natValue F.z - 1 by
            simp [natValue]; omega, ← hb']
        push_cast
        match_scalars <;> ring
      all_goals
        intro hf
        simp [combination_pairTerms, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · rw [ty] at hT
    rw [tz, add_zero] at hF
    refine ⟨overFall F, .append (hasShape_guarded ?_) ?_, fun P w hw => ?_⟩
    iterate 2
      · refine hasShape_pairTerms he ?_ ?_ ?_ ?_ ?_
        · dsimp only; rw [← hT, ← hF]; abel
        · dsimp only; abel
        · dsimp only; abel
        · simp [slot, ← hF₁, ← hF₂, ofInt, add_right_comm]
        · simp [slot, ← hF₂, ofInt]
    have hiF := hw F (by simp); have hiT := (hw T (by simp)).1
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := hiF.values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hiF
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    refine ⟨?_, ?_⟩
    · refine .append (isRegular_guarded fun hne => ?_) ?_
      all_goals
        refine isRegular_pairTerms (isRegularAt_iff.2 ?_) (isRegularAt_iff.2 ?_) ⟨?_, ?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (try dsimp only)
        first
        | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            map_add, eval_ofInt, ← e₁, ← e₂, ← e₃, and_true]; omega)
        | (simp only [map_add, map_sub, map_zero, eval_ofInt, ← e₁, ← e₂, ← e₃]; omega)
        | exact (hz.mono (by omega)).sub_one hne
        | exact (hx.mono (by omega)).add_one
        | exact (hy.mono (by omega)).add_one
        | exact hx.mono (by omega)
        | exact hy.mono (by omega)
        | exact hz.mono (by omega)
        | exact isAbove_ofInt w le_rfl
        | exact isAbove_ofInt w zero_le_one
        | exact (hx.mono (by omega)).add (hz.mono (by omega))
        | (rw [add_sub_assoc]; exact (hx.mono (by omega)).add ((hz.mono (by omega)).sub_one hne))
    · have h := P.S.strandOver_mul_fork_fall P.hδ P.hq rfl (A := P.A) hp' hb' (by omega) (by omega)
      have hp1 : P.natValue p = P.natValue T.x + 1 := by
        rw [← hT, natValue_add hiT (isAbove_ofInt _ zero_le_one), natValue_ofInt, Int.toNat_one]
      simp only [pathElement, forkElement, ty, tz, mul_one, natValue_ofInt, hp1,
        Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
      rw [h, overFall, combination_append, combination_guarded,
        combination_pairTerms, combination_pairTerms]
      · simp only [forkElement, natValue_ofInt, Int.toNat_one, QuantumTerm.eval,
          QuantumTerm.qProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          map_add, map_neg, eval_ofInt, ← e₁, ← e₂, ← e₃,
          show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
        rw [show P.natValue (F.x + ofInt 1) = P.natValue F.x + 1 by simp [natValue]; omega,
          show P.natValue (F.y + ofInt 1) = P.natValue F.y + 1 by simp [natValue]; omega,
          show P.natValue (F.z - ofInt 1) = P.natValue F.z - 1 by simp [natValue],
          show P.natValue (F.x + F.z) = P.natValue F.x + P.natValue F.z by simp [natValue]; omega,
          show P.natValue (F.x + F.z - ofInt 1) = P.natValue F.x + P.natValue F.z - 1 by
            simp [natValue]; omega, ← hb']
        push_cast
        match_scalars <;> ring
      · intro hf
        simp [combination_pairTerms, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · exact ⟨[], by simp [HasShape], fun P w hw => absurd (hw T (by simp)) (none P (w + 4))⟩

/-- The terms of a crossing of a returning strand that raised the colour behind the bundle `F`. -/
def backRise (p : AffineForm ι) (F : ForkLabel ι) : List (PathTerm ι) :=
  let b := F.y + F.z
  pairTerms ⟨1, -b, [F.z + ofInt 1], [b + ofInt 1]⟩ ⟨1, b + ofInt 2, [F.y], [b + ofInt 1]⟩
      ⟨p, 0, ofInt 1⟩ ⟨F.x + ofInt 1, F.y, F.z⟩ ++
    guarded F.y (pairTerms
      ⟨1, -b, [F.y, F.x + F.y + F.z + ofInt 2], [p + ofInt 1, b + ofInt 1]⟩
      ⟨-1, b + ofInt 2, [F.y, F.x + ofInt 1], [p + ofInt 1, b + ofInt 1]⟩
      ⟨p - ofInt 1, ofInt 1, 0⟩ ⟨F.x, F.y - ofInt 1, F.z + ofInt 1⟩)

/-- The terms of a crossing of a returning strand that lowered the colour to `t` behind the bundle
`F`. -/
def backFall (p : AffineForm ι) (F : ForkLabel ι) (t : AffineForm ι) : List (PathTerm ι) :=
  let b := F.y + F.z
  let s := F.x + F.y + F.z + ofInt 1
  guarded F.z (pairTerms ⟨1, -b, [F.x, F.z], [t + ofInt 1, b + ofInt 1]⟩
      ⟨-1, b + ofInt 2, [F.z, s], [t + ofInt 1, b + ofInt 1]⟩
      ⟨p, 0, ofInt 1⟩ ⟨F.x, F.y + ofInt 1, F.z - ofInt 1⟩) ++
    guarded F.x (pairTerms
      ⟨1, -b, [F.x, F.y + ofInt 1, s], [t + ofInt 1, p + ofInt 1, b + ofInt 1]⟩
      ⟨1, b + ofInt 2, [F.x, F.z, s], [t + ofInt 1, p + ofInt 1, b + ofInt 1]⟩
      ⟨p - ofInt 1, ofInt 1, 0⟩ ⟨F.x - ofInt 1, F.y, F.z⟩)

/-- A returning strand crosses the bundle before it. -/
theorem expands_strandBack (a u : ι → ℤ) {b : AffineForm ι} (hb : IsPositive b) :
    Expands 6 a [(b, u), (ofInt 1, u)] [(ofInt 1, a), (b, u)]
      fun P => P.S.strandBack P.A⁻¹ 0 (P.natValue b) := by
  intro p hpa st hst hl
  obtain ⟨F, l₁, rfl, hF₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain ⟨T, l₂, rfl, hT₀, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain ⟨hF, hT, -⟩ := hst
  simp only [slot, Prod.mk.injEq] at hT₀ hF₀
  obtain ⟨hT₁, -⟩ := hT₀
  obtain ⟨hF₁, hF₂⟩ := hF₀
  rcases strand_cases T hT₁ with ⟨ty, tz⟩ | ⟨ty, tz⟩ | none
  · rw [ty, add_zero] at hT
    have he : pathEnd p [F, T] = F.x + F.z + ofInt 1 := by simp [pathEnd, hT, tz]
    refine ⟨backRise p F, .append ?_ (hasShape_guarded ?_), fun P w hw => ?_⟩
    iterate 2
      · refine hasShape_pairTerms he ?_ ?_ ?_ ?_ ?_
        · dsimp only; abel
        · dsimp only; rw [← hF]; abel
        · dsimp only; abel
        · simp [slot, hpa, ofInt]
        · simp [slot, ← hF₁, ← hF₂, ofInt, sub_add_eq_add_sub, ← add_assoc]
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hpI : P.IsAbove (w + 6) p := hF ▸ hx.add hy
    have e₀ := hpI.natValue_cast
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    refine ⟨?_, ?_⟩
    · refine .append ?_ (isRegular_guarded fun hne => ?_)
      all_goals
        refine isRegular_pairTerms (isRegularAt_iff.2 ?_) (isRegularAt_iff.2 ?_) ⟨?_, ?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (try dsimp only)
        first
        | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            map_add, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃, and_true]; omega)
        | (simp only [map_add, map_sub, map_zero, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃]; omega)
        | exact (hy.mono (by omega)).sub_one hne
        | exact (hx.mono (by omega)).add_one
        | exact (hz.mono (by omega)).add_one
        | exact hx.mono (by omega)
        | exact hy.mono (by omega)
        | exact hz.mono (by omega)
        | exact hpI.mono (by omega)
        | exact isAbove_ofInt w le_rfl
        | exact isAbove_ofInt w zero_le_one
        | (rw [← hF, add_sub_assoc]; exact (hx.mono (by omega)).add
            ((hy.mono (by omega)).sub_one hne))
    · have h := P.S.strandBack_mul_fork_rise P.hδ P.hq rfl (A := P.A) hp' hb' (by omega) (by omega)
      simp only [pathElement, forkElement, ty, tz, hT, mul_one, natValue_ofInt,
        Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue],
        show P.natValue (F.x + F.z) = P.natValue F.x + P.natValue F.z by simp [natValue]; omega]
      rw [h, backRise, combination_append, combination_guarded,
        combination_pairTerms, combination_pairTerms]
      · simp only [forkElement, natValue_ofInt, Int.toNat_one, QuantumTerm.eval,
          QuantumTerm.qProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          map_add, map_neg, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃,
          show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
        rw [show P.natValue (F.x + ofInt 1) = P.natValue F.x + 1 by simp [natValue]; omega,
          show P.natValue (F.y - ofInt 1) = P.natValue F.y - 1 by simp [natValue],
          show P.natValue (F.z + ofInt 1) = P.natValue F.z + 1 by simp [natValue]; omega,
          show P.natValue (p - ofInt 1) = P.natValue p - 1 by simp [natValue], ← hb']
        push_cast
        match_scalars <;> ring
      · intro hf
        simp [combination_pairTerms, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · rw [ty] at hT
    have he : pathEnd p [F, T] = T.x := by simp [pathEnd, tz]
    refine ⟨backFall p F T.x, .append (hasShape_guarded ?_) (hasShape_guarded ?_), fun P w hw => ?_⟩
    iterate 2
      · refine hasShape_pairTerms he ?_ ?_ ?_ ?_ ?_
        · dsimp only; abel
        · dsimp only; rw [← hF]; abel
        · exact add_right_cancel (b := ofInt 1) (by rw [hT]; dsimp only; abel)
        · simp [slot, hpa, ofInt]
        · simp [slot, ← hF₁, ← hF₂, ofInt, add_sub_assoc, sub_add_eq_add_sub]
    obtain ⟨hp', hb', e₁, e₂, e₃, hs⟩ := (hw F (by simp)).values hF hF₁
    obtain ⟨hx, hy, hz, -⟩ := hw F (by simp)
    have hiT := (hw T (by simp)).1
    have hpI : P.IsAbove (w + 6) p := hF ▸ hx.add hy
    have e₀ := hpI.natValue_cast
    have e₄ := hiT.natValue_cast
    have ht : P.natValue F.x + P.natValue F.z = P.natValue T.x + 1 := by
      have := congrArg (AffineForm.eval P.σ) hT
      simp only [map_add, eval_ofInt, ← e₁, ← e₃, ← e₄] at this; omega
    have hb1 : 1 ≤ P.natValue b := IsInside.one_le_slot (w := w + 5) (hw F (by simp)) hF₁ hb
    refine ⟨?_, ?_⟩
    · refine .append (isRegular_guarded fun hne => ?_) (isRegular_guarded fun hne => ?_)
      all_goals
        refine isRegular_pairTerms (isRegularAt_iff.2 ?_) (isRegularAt_iff.2 ?_) ⟨?_, ?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_⟩
      all_goals
        (try dsimp only)
        first
        | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            map_add, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃, ← e₄, and_true]; omega)
        | (simp only [map_add, map_sub, map_zero, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃]; omega)
        | exact (hx.mono (by omega)).sub_one hne
        | exact (hz.mono (by omega)).sub_one hne
        | exact (hy.mono (by omega)).add_one
        | exact hx.mono (by omega)
        | exact hy.mono (by omega)
        | exact hz.mono (by omega)
        | exact hpI.mono (by omega)
        | exact isAbove_ofInt w le_rfl
        | exact isAbove_ofInt w zero_le_one
        | (rw [← hF, add_sub_right_comm]; exact ((hx.mono (by omega)).sub_one hne).add
            (hy.mono (by omega)))
    · have h := P.S.strandBack_mul_fork_fall P.hδ P.hq rfl (A := P.A) hp' hb' ht (by omega)
          (by omega)
      simp only [pathElement, forkElement, ty, tz, mul_one, natValue_ofInt,
        Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
      rw [h, backFall, combination_append, combination_guarded, combination_guarded,
        combination_pairTerms, combination_pairTerms]
      · simp only [forkElement, natValue_ofInt, Int.toNat_one, QuantumTerm.eval,
          QuantumTerm.qProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          map_add, map_neg, eval_ofInt, ← e₀, ← e₁, ← e₂, ← e₃, ← e₄,
          show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
        rw [show P.natValue (F.y + ofInt 1) = P.natValue F.y + 1 by simp [natValue]; omega,
          show P.natValue (F.z - ofInt 1) = P.natValue F.z - 1 by simp [natValue],
          show P.natValue (F.x - ofInt 1) = P.natValue F.x - 1 by simp [natValue],
          show P.natValue (p - ofInt 1) = P.natValue p - 1 by simp [natValue], ← hb']
        push_cast
        match_scalars <;> ring
      all_goals
        intro hf
        simp [combination_pairTerms, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]
  · exact ⟨[], by simp [HasShape], fun P w hw => absurd (hw T (by simp)) (none P (w + 4))⟩

end Canon.StrandPoint

end
