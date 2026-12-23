import Canon.Lemmas.RAM.WordProgram.Tables

/-!
# The cascade, the reading of the word and the whole word problem program

Specifications of the upper pieces of the program of `Canon.Lemmas.RAM.WordProgram`, against
the functions of `Canon.Lemmas.Braid.WordAlgorithm`: the cascade of a simple braid through the
factors, the loop that reads the word from the right, and the whole program. They are stated
for any bound `S` on the running time of the sort of the pairs of keys (`SortsWithin`), so that
they do not depend on how the sort is verified.

## Main results

* `RAM.WordProgram.cascade_spec`: the statement `cascade` computes
  `Braid.WordAlgorithm.cascade` on the array of factors.
* `RAM.WordProgram.readWord_spec`: the statement `readWord` computes the state
  `Braid.WordAlgorithm.run n w`.
* `RAM.WordProgram.main_spec`: the program leaves `1` or `0` according to
  `Braid.WordAlgorithm.accepts n w`, within `L * (L * (S + 24 * n + 14) + 21 * n + 46) + 7`
  instructions for a word of length `L`.
-/

namespace RAM

variable {B : ℕ} {cap : ℕ → ℕ}

/-- The rule for an arithmetic assignment followed by a statement. -/
theorem Runs.op_seq {x : ℕ} {o : Op} {a b : Atom} {c : Stmt} {s : Store} {T : ℕ}
    {Q : Store → Prop} (hdef : o.defined (a.eval s) (b.eval s) = true)
    (hB : (o.eval (a.eval s) (b.eval s)).natAbs ≤ B)
    (h : ∀ s₁, s₁ = s.setVar x (o.eval (a.eval s) (b.eval s)) → Runs B cap c s₁ T Q) :
    Runs B cap (Stmt.seq (Stmt.op x o a b) c) s (1 + T) Q := by
  obtain ⟨s', t, h1, h2, h3⟩ := h _ rfl
  exact ⟨s', 1 + t, Run.seq (Run.op hdef hB) h1, by omega, h3⟩

/-- The rule for a read of an array followed by a statement. -/
theorem Runs.load_seq {x r : ℕ} {i : Atom} {c : Stmt} {s : Store} {T : ℕ} {Q : Store → Prop}
    {j : ℕ} (hj : i.eval s = (j : ℤ)) (hcap : j < cap r)
    (h : ∀ s₁, s₁ = s.setVar x (s.arr r j) → Runs B cap c s₁ T Q) :
    Runs B cap (Stmt.seq (Stmt.load x r i) c) s (2 + T) Q := by
  obtain ⟨s', t, h1, h2, h3⟩ := h _ rfl
  exact ⟨s', 2 + t, Run.seq (Run.load hj hcap) h1, by omega, h3⟩

end RAM

namespace RAM.WordProgram

open RAM Braid.WordAlgorithm Garside.WeakMeet

variable {n L B S : ℕ} {cap : ℕ → ℕ}

/-- The statement `sortKeys` sorts, for `n` strands and within `S` instructions: from `n` in
the variable `0` and a list of `n` pairs of keys, bounded by `B`, with its first components in
the array `2` and its second components in the array `3`, it leaves the two columns of the sort
of `Garside.WeakMeet` of the list in these arrays, and changes nothing but its working
variables and the arrays `2` to `7`. -/
def SortsWithin (B : ℕ) (cap : ℕ → ℕ) (n S : ℕ) : Prop :=
  ∀ (s : Store) (zs : List (ℤ × ℤ)), zs.length = n → s.var 0 = n →
    Holds s 2 0 (zs.map Prod.fst) → Holds s 3 0 (zs.map Prod.snd) →
    (∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) →
    Runs B cap sortKeys s S fun s' =>
      Holds s' 2 0 ((sort Prod.fst Prod.snd zs).map Prod.fst) ∧
      Holds s' 3 0 ((sort Prod.fst Prod.snd zs).map Prod.snd) ∧
      Frame [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7] s s'

/-- A frame can be enlarged. -/
theorem Frame.mono_subset {vs vs' rs rs' : List ℕ} {s s' : Store} (h : Frame vs rs s s')
    (hv : vs ⊆ vs') (hr : rs ⊆ rs') : Frame vs' rs' s s' :=
  h.mono (fun _ h' => hv h') (fun _ h' => hr h')

/-- The places of the factor `q` lie before the factor `i` when `q < i`. -/
theorem mul_add_lt_mul {q i n t : ℕ} (hq : q < i) (ht : t < n) : q * n + t < i * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at h
  omega

/-- A list of factors with one more factor at its end is held as soon as the list is held and
the new factor is held at its place. -/
theorem holdsFactors_append_singleton {s : Store} {fs : List (List ℤ)} {y : List ℤ}
    (h : HoldsFactors s n fs) (hy : Holds s 1 (fs.length * n) y) :
    HoldsFactors s n (fs ++ [y]) := by
  intro q hq
  by_cases hq' : q < fs.length
  · rw [List.getElem_append_left hq']
    exact h q hq'
  · have hq2 : q = fs.length := by
      rw [List.length_append, List.length_singleton] at hq
      omega
    subst hq2
    simpa using hy

/-- One round of the cascade: the simple braid with the table `xi` in the array `2` is pushed
through the factor `b` at the place `i * n`, which is replaced by the first component of the
pair step, while the second component becomes the table in the array `2`. -/
theorem cascadeRound_spec (hfit : Fits n L cap) (hsort : SortsWithin B cap n S) {s : Store}
    {xi b : List ℤ} {i : ℕ} (hs0 : s.var 0 = n) (h8 : s.var 8 = i) (hiL : i < L)
    (hxi : Holds s 2 0 xi)
    (hxt : IsTable n xi) (hb : Holds s 1 (i * n) b) (hbt : IsTable n b)
    (hB : 2 * n + L * n + L + 2 ≤ B) :
    Runs B cap (Stmt.block [Stmt.op 9 Op.mul (Atom.var 8) (Atom.var 0), invFactor, sortKeys,
        storeFactor, invCarry, Stmt.op 8 Op.add (Atom.var 8) (Atom.const 1)]) s
      (S + 23 * n + 8) fun s' =>
      Holds s' 1 (i * n) (pairStep xi b).1 ∧ Holds s' 2 0 (pairStep xi b).2 ∧
      (∀ j, (j < i * n ∨ i * n + n ≤ j) → s'.arr 1 j = s.arr 1 j) ∧ s'.var 8 = i + 1 ∧
      Frame [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
        [1, 2, 3, 4, 5, 6, 7] s s' := by
  have hin : i * n + n ≤ L * n := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hiL)
    rwa [Nat.succ_mul] at h
  have hxlen := hxt.length_eq
  have hit := hbt.invTable
  have hilen := hit.length_eq
  have e1 : (pairStep xi b).1 =
      (sort Prod.fst Prod.snd (xi.zip (invTable b))).map Prod.fst := rfl
  have e2 : (pairStep xi b).2 =
      invTable ((sort Prod.fst Prod.snd (xi.zip (invTable b))).map Prod.snd) := rfl
  have hps := hxt.pairStep hbt
  rw [e1] at hps
  generalize hzs : xi.zip (invTable b) = zs at e1 e2 hps
  have hzlen : zs.length = n := by rw [← hzs, List.length_zip, hxlen, hilen, min_self]
  have hz1 : zs.map Prod.fst = xi := by
    rw [← hzs]
    exact List.map_fst_zip (by rw [hxlen, hilen])
  have hz2 : zs.map Prod.snd = invTable b := by
    rw [← hzs]
    exact List.map_snd_zip (by rw [hxlen, hilen])
  have hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B := by
    intro z hz
    rw [← hzs] at hz
    obtain ⟨h1, h2⟩ := List.of_mem_zip hz
    exact ⟨hxt.natAbs_le (by omega) _ h1, hit.natAbs_le (by omega) _ h2⟩
  have hyt : IsTable n ((sort Prod.fst Prod.snd zs).map Prod.snd) :=
    hit.of_perm (by rw [← hz2]; exact (sort_perm zs).map _)
  have hslen : ((sort Prod.fst Prod.snd zs).map Prod.fst).length = n := by
    rw [List.length_map, (sort_perm zs).length_eq, hzlen]
  simp only [Stmt.block]
  refine Runs.weaken (T := 1 + ((8 * n + 2) + (S +
    ((8 * n + 2) + ((7 * n + 2) + (1 + 0)))))) ?_ (by omega) (fun _ h => h)
  have e9 : Op.eval Op.mul (Atom.eval s (Atom.var 8)) (Atom.eval s (Atom.var 0)) =
      ((i * n : ℕ) : ℤ) := by
    simp [Op.eval, Atom.eval, h8, hs0]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e9, Int.natAbs_natCast]
    omega
  intro s₁ hs₁
  rw [e9] at hs₁
  have h0₁ : s₁.var 0 = n := by rw [hs₁, Store.setVar_var_ne _ _ (by decide), hs0]
  have h8₁ : s₁.var 8 = i := by rw [hs₁, Store.setVar_var_ne _ _ (by decide), h8]
  have h9₁ : s₁.var 9 = (i * n : ℕ) := by rw [hs₁, Store.setVar_var_same]
  have ha₁ : s₁.arr = s.arr := by rw [hs₁, Store.setVar_arr]
  have hf₁ : Frame [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
      [1, 2, 3, 4, 5, 6, 7] s s₁ := by
    rw [hs₁]
    exact (Frame.refl _ _ s).setVar (by decide) _
  refine Runs.seq (invFactor_spec hfit h0₁ h9₁ (hb.congr fun j _ => by rw [ha₁]) hbt hin
    (by omega)) ?_
  rintro s₂ ⟨h3₂, hfr₂⟩
  have h0₂ : s₂.var 0 = n := by rw [hfr₂.1 0 (by decide), h0₁]
  have h8₂ : s₂.var 8 = i := by rw [hfr₂.1 8 (by decide), h8₁]
  have h9₂ : s₂.var 9 = (i * n : ℕ) := by rw [hfr₂.1 9 (by decide), h9₁]
  have ha1₂ : s₂.arr 1 = s.arr 1 := by rw [hfr₂.2 1 (by decide), ha₁]
  have ha2₂ : s₂.arr 2 = s.arr 2 := by rw [hfr₂.2 2 (by decide), ha₁]
  have hf₂ := hf₁.trans (hfr₂.mono_subset (by decide) (by decide))
  refine Runs.seq (hsort s₂ zs hzlen h0₂ (by
    rw [hz1]
    exact hxi.congr fun j _ => by rw [ha2₂]) (by rw [hz2]; exact h3₂) hzB) ?_
  rintro s₃ ⟨h2₃, h3₃, hfr₃⟩
  have h0₃ : s₃.var 0 = n := by rw [hfr₃.1 0 (by decide), h0₂]
  have h8₃ : s₃.var 8 = i := by rw [hfr₃.1 8 (by decide), h8₂]
  have h9₃ : s₃.var 9 = (i * n : ℕ) := by rw [hfr₃.1 9 (by decide), h9₂]
  have ha1₃ : s₃.arr 1 = s.arr 1 := by rw [hfr₃.2 1 (by decide), ha1₂]
  have hf₃ := hf₂.trans (hfr₃.mono_subset (by decide) (by decide))
  refine Runs.seq (storeFactor_spec hfit h0₃ h9₃ h2₃ hslen hin (by omega)
    (hps.1.natAbs_le (by omega))) ?_
  rintro s₄ ⟨h1₄, hout₄, hfr₄⟩
  have h0₄ : s₄.var 0 = n := by rw [hfr₄.1 0 (by decide), h0₃]
  have h8₄ : s₄.var 8 = i := by rw [hfr₄.1 8 (by decide), h8₃]
  have ha3₄ : s₄.arr 3 = s₃.arr 3 := hfr₄.2 3 (by decide)
  have hf₄ := hf₃.trans (hfr₄.mono_subset (by decide) (by decide))
  refine Runs.seq (invCarry_spec hfit h0₄ (h3₃.congr fun j _ => by rw [ha3₄]) hyt
    (by omega)) ?_
  rintro s₅ ⟨h2₅, hfr₅⟩
  have h8₅ : s₅.var 8 = i := by rw [hfr₅.1 8 (by decide), h8₄]
  have ha1₅ : s₅.arr 1 = s₄.arr 1 := hfr₅.2 1 (by decide)
  have hf₅ := hf₄.trans (hfr₅.mono_subset (by decide) (by decide))
  have e8 : Op.eval Op.add (Atom.eval s₅ (Atom.var 8)) (Atom.eval s₅ (Atom.const 1)) =
      ((i + 1 : ℕ) : ℤ) := by
    simp [Op.eval, Atom.eval, h8₅]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e8, Int.natAbs_natCast]
    omega
  intro s₆ hs₆
  rw [e8] at hs₆
  have ha₆ : s₆.arr = s₅.arr := by rw [hs₆, Store.setVar_arr]
  refine Runs.skip ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact h1₄.congr fun j _ => by rw [ha₆, ha1₅]
  · rw [e2]
    exact h2₅.congr fun j _ => by rw [ha₆]
  · intro j hj
    rw [ha₆, ha1₅, hout₄ j hj, ha1₃]
  · rw [hs₆, Store.setVar_var_same, Nat.cast_add, Nat.cast_one]
  · rw [hs₆]
    exact hf₅.setVar (by decide) _

/-- `cascade` pushes the simple braid with the table `x` in the array `2` through the `k`
factors `fs` held in the array `1`: afterwards the array `1` holds the `k + 1` factors
`Braid.WordAlgorithm.cascade x fs`, and the variable `5` holds their number. -/
theorem cascade_spec (hfit : Fits n L cap) (hsort : SortsWithin B cap n S) {s : Store}
    {x : List ℤ} {fs : List (List ℤ)} {k : ℕ} (hs0 : s.var 0 = n) (hk : s.var 5 = k)
    (hfs : HoldsFactors s n fs)
    (hlen : fs.length = k) (hkL : k < L) (hx : Holds s 2 0 x) (hxt : IsTable n x)
    (hft : ∀ b ∈ fs, IsTable n b) (hB : 2 * n + L * n + L + 2 ≤ B) :
    Runs B cap cascade s ((k + 1) * (S + 24 * n + 14)) fun s' =>
      HoldsFactors s' n (Braid.WordAlgorithm.cascade x fs) ∧ s'.var 5 = k + 1 ∧
      Frame [5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
        [1, 2, 3, 4, 5, 6, 7] s s' := by
  have hkn : k * n + n ≤ L * n := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hkL)
    rwa [Nat.succ_mul] at h
  unfold cascade
  simp only [Stmt.block, Stmt.set]
  refine Runs.weaken (T := 1 + ((k * ((S + 23 * n + 8) + 2) + 1) +
    (1 + ((8 * n + 2) + (1 + 0))))) ?_ ?_ (fun _ h => h)
  swap
  · have h := Nat.mul_le_mul_left k (show S + 23 * n + 8 + 2 ≤ S + 24 * n + 14 by omega)
    rw [Nat.succ_mul k]
    omega
  refine Runs.op_seq rfl (by simp [Op.eval, Atom.eval]) ?_
  intro s₁ hs₁
  have e0 : Op.eval Op.add (Atom.eval s (Atom.const 0)) (Atom.eval s (Atom.const 0)) = 0 := by
    simp [Op.eval, Atom.eval]
  rw [e0] at hs₁
  have ha₁ : s₁.arr = s.arr := by rw [hs₁, Store.setVar_arr]
  refine Runs.seq (Q := fun s' => ∃ outs xi, outs.length = k ∧ (∀ t ∈ outs, t.length = n) ∧
      IsTable n xi ∧
      Braid.WordAlgorithm.cascade x fs = outs ++ Braid.WordAlgorithm.cascade xi (fs.drop k) ∧
      HoldsFactors s' n outs ∧ (∀ q (hq : q < fs.length), k ≤ q → Holds s' 1 (q * n) fs[q]) ∧
      Holds s' 2 0 xi ∧ s'.var 8 = k ∧
      Frame [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
        [1, 2, 3, 4, 5, 6, 7] s s') ?_ ?_
  · refine Runs.loop (fun i s' => ∃ outs xi, outs.length = i ∧ (∀ t ∈ outs, t.length = n) ∧
      IsTable n xi ∧
      Braid.WordAlgorithm.cascade x fs = outs ++ Braid.WordAlgorithm.cascade xi (fs.drop i) ∧
      HoldsFactors s' n outs ∧ (∀ q (hq : q < fs.length), i ≤ q → Holds s' 1 (q * n) fs[q]) ∧
      Holds s' 2 0 xi ∧ s'.var 8 = i ∧
      Frame [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
        [1, 2, 3, 4, 5, 6, 7] s s') k (S + 23 * n + 8) ?_ ?_ ?_
    · rintro i hi s' ⟨outs, xi, holen, hol, hxit, hc, hA, hR, hxi, h8, hfr⟩
      have h0' : s'.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
      have h5' : s'.var 5 = k := by rw [hfr.1 5 (by decide), hk]
      have hi' : i < fs.length := by omega
      have hbt := hft fs[i] (List.getElem_mem hi')
      refine ⟨by simp [Cmp.eval, Atom.eval, h8, h5', hi], ?_⟩
      refine (cascadeRound_spec hfit hsort h0' h8 (by omega) hxi hxit (hR i hi' le_rfl) hbt
        hB).weaken le_rfl ?_
      rintro s'' ⟨h1, h2, hout, h8', hfr'⟩
      have hps := hxit.pairStep hbt
      refine ⟨outs ++ [(pairStep xi fs[i]).1], (pairStep xi fs[i]).2, by simp [holen], ?_,
        hps.2, ?_, ?_, ?_, h2, h8', hfr.trans hfr'⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hol t ht
        · rw [List.mem_singleton] at ht
          rw [ht]
          exact hps.1.length_eq
      · rw [hc, List.drop_eq_getElem_cons hi', Braid.WordAlgorithm.cascade, List.append_assoc,
          List.singleton_append]
      · refine holdsFactors_append_singleton (fun q hq => (hA q hq).congr fun t ht => ?_) ?_
        · have hlt : t < n := by
            rw [hol _ (List.getElem_mem hq)] at ht
            exact ht
          exact hout _ (Or.inl (mul_add_lt_mul (by omega) hlt))
        · rw [holen]
          exact h1
      · intro q hq hiq
        refine (hR q hq (by omega)).congr fun t _ => hout _ (Or.inr ?_)
        have h := Nat.mul_le_mul_right n hiq
        rw [Nat.succ_mul] at h
        omega
    · rintro s' ⟨outs, xi, -, -, -, -, -, -, -, h8, hfr⟩
      have h5' : s'.var 5 = k := by rw [hfr.1 5 (by decide), hk]
      simp [Cmp.eval, Atom.eval, h8, h5']
    · refine ⟨[], x, rfl, by simp, hxt, by simp, fun q hq => absurd hq (by simp), ?_, ?_, ?_, ?_⟩
      · intro q hq _
        exact (hfs q hq).congr fun t _ => by rw [ha₁]
      · exact hx.congr fun t _ => by rw [ha₁]
      · rw [hs₁, Store.setVar_var_same]
        rfl
      · rw [hs₁]
        exact (Frame.refl _ _ s).setVar (by decide) _
  rintro s₂ ⟨outs, xk, holen, hol, hxkt, hc, hA, -, hxk, h8, hfr⟩
  have h0₂ : s₂.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
  have h5₂ : s₂.var 5 = k := by rw [hfr.1 5 (by decide), hk]
  have e9 : Op.eval Op.mul (Atom.eval s₂ (Atom.var 5)) (Atom.eval s₂ (Atom.var 0)) =
      ((k * n : ℕ) : ℤ) := by
    simp [Op.eval, Atom.eval, h5₂, h0₂]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e9, Int.natAbs_natCast]
    omega
  intro s₃ hs₃
  rw [e9] at hs₃
  have h0₃ : s₃.var 0 = n := by rw [hs₃, Store.setVar_var_ne _ _ (by decide), h0₂]
  have h5₃ : s₃.var 5 = k := by rw [hs₃, Store.setVar_var_ne _ _ (by decide), h5₂]
  have h9₃ : s₃.var 9 = (k * n : ℕ) := by rw [hs₃, Store.setVar_var_same]
  have ha₃ : s₃.arr = s₂.arr := by rw [hs₃, Store.setVar_arr]
  have hf₃ : Frame [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
      [1, 2, 3, 4, 5, 6, 7] s s₃ := by
    rw [hs₃]
    exact hfr.setVar (by decide) _
  refine Runs.seq (storeFactor_spec hfit h0₃ h9₃ (hxk.congr fun t _ => by rw [ha₃])
    hxkt.length_eq hkn (by omega) (hxkt.natAbs_le (by omega))) ?_
  rintro s₄ ⟨h1₄, hout₄, hfr₄⟩
  have h5₄ : s₄.var 5 = k := by rw [hfr₄.1 5 (by decide), h5₃]
  have hf₄ := hf₃.trans (hfr₄.mono_subset (by decide) (by decide))
  have e5 : Op.eval Op.add (Atom.eval s₄ (Atom.var 5)) (Atom.eval s₄ (Atom.const 1)) =
      ((k + 1 : ℕ) : ℤ) := by
    simp [Op.eval, Atom.eval, h5₄]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e5, Int.natAbs_natCast]
    omega
  intro s₅ hs₅
  rw [e5] at hs₅
  have ha₅ : s₅.arr = s₄.arr := by rw [hs₅, Store.setVar_arr]
  refine Runs.skip ⟨?_, ?_, ?_⟩
  · have hnil : fs.drop k = [] := by rw [← hlen, List.drop_length]
    rw [hc, hnil, Braid.WordAlgorithm.cascade]
    refine holdsFactors_append_singleton (fun q hq => (hA q hq).congr fun t ht => ?_) ?_
    · have hlt : t < n := by
        rw [hol _ (List.getElem_mem hq)] at ht
        exact ht
      rw [ha₅, hout₄ _ (Or.inl (mul_add_lt_mul (by omega) hlt)), ha₃]
    · rw [holen]
      exact h1₄.congr fun t _ => by rw [ha₅]
  · rw [hs₅, Store.setVar_var_same, Nat.cast_add, Nat.cast_one]
  · rw [hs₅]
    exact (hf₄.mono_subset (by decide) (by decide)).setVar (by decide) _

/-- One round of the reading of the word: the letter at the place `p` is pushed through the
factors of the letters after it. -/
theorem readRound_spec (hfit : Fits n L cap) (hsort : SortsWithin B cap n S) {s : Store}
    {w : List ℤ} {p : ℕ} (hs0 : s.var 0 = n) (hw : Holds s 0 0 w) (hlen : w.length = L)
    (hlet : ∀ c ∈ w, c ≠ 0 ∧ |c| < n) (hB : 2 * n + L * n + L + 2 ≤ B) (hp : p < L)
    (h3 : s.var 3 = ((p + 1 : ℕ) : ℤ)) (h4 : s.var 4 = ((run n (w.drop (p + 1))).1 : ℤ))
    (h5 : s.var 5 = ((L - (p + 1) : ℕ) : ℤ))
    (hfs : HoldsFactors s n (run n (w.drop (p + 1))).2) :
    Runs B cap (Stmt.block [Stmt.op 3 Op.sub (Atom.var 3) (Atom.const 1),
        Stmt.load 7 0 (Atom.var 3), decode, fillLetter, cascade]) s
      (L * (S + 24 * n + 14) + 8 * n + 35) fun s' =>
      s'.var 0 = n ∧ Holds s' 0 0 w ∧ s'.var 3 = (p : ℤ) ∧
      s'.var 4 = ((run n (w.drop p)).1 : ℤ) ∧ s'.var 5 = ((L - p : ℕ) : ℤ) ∧
      HoldsFactors s' n (run n (w.drop p)).2 := by
  have hpw : p < w.length := by omega
  obtain ⟨hc0, hcn⟩ := hlet w[p] (List.getElem_mem hpw)
  have hdrop : w.drop p = w[p] :: w.drop (p + 1) := List.drop_eq_getElem_cons hpw
  have hrun : run n (w.drop p) = Braid.WordAlgorithm.step n w[p] (run n (w.drop (p + 1))) := by
    rw [hdrop]
    rfl
  have hm : (run n (w.drop (p + 1))).1 ≤ L :=
    (fst_run_le n _).trans (by rw [List.length_drop]; omega)
  have hfl : (run n (w.drop (p + 1))).2.length = L - (p + 1) := by
    rw [length_snd_run, List.length_drop, hlen]
  have hft : ∀ t ∈ (run n (w.drop (p + 1))).2, IsTable n t :=
    isTable_of_mem_run fun c hc => hlet c (List.mem_of_mem_drop hc)
  have hwp : s.arr 0 p = w[p] := by
    have h := hw p hpw
    rwa [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpw,
      Option.getD_some] at h
  rw [hrun, step_eq]
  generalize run n (w.drop (p + 1)) = st at h4 hfs hm hfl hft
  generalize w[p] = c at hc0 hcn hwp
  have hc1 : 1 ≤ |c| := Int.one_le_abs hc0
  generalize hidx : (if st.1 % 2 = 0 then |c| - 1 else (n : ℤ) - 2 - (|c| - 1)) = idx
  have hidx0 : 0 ≤ idx := by
    rw [← hidx]
    split_ifs <;> omega
  have hidx1 : idx + 1 < n := by
    rw [← hidx]
    split_ifs <;> omega
  have hidxn : ((idx.toNat : ℕ) : ℤ) = idx := Int.toNat_of_nonneg hidx0
  simp only [Stmt.block]
  refine Runs.weaken (T := 1 + (2 + (20 + ((8 * n + 12) + ((L - (p + 1) + 1) *
    (S + 24 * n + 14) + 0))))) ?_ ?_ (fun _ h => h)
  swap
  · have h := Nat.mul_le_mul_right (S + 24 * n + 14)
      (show L - (p + 1) + 1 ≤ L by omega)
    omega
  have e3 : Op.eval Op.sub (Atom.eval s (Atom.var 3)) (Atom.eval s (Atom.const 1)) =
      (p : ℤ) := by
    simp [Op.eval, Atom.eval, h3]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e3, Int.natAbs_natCast]
    omega
  intro s₁ hs₁
  rw [e3] at hs₁
  have h3₁ : s₁.var 3 = p := by rw [hs₁, Store.setVar_var_same]
  have hv₁ : ∀ v, v ≠ 3 → s₁.var v = s.var v := fun v hv => by
    rw [hs₁, Store.setVar_var_ne _ _ hv]
  have ha₁ : s₁.arr = s.arr := by rw [hs₁, Store.setVar_arr]
  refine Runs.load_seq (j := p) (by simp [Atom.eval, h3₁]) (by have := hfit.letters; omega) ?_
  intro s₂ hs₂
  have h7₂ : s₂.var 7 = c := by rw [hs₂, Store.setVar_var_same, ha₁, hwp]
  have hv₂ : ∀ v, v ≠ 3 → v ≠ 7 → s₂.var v = s.var v := fun v hv hv' => by
    rw [hs₂, Store.setVar_var_ne _ _ hv', hv₁ v hv]
  have h3₂ : s₂.var 3 = p := by rw [hs₂, Store.setVar_var_ne _ _ (by decide), h3₁]
  have ha₂ : s₂.arr = s.arr := by rw [hs₂, Store.setVar_arr, ha₁]
  have h0₂ : s₂.var 0 = n := by rw [hv₂ 0 (by decide) (by decide), hs0]
  have h4₂ : s₂.var 4 = (st.1 : ℤ) := by rw [hv₂ 4 (by decide) (by decide), h4]
  refine Runs.seq (decode_spec h0₂ h4₂ h7₂ hc0 hcn (by omega)) ?_
  rintro s₃ ⟨h6₃, h26₃, h27₃, h4₃, hfr₃⟩
  rw [hidx] at h6₃
  have h0₃ : s₃.var 0 = n := by rw [hfr₃.1 0 (by decide), h0₂]
  have h3₃ : s₃.var 3 = p := by rw [hfr₃.1 3 (by decide), h3₂]
  have h5₃ : s₃.var 5 = ((L - (p + 1) : ℕ) : ℤ) := by
    rw [hfr₃.1 5 (by decide), hv₂ 5 (by decide) (by decide), h5]
  have ha₃ : s₃.arr = s.arr := by
    funext r
    rw [hfr₃.2 r (by simp), ha₂]
  refine Runs.seq (fillLetter_spec hfit (j := idx.toNat) (neg := !decide (0 < c)) h0₃
    (by rw [h6₃, hidxn]) (by omega) (by rw [h26₃]; cases decide (0 < c) <;> rfl)
    (by rw [h27₃]; cases decide (0 < c) <;> rfl) (by omega)) ?_
  rintro s₄ ⟨h2₄, hfr₄⟩
  rw [hidxn] at h2₄
  have h0₄ : s₄.var 0 = n := by rw [hfr₄.1 0 (by decide), h0₃]
  have h3₄ : s₄.var 3 = p := by rw [hfr₄.1 3 (by decide), h3₃]
  have h4₄ : s₄.var 4 = (if 0 < c then (st.1 : ℤ) else st.1 + 1) := by
    rw [hfr₄.1 4 (by decide), h4₃]
  have h5₄ : s₄.var 5 = ((L - (p + 1) : ℕ) : ℤ) := by rw [hfr₄.1 5 (by decide), h5₃]
  have ha0₄ : s₄.arr 0 = s.arr 0 := by rw [hfr₄.2 0 (by decide), ha₃]
  have ha1₄ : s₄.arr 1 = s.arr 1 := by rw [hfr₄.2 1 (by decide), ha₃]
  refine Runs.seq (cascade_spec hfit hsort h0₄ h5₄ (fun q hq => (hfs q hq).congr fun t _ => by
    rw [ha1₄]) hfl (by omega) h2₄ (isTable_letterTable hidx0 hidx1 _) hft hB) ?_
  rintro s₅ ⟨hF, h5₅, hfr₅⟩
  refine Runs.skip ⟨?_, ?_, ?_, ?_, ?_, hF⟩
  · rw [hfr₅.1 0 (by decide), h0₄]
  · exact hw.congr fun t _ => by rw [hfr₅.2 0 (by decide), ha0₄]
  · rw [hfr₅.1 3 (by decide), h3₄]
  · rw [hfr₅.1 4 (by decide), h4₄]
    split_ifs <;> simp
  · rw [h5₅]
    omega

/-- `readWord` reads the word `w` held in the array `0` from the right: afterwards the array
`1` holds the factors of the state `run n w` of the algorithm, the variable `4` its exponent,
and the variable `5` the number of factors, the length of the word. -/
theorem readWord_spec (hfit : Fits n L cap) (hsort : SortsWithin B cap n S) {s : Store}
    {w : List ℤ} (hs0 : s.var 0 = n) (hs1 : s.var 1 = L) (hw : Holds s 0 0 w) (hlen : w.length = L)
    (hlet : ∀ c ∈ w, c ≠ 0 ∧ |c| < n) (hB : 2 * n + L * n + L + 2 ≤ B) :
    Runs B cap readWord s
      (L * (L * (S + 24 * n + 14) + 8 * n + 40) + 4) fun s' =>
      HoldsFactors s' n (run n w).2 ∧ s'.var 4 = (run n w).1 ∧ s'.var 5 = L ∧ s'.var 0 = n := by
  unfold readWord
  simp only [Stmt.block, Stmt.set]
  refine Runs.weaken (T := 1 + (1 + (1 + ((L * ((L * (S + 24 * n + 14) + 8 * n + 35) + 2) + 1) +
    0)))) ?_ ?_ (fun _ h => h)
  swap
  · have h := Nat.mul_le_mul_left L (show L * (S + 24 * n + 14) + 8 * n + 35 + 2 ≤
      L * (S + 24 * n + 14) + 8 * n + 40 by omega)
    omega
  refine Runs.op_seq rfl (by simp [Op.eval, Atom.eval]) ?_
  intro s₁ hs₁
  have e0 : ∀ t : Store, Op.eval Op.add (Atom.eval t (Atom.const 0))
      (Atom.eval t (Atom.const 0)) = 0 := fun t => by simp [Op.eval, Atom.eval]
  rw [e0] at hs₁
  refine Runs.op_seq rfl (by simp [Op.eval, Atom.eval]) ?_
  intro s₂ hs₂
  rw [e0] at hs₂
  have h1₂ : s₂.var 1 = L := by
    rw [hs₂, Store.setVar_var_ne _ _ (by decide), hs₁, Store.setVar_var_ne _ _ (by decide), hs1]
  have e1 : Op.eval Op.add (Atom.eval s₂ (Atom.var 1)) (Atom.eval s₂ (Atom.const 0)) =
      (L : ℤ) := by
    simp [Op.eval, Atom.eval, h1₂]
  refine Runs.op_seq rfl ?_ ?_
  · rw [e1, Int.natAbs_natCast]
    omega
  intro s₃ hs₃
  rw [e1] at hs₃
  have ha₃ : s₃.arr = s.arr := by
    rw [hs₃, Store.setVar_arr, hs₂, Store.setVar_arr, hs₁, Store.setVar_arr]
  have hnil : w.drop L = [] := by rw [← hlen, List.drop_length]
  refine Runs.seq (Q := fun s' => s'.var 0 = n ∧ Holds s' 0 0 w ∧
      s'.var 3 = ((L - L : ℕ) : ℤ) ∧ s'.var 4 = ((run n (w.drop (L - L))).1 : ℤ) ∧
      s'.var 5 = ((L : ℕ) : ℤ) ∧ HoldsFactors s' n (run n (w.drop (L - L))).2) ?_ ?_
  · refine Runs.loop (fun i s' => s'.var 0 = n ∧ Holds s' 0 0 w ∧
      s'.var 3 = ((L - i : ℕ) : ℤ) ∧ s'.var 4 = ((run n (w.drop (L - i))).1 : ℤ) ∧
      s'.var 5 = ((i : ℕ) : ℤ) ∧ HoldsFactors s' n (run n (w.drop (L - i))).2) L
      (L * (S + 24 * n + 14) + 8 * n + 35) ?_ ?_ ?_
    · rintro i hi s' ⟨h0, hw', h3, h4, h5, hF⟩
      refine ⟨?_, ?_⟩
      · simp only [Cmp.eval, Atom.eval, h3, decide_eq_true_eq]
        omega
      have e : L - i = (L - (i + 1)) + 1 := by omega
      rw [e] at h3 h4 hF
      have h5' : s'.var 5 = ((L - (L - (i + 1) + 1) : ℕ) : ℤ) := by
        rw [h5]
        congr 1
        omega
      refine (readRound_spec hfit hsort h0 hw' hlen hlet hB (p := L - (i + 1)) (by omega) h3 h4 h5'
        hF).weaken le_rfl ?_
      rintro s'' ⟨h0', hw'', h3', h4', h5'', hF'⟩
      refine ⟨h0', hw'', h3', h4', ?_, hF'⟩
      rw [h5'']
      congr 1
      omega
    · rintro s' ⟨-, -, h3, -⟩
      simp [Cmp.eval, Atom.eval, h3]
    · rw [Nat.sub_zero, hnil]
      refine ⟨?_, hw.congr fun t _ => by rw [ha₃], ?_, ?_, ?_,
        fun q hq => absurd hq (by simp [run])⟩
      · rw [hs₃, Store.setVar_var_ne _ _ (by decide), hs₂, Store.setVar_var_ne _ _ (by decide),
          hs₁, Store.setVar_var_ne _ _ (by decide), hs0]
      · rw [hs₃, Store.setVar_var_same]
      · rw [hs₃, Store.setVar_var_ne _ _ (by decide), hs₂, Store.setVar_var_ne _ _ (by decide),
          hs₁, Store.setVar_var_same]
        rfl
      · rw [hs₃, Store.setVar_var_ne _ _ (by decide), hs₂, Store.setVar_var_same]
        rfl
  rintro s₄ ⟨h0, -, -, h4, h5, hF⟩
  rw [Nat.sub_self, List.drop_zero] at h4 hF
  exact Runs.skip ⟨hF, h4, h5, h0⟩

/-- **The program computes the answer of Thurston's algorithm.** From `n ≥ 2` in the variable
`0`, the length `L` of the word in the variable `1` and its letters in the array `0`, the
program `main` leaves in the variable `2` the number `1` if the algorithm accepts the word and
`0` otherwise, within a number of instructions bounded by a multiple of `L² · n · log n`. -/
theorem main_spec (hfit : Fits n L cap) (hsort : SortsWithin B cap n S) {s : Store}
    {w : List ℤ} (hs0 : s.var 0 = n) (hs1 : s.var 1 = L) (hw : Holds s 0 0 w) (hlen : w.length = L)
    (hlet : ∀ c ∈ w, c ≠ 0 ∧ |c| < n) (hB : 2 * n + L * n + L + 2 ≤ B) :
    Runs B cap main s
      (L * (L * (S + 24 * n + 14) + 21 * n + 46) + 7) fun s' =>
      s'.var 2 = if accepts n w = true then 1 else 0 := by
  unfold main
  refine Runs.weaken (T := (L * (L * (S + 24 * n + 14) + 8 * n + 40) + 4) +
    (L * (13 * n + 6) + 3)) ?_ ?_ (fun _ h => h)
  swap
  · generalize L * (S + 24 * n + 14) = X
    have h : L * (X + 8 * n + 40) + L * (13 * n + 6) = L * (X + 21 * n + 46) := by ring
    omega
  refine Runs.seq (readWord_spec hfit hsort hs0 hs1 hw hlen hlet hB) ?_
  rintro s₁ ⟨hF, h4, h5, h0⟩
  refine (checkFactors_spec hfit h0 h4 h5 hF (by rw [length_snd_run, hlen]) le_rfl
    (fun b hb => (isTable_of_mem_run hlet b hb).length_eq) hB).weaken le_rfl ?_
  intro s₂ h2
  rw [h2]
  rfl

end RAM.WordProgram
