/-
The graded pair of a frame.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Truncated
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FrameOps

/-!
# The graded pair of a frame

Every frame has a graded pair: the leading part of `x y` and the leading top coefficient in degree
zero.  Below the period the operator is nilpotent, as `y` is integral over `ℂ[[x]]`.

## Main results

* `SkeinStructure.PlaneCurve.IsFrame.exists_isFramePair`.
* `SkeinStructure.PlaneCurve.IsFramePair.isNilpotent`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ}
  {b : μ.cells → ChainWindow f l → ℂ}

/-- The entry of the top coefficient at `x ^ (n - 1)`. -/
def topEntry (hn : 0 < f.natDegree) : ChainWindow f l :=
  (⟨f.natDegree - 1, by
    have := Nat.le_mul_self f.natDegree
    simp only [chainBound, mul_assoc]
    omega⟩, ⟨f.natDegree - 1, by omega⟩)

/-- An entry of the top coefficient at `x ^ (n - 1)` is that entry. -/
theorem eq_topEntry (hn : 0 < f.natDegree) {q : ChainWindow f l}
    (h1 : (q.1 : ℕ) + 1 = f.natDegree) (h2 : (q.2 : ℕ) + 1 = f.natDegree) : q = topEntry hn :=
  Prod.ext (Fin.ext (by simp only [topEntry]; omega)) (Fin.ext (by simp only [topEntry]; omega))

/-- The product `x y` moves the members of a frame up by `J`. -/
theorem IsFrame.mulX_mulY_mem (hb : IsFrame f μ D J l b) (hf : f.Monic) {u : ℤ}
    {v : ChainWindow f l → ℂ} (hv : v ∈ frameSpan f μ D J l b u) :
    mulX (chainBound f.natDegree l) f.natDegree (mulY f (chainBound f.natDegree l) f.natDegree v) ∈
      frameSpan f μ D J l b (u + J) :=
  map_mulX_mulY_mem hf (fun p => (Nat.cast_add _ _).subst
    (motive := fun t : ℤ => _ ∈ frameSpan f μ D J l b t) (hb.map_mem p)) hv

/-- The low top coefficients of the members vanish. -/
theorem IsFrame.top_eq_zero_of_mem (hb : IsFrame f μ D J l b) {u : ℤ} {v : ChainWindow f l → ℂ}
    (hv : v ∈ frameSpan f μ D J l b u) {q : ChainWindow f l} (hq : (q.2 : ℕ) + 1 = f.natDegree)
    (hq' : (q.1 : ℕ) + 1 < f.natDegree + (if u ≤ 0 then 0 else 1)) : v q = 0 :=
  top_eq_zero_of_mem_chainSpan (fun p => Int.natCast_nonneg _)
    (fun p q h1 h2 => hb.top_eq_zero p q h1 (by simpa using h2)) hv hq hq'

/-- **Existence of the pair.** -/
theorem IsFrame.exists_isFramePair (hb : IsFrame f μ D J l b) (hD : 0 < D)
    (hn : 0 < f.natDegree) :
    ∃ a η, IsFramePair f μ D J l b a η := by
  classical
  have hA : ∀ p : μ.cells, ∃ c : μ.cells → ℂ,
      c ∈ gradePiece (frameDegree μ D J) (((cellResidue D J p.1 + J) % D : ℕ) : ZMod D) ∧
      mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree (b p)) -
        (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
          (Fintype.linearCombination ℂ b c) ∈
        frameSpan f μ D J l b ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ) := by
    intro p
    have h := hb.map_mem p
    rw [← Nat.div_add_mod' (cellResidue D J p.1 + J) D] at h
    obtain ⟨c, hc, hmem⟩ := exists_graded_sub_mem (fun p => cellResidue_bounds hD p) _
      (Nat.mod_lt _ hD) h
    refine ⟨c, (mem_gradePiece_natCast_iff hD (Nat.mod_lt _ hD)).2 fun p' hp' =>
      hc p' (by exact_mod_cast hp'), ?_⟩
    rwa [Nat.div_add_mod' (cellResidue D J p.1 + J) D] at hmem
  choose A hA hAmem using hA
  refine ⟨(Pi.basisFun ℂ μ.cells).constr ℂ A, Fintype.linearCombination ℂ
    fun p : μ.cells => if cellResidue D J p.1 = 0 then b p (topEntry hn) else 0, ?_, ?_, ?_⟩
  · rintro r _ ⟨w, hw, rfl⟩
    rw [pi_eq_sum_univ' w, map_sum]
    simp only [map_smul]
    refine sum_mem fun p _ => ?_
    rw [← Pi.basisFun_apply, Basis.constr_basis]
    rcases eq_or_ne (w p) 0 with h0 | h0
    · simp [h0]
    · have hp : frameDegree μ D J p = r := not_ne_iff.1 fun h => h0 (mem_gradePiece_iff.1 hw p h)
      rw [← hp, frameDegree_eq hD, ← Nat.cast_add, ← ZMod.natCast_mod (cellResidue D J p.1 + J) D]
      exact Submodule.smul_mem _ _ (hA p)
  · intro p
    rw [← Pi.basisFun_apply, Basis.constr_basis]
    exact hAmem p
  · intro p q h1 h2
    rw [Fintype.linearCombination_apply_single, one_smul, eq_topEntry hn h1 h2]

variable {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}

/-- The operator of a pair is the leading part of `x y` on every combination of one degree. -/
theorem IsFramePair.sub_mem_of_mem (hp : IsFramePair f μ D J l b a η) (hD : 0 < D) {v : ℕ}
    (hv : v < D) {w : μ.cells → ℂ} (hw : w ∈ gradePiece (frameDegree μ D J) (v : ZMod D)) :
    mulX (chainBound f.natDegree l) f.natDegree
        (mulY f (chainBound f.natDegree l) f.natDegree (Fintype.linearCombination ℂ b w)) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((v + J) / D))
        (Fintype.linearCombination ℂ b (a w)) ∈
      frameSpan f μ D J l b ((v + J + 1 : ℕ) : ℤ) := by
  classical
  suffices hs : ((mulX (chainBound f.natDegree l) f.natDegree) ∘ₗ
      (mulY f (chainBound f.natDegree l) f.natDegree) ∘ₗ Fintype.linearCombination ℂ b -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((v + J) / D)) ∘ₗ
        Fintype.linearCombination ℂ b ∘ₗ a) w ∈ frameSpan f μ D J l b ((v + J + 1 : ℕ) : ℤ) from hs
  rw [pi_eq_sum_univ' w, map_sum]
  simp only [map_smul]
  refine sum_mem fun p _ => ?_
  rcases eq_or_ne (w p) 0 with h0 | h0
  · simp [h0]
  · refine Submodule.smul_mem _ _ ?_
    have hres : cellResidue D J p.1 = v :=
      not_ne_iff.1 fun h => h0 ((mem_gradePiece_natCast_iff hD hv).1 hw p h)
    simpa [Fintype.linearCombination_apply_single, hres] using hp.sub_mem p

/-- The covector of a pair is the top coefficient on the combinations of degree zero. -/
theorem IsFramePair.covector_of_mem (hp : IsFramePair f μ D J l b a η) (hD : 0 < D)
    (hn : 0 < f.natDegree) {v : ℕ} (hv : v < D) {w : μ.cells → ℂ}
    (hw : w ∈ gradePiece (frameDegree μ D J) (v : ZMod D)) :
    η w = if v = 0 then Fintype.linearCombination ℂ b w (topEntry hn) else 0 := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  simp only [map_smul]
  have h : ∀ p : μ.cells, w p • η (Pi.single p 1) =
      if v = 0 then w p * b p (topEntry hn) else 0 := by
    intro p
    rcases eq_or_ne (w p) 0 with h0 | h0
    · simp [h0]
    · have hres : cellResidue D J p.1 = v :=
        not_ne_iff.1 fun h => h0 ((mem_gradePiece_natCast_iff hD hv).1 hw p h)
      rw [hp.covector_apply p (topEntry hn) (by simp only [topEntry]; omega)
        (by simp only [topEntry]; omega), hres]
      split <;> simp
  rw [Finset.sum_congr rfl fun p _ => h p]
  split
  · simp [Fintype.linearCombination_apply]
  · simp

/-- The covector kills the degrees other than zero. -/
theorem IsFramePair.gradePiece_le_ker (hp : IsFramePair f μ D J l b a η) (hD : 0 < D)
    (hn : 0 < f.natDegree) {r : ZMod D} (hr : r ≠ 0) :
    gradePiece (frameDegree μ D J) r ≤ LinearMap.ker η := by
  intro w hw
  have : NeZero D := ⟨hD.ne'⟩
  rw [← ZMod.natCast_zmod_val r] at hw hr
  rw [LinearMap.mem_ker, hp.covector_of_mem hD hn (ZMod.val_lt r) hw, if_neg]
  exact fun h => hr (by simp [h])

/-- Below the period `(x y) ^ n` moves every member more than `n` times `J`: `y` satisfies `f`. -/
theorem IsFrame.pow_mulX_mulY_mem (hb : IsFrame f μ D J l b) (hf : f.Monic) (hJ : J < D)
    {u : ℤ} {v : ChainWindow f l → ℂ} (hv : v ∈ frameSpan f μ D J l b u) :
    ((mulX (chainBound f.natDegree l) f.natDegree *
        mulY f (chainBound f.natDegree l) f.natDegree) ^ f.natDegree) v ∈
      frameSpan f μ D J l b (u + f.natDegree * J + 1) := by
  set n := f.natDegree with hn
  set L := chainBound n l
  set Z := mulX L n * mulY f L n
  set W := frameSpan f μ D J l b (u + n * J + 1)
  have hZ : ∀ i : ℕ, (Z ^ i) v ∈ frameSpan f μ D J l b (u + i * J) := by
    intro i
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := hb.mulX_mulY_mem hf ih
      rwa [show u + (i : ℤ) * J + J = u + ((i + 1 : ℕ) : ℤ) * J by push_cast; ring] at this
  obtain ⟨h, rfl⟩ := toCoord_surjective (L := L) hf v
  have hpow : ∀ i : ℕ, (Z ^ i) (toCoord f L h) =
      toCoord f L ((Polynomial.C PowerSeries.X * Polynomial.X) ^ i * h) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' Z, Module.End.mul_apply, ih, pow_succ', mul_assoc, mul_assoc,
        toCoord_C_X_mul, toCoord_X_mul hf]
      rfl
  have hW : W ≤ W.comap (mulX L n) := fun w hw => by
    rw [Submodule.mem_comap, ← pow_one (mulX L n)]
    exact chainSpan_anti (by omega) (map_pow_chainSpan_le 1 _ (Submodule.mem_map_of_mem hw))
  have heq : (Polynomial.C PowerSeries.X * Polynomial.X : Polynomial (PowerSeries ℂ)) ^ n * h =
      f * (Polynomial.C (PowerSeries.X ^ n) * h) - ∑ i ∈ Finset.range n,
        Polynomial.C (f.coeff i) * (Polynomial.C (PowerSeries.X ^ (n - i)) *
          ((Polynomial.C PowerSeries.X * Polynomial.X) ^ i * h)) := by
    conv_rhs => enter [1, 1]; rw [hf.as_sum]
    rw [add_mul, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero (fun i hi => ?_)]
    · rw [mul_pow, Polynomial.C_pow]
      ring
    · rw [sub_eq_zero, mul_pow, ← Polynomial.C_pow,
        show PowerSeries.X ^ n = (PowerSeries.X : PowerSeries ℂ) ^ (n - i) * PowerSeries.X ^ i by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le], Polynomial.C_mul]
      ring
  rw [hpow, heq, map_sub, map_sum,
    (toCoord_eq_zero_iff hf _).2 (Ideal.mul_mem_right _ _ self_mem_truncIdeal), zero_sub]
  refine neg_mem (sum_mem fun i hi => toCoord_C_mul_mem hf hW _ ?_)
  have hkey : ∀ (k : ℕ) (g : Polynomial (PowerSeries ℂ)),
      toCoord f L (Polynomial.C (PowerSeries.X ^ k) * g) = (mulX L n ^ k) (toCoord f L g) := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Polynomial.C_mul, mul_assoc, toCoord_C_X_mul, ih, ← Module.End.mul_apply,
        ← pow_succ']
  rw [hkey, ← hpow]
  refine chainSpan_anti ?_ (map_pow_chainSpan_le (n - i) _ (Submodule.mem_map_of_mem (hZ i)))
  have hin := Finset.mem_range.1 hi
  rw [Nat.cast_sub hin.le]
  have h1 : (1 : ℤ) ≤ ((n : ℤ) - i) * ((D : ℤ) - J) :=
    one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  nlinarith

/-- **Nilpotency.** Below the period the operator of the pair is nilpotent. -/
theorem IsFramePair.isNilpotent (hp : IsFramePair f μ D J l b a η) (hb : IsFrame f μ D J l b)
    (hf : f.Monic) (hD : 0 < D) (hJ : J < D) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) : IsNilpotent a := by
  classical
  set n := f.natDegree
  set L := chainBound n l
  set Z := mulX L n * mulY f L n
  refine ⟨n, (Pi.basisFun ℂ μ.cells).ext fun p => ?_⟩
  rw [Pi.basisFun_apply, LinearMap.zero_apply]
  set v := cellResidue D J p.1
  have hv : v < D := cellResidue_lt hD _
  have hgr : ∀ k : ℕ, (a ^ k) (Pi.single p 1) ∈
      gradePiece (frameDegree μ D J) (((v + k * J) % D : ℕ) : ZMod D) ∧
      (Z ^ k) (b p) - (mulX L n ^ ((v + k * J) / D))
        (Fintype.linearCombination ℂ b ((a ^ k) (Pi.single p 1))) ∈
        frameSpan f μ D J l b ((v + k * J + 1 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨mem_gradePiece_iff.2 fun p' hp' => ?_, ?_⟩
      · simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hv] at hp'
        rw [pow_zero, Module.End.one_apply]
        exact Pi.single_eq_of_ne (fun e => hp' (by rw [e]; exact frameDegree_eq hD p)) _
      · simp [Nat.div_eq_of_lt hv, Fintype.linearCombination_apply_single]
    | succ k ih =>
      obtain ⟨ihg, ihm⟩ := ih
      have hstep := hp.sub_mem_of_mem hD (Nat.mod_lt _ hD) ihg
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, ZMod.natCast_mod, Nat.succ_mul, ← add_assoc,
          Nat.cast_add (v + k * J) J, ← ZMod.natCast_mod (v + k * J) D]
        exact hp.map_gradePiece _ ⟨_, ihg, rfl⟩
      · have h1 := hb.mulX_mulY_mem hf ihm
        set q := (v + k * J) / D with hq
        set v' := (v + k * J) % D with hv'
        have hdiv : (v + (k + 1) * J) / D = q + (v' + J) / D := by
          rw [show v + (k + 1) * J = (v' + J) + q * D by
            rw [Nat.succ_mul, ← add_assoc, ← Nat.mod_add_div' (v + k * J) D, ← hq, ← hv']
            ring, Nat.add_mul_div_right _ _ hD, add_comm]
        have h2 : (mulX L n ^ q) (mulX L n (mulY f L n
            (Fintype.linearCombination ℂ b ((a ^ k) (Pi.single p 1)))) -
            (mulX L n ^ ((v' + J) / D)) (Fintype.linearCombination ℂ b
              (a ((a ^ k) (Pi.single p 1))))) ∈
            frameSpan f μ D J l b ((v + (k + 1) * J + 1 : ℕ) : ℤ) := by
          refine chainSpan_anti (le_of_eq ?_)
            (map_pow_chainSpan_le q _ (Submodule.mem_map_of_mem hstep))
          have := Nat.mod_add_div' (v + k * J) D
          rw [← hq, ← hv'] at this
          rw [Nat.succ_mul]
          push_cast
          have : ((v' : ℤ) + q * D) = v + k * J := by exact_mod_cast this
          linarith
        rw [map_sub, ← mulX_mulY_pow_apply hf] at h2
        have h3 := add_mem h2 (show _ ∈ frameSpan f μ D J l b ((v + (k + 1) * J + 1 : ℕ) : ℤ) from
          chainSpan_anti (by rw [Nat.succ_mul]; push_cast; linarith) h1)
        rw [hdiv, pow_succ', pow_succ' a, Module.End.mul_apply, Module.End.mul_apply, pow_add,
          Module.End.mul_apply]
        convert h3 using 1
        simp only [map_sub, Z, Module.End.mul_apply]
        abel
  obtain ⟨hg, hm⟩ := hgr n
  refine hb.eq_zero_of_pow_comb_mem hD hJ.le hn hμ (q := (v + n * J) / D) ?_
    (Nat.mod_lt _ hD) hg ?_
  · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).2 ?_)
    have : n * J ≤ n * D := Nat.mul_le_mul_left n hJ.le
    simp only [Nat.succ_mul, n] at this ⊢
    omega
  · rw [Nat.div_add_mod']
    have h0 := hb.pow_mulX_mulY_mem hf hJ
      (mem_chainSpan (β := b) (r := fun p => (cellResidue D J p.1 : ℤ)) p le_rfl)
    have h4 := _root_.sub_mem h0 (show _ ∈ frameSpan f μ D J l b _ from
      chainSpan_anti (by simp only [v, n]; push_cast; linarith) hm)
    rw [sub_sub_cancel] at h4
    exact chainSpan_anti (by simp only [v, n]; push_cast; linarith) h4

end SkeinStructure.PlaneCurve

end
