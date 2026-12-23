/-
Products and leading parts in the chain of a frame.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FrameBasic

/-!
# Leading parts in the chain of a frame

The product `x y` of the members moves them up when it does so on the frame, the top coefficient
of the members vanishes where it does on the frame, and every vector of a member has a leading
part: a combination of the frame at that position, unique for the chains with small codimension.

## Main results

* `SkeinStructure.PlaneCurve.map_mulX_mulY_mem`: `x y` on the members.
* `SkeinStructure.PlaneCurve.exists_graded_sub_mem`: leading parts.
* `SkeinStructure.PlaneCurve.IsFrame.eq_zero_of_pow_comb_mem`: their uniqueness.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {L n D : ℕ} {C : Type*}

/-- The operators of `x` and `y` commute. -/
theorem commute_mulX_mulY (hf : f.Monic) :
    Commute (mulX L f.natDegree) (mulY f L f.natDegree) :=
  LinearMap.ext fun v => (mulY_mulX hf v).symm

/-- `x y` commutes with the powers of `x`. -/
theorem mulX_mulY_pow_apply (hf : f.Monic) (q : ℕ) (v : Fin L × Fin f.natDegree → ℂ) :
    mulX L f.natDegree (mulY f L f.natDegree ((mulX L f.natDegree ^ q) v)) =
      (mulX L f.natDegree ^ q) (mulX L f.natDegree (mulY f L f.natDegree v)) :=
  LinearMap.congr_fun
    (((Commute.refl (mulX L f.natDegree)).pow_right q).mul_left
      ((commute_mulX_mulY hf).symm.pow_right q)).eq v

/-- When `x y` moves the frame up by `j`, it moves every member up by `j`. -/
theorem map_mulX_mulY_mem (hf : f.Monic) {β : C → Fin L × Fin f.natDegree → ℂ} {r : C → ℤ}
    {j : ℤ} (h : ∀ p, mulX L f.natDegree (mulY f L f.natDegree (β p)) ∈
      chainSpan L f.natDegree D β r (r p + j)) {u : ℤ} {v : Fin L × Fin f.natDegree → ℂ}
    (hv : v ∈ chainSpan L f.natDegree D β r u) :
    mulX L f.natDegree (mulY f L f.natDegree v) ∈ chainSpan L f.natDegree D β r (u + j) := by
  suffices hs : chainSpan L f.natDegree D β r u ≤ (chainSpan L f.natDegree D β r (u + j)).comap
      (mulX L f.natDegree ∘ₗ mulY f L f.natDegree) from hs hv
  refine chainSpan_le_iff.2 fun q p hq => ?_
  rw [Submodule.mem_comap, LinearMap.comp_apply, mulX_mulY_pow_apply hf]
  exact chainSpan_anti (by linarith)
    (map_pow_chainSpan_le q _ (Submodule.mem_map_of_mem (h p)))

variable {β : C → Fin L × Fin n → ℂ} {r : C → ℤ}

/-- The low top coefficients of the members vanish where those of the frame do. -/
theorem top_eq_zero_of_mem_chainSpan (hr : ∀ p, 0 ≤ r p)
    (htop : ∀ (p : C) (q : Fin L × Fin n), (q.2 : ℕ) + 1 = n →
      (q.1 : ℕ) + 1 < n + (if r p = 0 then 0 else 1) → β p q = 0)
    {u : ℤ} {v : Fin L × Fin n → ℂ} (hv : v ∈ chainSpan L n D β r u) {q : Fin L × Fin n}
    (hq : (q.2 : ℕ) + 1 = n) (hq' : (q.1 : ℕ) + 1 < n + (if u ≤ 0 then 0 else 1)) : v q = 0 := by
  suffices hs : chainSpan L n D β r u ≤
      LinearMap.ker (LinearMap.proj q : (Fin L × Fin n → ℂ) →ₗ[ℂ] ℂ) from hs hv
  refine chainSpan_le_iff.2 fun k p hk => ?_
  rw [LinearMap.mem_ker, LinearMap.proj_apply, mulX_pow_apply]
  split_ifs with hle
  · refine htop p _ hq ?_
    have := hr p
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add] at hk
      simp only [Nat.sub_zero]
      split_ifs at hq' ⊢ <;> omega
    · simp only
      split_ifs at hq' ⊢ <;> omega
  · rfl

variable [Fintype C]

/-- A product of a power of `x` with a combination of the frame lies in the member at `T` if the
positions of the terms that occur are at least `T`. -/
theorem pow_comb_mem_chainSpan {T : ℤ} {q : ℕ} {a : C → ℂ}
    (h : ∀ p, a p ≠ 0 → T ≤ q * D + r p) :
    (mulX L n ^ q) (Fintype.linearCombination ℂ β a) ∈ chainSpan L n D β r T := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine sum_mem fun p _ => ?_
  rw [map_smul]
  rcases eq_or_ne (a p) 0 with h0 | h0
  · simp [h0]
  · exact Submodule.smul_mem _ _ (pow_mem_chainSpan q p (h p h0))

/-- **Leading parts.** A vector of the member at the position `q D + v` differs from `x ^ q` times
a combination of the frame at `v` by a vector of the next member. -/
theorem exists_graded_sub_mem (hr : ∀ p, 0 ≤ r p ∧ r p < D) (q : ℕ) {v : ℕ} (hv : v < D)
    {w : Fin L × Fin n → ℂ} (hw : w ∈ chainSpan L n D β r ((q * D + v : ℕ) : ℤ)) :
    ∃ a : C → ℂ, (∀ p, r p ≠ v → a p = 0) ∧
      w - (mulX L n ^ q) (Fintype.linearCombination ℂ β a) ∈
        chainSpan L n D β r ((q * D + v + 1 : ℕ) : ℤ) := by
  classical
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, p, hk, rfl⟩ := hx
    rcases (Int.le_iff_eq_or_lt).1 hk with hk' | hk'
    · -- the position is `q D + v`
      have hkq : k = q := by
        have h1 := hr p
        push_cast at hk'
        rcases lt_trichotomy k q with hlt | heq | hlt
        · have : ((k : ℤ) + 1) * D ≤ q * D := by
            exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt)
          linarith [h1.2, (Int.natCast_nonneg v)]
        · exact heq
        · have : ((q : ℤ) + 1) * D ≤ k * D := by
            exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt)
          have : (v : ℤ) < D := by exact_mod_cast hv
          linarith [h1.1]
      subst hkq
      refine ⟨Pi.single p 1, fun p' hp' => Pi.single_eq_of_ne (fun h => hp' ?_) _, ?_⟩
      · subst h
        push_cast at hk'
        linarith
      · simp
    · exact ⟨0, fun _ _ => rfl, by
        rw [map_zero, map_zero, sub_zero]
        exact pow_mem_chainSpan k p (by push_cast at hk' ⊢; linarith)⟩
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨a', ha', hya⟩ := hy
    refine ⟨a + a', fun p hp => by simp [ha p hp, ha' p hp], ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hxa hya
  | smul c x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨c • a, fun p hp => by simp [ha p hp], ?_⟩
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hxa

variable {μ : YoungDiagram} {J l : ℕ}

/-- A residue is the degree of its cell. -/
theorem frameDegree_eq (hD : 0 < D) (p : μ.cells) :
    frameDegree μ D J p = (cellResidue D J p.1 : ZMod D) := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).2 (dvd_cellResidue_add (j := J) hD p.1)
  push_cast at h
  rw [frameDegree]
  linear_combination -h

/-- The degree determines the residue. -/
theorem frameDegree_eq_natCast_iff (hD : 0 < D) {p : μ.cells} {v : ℕ} (hv : v < D) :
    frameDegree μ D J p = (v : ZMod D) ↔ cellResidue D J p.1 = v := by
  rw [frameDegree_eq hD, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (cellResidue_lt hD _), Nat.mod_eq_of_lt hv]

/-- The vectors of one degree are those supported on its residue. -/
theorem mem_gradePiece_natCast_iff (hD : 0 < D) {v : ℕ} (hv : v < D) {a : μ.cells → ℂ} :
    a ∈ gradePiece (frameDegree μ D J) (v : ZMod D) ↔
      ∀ p : μ.cells, cellResidue D J p.1 ≠ v → a p = 0 := by
  simp only [mem_gradePiece_iff, ne_eq, frameDegree_eq_natCast_iff hD hv]

variable {b : μ.cells → ChainWindow f l → ℂ}

/-- **Uniqueness of leading parts.** A combination of a frame at one residue whose product with a
small power of `x` is deeper is zero. -/
theorem IsFrame.eq_zero_of_pow_comb_mem (hb : IsFrame f μ D J l b) (hD : 0 < D) (hJ : J ≤ D)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) {q v : ℕ}
    (hq : q ≤ f.natDegree + 1) (hv : v < D) {a : μ.cells → ℂ}
    (ha : a ∈ gradePiece (frameDegree μ D J) (v : ZMod D))
    (hmem : (mulX (chainBound f.natDegree l) f.natDegree ^ q)
      (Fintype.linearCombination ℂ b a) ∈ frameSpan f μ D J l b ((q * D + v + 1 : ℕ) : ℤ)) :
    a = 0 := by
  rw [Fintype.linearCombination_apply, frameSpan] at hmem
  refine eq_zero_of_pow_sum_smul_mem_chainSpan (chainBound_pos _ _)
    ((Fintype.card_coe μ.cells).trans hμ) (fun p => cellResidue_bounds hD p)
    (hb.ker_le hD hJ hn hμ) (q := q) ?_ (u := (v : ℤ)) (by exact_mod_cast hv) (fun p hp => ?_) ?_
  · simpa using ker_pow_le_of_index (i := 1) hD hJ hμ (fun p => cellResidue_bounds hD p)
      (by omega) hb.index
  · exact_mod_cast (not_ne_iff.1 fun h => hp ((mem_gradePiece_natCast_iff hD hv).1 ha p h)).le
  · rw [show (v : ℤ) + q * D + 1 = ((q * D + v + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hmem

/-- Uniqueness of leading parts in the period. -/
theorem IsFrame.eq_zero_of_comb_mem (hb : IsFrame f μ D J l b) (hD : 0 < D) (hJ : J ≤ D)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) {v : ℕ} (hv : v < D)
    {a : μ.cells → ℂ} (ha : a ∈ gradePiece (frameDegree μ D J) (v : ZMod D))
    (hmem : Fintype.linearCombination ℂ b a ∈ frameSpan f μ D J l b ((v + 1 : ℕ) : ℤ)) :
    a = 0 :=
  hb.eq_zero_of_pow_comb_mem hD hJ hn hμ (q := 0) (Nat.zero_le _) hv ha (by simpa using hmem)

end SkeinStructure.PlaneCurve

end
