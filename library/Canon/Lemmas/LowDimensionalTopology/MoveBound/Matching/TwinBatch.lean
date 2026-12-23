/-
The batch of exchanges at a run of twins of low valence.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ExchangeGrid
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flip
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Partners
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Runs
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Tight

/-!
# A batch at a run of twins

The last twin of a run on a tight surface has two partners or three, and three are made two by
exchanging levels.  Exchanging two intervals of the binding at it then puts all chords from the run
to one of the gaps inside a gap, so the weight falls by twice the length of the run.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsTight.exists_twinBatch`: the batch.
-/

namespace LowDimensionalTopology.Matching

open Grid Grid.Diagram GridMoves Finset

variable {n : ℕ} {R : Rim n}

/-- Of two other gaps one comes first, seen upwards from the other. -/
theorem sub_emod_lt_or (x y z : Fin n) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    (((z : ℕ) : ℤ) - y) % n < (((x : ℕ) : ℤ) - y) % n ∨
      (((y : ℕ) : ℤ) - z) % n < (((x : ℕ) : ℤ) - z) % n := by
  simp only [sub_emod_eq z.isLt y.isLt, sub_emod_eq x.isLt y.isLt, sub_emod_eq y.isLt z.isLt,
    sub_emod_eq x.isLt z.isLt]
  have := Fin.val_ne_iff.2 hyx
  have := Fin.val_ne_iff.2 hzx
  have := Fin.val_ne_iff.2 hzy
  have := x.isLt
  have := y.isLt
  have := z.isLt
  split_ifs <;> omega

namespace Sheet

variable {S : Sheet R}

/-- A run of twins lies in one gap, climbs, and leads on every level to one site. -/
theorem isParallel_of_run {m : ℕ} {a : ℕ → Fin n × ℤ}
    (hrun : ∀ i, i + 1 < m → S.IsTwin (a i) (a (i + 1))) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    (a i).1 = (a j).1 ∧ (a i).2 + ((j - i : ℕ) : ℤ) ≤ (a j).2 ∧
      ∀ k, S.IsParallel k (.inl (a i)) (.inl (a j)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨rfl, by simp, fun k => rfl⟩
  | succ j hij ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    obtain ⟨⟨-, e, f, -⟩, hp⟩ := hrun j hj
    refine ⟨h₁.trans e.symm, ?_, fun k => (h₃ k).trans (hp k)⟩
    push_cast [Nat.succ_sub hij]
    omega

/-- **Exchange at a point with two partners in either order.** -/
theorem exists_exchange_grid_of_two [NeZero n] {G : Diagram n} (hR : R.IsRimOf G)
    (hS : S.IsSpherical) {x y z : Fin n × ℤ} (hx : x ∈ S.pts) (hval : S.valence x < 4)
    (hyx : y.1 ≠ x.1) (hzx : z.1 ≠ x.1) (hzy : z.1 ≠ y.1)
    (hall : ∀ k, S.mate k (.inl x) = .inl y ∨ S.mate k (.inl x) = .inl z) {ky kz : ZMod n}
    (hky : S.mate ky (.inl x) = .inl y) (hkz : S.mate kz (.inl x) = .inl z) (P : Finset ℤ)
    (hPy : ∀ i ∈ P, (x.1, i) ∈ S.pts ∧ i ≤ x.2 ∧
      ∃ j, S.mate ky (.inl (x.1, i)) = .inl (y.1, j))
    (hPz : ∀ i ∈ P, (x.1, i) ∈ S.pts ∧ i ≤ x.2 ∧
      ∃ j, S.mate kz (.inl (x.1, i)) = .inl (z.1, j)) :
    ∃ (R' : Rim n) (G' : Diagram n) (S' : Sheet R'), R'.IsRimOf G' ∧ S'.IsSpherical ∧
      S'.weight + 2 * P.card ≤ S.weight ∧ MovesWithin n (3 * (n * n / 4)) 2 0 G G' := by
  rcases sub_emod_lt_or x.1 y.1 z.1 hyx hzx hzy with h | h
  · exact S.exists_exchange_grid hR hS hx hval hyx hzx hzy h hall hky P hPy
  · exact S.exists_exchange_grid hR hS hx hval hzx hyx hzy.symm h (fun k => (hall k).symm) hkz P
      hPz

/-- **A batch.**  A run of `m ≥ 2` twins of valence below four on a tight surface gives a surface
of discs and spheres lighter by `m`, on a rim of a diagram reached by at most `2 n ^ 2`
commutations and four cyclic permutations. -/
theorem IsTight.exists_twinBatch [NeZero n] (hS : S.IsTight) {G : Diagram n} (hR : R.IsRimOf G)
    (m : ℕ) (a : ℕ → Fin n × ℤ) (hm : 2 ≤ m)
    (ha : ∀ i < m, a i ∈ S.pts ∧ S.valence (a i) < 4)
    (hrun : ∀ i, i + 1 < m → S.IsTwin (a i) (a (i + 1))) :
    ∃ (R' : Rim n) (G' : Diagram n) (S' : Sheet R'), R'.IsRimOf G' ∧ S'.IsSpherical ∧
      S'.weight + m ≤ S.weight ∧ MovesWithin n (2 * n ^ 2) 4 0 G G' := by
  obtain ⟨x, hxa⟩ : ∃ x, x = a (m - 1) := ⟨_, rfl⟩
  obtain ⟨hx, hv⟩ : x ∈ S.pts ∧ S.valence x < 4 := hxa ▸ ha (m - 1) (by omega)
  have hint : ∀ k, ∃ p, S.mate k (.inl x) = .inl p := fun k => by
    have h := hrun (m - 2) (by omega)
    rw [show m - 2 + 1 = m - 1 by omega, ← hxa] at h
    obtain ⟨-, p, -, hp, -⟩ := h.exists_mate hS.noGapChord hR.hi_lt (ha _ (by omega)).1 k
    exact ⟨p, hp⟩
  set P := (Finset.range m).image fun i => (a i).2 with hPdef
  have hcard : P.card = m := by
    rw [hPdef, card_image_of_injOn, card_range]
    intro i hi j hj e
    replace e : (a i).2 = (a j).2 := e
    simp only [coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with h | h
    · have := (isParallel_of_run hrun h hj).2.1
      omega
    · have := (isParallel_of_run hrun h hi).2.1
      omega
  have hP : ∀ (k : ZMod n) (y : Fin n × ℤ), S.mate k (.inl x) = .inl y → ∀ l ∈ P,
      (x.1, l) ∈ S.pts ∧ l ≤ x.2 ∧ ∃ j, S.mate k (.inl (x.1, l)) = .inl (y.1, j) := by
    intro k y hk l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    rw [Finset.mem_range] at hi
    obtain ⟨h₁, h₂, h₃⟩ := isParallel_of_run hrun (show i ≤ m - 1 by omega) (by omega)
    rw [← hxa] at h₁ h₂ h₃
    rw [← h₁]
    refine ⟨(ha i hi).1, by omega, ?_⟩
    have := h₃ k
    rw [IsParallel, hk] at this
    exact site_eq_inl_iff.1 this
  have hn4 : 3 * (n * n / 4) ≤ n ^ 2 := by
    rw [sq]
    have := Nat.div_mul_le_self (n * n) 4
    omega
  rcases hS.isMinimal.partners_cases hx hint hv with
    ⟨y, z, hyx, hzx, hzy, hall, ⟨ky, hky⟩, kz, hkz⟩ |
    ⟨k₁, t, e, p, q, r, ht, hte, hen, hmate, hpx, hqx, hrx, hqp, hrp, hrq, hsep⟩
  · obtain ⟨R', G', S', h₁, h₂, h₃, h₄⟩ := exists_exchange_grid_of_two hR hS.isMinimal.1 hx hv
      hyx hzx hzy hall hky hkz P (hP ky y hky) (hP kz z hkz)
    exact ⟨R', G', S', h₁, h₂, by omega, h₄.mono (by omega) (by omega) le_rfl⟩
  · have hne : ∀ {u v : Fin n × ℤ}, u.1 ≠ v.1 → u ≠ v := fun h e => h (congrArg Prod.fst e)
    obtain ⟨R₁, G₁, S₁, hR₁, hpts, hS₁, hmoves, hall, hval, hkeep⟩ :=
      exists_two_partners hR hS.isMinimal.1 hx ht hte hen hmate (hne hpx) (hne hqx) (hne hrx)
        (hne hqp) (hne hrp) hsep
    have hq : S.mate (k₁ + t) (.inl x) = .inl q := by
      rw [hmate t (by omega), if_neg (lt_irrefl t), if_pos hte]
    have hr : S.mate (k₁ + e) (.inl x) = .inl r := by
      rw [hmate e hen, if_neg (by omega), if_neg (lt_irrefl e)]
    have hkt := hkeep t (by omega) le_rfl
    have hke := hkeep e hen (by omega)
    obtain ⟨R', G', S', h₁, h₂, h₃, h₄⟩ := exists_exchange_grid_of_two hR₁ hS₁ (hpts ▸ hx) hval
      hqx hrx hrq hall (ky := k₁ + (t : ZMod n)) (kz := k₁ + (e : ZMod n))
      (by rw [hkt, hq]) (by rw [hke, hr]) P
      (fun l hl => by rw [hkt, hpts]; exact hP _ q hq l hl)
      (fun l hl => by rw [hke, hpts]; exact hP _ r hr l hl)
    have hw : S₁.weight = S.weight := congrArg card hpts
    exact ⟨R', G', S', h₁, h₂, by omega, (hmoves.trans h₄).mono (by omega) le_rfl le_rfl⟩

end Sheet

end LowDimensionalTopology.Matching
