/-
Loops with pieces as polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Triangle
import Mathlib.Data.Finset.Sort

/-!
# Loops with pieces as polygons

A simple loop in the plane with `K` affine pieces is a simple polygon with at most `2 K ^ 2 + 4`
vertices.  The boundary of a triangle is a loop with `9` pieces.

## Main results

* `LowDimensionalTopology.Tower.Plane.exists_isSimple_of_loop`.
* `LowDimensionalTopology.Tower.Plane.exists_triangleLoop`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- **A loop with pieces is a polygon.** -/
theorem exists_isSimple_of_loop {K : ℕ} {θ : ℝ → ℂ} (hθ : HasPiecesOn K θ (Icc 0 1))
    (hc : ContinuousOn θ (Icc 0 1)) (h01 : θ 0 = θ 1) (hinj : InjOn θ (Ico 0 1)) :
    ∃ m v, IsSimple m v ∧ m ≤ 2 * K ^ 2 + 4 ∧ chain v 0 m = θ '' Icc 0 1 := by
  classical
  obtain ⟨P, hP, haff⟩ := hθ.exists_times hc
  rw [Complex.finrank_real_complex] at hP
  set Q : Finset ℝ := (P.filter fun p => p ∈ Icc (0 : ℝ) 1) ∪ {0, 1 / 3, 2 / 3, 1} with hQ
  have hQmem : ∀ p ∈ Q, p ∈ Icc (0 : ℝ) 1 := fun p hp => by
    simp only [hQ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      at hp
    rcases hp with ⟨-, hp⟩ | rfl | rfl | rfl | rfl
    · exact hp
    all_goals norm_num
  have h4 : 4 ≤ Q.card := by
    refine le_trans ?_ (Finset.card_le_card Finset.subset_union_right)
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hcard : Q.card ≤ 2 * K ^ 2 + 4 :=
    (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hP)
      Finset.card_le_four)
  set m := Q.card - 1
  let e : Fin (m + 1) ↪o ℝ := Q.orderEmbOfFin (by omega)
  have he : ∀ j, e j ∈ Q := fun j => Finset.orderEmbOfFin_mem _ _ _
  have hsurj : ∀ x ∈ Q, ∃ j, e j = x := fun x hx => by
    have := Finset.range_orderEmbOfFin Q (show Q.card = m + 1 by omega)
    exact (Set.ext_iff.1 this x).2 hx
  have he0 : e 0 = 0 := by
    obtain ⟨j, hj⟩ := hsurj 0 (by simp [hQ])
    exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j)) (hQmem _ (he 0)).1
  have hem : e (Fin.last m) = 1 := by
    obtain ⟨j, hj⟩ := hsurj 1 (by simp [hQ])
    exact le_antisymm (hQmem _ (he _)).2 (hj ▸ e.monotone (Fin.le_last j))
  let t : ℕ → ℝ := fun j => if h : j < m + 1 then e ⟨j, h⟩ else 1
  have ht0 : t 0 = 0 := by simpa [t] using he0
  have htm : t m = 1 := by
    rw [← hem]
    simp [t, Fin.last]
  have htlt : ∀ a b, a < b → b ≤ m → t a < t b := fun a b hab hb => by
    simp only [t, dif_pos (show a < m + 1 by omega), dif_pos (show b < m + 1 by omega)]
    exact e.strictMono hab
  have htI : ∀ a, a ≤ m → t a ∈ Icc (0 : ℝ) 1 := fun a ha => by
    simp only [t, dif_pos (show a < m + 1 by omega)]
    exact hQmem _ (he _)
  set v : ℕ → ℂ := fun j => θ (t (j % m))
  have hv : ∀ j, j ≤ m → v j = θ (t j) := fun j hj => by
    rcases hj.lt_or_eq with h | rfl
    · simp only [v, Nat.mod_eq_of_lt h]
    · simp only [v, Nat.mod_self, ht0, htm, h01]
  -- between successive times the loop is affine
  have hedge : ∀ a < m, ∀ s ∈ Icc (0 : ℝ) 1,
      edgeAt v a s = θ ((1 - s) * t a + s * t (a + 1)) := fun a ha s hs => by
    have hab := htlt a (a + 1) (Nat.lt_succ_self a) ha
    obtain ⟨A, hA⟩ := haff _ _ (htI a (by omega)).1 hab (htI (a + 1) ha).2 fun p hp hpI => by
      obtain ⟨j, hj⟩ := hsurj p (by
        simp only [hQ, Finset.mem_union, Finset.mem_filter]
        exact .inl ⟨hp, (htI a (by omega)).1.trans hpI.1.le, hpI.2.le.trans (htI (a + 1) ha).2⟩)
      simp only [t, dif_pos (show a < m + 1 by omega), dif_pos (show a + 1 < m + 1 by omega), ← hj,
        mem_Ioo, e.lt_iff_lt, Fin.lt_def] at hpI
      omega
    rw [edgeAt, hv a (by omega), hv (a + 1) ha, hA (left_mem_Icc.2 hab.le),
      hA (right_mem_Icc.2 hab.le), hA ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
      ← Convex.combo_affine_apply (sub_add_cancel 1 s)]
    rfl
  have hsimple : IsSimple m v := by
    refine ⟨by omega, fun j => by simp [v], fun a ha b hb s hs r hr h => ?_⟩
    rw [hedge a ha s (Ico_subset_Icc_self hs), hedge b hb r (Ico_subset_Icc_self hr)] at h
    have hmem : ∀ a < m, ∀ s ∈ Ico (0 : ℝ) 1,
        t a ≤ (1 - s) * t a + s * t (a + 1) ∧ (1 - s) * t a + s * t (a + 1) < t (a + 1) :=
      fun a ha s hs => by
        have hab := htlt a (a + 1) (Nat.lt_succ_self a) ha
        constructor <;> nlinarith [hs.1, hs.2]
    have h₁ := hmem a ha s hs
    have h₂ := hmem b hb r hr
    have hin : ∀ a < m, ∀ x : ℝ, t a ≤ x → x < t (a + 1) → x ∈ Ico (0 : ℝ) 1 :=
      fun a ha x h₁ h₂ =>
        ⟨(htI a ha.le).1.trans h₁, h₂.trans_le (htI (a + 1) ha).2⟩
    have heq := hinj (hin a ha _ h₁.1 h₁.2) (hin b hb _ h₂.1 h₂.2) h
    have hab : a = b := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rcases (Nat.succ_le_of_lt hlt).lt_or_eq with h' | h'
        · linarith [htlt (a + 1) b h' hb.le]
        · obtain rfl : b = a + 1 := h'.symm
          linarith
      · rcases (Nat.succ_le_of_lt hlt).lt_or_eq with h' | h'
        · linarith [htlt (b + 1) a h' ha.le]
        · obtain rfl : a = b + 1 := h'.symm
          linarith
    subst hab
    exact ⟨rfl, by nlinarith [htlt a (a + 1) (Nat.lt_succ_self a) ha]⟩
  refine ⟨m, v, hsimple, by omega, Subset.antisymm ?_ ?_⟩
  · rintro x hx
    obtain ⟨a, -, ha, hxa⟩ := mem_chain.1 hx
    rw [segment_eq_image] at hxa
    obtain ⟨s, hs, rfl⟩ := hxa
    refine ⟨(1 - s) * t a + s * t (a + 1), ?_, (hedge a ha s hs).symm⟩
    exact (convex_Icc (0 : ℝ) 1) (htI a ha.le) (htI (a + 1) ha) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel 1 s)
  · rintro _ ⟨x, hx, rfl⟩
    have hex : ∃ a, a < m ∧ t a ≤ x ∧ x ≤ t (a + 1) := by
      have : ∀ j, j ≤ m → x ≤ t j → j = 0 ∧ x = 0 ∨ ∃ a, a < m ∧ t a ≤ x ∧ x ≤ t (a + 1) := by
        intro j
        induction j with
        | zero => exact fun _ h => .inl ⟨rfl, le_antisymm (ht0 ▸ h) hx.1⟩
        | succ j ih =>
          intro hj h
          rcases le_total (t j) x with h' | h'
          · exact .inr ⟨j, hj, h', h⟩
          · rcases ih (by omega) h' with ⟨rfl, rfl⟩ | h''
            · exact .inr ⟨0, hj, ht0.le, h⟩
            · exact .inr h''
      rcases this m le_rfl (htm ▸ hx.2) with ⟨h, -⟩ | h
      exacts [by omega, h]
    obtain ⟨a, ha, hxa, hxb⟩ := hex
    have hab := htlt a (a + 1) (Nat.lt_succ_self a) ha
    set s := (x - t a) / (t (a + 1) - t a)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    have hxs : (1 - s) * t a + s * t (a + 1) = x := by
      simp only [s]; field_simp [(sub_pos.2 hab).ne']; ring
    rw [← hxs, ← hedge a ha s hs]
    exact mem_chain.2 ⟨a, Nat.zero_le _, ha, segment_eq_image ℝ (v a) (v (a + 1)) ▸
      mem_image_of_mem _ hs⟩

/-- The second coordinate along the boundary. -/
def loopCoordOne (s : ℝ) : ℝ :=
  max 0 (min (3 * s) (2 - 3 * s))

/-- The third coordinate along the boundary. -/
def loopCoordTwo (s : ℝ) : ℝ :=
  max 0 (min (3 * s - 1) (3 - 3 * s))

/-- **The boundary of a triangle as a loop.** -/
theorem exists_triangleLoop (B : AffineBasis (Fin 3) ℝ ℂ) :
    ∃ τ : ℝ → ℂ, HasPiecesOn 9 τ (Icc 0 1) ∧ ContinuousOn τ (Icc 0 1) ∧ τ 0 = τ 1 ∧
      InjOn τ (Ico 0 1) ∧ τ '' Icc 0 1 = frontier (convexHull ℝ (range B)) := by
  let τ : ℝ → ℂ := fun s => B 0 + loopCoordOne s • (B 1 - B 0) + loopCoordTwo s • (B 2 - B 0)
  have hco : ∀ s, B.coord 1 (τ s) = loopCoordOne s ∧ B.coord 2 (τ s) = loopCoordTwo s ∧
      B.coord 0 (τ s) = 1 - loopCoordOne s - loopCoordTwo s := fun s => by
    let w : Fin 3 → ℝ := ![1 - loopCoordOne s - loopCoordTwo s, loopCoordOne s, loopCoordTwo s]
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have e : τ s = Finset.univ.affineCombination ℝ B w := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      simp [τ, w, Fin.sum_univ_three, smul_sub]
      ring
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [e, B.coord_apply_combination_of_mem (Finset.mem_univ _) hw] <;> simp [w]
  have hlow : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 3 → loopCoordOne s = 3 * s ∧ loopCoordTwo s = 0 :=
    fun s h0 h1 => ⟨by rw [loopCoordOne, min_eq_left (by linarith), max_eq_right (by linarith)],
      max_eq_left ((min_le_left _ _).trans (by linarith))⟩
  have hmid : ∀ s : ℝ, 1 / 3 ≤ s → s ≤ 2 / 3 →
      loopCoordOne s = 2 - 3 * s ∧ loopCoordTwo s = 3 * s - 1 :=
    fun s h0 h1 => ⟨by rw [loopCoordOne, min_eq_right (by linarith), max_eq_right (by linarith)],
      by rw [loopCoordTwo, min_eq_left (by linarith), max_eq_right (by linarith)]⟩
  have hhigh : ∀ s : ℝ, 2 / 3 ≤ s → s ≤ 1 → loopCoordOne s = 0 ∧ loopCoordTwo s = 3 - 3 * s :=
    fun s h0 h1 => ⟨max_eq_left ((min_le_right _ _).trans (by linarith)),
      by rw [loopCoordTwo, min_eq_right (by linarith), max_eq_right (by linarith)]⟩
  have hcases : ∀ s ∈ Icc (0 : ℝ) 1,
      (s ≤ 1 / 3 ∧ loopCoordOne s = 3 * s ∧ loopCoordTwo s = 0) ∨
      (1 / 3 ≤ s ∧ s ≤ 2 / 3 ∧ loopCoordOne s = 2 - 3 * s ∧ loopCoordTwo s = 3 * s - 1) ∨
      (2 / 3 ≤ s ∧ loopCoordOne s = 0 ∧ loopCoordTwo s = 3 - 3 * s) := fun s hs => by
    rcases le_total s (1 / 3) with h | h
    · exact .inl ⟨h, hlow s hs.1 h⟩
    rcases le_total s (2 / 3) with h' | h'
    · exact .inr (.inl ⟨h, h', hmid s h h'⟩)
    · exact .inr (.inr ⟨h', hhigh s h' hs.2⟩)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · let L : ℝ → ℝ → ℝ →ᵃ[ℝ] ℝ := fun a c => a • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ c
    let A₁ : Fin 3 → ℝ →ᵃ[ℝ] ℝ := ![L 3 0, L (-3) 2, L 0 0]
    let A₂ : Fin 3 → ℝ →ᵃ[ℝ] ℝ := ![L 0 0, L 3 (-1), L (-3) 3]
    let e : Fin 3 × Fin 3 ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp)
    let T : ℂ → ℝ →ₗ[ℝ] ℂ := fun w => LinearMap.toSpanSingleton ℝ ℂ w
    refine ⟨fun o => AffineMap.const ℝ ℝ (B 0) + (T (B 1 - B 0)).toAffineMap.comp
      (A₁ (e.symm o).1) + (T (B 2 - B 0)).toAffineMap.comp (A₂ (e.symm o).2), fun s hs => ?_⟩
    rcases hcases s hs with ⟨-, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨e (0, 0), by simp [τ, T, A₁, A₂, L, h1, h2]⟩
    · exact ⟨e (1, 1), by simp [τ, T, A₁, A₂, L, h1, h2]; ring⟩
    · exact ⟨e (2, 2), by simp [τ, T, A₁, A₂, L, h1, h2]; ring⟩
  · simp only [τ, loopCoordOne, loopCoordTwo]
    fun_prop
  · obtain ⟨a1, a2⟩ := hlow 0 le_rfl (by norm_num)
    obtain ⟨b1, b2⟩ := hhigh 1 (by norm_num) le_rfl
    simp only [τ, a1, a2, b1, b2]
    norm_num
  · intro s hs r hr h
    have h1 : loopCoordOne s = loopCoordOne r := by rw [← (hco s).1, h, (hco r).1]
    have h2 : loopCoordTwo s = loopCoordTwo r := by rw [← (hco s).2.1, h, (hco r).2.1]
    rcases hcases s (Ico_subset_Icc_self hs) with ⟨a, e1, e2⟩ | ⟨a, a', e1, e2⟩ | ⟨a, e1, e2⟩ <;>
      rcases hcases r (Ico_subset_Icc_self hr) with ⟨c, f1, f2⟩ | ⟨c, c', f1, f2⟩ | ⟨c, f1, f2⟩ <;>
        linarith [hs.1, hs.2, hr.1, hr.2]
  · rw [((finite_range B).isCompact_convexHull ℝ).isClosed.frontier_eq, B.interior_convexHull,
      B.convexHull_eq_nonneg_coord]
    ext y
    simp only [mem_sdiff, mem_ofPred_eq, not_forall, not_lt]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨c1, c2, c0⟩ := hco s
      rcases hcases s hs with ⟨a, e1, e2⟩ | ⟨a, a', e1, e2⟩ | ⟨a, e1, e2⟩
      · exact ⟨fun i => by fin_cases i <;> simp [c0, c1, c2, e1, e2] <;> linarith [hs.1],
          2, by rw [c2, e2]⟩
      · exact ⟨fun i => by fin_cases i <;> simp [c0, c1, c2, e1, e2] <;> linarith,
          0, by rw [c0, e1, e2]; linarith⟩
      · exact ⟨fun i => by fin_cases i <;> simp [c0, c1, c2, e1, e2] <;> linarith [hs.2],
          1, by rw [c1, e1]⟩
    · rintro ⟨hn, i, hi⟩
      have hsum := coord_sum B y
      have heq : ∀ s, loopCoordOne s = B.coord 1 y → loopCoordTwo s = B.coord 2 y → τ s = y :=
        fun s e1 e2 => B.ext_elem fun j => by
          fin_cases j
          exacts [(hco s).2.2.trans
              (show _ = B.coord 0 y by rw [e1, e2]; linarith), (hco s).1.trans e1,
            (hco s).2.1.trans e2]
      have h0 := le_antisymm hi (hn i)
      fin_cases i
      · have h0' : B.coord 0 y = 0 := h0
        refine ⟨(1 + B.coord 2 y) / 3, ⟨by linarith [hn 2], by linarith [hn 1]⟩, ?_⟩
        obtain ⟨e1, e2⟩ := hmid ((1 + B.coord 2 y) / 3) (by linarith [hn 2]) (by linarith [hn 1])
        exact heq _ (by rw [e1]; linarith) (by rw [e2]; linarith)
      · have h0' : B.coord 1 y = 0 := h0
        refine ⟨(3 - B.coord 2 y) / 3, ⟨by linarith [hn 0], by linarith [hn 2]⟩, ?_⟩
        obtain ⟨e1, e2⟩ := hhigh ((3 - B.coord 2 y) / 3) (by linarith [hn 0]) (by linarith [hn 2])
        exact heq _ (by rw [e1]; linarith) (by rw [e2]; linarith)
      · have h0' : B.coord 2 y = 0 := h0
        refine ⟨B.coord 1 y / 3, ⟨by linarith [hn 1], by linarith [hn 0]⟩, ?_⟩
        obtain ⟨e1, e2⟩ := hlow (B.coord 1 y / 3) (by linarith [hn 1]) (by linarith [hn 0])
        exact heq _ (by rw [e1]; linarith) (by rw [e2]; linarith)

end LowDimensionalTopology.Tower.Plane
