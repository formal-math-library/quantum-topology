/-
A small period over a side of a torus.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Cocycles
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.SideComplex
import Canon.Lemmas.NormalSurfaces.Hilbert.Indecomposable

/-!
# A small period over a side

A torus chart on a polyhedron and a closed set with frontier in it are given.  A map to the circle
over the set has the periods of integers on the edges of a bounded complex that add up on each
simplex.  These integers are the differences of the natural solutions of equations with small
coefficients, and the periods are additive, so some indecomposable solution has nonzero periods as
soon as one has, and its entries are bounded.

## Main results

* `LowDimensionalTopology.Tower.exists_small_mem_sidePeriods`: the bounded period.
-/

open Set Diagram NormalSurface NormalSurfaces

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An additive value that is nonzero on a natural solution is nonzero on a small one. -/
theorem exists_small_solution_ne_zero {ι A : Type*} [Fintype ι] [AddCommGroup A]
    {E : List (ι → ℤ)} {c : ℕ} (hE : ∀ a ∈ E, ∀ i, |a i| ≤ c) (F : (ι → ℕ) → A)
    (hF : ∀ y z, SolvesAll E y → SolvesAll E z → F (y + z) = F y + F z) {x : ι → ℕ}
    (hx : SolvesAll E x) (hx0 : F x ≠ 0) :
    ∃ y, SolvesAll E y ∧ F y ≠ 0 ∧ ∀ i, y i ≤ hilbertBound c (Fintype.card ι) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have hF0 : F 0 = 0 := by
      have h0 : SolvesAll E (0 : ι → ℕ) := fun a _ => by simp
      have := hF 0 0 h0 h0
      rwa [add_zero, eq_comm, add_eq_left] at this
    by_cases hi : IsIndecomposableSolution E x
    · exact ⟨x, hx, hx0, apply_le_hilbertBound hi hE⟩
    obtain ⟨y, hy, hle, hy0, hyx⟩ : ∃ y, SolvesAll E y ∧ y ≤ x ∧ y ≠ 0 ∧ y ≠ x := by
      by_contra h
      push Not at h
      exact hi ⟨fun e => hx0 (e ▸ hF0), hx,
        fun y hy hle => (em (y = 0)).imp_right fun h0 => h y hy hle h0⟩
    have hsplit : y + (x - y) = x := funext fun i => Nat.add_sub_cancel' (hle i)
    by_cases hFy : F y = 0
    · refine ih (x - y) (lt_of_le_of_ne (fun i => Nat.sub_le _ _) fun e => hy0 ?_)
        (hx.sub hy hle) ?_
      · funext i
        have h := congrFun hsplit i
        rw [Pi.add_apply, congrFun e i] at h
        simpa using h
      · intro h
        exact hx0 (by rw [← hsplit, hF _ _ hy (hx.sub hy hle), hFy, h, add_zero])
    · exact ih y (lt_of_le_of_ne hle hyx) hy hFy

/-- A product with the exponentials of the numbers of simplices and of unknowns stays below a tower
of height four. -/
theorem sideBound_le {t N K d : ℕ} (hK : K ≤ ((2 * (64 + t * 64) + 1) ^ 3 + 1) ^ 4)
    (hd : d ≤ (4 * K) ^ 2 + (4 * K) ^ 2) :
    2 * (3 ^ (3 * N ^ 2) * K) * (2 * (2 * hilbertBound 3 d) + 1) ≤ iteratedExp 4 (t + N + 10) := by
  set y := t + N + 10
  have hy : y ≤ 2 ^ y := Nat.lt_two_pow_self.le
  have h1 : 2 * (64 + t * 64) + 1 ≤ 2 ^ (2 * y) := by
    have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
    rw [two_mul y, pow_add]
    calc 2 * (64 + t * 64) + 1 ≤ 2 ^ 8 * y := by norm_num; omega
      _ ≤ 2 ^ y * 2 ^ y := Nat.mul_le_mul h8 hy
  have h2 : K ≤ 2 ^ (28 * y) := by
    refine hK.trans ?_
    calc ((2 * (64 + t * 64) + 1) ^ 3 + 1) ^ 4 ≤ ((2 ^ (2 * y)) ^ 3 + 1) ^ 4 := by gcongr
      _ ≤ (2 ^ (7 * y)) ^ 4 := by
        gcongr
        rw [← pow_mul]
        have : (2 : ℕ) ^ (2 * y * 3 + 1) ≤ 2 ^ (7 * y) := Nat.pow_le_pow_right two_pos (by omega)
        rw [pow_succ] at this
        have : 0 < (2 : ℕ) ^ (2 * y * 3) := pow_pos two_pos _
        omega
      _ = 2 ^ (28 * y) := by rw [← pow_mul]; ring_nf
  have h3 : d ≤ 2 ^ (62 * y) := by
    refine hd.trans ?_
    calc (4 * K) ^ 2 + (4 * K) ^ 2 ≤ 2 * (2 ^ 2 * 2 ^ (28 * y)) ^ 2 := by
          rw [two_mul]; gcongr <;> norm_num
      _ = 2 ^ (5 + 56 * y) := by ring_nf
      _ ≤ 2 ^ (62 * y) := Nat.pow_le_pow_right two_pos (by omega)
  set P := 2 ^ (126 * y)
  have h4 : hilbertBound 3 d ≤ 2 ^ P := by
    refine (hilbertBound_le_two_pow 3 d).trans (Nat.pow_le_pow_right two_pos ?_)
    have h5 : 5 ≤ 2 ^ (62 * y) := le_trans (by norm_num : 5 ≤ 2 ^ 3)
      (Nat.pow_le_pow_right two_pos (by omega))
    calc d * (d + 3 + 2) ≤ 2 ^ (62 * y) * (2 * 2 ^ (62 * y)) := Nat.mul_le_mul h3 (by omega)
      _ = 2 ^ (1 + 124 * y) := by ring_nf
      _ ≤ P := Nat.pow_le_pow_right two_pos (by omega)
  have hyP : y ≤ P := hy.trans (Nat.pow_le_pow_right two_pos (by omega))
  have h6 : 3 ^ (3 * N ^ 2) ≤ 2 ^ (6 * P) := by
    calc 3 ^ (3 * N ^ 2) ≤ 4 ^ (3 * N ^ 2) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (3 * N ^ 2)) := by rw [pow_mul 2]; norm_num
      _ ≤ 2 ^ (6 * P) := by
        refine Nat.pow_le_pow_right two_pos ?_
        have : N ^ 2 ≤ P := calc N ^ 2 ≤ (2 ^ y) ^ 2 := by gcongr; omega
          _ = 2 ^ (y * 2) := by rw [← pow_mul]
          _ ≤ P := Nat.pow_le_pow_right two_pos (by omega)
        omega
  have h7 : K ≤ 2 ^ P := h2.trans (le_trans (Nat.pow_le_pow_right two_pos (by omega :
    28 * y ≤ 126 * y)) Nat.lt_two_pow_self.le)
  have h8 : 2 * (2 * hilbertBound 3 d) + 1 ≤ 2 ^ (3 + P) := by
    rw [pow_add]
    have : 0 < 2 ^ P := pow_pos two_pos _
    omega
  calc 2 * (3 ^ (3 * N ^ 2) * K) * (2 * (2 * hilbertBound 3 d) + 1)
      ≤ 2 * (2 ^ (6 * P) * 2 ^ P) * 2 ^ (3 + P) := by gcongr
    _ = 2 ^ (4 + 8 * P) := by
      rw [← pow_add, ← pow_succ', ← pow_add,
        show 6 * P + P + 1 + (3 + P) = 4 + 8 * P by omega]
    _ ≤ 2 ^ 2 ^ (127 * y) := by
      refine Nat.pow_le_pow_right two_pos ?_
      have : 2 ^ 4 * P ≤ 2 ^ (127 * y) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
      have : 0 < P := pow_pos two_pos _
      omega
    _ ≤ iteratedExp 4 y := by
      rw [iteratedExp_succ 3, iteratedExp_succ 2]
      refine Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)
      rw [iteratedExp_succ 1, iteratedExp_succ 0, iteratedExp_zero]
      have h10 : 2 * y ≤ 2 ^ y := by
        obtain ⟨m, hm⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
        have := (Nat.lt_two_pow_self : m < 2 ^ m)
        rw [hm, pow_succ]
        omega
      calc 127 * y ≤ 2 ^ y * 2 ^ y := Nat.mul_le_mul (le_trans (by norm_num : 127 ≤ 2 ^ 10)
            (Nat.pow_le_pow_right two_pos (by omega))) hy
        _ = 2 ^ (2 * y) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right two_pos h10

open Classical in
/-- **A side with a nonzero period has a small one.** -/
theorem exists_small_mem_sidePeriods {t N : ℕ} {T X : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hP : IsPolyhedronWith t T) (hc : IsTorusChart N T c d) {c' : C(ℂ, T)}
    (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) (hX : IsClosed X) (hTX : T ⊆ X)
    (hfr : frontier X ⊆ T) {k : ℤ × ℤ} (hk : k ∈ sidePeriods c' X) (hk0 : k ≠ 0) :
    ∃ u ∈ sidePeriods c' X, u ≠ 0 ∧
      |u.1| ≤ (iteratedExp 4 (t + N + 10) : ℕ) ∧ |u.2| ≤ (iteratedExp 4 (t + N + 10) : ℕ) := by
  have hcover : IsLatticeCover c' := ⟨fun x => ⟨d x, Subtype.ext (by
    rw [hcc]; exact (hc.section_spec x x.2).1)⟩, fun z z' => by
      rw [← hc.eq_iff, Subtype.ext_iff, hcc, hcc]⟩
  obtain ⟨K, r, hKcard, hK, hint, hKX, hrc, hrm, hrT⟩ := exists_sideComplex hP hX hTX hfr
  set U := ⋃ s ∈ K, convexHull ℝ (s : Set E3)
  have hTU : T ⊆ U := fun x hx => hrT x hx ▸ hrm (hTX hx)
  obtain ⟨lam, hcont, hlam⟩ := exists_weights_of_complex K (fun s hs => (hK s hs).2.2) hint
  -- the maps of integers on the pairs of vertices
  let IsCocycle : (E3 → E3 → ℤ) → Prop := fun w =>
    ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, w a c = w a b + w b c
  let H : (E3 → E3 → ℤ) → E3 → Circle := fun w =>
    if hw : IsCocycle w then (exists_cocycleMap hcont hlam hw).choose else fun _ => 1
  have hHc : ∀ w, ContinuousOn (H w) U := fun w => by
    simp only [H]
    split_ifs with hw
    exacts [(exists_cocycleMap hcont hlam hw).choose_spec.1, continuousOn_const]
  have hHs : ∀ w, IsCocycle w → ∀ s ∈ K, ∀ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set E3),
      H w x = Circle.exp (2 * Real.pi * ∑ b ∈ s, lam x b * (w a b : ℝ)) := fun w hw => by
    simp only [H, dif_pos hw]
    exact (exists_cocycleMap hcont hlam hw).choose_spec.2
  let g : (E3 → E3 → ℤ) → C(T, Circle) := fun w =>
    ⟨T.domRestrict (H w), ((hHc w).mono hTU).domRestrict⟩
  have hgadd : ∀ w v, IsCocycle w → IsCocycle v →
      periods c' (g (w + v)) = periods c' (g w) + periods c' (g v) := by
    intro w v hw hv
    have hwv : IsCocycle (w + v) := fun s hs a ha b hb e he => by
      simp only [Pi.add_apply, hw s hs a ha b hb e he, hv s hs a ha b hb e he]
      ring
    rw [← hcover.periods_mul]
    refine congrArg (periods c') (ContinuousMap.ext fun x => ?_)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hTU x.2)
    obtain ⟨a, ha, -⟩ := exists_support_vertex hlam hs hxs
    show H (w + v) x = H w x * H v x
    rw [hHs _ hwv s hs a ha _ hxs, hHs _ hw s hs a ha _ hxs, hHs _ hv s hs a ha _ hxs,
      ← Circle.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, Int.cast_add, mul_add]
  have hmem : ∀ w, periods c' (g w) ∈ sidePeriods c' X := fun w =>
    ⟨fun x => H w (r x), g w, (hHc w).comp hrc.continuousOn hrm,
      fun x => congrArg (H w) (hrT x x.2).symm, rfl⟩
  -- the given period comes from such integers
  obtain ⟨f, g₀, hf, hg₀, rfl⟩ := hk
  obtain ⟨w₀, hw₀, hdiff⟩ := exists_cocycle_of_map hcont hlam hint (hf.mono hKX)
  obtain ⟨ψ, hψ, hψf⟩ := hdiff (H w₀) (hHs w₀ hw₀)
  have hper : periods c' (g w₀) = periods c' g₀ := by
    let e : C(T, Circle) := ⟨fun x => Circle.exp (2 * Real.pi * ψ x),
      Circle.exp.continuous.comp (continuous_const.mul (hψ.mono hTU).domRestrict)⟩
    have he : periods c' e = 0 :=
      hcover.periods_eq_zero_of_lift (hψ.mono hTU) fun x => rfl
    rw [show g₀ = e * g w₀ from ContinuousMap.ext fun x => by
      rw [hg₀]; exact (hψf _ (hTU x.2)).symm, hcover.periods_mul, he, zero_add]
  -- the natural solutions
  set W := K.biUnion id
  have hmemW : ∀ s ∈ K, ∀ v ∈ s, v ∈ W := fun s hs v hv => Finset.mem_biUnion.2 ⟨s, hs, hv⟩
  let wx : ((W × W) ⊕ (W × W) → ℕ) → E3 → E3 → ℤ := fun x a b =>
    if h : a ∈ W ∧ b ∈ W then (x (.inl (⟨a, h.1⟩, ⟨b, h.2⟩)) : ℤ) - x (.inr (⟨a, h.1⟩, ⟨b, h.2⟩))
    else 0
  let row : W × W × W → W × W → ℤ := fun q p => (if p = (q.1, q.2.2) then 1 else 0) -
    (if p = (q.1, q.2.1) then 1 else 0) - if p = (q.2.1, q.2.2) then 1 else 0
  let L : List ((W × W) ⊕ (W × W) → ℤ) :=
    ((Finset.univ.filter fun q : W × W × W =>
      ∃ s ∈ K, (q.1 : E3) ∈ s ∧ (q.2.1 : E3) ∈ s ∧ (q.2.2 : E3) ∈ s).toList).map
        fun q => Sum.elim (row q) (-row q)
  have hL : ∀ a ∈ L, ∀ i, |a i| ≤ ((3 : ℕ) : ℤ) := by
    intro a ha i
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
    rcases i with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, row, abs_neg] <;>
      (split_ifs <;> norm_num)
  have hsol : ∀ x, SolvesAll L x ↔ IsCocycle (wx x) := by
    intro x
    have hrow : ∀ q : W × W × W, ∑ i, Sum.elim (row q) (-row q) i * (x i : ℤ) =
        wx x q.1 q.2.2 - wx x q.1 q.2.1 - wx x q.2.1 q.2.2 := fun q => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, row, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, wx]
      simp only [Finset.coe_mem, and_self, dite_true, Subtype.coe_eta]
      ring
    refine ⟨fun h s hs a ha b hb e he => ?_, fun h a ha => ?_⟩
    · have := h _ (List.mem_map.2 ⟨(⟨a, hmemW s hs a ha⟩, ⟨b, hmemW s hs b hb⟩,
        ⟨e, hmemW s hs e he⟩), Finset.mem_toList.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, s, hs, ha, hb, he⟩), rfl⟩)
      rw [hrow] at this
      linarith
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, hs, h1, h2, h3⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hq)).2
      rw [hrow, h s hs _ h1 _ h2 _ h3]
      ring
  let x₀ : (W × W) ⊕ (W × W) → ℕ := Sum.elim (fun p => (w₀ p.1 p.2).toNat)
    fun p => (-w₀ p.1 p.2).toNat
  have hwx₀ : ∀ a ∈ W, ∀ b ∈ W, wx x₀ a b = w₀ a b := fun a ha b hb => by
    simp only [wx, x₀, dif_pos (show a ∈ W ∧ b ∈ W from ⟨ha, hb⟩), Sum.elim_inl, Sum.elim_inr,
      Int.toNat_sub_toNat_neg]
  have hx₀ : IsCocycle (wx x₀) := fun s hs a ha b hb e he => by
    rw [hwx₀ _ (hmemW s hs a ha) _ (hmemW s hs e he), hwx₀ _ (hmemW s hs a ha) _ (hmemW s hs b hb),
      hwx₀ _ (hmemW s hs b hb) _ (hmemW s hs e he), hw₀ s hs a ha b hb e he]
  have hx₀0 : periods c' (g (wx x₀)) ≠ 0 := by
    rw [show g (wx x₀) = g w₀ from ContinuousMap.ext fun x => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hTU x.2)
      obtain ⟨a, ha, -⟩ := exists_support_vertex hlam hs hxs
      show H (wx x₀) x = H w₀ x
      rw [hHs _ hx₀ s hs a ha _ hxs, hHs _ hw₀ s hs a ha _ hxs,
        Finset.sum_congr rfl fun b hb => by
          rw [hwx₀ _ (hmemW s hs a ha) _ (hmemW s hs b hb)]], hper]
    exact hk0
  obtain ⟨y, hy, hy0, hyle⟩ := exists_small_solution_ne_zero hL
    (fun x => periods c' (g (wx x))) (fun y z hy hz => by
      rw [← hgadd _ _ ((hsol y).1 hy) ((hsol z).1 hz)]
      refine congrArg (fun w => periods c' (g w)) (funext fun a => funext fun b => ?_)
      simp only [wx, Pi.add_apply]
      split_ifs
      · push_cast
        ring
      · rfl) ((hsol x₀).2 hx₀) hx₀0
  refine ⟨_, hmem (wx y), hy0, ?_⟩
  set Hb := hilbertBound 3 (Fintype.card ((W × W) ⊕ (W × W)))
  have hM : ∀ a b, |wx y a b| ≤ ((2 * Hb : ℕ) : ℤ) := fun a b => by
    simp only [wx]
    split_ifs with h
    · have h1 := hyle (.inl (⟨a, h.1⟩, ⟨b, h.2⟩))
      have h2 := hyle (.inr (⟨a, h.1⟩, ⟨b, h.2⟩))
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · simp
  have hW : W.card ≤ 4 * K.card :=
    (Finset.card_biUnion_le_card_mul _ _ 4 fun s hs => (hK s hs).2.1).trans_eq (mul_comm _ _)
  obtain ⟨h1, h2⟩ := abs_periods_le_of_cocycle hcont hlam hc hcc hTU hM
    (hHs _ ((hsol y).1 hy)) (g := g (wx y)) fun _ => rfl
  rw [finrank_euclideanSpace_fin] at h1 h2
  have hb := sideBound_le (N := N) hKcard (d := Fintype.card ((W × W) ⊕ (W × W))) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, sq]
    gcongr)
  exact ⟨h1.trans (by exact_mod_cast hb), h2.trans (by exact_mod_cast hb)⟩

end LowDimensionalTopology.Tower
