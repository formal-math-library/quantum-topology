/-
One stage of Bing shrinking in a solid torus.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkTwist
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Int.GCD

/-!
# One stage of Bing shrinking in a solid torus

A map `G` of the solid torus `AddCircle 1 × D` is interlaced at most `n` times for two sets `A`
and `B` when at most `2 * n` slabs of the torus alternately miss `A` and `B`. A torus folded over
an arc of the circle, the arc carried by a twist onto `m` consecutive slabs, is interlaced at most
`m - 1` times. So a stage of Bing doubling lowers the number by one, and a stage of Whitehead
doubling at most doubles it.

Route: Bing's rotation of the clasps, with the meridional discs replaced by slabs.
-/

noncomputable section

open Set Function

namespace TopologicalFour.Skyscraper

variable {D X : Type*}

/-- The slabs of `G` over `S` with ends at the `c j` alternately miss `A` and `B`. -/
def IsSlabCut (A B : Set X) (G : AddCircle (1 : ℝ) × D → X) (S : Set D) (m : ℕ) (c : ℤ → ℝ) :
    Prop :=
  StrictMono c ∧ (∀ j, c (j + 2 * m) = c j + 1) ∧
    ∀ j, ∀ t ∈ Icc (c j) (c (j + 1)), ∀ x ∈ S,
      (Even j → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
        (Odd j → G ((t : AddCircle (1 : ℝ)), x) ∉ B)

/-- `G` over `S` is interlaced at most `n` times for `A` and `B`: it misses one of them, or it is
cut into at most `2 * n` slabs which alternately miss them. -/
def Interlaced (A B : Set X) (G : AddCircle (1 : ℝ) × D → X) (S : Set D) (n : ℕ) : Prop :=
  ((∀ θ, ∀ x ∈ S, G (θ, x) ∉ A) ∨ ∀ θ, ∀ x ∈ S, G (θ, x) ∉ B) ∨
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ ∃ c, IsSlabCut A B G S m c

/-- `b` is a torus in the solid torus, inside `S`, whose core at `o` is folded over the arc from
`p` to `q`: it stays anyhow within `η` of the two ends while it turns and runs monotonically in
between.  The parameter of the torus may start at any `s`. -/
def IsFolded (S : Set D) (o : D) (b : AddCircle (1 : ℝ) × D → AddCircle (1 : ℝ) × D) (p q η : ℝ) :
    Prop :=
  (∀ z, (b z).2 ∈ S) ∧ ∃ (s : ℝ) (Θ : ℝ → ℝ),
    (∀ t : ℝ, (b (((t + s : ℝ) : AddCircle (1 : ℝ)), o)).1 = (Θ t : AddCircle (1 : ℝ))) ∧
    Continuous Θ ∧
    (∀ t ∈ Icc (-1 / 8 : ℝ) (1 / 8), Θ t ∈ Icc (p - η) (p + η)) ∧
    (∀ t ∈ Icc (3 / 8 : ℝ) (5 / 8), Θ t ∈ Icc (q - η) (q + η)) ∧
    MonotoneOn Θ (Icc (1 / 8) (3 / 8)) ∧ AntitoneOn Θ (Icc (5 / 8) (7 / 8)) ∧
    Θ (7 / 8) ∈ Icc (p - η) (p + η)

theorem Interlaced.mono {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S S' : Set D} {n n' : ℕ}
    (h : Interlaced A B G S n) (hS : S' ⊆ S) (hn : n ≤ n') : Interlaced A B G S' n' := by
  rcases h with (h | h) | ⟨m, h1, h2, c, hc, hp, hs⟩
  · exact Or.inl (Or.inl fun θ x hx => h θ x (hS hx))
  · exact Or.inl (Or.inr fun θ x hx => h θ x (hS hx))
  · exact Or.inr ⟨m, h1, h2.trans hn, c, hc, hp, fun j t ht x hx => hs j t ht x (hS hx)⟩

theorem interlaced_zero {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S : Set D}
    (h : Interlaced A B G S 0) :
    (∀ θ, ∀ x ∈ S, G (θ, x) ∉ A) ∨ ∀ θ, ∀ x ∈ S, G (θ, x) ∉ B := by
  rcases h with h | ⟨m, h1, h2, -⟩
  · exact h
  · omega

theorem IsSlabCut.shift {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S : Set D} {m : ℕ}
    {c : ℤ → ℝ} (h : IsSlabCut A B G S m c) (k : ℤ) :
    (Even k → IsSlabCut A B G S m fun j => c (j + k)) ∧
      (Odd k → IsSlabCut B A G S m fun j => c (j + k)) := by
  obtain ⟨hc, hp, hs⟩ := h
  have h1 : StrictMono fun j => c (j + k) := fun i j hij => hc (by omega)
  have h2 : ∀ j, c (j + 2 * m + k) = c (j + k) + 1 := fun j => by
    rw [show j + 2 * (m : ℤ) + k = j + k + 2 * m by ring]; exact hp _
  constructor <;> intro hk <;> refine ⟨h1, h2, fun j t ht x hx => ?_⟩ <;>
    (have h3 := hs (j + k) t (by rwa [show j + k + 1 = j + 1 + k by ring]) x hx)
  · exact ⟨fun hj => h3.1 (hj.add hk), fun hj => h3.2 (hj.add_even hk)⟩
  · exact ⟨fun hj => h3.2 (hj.add_odd hk), fun hj => h3.1 (hj.add_odd hk)⟩

theorem Interlaced.symm {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S : Set D} {n : ℕ}
    (h : Interlaced A B G S n) : Interlaced B A G S n := by
  rcases h with h | ⟨m, h1, h2, c, hc⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨m, h1, h2, _, (hc.shift 1).2 odd_one⟩

lemma IsSlabCut.add_mul {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S : Set D} {m : ℕ}
    {c : ℤ → ℝ} (h : IsSlabCut A B G S m c) (j k : ℤ) : c (j + 2 * m * k) = c j + k := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [show j + 2 * (m : ℤ) * ((i : ℤ) + 1) = j + 2 * m * i + 2 * m by ring, h.2.1, ih]
    push_cast; ring
  | pred i ih =>
    have := h.2.1 (j + 2 * m * (-i - 1))
    rw [show j + 2 * (m : ℤ) * (-i - 1) + 2 * m = j + 2 * m * -i by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- Cuts on one period give slabs all round the circle. -/
theorem exists_slabCut {A B : Set X} {G : AddCircle (1 : ℝ) × D → X} {S : Set D} {m : ℕ}
    (hm : 1 ≤ m) (e : ℕ → ℝ) (he : ∀ r < 2 * m, e r < e (r + 1)) (he1 : e (2 * m) = e 0 + 1)
    (hs : ∀ r < 2 * m, ∀ t ∈ Icc (e r) (e (r + 1)), ∀ x ∈ S,
      (Even r → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
        (Odd r → G ((t : AddCircle (1 : ℝ)), x) ∉ B)) :
    ∃ c, IsSlabCut A B G S m c ∧ c 0 = e 0 := by
  let M : ℤ := 2 * m
  have hM : 0 < M := by positivity
  let c : ℤ → ℝ := fun j => e (j % M).toNat + (j / M : ℤ)
  have hsplit : ∀ j : ℤ, ∃ (r : ℕ) (k : ℤ), r < 2 * m ∧ j = r + M * k ∧
      c j = e r + k ∧ c (j + 1) = e (r + 1) + k := by
    intro j
    refine ⟨(j % M).toNat, j / M, ?_, ?_, rfl, ?_⟩
    · have := Int.emod_lt_of_pos j hM
      have := Int.emod_nonneg j hM.ne'
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg j hM.ne'), Int.emod_add_mul_ediv]
    · have h0 := Int.emod_nonneg j hM.ne'
      have h1 := Int.emod_lt_of_pos j hM
      have h2 := Int.emod_add_mul_ediv j M
      rcases (Int.add_one_le_iff.2 h1).lt_or_eq with h | h
      · obtain ⟨hd, hr⟩ := (Int.ediv_emod_unique hM).2
          (⟨by linarith, by omega, h⟩ :
            (j % M + 1) + M * (j / M) = j + 1 ∧ 0 ≤ j % M + 1 ∧ j % M + 1 < M)
        show e _ + _ = _
        rw [hd, hr, show (j % M + 1).toNat = (j % M).toNat + 1 by omega]
      · obtain ⟨hd, hr⟩ := (Int.ediv_emod_unique hM).2
          (⟨by linarith, le_rfl, hM⟩ :
            0 + M * (j / M + 1) = j + 1 ∧ (0 : ℤ) ≤ 0 ∧ 0 < M)
        show e _ + _ = _
        rw [hd, hr, show (j % M).toNat + 1 = 2 * m by omega, he1]
        push_cast
        ring
  refine ⟨c, ⟨strictMono_int_of_lt_succ fun j => ?_, fun j => ?_, fun j t ht x hx => ?_⟩, ?_⟩
  · obtain ⟨r, k, hr, -, h1, h2⟩ := hsplit j
    rw [h1, h2]
    linarith [he r hr]
  · show e ((j + M) % M).toNat + (((j + M) / M : ℤ) : ℝ) = _
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hM.ne']
    push_cast
    ring
  · obtain ⟨r, k, hr, hj, h1, h2⟩ := hsplit j
    rw [h1, h2] at ht
    have h3 := hs r hr (t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    have h4 : ((t - k : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by simp
    rw [h4] at h3
    have hpar : Even j ↔ Even r := by simp [hj, M, parity_simps]
    exact ⟨fun h => h3.1 (hpar.1 h),
      fun h => h3.2 (Nat.not_even_iff_odd.1 fun hr => Int.not_even_iff_odd.2 h (hpar.2 hr))⟩
  · simp [c]

variable [TopologicalSpace D] [TopologicalSpace X]

/-- Slabs which miss closed sets still miss them after a slight thickening. -/
theorem IsSlabCut.exists_margin [CompactSpace D] {A B : Set X} {G : AddCircle (1 : ℝ) × D → X}
    {S : Set D} {m : ℕ} {c : ℤ → ℝ} (hA : IsClosed A) (hB : IsClosed B) (hG : Continuous G)
    (hS : IsClosed S) (hm : 1 ≤ m) (h : IsSlabCut A B G S m c) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ j, c j + δ < c (j + 1) - δ) ∧
      ∀ j, ∀ t ∈ Icc (c j - δ) (c (j + 1) + δ), ∀ x ∈ S,
        (Even j → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
          (Odd j → G ((t : AddCircle (1 : ℝ)), x) ∉ B) := by
  have hopen : ∀ E : Set X, IsClosed E →
      IsOpen {t : ℝ | ∀ x ∈ S, G ((t : AddCircle (1 : ℝ)), x) ∉ E} := by
    intro E hE
    have hc : IsClosed {p : ℝ × D | p.2 ∈ S ∧ G ((p.1 : AddCircle (1 : ℝ)), p.2) ∈ E} :=
      (hS.preimage continuous_snd).inter
        (hE.preimage (hG.comp (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
          continuous_snd)))
    have := (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl
    convert this using 1
    ext t
    simp
  have key : ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ 2 * δ < c (r + 1) - c r ∧
      ∀ t ∈ Icc (c r - δ) (c (r + 1) + δ), ∀ x ∈ S,
        (Even (r : ℤ) → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
          (Odd (r : ℤ) → G ((t : AddCircle (1 : ℝ)), x) ∉ B) := by
    intro r
    have hlt : c r < c (r + 1) := h.1 (by omega)
    obtain ⟨E, hE, hEs⟩ : ∃ E, IsClosed E ∧
        (Even (r : ℤ) ∧ E = A ∨ Odd (r : ℤ) ∧ E = B) := by
      rcases Int.even_or_odd (r : ℤ) with hr | hr
      · exact ⟨A, hA, Or.inl ⟨hr, rfl⟩⟩
      · exact ⟨B, hB, Or.inr ⟨hr, rfl⟩⟩
    have hsub : Icc (c r) (c (r + 1)) ⊆ {t : ℝ | ∀ x ∈ S, G ((t : AddCircle (1 : ℝ)), x) ∉ E} := by
      intro t ht x hx
      rcases hEs with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
      · exact (h.2.2 r t ht x hx).1 hr
      · exact (h.2.2 r t ht x hx).2 hr
    obtain ⟨ε, hε, hεsub⟩ := isCompact_Icc.exists_thickening_subset_open (hopen E hE) hsub
    refine ⟨min (ε / 2) ((c (r + 1) - c r) / 4), lt_min (by linarith) (by linarith),
      by linarith [min_le_right (ε / 2) ((c (r + 1) - c r) / 4)], fun t ht x hx => ?_⟩
    have hnear : t ∈ Metric.thickening ε (Icc (c r) (c (r + 1))) := by
      have h2 := min_le_left (ε / 2) ((c (r + 1) - c r) / 4)
      rw [Metric.mem_thickening_iff]
      rcases le_total t (c r) with h1 | h1
      · exact ⟨c r, ⟨le_rfl, hlt.le⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1]⟩
      rcases le_total t (c (r + 1)) with h3 | h3
      · exact ⟨t, ⟨h1, h3⟩, by simpa using hε⟩
      · exact ⟨c (r + 1), ⟨hlt.le, le_rfl⟩,
          by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]⟩
    rcases hEs with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · exact ⟨fun _ => hεsub hnear x hx, fun ho => absurd hr (Int.not_even_iff_odd.2 ho)⟩
    · exact ⟨fun he => absurd he (Int.not_even_iff_odd.2 hr), fun _ => hεsub hnear x hx⟩
  choose δ hδ hgap hδs using key
  obtain ⟨r₀, -, hmin⟩ :=
    (Finset.range (2 * m)).exists_min_image δ ⟨0, Finset.mem_range.2 (by omega)⟩
  have hM : (0 : ℤ) < 2 * m := by omega
  have hsplit : ∀ j : ℤ, ∃ (r : ℕ) (k : ℤ), r < 2 * m ∧ (Even j ↔ Even (r : ℤ)) ∧
      c j = c r + k ∧ c (j + 1) = c (r + 1) + k := by
    intro j
    have h0 := Int.emod_nonneg j hM.ne'
    have h1 := Int.emod_lt_of_pos j hM
    have hj : ((j % (2 * (m : ℤ))).toNat : ℤ) + 2 * m * (j / (2 * m)) = j := by
      rw [Int.toNat_of_nonneg h0, Int.emod_add_mul_ediv]
    refine ⟨(j % (2 * (m : ℤ))).toNat, j / (2 * m), by omega, ?_, ?_, ?_⟩
    · conv_lhs => rw [← hj]
      simp [parity_simps]
    · conv_lhs => rw [← hj]
      exact h.add_mul _ _
    · conv_lhs => rw [← hj, add_right_comm]
      exact h.add_mul _ _
  refine ⟨δ r₀, hδ r₀, fun j => ?_, fun j t ht x hx => ?_⟩
  · obtain ⟨r, k, hr, -, h1, h2⟩ := hsplit j
    rw [h1, h2]
    linarith [hmin r (Finset.mem_range.2 hr), hgap r]
  · obtain ⟨r, k, hr, hpar, h1, h2⟩ := hsplit j
    rw [h1, h2] at ht
    have h3 := hmin r (Finset.mem_range.2 hr)
    have h4 := hδs r (t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    rw [show ((t - k : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) by simp] at h4
    refine ⟨fun he => h4.1 (hpar.1 he), fun ho => h4.2 (Int.not_even_iff_odd.1 fun he => ?_)⟩
    exact Int.not_even_iff_odd.2 ho (hpar.2 he)

omit [TopologicalSpace D] [TopologicalSpace X] in
/-- A torus folded over an arc which a twist carries onto `m` consecutive slabs. -/
theorem interlaced_of_isFolded {A B : Set X} {G : AddCircle (1 : ℝ) × D → X}
    {h : AddCircle (1 : ℝ) × D → AddCircle (1 : ℝ) × D}
    {b : AddCircle (1 : ℝ) × D → AddCircle (1 : ℝ) × D} {K : Set D} {o : D} {φ : ℝ → ℝ}
    {p q η δ : ℝ} {m : ℕ} {c : ℤ → ℝ} (hm : 1 ≤ m)
    (hφc : Continuous φ) (hφ : Monotone φ)
    (hh : ∀ (t : ℝ), ∀ x ∈ K, h ((t : AddCircle (1 : ℝ)), x) = ((φ t : AddCircle (1 : ℝ)), x))
    (hb : IsFolded K o b p q η) (hc : StrictMono c) (hgap : ∀ j, c j + δ < c (j + 1) - δ)
    (hδ : 0 < δ)
    (hs : ∀ j, ∀ t ∈ Icc (c j - δ) (c (j + 1) + δ), ∀ x ∈ K,
      (Even j → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
        (Odd j → G ((t : AddCircle (1 : ℝ)), x) ∉ B))
    (hp0 : c 0 - δ ≤ φ (p - η)) (hp1 : φ (p + η) ≤ c 0 + δ)
    (hq0 : c m - δ ≤ φ (q - η)) (hq1 : φ (q + η) ≤ c m + δ) :
    Interlaced A B (G ∘ h ∘ b) {o} (m - 1) := by
  obtain ⟨hbS, s, Θ, hΘ, hΘc, hP, hQ, hup, hdn, h78⟩ := hb
  let ψ : ℝ → ℝ := fun t => φ (Θ t)
  have hψc : Continuous ψ := hφc.comp hΘc
  have inP : ∀ t, Θ t ∈ Icc (p - η) (p + η) → ψ t ∈ Icc (c 0 - δ) (c 0 + δ) := fun t ht =>
    ⟨hp0.trans (hφ ht.1), (hφ ht.2).trans hp1⟩
  have inQ : ∀ t, Θ t ∈ Icc (q - η) (q + η) → ψ t ∈ Icc (c m - δ) (c m + δ) := fun t ht =>
    ⟨hq0.trans (hφ ht.1), (hφ ht.2).trans hq1⟩
  have hψ1 := inP _ (hP (1 / 8) ⟨by norm_num, le_rfl⟩)
  have hψ3 := inQ _ (hQ (3 / 8) ⟨le_rfl, by norm_num⟩)
  have hψ5 := inQ _ (hQ (5 / 8) ⟨by norm_num, le_rfl⟩)
  have hψ7 := inP _ h78
  have hψup : MonotoneOn ψ (Icc (1 / 8) (3 / 8)) := fun a ha b hb hab => hφ (hup ha hb hab)
  have hψdn : AntitoneOn ψ (Icc (5 / 8) (7 / 8)) := fun a ha b hb hab => hφ (hdn ha hb hab)
  have eval : ∀ t : ℝ, ∃ y ∈ K,
      (G ∘ h ∘ b) (((t + s : ℝ) : AddCircle (1 : ℝ)), o) = G ((ψ t : AddCircle (1 : ℝ)), y) := by
    intro t
    refine ⟨_, hbS (((t + s : ℝ) : AddCircle (1 : ℝ)), o), ?_⟩
    have : b (((t + s : ℝ) : AddCircle (1 : ℝ)), o) =
        ((Θ t : AddCircle (1 : ℝ)), (b (((t + s : ℝ) : AddCircle (1 : ℝ)), o)).2) :=
      Prod.ext (hΘ t) rfl
    simp only [comp_apply]
    rw [this, hh _ _ (hbS _)]
  rcases hm.eq_or_lt with rfl | hm2
  · refine Or.inl (Or.inl fun θ x hx => ?_)
    obtain rfl : x = o := hx
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (-1 / 8 : ℝ) (7 / 8),
        ((t + s : ℝ) : AddCircle (1 : ℝ)) = θ := by
      refine ⟨AddCircle.equivIco 1 (-1 / 8) (θ - (s : AddCircle (1 : ℝ))), ?_, ?_⟩
      · have := (AddCircle.equivIco (1 : ℝ) (-1 / 8) (θ - (s : AddCircle (1 : ℝ)))).2
        exact ⟨this.1, by linarith [this.2]⟩
      · rw [AddCircle.coe_add, AddCircle.coe_equivIco, sub_add_cancel]
    obtain ⟨y, hy, heq⟩ := eval t
    rw [heq]
    refine (hs 0 _ ?_ y hy).1 ⟨0, rfl⟩
    have hc01 := hc (show (0 : ℤ) < 1 by norm_num)
    simp only [Nat.cast_one] at hψ3 hψ5
    rw [zero_add]
    rcases le_total t (1 / 8) with h1 | h1
    · have := inP t (hP t ⟨ht.1, h1⟩)
      exact ⟨this.1, by linarith [this.2]⟩
    rcases le_total t (3 / 8) with h2 | h2
    · exact ⟨hψ1.1.trans (hψup ⟨le_rfl, by norm_num⟩ ⟨h1, h2⟩ h1),
        (hψup ⟨h1, h2⟩ ⟨by norm_num, le_rfl⟩ h2).trans hψ3.2⟩
    rcases le_total t (5 / 8) with h3 | h3
    · have := inQ t (hQ t ⟨h2, h3⟩)
      simp only [Nat.cast_one] at this
      exact ⟨by linarith [this.1], this.2⟩
    · exact ⟨hψ7.1.trans (hψdn ⟨h3, ht.2⟩ ⟨by norm_num, le_rfl⟩ ht.2),
        (hψdn ⟨le_rfl, by norm_num⟩ ⟨h3, ht.2⟩ h3).trans hψ5.2⟩
  have hT : ∀ j : ℕ, 1 ≤ j → j < m → ∃ u v : ℝ, u ∈ Ioo (1 / 8 : ℝ) (3 / 8) ∧
      v ∈ Ioo (5 / 8 : ℝ) (7 / 8) ∧ ψ u = c j ∧ ψ v = c j := by
    intro j hj1 hj2
    have h1 : c ((0 : ℤ) + 1) ≤ c j := hc.monotone (by omega)
    have h2 : c ((j : ℤ) + 1) ≤ c m := hc.monotone (by omega)
    have h3 := hgap 0
    have h4 := hgap j
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)
      hψc.continuousOn ⟨show ψ (1 / 8) < c j by linarith [hψ1.2],
        show c j < ψ (3 / 8) by linarith [hψ3.1]⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo' (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8)
      hψc.continuousOn ⟨show ψ (7 / 8) < c j by linarith [hψ7.2],
        show c j < ψ (5 / 8) by linarith [hψ5.1]⟩
    exact ⟨u, v, hu, hv, hu', hv'⟩
  choose! u v hu hv hψu hψv using hT
  have humono : ∀ i j, 1 ≤ i → i < j → j < m → u i < u j := by
    intro i j h1 h2 h3
    by_contra! hle
    have h4 := hψup (Ioo_subset_Icc_self (hu j (by omega) h3))
      (Ioo_subset_Icc_self (hu i h1 (by omega))) hle
    rw [hψu i h1 (by omega), hψu j (by omega) h3] at h4
    exact (hc (show (i : ℤ) < j by omega)).not_ge h4
  have hvmono : ∀ i j, 1 ≤ i → i < j → j < m → v j < v i := by
    intro i j h1 h2 h3
    by_contra! hle
    have h4 := hψdn (Ioo_subset_Icc_self (hv i h1 (by omega)))
      (Ioo_subset_Icc_self (hv j (by omega) h3)) hle
    rw [hψv i h1 (by omega), hψv j (by omega) h3] at h4
    exact (hc (show (i : ℤ) < j by omega)).not_ge h4
  let e : ℕ → ℝ := fun r =>
    if r = 0 then v 1 - 1 else if r < m then u r else v (2 * m - 1 - r)
  have he0 : e 0 = v 1 - 1 := if_pos rfl
  have helow : ∀ r, 1 ≤ r → r < m → e r = u r := fun r h1 h2 => by
    simp only [e, if_neg (by omega : ¬r = 0), if_pos h2]
  have hehigh : ∀ r, m ≤ r → e r = v (2 * m - 1 - r) := fun r h1 => by
    simp only [e, if_neg (by omega : ¬r = 0), if_neg (by omega : ¬r < m)]
  refine Or.inr ⟨m - 1, by omega, le_rfl, ?_⟩
  suffices H : _ ∧ _ ∧ _ by
    exact (exists_slabCut (S := {o}) (m := m - 1) (by omega) (fun r => e r + s) H.1 H.2.1
      H.2.2).imp fun _ hc' => hc'.1
  refine ⟨fun r hr => add_lt_add_left (?_ : e r < e (r + 1)) s, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [he0, helow 1 le_rfl hm2]; linarith [(hu 1 le_rfl hm2).1, (hv 1 le_rfl hm2).2]
    rcases lt_or_ge (r + 1) m with h1 | h1
    · rw [helow r hr0 (by omega), helow (r + 1) (by omega) h1]
      exact humono r (r + 1) hr0 (by omega) h1
    rcases lt_or_ge r m with h2 | h2
    · rw [helow r hr0 h2, hehigh (r + 1) h1]
      linarith [(hu r hr0 h2).2, (hv (2 * m - 1 - (r + 1)) (by omega) (by omega)).1]
    · rw [hehigh r h2, hehigh (r + 1) (by omega)]
      exact hvmono _ _ (by omega) (by omega) (by omega)
  · show e (2 * (m - 1)) + s = e 0 + s + 1
    rw [he0, hehigh _ (by omega), show 2 * m - 1 - 2 * (m - 1) = 1 by omega]; ring
  intro r hr t₀ ht₀ x hx
  obtain ⟨t, rfl⟩ : ∃ t, t₀ = t + s := ⟨t₀ - s, by ring⟩
  have ht : t ∈ Icc (e r) (e (r + 1)) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain rfl : x = o := hx
  have main : ∀ (i : ℕ) (t' : ℝ), (t' : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) →
      (Even r ↔ Even (i : ℤ)) → c i - δ ≤ ψ t' → ψ t' ≤ c (i + 1) + δ →
      (Even r → (G ∘ h ∘ b) (((t + s : ℝ) : AddCircle (1 : ℝ)), x) ∉ A) ∧
        (Odd r → (G ∘ h ∘ b) (((t + s : ℝ) : AddCircle (1 : ℝ)), x) ∉ B) := by
    intro i t' hco hi h1 h2
    obtain ⟨y, hy, heq⟩ := eval t'
    rw [AddCircle.coe_add, ← hco, ← AddCircle.coe_add, heq]
    exact ⟨fun he => (hs i _ ⟨h1, h2⟩ y hy).1 (hi.1 he), fun ho => (hs i _ ⟨h1, h2⟩ y hy).2
      (Int.not_even_iff_odd.1 fun he => Nat.not_even_iff_odd.2 ho (hi.2 he))⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [he0, helow 1 le_rfl hm2] at ht
    have g := hu 1 le_rfl hm2
    have g' := hv 1 le_rfl hm2
    obtain ⟨t', hco, hlo, hhi⟩ : ∃ t' : ℝ,
        (t' : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) ∧ c 0 - δ ≤ ψ t' ∧ ψ t' ≤ c 1 + δ := by
      have hc01 := hc (show (0 : ℤ) < 1 by norm_num)
      rcases lt_or_ge t (-1 / 8) with h1 | h1
      · have ht' : t + 1 ∈ Icc (5 / 8 : ℝ) (7 / 8) := ⟨by linarith [ht.1, g'.1], by linarith⟩
        have k1 := hψdn ht' ⟨by norm_num, le_rfl⟩ ht'.2
        have k2 := hψdn (Ioo_subset_Icc_self g') ht' (by linarith [ht.1])
        rw [hψv 1 le_rfl hm2, Nat.cast_one] at k2
        exact ⟨t + 1, by simp, by linarith [hψ7.1], by linarith⟩
      rcases le_total t (1 / 8) with h2 | h2
      · have := inP t (hP t ⟨h1, h2⟩)
        exact ⟨t, rfl, this.1, by linarith [this.2]⟩
      · have ht' : t ∈ Icc (1 / 8 : ℝ) (3 / 8) := ⟨h2, by linarith [ht.2, g.2]⟩
        have k1 := hψup ⟨le_rfl, by norm_num⟩ ht' h2
        have k2 := hψup ht' (Ioo_subset_Icc_self g) ht.2
        rw [hψu 1 le_rfl hm2, Nat.cast_one] at k2
        exact ⟨t, rfl, by linarith [hψ1.1], by linarith⟩
    exact main 0 t' hco (by simp) hlo (by simpa using hhi)
  rcases lt_or_ge (r + 1) m with h1 | h1
  · rw [helow r hr0 (by omega), helow (r + 1) (by omega) h1] at ht
    have g := Ioo_subset_Icc_self (hu r hr0 (by omega))
    have g' := Ioo_subset_Icc_self (hu (r + 1) (by omega) h1)
    have ht' : t ∈ Icc (1 / 8 : ℝ) (3 / 8) := ⟨g.1.trans ht.1, ht.2.trans g'.2⟩
    have k3 := hψup g ht' ht.1
    have k4 := hψup ht' g' ht.2
    rw [hψu r hr0 (by omega)] at k3
    rw [hψu (r + 1) (by omega) h1, Nat.cast_succ] at k4
    exact main r t rfl (by simp [Int.even_coe_nat]) (by linarith) (by linarith)
  rcases lt_or_ge r m with h2 | h2
  · rw [helow r hr0 h2, hehigh (r + 1) h1, show 2 * m - 1 - (r + 1) = r by omega] at ht
    have g := Ioo_subset_Icc_self (hu r hr0 h2)
    have g' := Ioo_subset_Icc_self (hv r hr0 h2)
    obtain ⟨k3, k4⟩ : c r - δ ≤ ψ t ∧ ψ t ≤ c m + δ := by
      have hrm := hgap r
      have hrm' : c ((r : ℤ) + 1) ≤ c m := hc.monotone (by omega)
      rcases le_total t (3 / 8) with h3 | h3
      · have ht' : t ∈ Icc (1 / 8 : ℝ) (3 / 8) := ⟨g.1.trans ht.1, h3⟩
        have := hψu r hr0 h2 ▸ hψup g ht' ht.1
        exact ⟨by linarith, (hψup ht' ⟨by norm_num, le_rfl⟩ h3).trans hψ3.2⟩
      rcases le_total t (5 / 8) with h4 | h4
      · have := inQ t (hQ t ⟨h3, h4⟩)
        exact ⟨by linarith [this.1], this.2⟩
      · have ht' : t ∈ Icc (5 / 8 : ℝ) (7 / 8) := ⟨h4, ht.2.trans g'.2⟩
        have := hψv r hr0 h2 ▸ hψdn ht' g' ht.2
        exact ⟨by linarith, (hψdn ⟨le_rfl, by norm_num⟩ ht' h4).trans hψ5.2⟩
    rw [show m = r + 1 by omega, Nat.cast_succ] at k4
    exact main r t rfl (by simp [Int.even_coe_nat]) k3 k4
  · rw [hehigh r h2, hehigh (r + 1) (by omega)] at ht
    obtain ⟨i, hi⟩ : ∃ i, i = 2 * m - 1 - (r + 1) := ⟨_, rfl⟩
    rw [← hi, show 2 * m - 1 - r = i + 1 by omega] at ht
    have g := Ioo_subset_Icc_self (hv i (by omega) (by omega))
    have g' := Ioo_subset_Icc_self (hv (i + 1) (by omega) (by omega))
    have ht' : t ∈ Icc (5 / 8 : ℝ) (7 / 8) := ⟨g'.1.trans ht.1, ht.2.trans g.2⟩
    have k3 := hψdn ht' g ht.2
    have k4 := hψdn g' ht' ht.1
    rw [hψv i (by omega) (by omega)] at k3
    rw [hψv (i + 1) (by omega) (by omega), Nat.cast_succ] at k4
    refine main i t rfl ?_ (by linarith) (by linarith)
    rw [Int.even_coe_nat, Nat.even_iff, Nat.even_iff]
    omega

end TopologicalFour.Skyscraper

end
