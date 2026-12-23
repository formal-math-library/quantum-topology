import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapEuler

/-!
# The jump across a level inside a body

Inside `0 ≤ k` a union `A` of components of the level `0` of an angle `θ` meets the edge `k = 0`
where a region `D` of the edge begins, on which `θ` is between `0` and a whole turn. In a simply
connected space a real function turns back once across a narrow slab of `θ` about `A`: outside the
edge it is this step over `D` and zero elsewhere, and inside it is locally the step near `A` and
constant elsewhere, up to whole turns.

## Main definitions

* `Canon.Sutured.lineFoot`, `Canon.Sutured.slabStep`, `Canon.Sutured.IsCap`,
  `Canon.Sutured.IsCapJump`

## Main results

* `Canon.Sutured.IsCap.exists_isCapJump`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The point where the line through a point below the edge meets the edge, and the point itself
above it. -/
def lineFoot (Φ : ℝ → N → N) (k : N → ℝ) (x : N) : N := Φ (max 0 (-k x)) x

/-- A closed and open part `A` of the level `0` of `θ` in the turns in `0 ≤ k`, and a region `D` of
the edge on which `θ` is in the first gap, which is the side `0 < θ` of `A` there and is bounded
by `A`. -/
structure IsCap (k θ : N → ℝ) (A D : Set N) : Prop where
  isClosed : IsClosed A
  subset : A ⊆ {x | 0 ≤ k x ∧ θ x = 0}
  isClosed_rest : IsClosed ({x | 0 ≤ k x ∧ ∃ n : ℤ, θ x = 2 * π * n} \ A)
  subset_edge : D ⊆ {x | k x = 0}
  mem_Ioo : ∀ p ∈ D, θ p ∈ Ioo 0 (2 * π)
  isClosed_union : IsClosed (D ∪ (A ∩ {x | k x = 0}))
  side : ∀ p ∈ A, k p = 0 → ∀ᶠ y in 𝓝 p, k y = 0 → (y ∈ D ↔ 0 < θ y)
  eventually_mem : ∀ p ∈ D, ∀ᶠ y in 𝓝 p, k y = 0 → y ∈ D

/-- The step from `0` to `1` over `[-ε, ε]`. -/
def slabStep (ε v : ℝ) : ℝ := smoothTransition ((v + ε) / (2 * ε))

section slabStep

variable {ε v t : ℝ}

theorem contDiff_slabStep (ε : ℝ) : ContDiff ℝ ∞ (slabStep ε) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem slabStep_mem_Icc (ε v : ℝ) : slabStep ε v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem slabStep_eq_zero (hε : 0 < ε) (hv : v ≤ -ε) : slabStep ε v = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem slabStep_eq_one (hε : 0 < ε) (hv : ε ≤ v) : slabStep ε v = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem slabStep_zero (hε : 0 < ε) : slabStep ε 0 = 1 / 2 := by
  rw [slabStep, show (0 + ε) / (2 * ε) = 1 / 2 by field_simp; ring]
  exact smoothTransition_half

theorem slabStep_mono (hε : 0 < ε) : Monotone (slabStep ε) :=
  smoothTransition.monotone.comp fun v v' h => by gcongr

theorem half_le_slabStep (hε : 0 < ε) (hv : 0 ≤ v) : 1 / 2 ≤ slabStep ε v :=
  slabStep_zero hε ▸ slabStep_mono hε hv

theorem slabStep_le_half (hε : 0 < ε) (hv : v ≤ 0) : slabStep ε v ≤ 1 / 2 :=
  slabStep_zero hε ▸ slabStep_mono hε hv

theorem slabStep_flat (hε : 0 < ε) (hv : ε < |v|) :
    (slabStep ε v = 0 ∨ slabStep ε v = 1) ∧ ∀ᶠ z in 𝓝 v, slabStep ε z = slabStep ε v := by
  rcases lt_abs.1 hv with h | h
  · exact ⟨.inr (slabStep_eq_one hε h.le), (eventually_gt_nhds h).mono fun z hz => by
      rw [slabStep_eq_one hε h.le, slabStep_eq_one hε hz.le]⟩
  · exact ⟨.inl (slabStep_eq_zero hε (by linarith)),
      (eventually_lt_nhds (show v < -ε by linarith)).mono fun z hz => by
        rw [slabStep_eq_zero hε hz.le, slabStep_eq_zero hε (v := v) (by linarith)]⟩

/-- A negative angle in the first gap stays there as part of the step is taken off it. -/
theorem sub_slabStep_neg (hε : 0 < ε) (hε1 : ε < 1) (hv : v ∈ Ioo (-(2 * π)) 0)
    (ht : t ∈ Icc (0 : ℝ) 1) : v - 2 * π * t * slabStep ε v ∈ Ioo (-(2 * π)) 0 := by
  have h01 := slabStep_mem_Icc ε v
  refine ⟨?_, by nlinarith [mul_nonneg ht.1 h01.1, pi_pos, hv.2]⟩
  rcases le_or_gt v (-ε) with h | h
  · rw [slabStep_eq_zero hε h, mul_zero, sub_zero]
    exact hv.1
  · nlinarith [two_le_pi, mul_le_mul ht.2 (slabStep_le_half hε hv.2.le) h01.1 zero_le_one]

/-- A small angle less the step is between minus a turn and zero. -/
theorem sub_slabStep_small (hε : 0 < ε) (hε1 : ε < 1) (hv : |v| < 1) :
    v - 2 * π * slabStep ε v ∈ Ioo (-(2 * π)) 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have hp := two_le_pi
  rcases lt_or_ge v 0 with h | h
  · simpa using sub_slabStep_neg hε hε1 (t := 1) ⟨by linarith, h⟩ ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, by nlinarith [half_le_slabStep hε h]⟩
  rcases h.eq_or_lt with rfl | h0
  · rw [slabStep_zero hε]
    linarith
  · nlinarith [(slabStep_mem_Icc ε v).2]

/-- An angle in the first gap less part of the step is within a turn of zero. -/
theorem sub_slabStep_nonneg (hε : 0 < ε) (hv : v ∈ Ico 0 (2 * π)) (ht : t ∈ Icc (0 : ℝ) 1) :
    v - 2 * π * t * slabStep ε v ∈ Ioo (-(2 * π)) (2 * π) := by
  have h01 := slabStep_mem_Icc ε v
  refine ⟨?_, by nlinarith [mul_nonneg ht.1 h01.1, pi_pos, hv.2]⟩
  rcases hv.1.eq_or_lt with rfl | h0
  · rw [slabStep_zero hε]
    nlinarith [ht.2, two_le_pi]
  · nlinarith [mul_le_mul ht.2 h01.2 h01.1 zero_le_one, pi_pos]

end slabStep

/-- A real function `L` that across the cap is minus a turn times the step: exactly over `D` and `A`
in the band outside the edge, and up to whole turns inside. -/
structure IsCapJump (k θ : N → ℝ) (δ₀ η : ℝ) (Φ : ℝ → N → N) (A D : Set N) (L : N → ℝ)
    (ε d : ℝ) : Prop where
  pos : 0 < ε
  lt_one : ε < 1
  lt_eta : ε < η
  gap : 0 < d
  contMDiffAt : ∀ x, -(δ₀ / 2) < k x → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ L x
  over : ∀ x, k x ∈ Icc (-(δ₀ / 2)) 0 → lineFoot Φ k x ∈ D ∪ A →
    0 ≤ θ x ∧ θ x ≤ 2 * π - d ∧ L x = -(2 * π) * slabStep ε (θ x)
  off : ∀ x, k x ∈ Icc (-(δ₀ / 2)) 0 → lineFoot Φ k x ∉ D ∪ A →
    L x = 0 ∨ θ x ∈ Ioo (-(2 * π)) 0 ∧ L x = -(2 * π) * slabStep ε (θ x)
  inside : ∀ x, 0 ≤ k x → ∃ j : ℤ, (L x = j * (2 * π) ∧ x ∉ A) ∨
    L x = -(2 * π) * slabStep ε (θ x) + j * (2 * π) ∧ |θ x| < 1 ∧
      ((∃ n : ℤ, θ x = 2 * π * n) → x ∈ A)
  locally_eq : ∀ x, -(δ₀ / 2) < k x → ∃ c : ℝ,
    ((∀ᶠ y in 𝓝 x, L y = c + -(2 * π) * slabStep ε (θ y)) ∧ θ x ∈ Ioo (-(2 * π)) (2 * π) ∧
      ((∃ n : ℤ, θ x = 2 * π * n) → lineFoot Φ k x ∈ A)) ∨
    ((∀ᶠ y in 𝓝 x, L y = c) ∧ lineFoot Φ k x ∉ A)

variable {k θ : N → ℝ} {δ₀ δ η M : ℝ} {Φ : ℝ → N → N} {X : (x : N) → TangentSpace (𝓡 3) x}
  {A D : Set N}

namespace IsEdgeLines

/-- The line over a point of the edge has its height as parameter. -/
theorem height_foot (h : IsEdgeLines k θ δ₀ η M Φ X) {p : N} (hp : k p = 0) {s : ℝ}
    (hs : |s| ≤ δ₀) : k (Φ s p) = s := by
  simpa [hp] using h.height p s (by simpa [hp] using (abs_nonneg s).trans hs)
    (by simpa [hp] using hs)

/-- The foot of a point below the edge is on it, and its line leads back to the point. -/
theorem lineFoot_of_mem (h : IsEdgeLines k θ δ₀ η M Φ X) {x : N} (hx : k x ∈ Icc (-δ₀) 0) :
    k (lineFoot Φ k x) = 0 ∧ Φ (k x) (lineFoot Φ k x) = x := by
  have hm : max 0 (-k x) = -k x := max_eq_right (neg_nonneg.2 hx.2)
  refine ⟨?_, by rw [lineFoot, hm, ← h.map_add, add_neg_cancel, h.map_zero]⟩
  rw [lineFoot, hm, h.height x _ (abs_le.2 ⟨hx.1, by linarith [hx.1, hx.2]⟩)
    (by rw [add_neg_cancel, abs_zero]; linarith [hx.1, hx.2]), add_neg_cancel]

/-- A point above the edge is its own foot. -/
theorem lineFoot_of_nonneg (h : IsEdgeLines k θ δ₀ η M Φ X) {x : N} (hx : 0 ≤ k x) :
    lineFoot Φ k x = x := by
  rw [lineFoot, max_eq_left (neg_nonpos.2 hx), h.map_zero]

/-- The foot of a point of a line is where the line starts. -/
theorem lineFoot_line (h : IsEdgeLines k θ δ₀ η M Φ X) {p : N} (hp : k p = 0) {s : ℝ}
    (hs : s ∈ Icc (-δ₀) 0) : lineFoot Φ k (Φ s p) = p := by
  rw [lineFoot, h.height_foot hp (abs_le.2 ⟨hs.1, by linarith [hs.1, hs.2]⟩),
    max_eq_right (neg_nonneg.2 hs.2), ← h.map_add, neg_add_cancel, h.map_zero]

/-- The whole turns and the sides of them are kept by the foot. -/
theorem lineFoot_sign (h : IsEdgeLines k θ δ₀ η M Φ X) (hθ : Continuous θ) {x : N}
    (hx : -δ₀ ≤ k x) (n : ℤ) :
    (θ x = 2 * π * n ↔ θ (lineFoot Φ k x) = 2 * π * n) ∧
      (2 * π * n < θ x ↔ 2 * π * n < θ (lineFoot Φ k x)) := by
  rcases le_total 0 (k x) with h0 | h0
  · simp [h.lineFoot_of_nonneg h0]
  obtain ⟨hp, hxp⟩ := h.lineFoot_of_mem ⟨hx, h0⟩
  have hk : k x ∈ Icc (-δ₀) 0 := ⟨hx, h0⟩
  have h0' : (0 : ℝ) ∈ Icc (-δ₀) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨a₁, a₂⟩ := h.sign_eq (sg := 1) hθ hp le_rfl (c := 2 * π * n) rfl one_ne_zero hk h0'
  obtain ⟨b₁, b₂⟩ := h.sign_eq (sg := 1) hθ hp le_rfl (c := 2 * π * n) rfl one_ne_zero h0' hk
  simp only [hxp, h.map_zero, one_mul, sub_pos] at a₁ a₂ b₁ b₂
  exact ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩

/-- The foot is continuous. -/
theorem continuous_lineFoot (h : IsEdgeLines k θ δ₀ η M Φ X) (hk : Continuous k) :
    Continuous (lineFoot Φ k) :=
  h.continuous.comp ((continuous_const.max hk.neg).prodMk continuous_id)

end IsEdgeLines

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- **The jump.** A cap has a jump. -/
theorem IsCap.exists_isCapJump (hcap : IsCap k θ A D) (hl : IsEdgeLines k θ δ₀ η M Φ X)
    (hδ₀ : 0 < δ₀) (hη : 0 < η) (hk : Continuous k)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hK : IsCompact {x | -δ₀ ≤ k x})
    (hedge : IsPreconnected {x | k x = 0}) (hne : (D ∪ (A ∩ {x | k x = 0})).Nonempty) :
    ∃ ε d L, IsCapJump k θ δ₀ η Φ A D L ε d := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hkc := hk
  have hθc := hθ.continuous
  set r := lineFoot Φ k
  have hr : Continuous r := hl.continuous_lineFoot hkc
  set K := {x | -δ₀ ≤ k x}
  set C := D ∪ (A ∩ {x | k x = 0})
  have hsign : ∀ x ∈ K, ∀ n : ℤ, (θ x = 2 * π * n ↔ θ (r x) = 2 * π * n) ∧
      (2 * π * n < θ x ↔ 2 * π * n < θ (r x)) := fun x hx n => hl.lineFoot_sign hθc hx n
  have hsign₀ : ∀ x ∈ K, (θ x = 0 ↔ θ (r x) = 0) ∧ (0 < θ x ↔ 0 < θ (r x)) := fun x hx => by
    simpa using hsign x hx 0
  have hfoot : ∀ x ∈ K, 0 ≤ k (r x) := fun x hx => by
    rcases le_total 0 (k x) with h | h
    · rwa [show r x = x from hl.lineFoot_of_nonneg h]
    · exact (hl.lineFoot_of_mem ⟨hx, h⟩).1.ge
  have hfoot0 : ∀ x ∈ K, k x ≤ 0 → k (r x) = 0 := fun x hx h => (hl.lineFoot_of_mem ⟨hx, h⟩).1
  -- a neighbourhood of `A` that sees its two sides
  obtain ⟨V, hV, hAV, hVcl⟩ := normal_exists_closure_subset hcap.isClosed
    ((isOpen_interior (s := {y | k y = 0 → (y ∈ D ↔ 0 < θ y)})).inter
      ((isOpen_lt hθc.abs (continuous_const (y := (1 : ℝ)))).inter hcap.isClosed_rest.isOpen_compl))
    fun p hp => ⟨by
        by_cases hp0 : k p = 0
        · exact mem_interior_iff_mem_nhds.2 (hcap.side p hp hp0)
        · exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
            ((isOpen_ne_fun hkc continuous_const).mem_nhds hp0) fun y hy h => absurd h hy),
      show |θ p| < 1 by rw [(hcap.subset hp).2, abs_zero]; exact one_pos,
      fun h => h.2 hp⟩
  have hV1 : ∀ y ∈ closure V, |θ y| < 1 := fun y hy => (hVcl hy).2.1
  have hVside : ∀ y ∈ closure V, k y = 0 → (y ∈ D ↔ 0 < θ y) := fun y hy =>
    interior_subset (hVcl hy).1
  have hA0 : ∀ x ∈ K, r x ∈ A → θ x = 0 := fun x hx h => (hsign₀ x hx).1.2 (hcap.subset h).2
  have hVrange : ∀ x ∈ K, r x ∈ closure V → θ x ∈ Ioo (-(2 * π)) (2 * π) := fun x hx h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hV1 _ h)
    have hp := two_le_pi
    refine ⟨?_, lt_of_not_ge fun hle => ?_⟩
    · have := ((hsign x hx (-1)).2.2 (by push_cast; linarith))
      push_cast at this
      linarith
    · rcases hle.eq_or_lt with he | hlt
      · have := (hsign x hx 1).1.1 (by push_cast; linarith)
        push_cast at this
        linarith
      · have := (hsign x hx 1).2.1 (by push_cast; linarith)
        push_cast at this
        linarith
  have hVturn : ∀ x ∈ K, r x ∈ closure V → (∃ n : ℤ, θ x = 2 * π * n) → θ x = 0 ∧ r x ∈ A := by
    rintro x hx h ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := hVrange x hx h
    rw [hn] at h1 h2
    have h3 : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (show (-1 : ℝ) < n by nlinarith [pi_pos]),
      by exact_mod_cast (show (n : ℝ) < 1 by nlinarith [pi_pos])⟩
    obtain rfl : n = 0 := by omega
    refine ⟨by simpa using hn, by_contra fun hA => (hVcl h).2.2 ⟨⟨hfoot x hx, 0, ?_⟩, hA⟩⟩
    exact (hsign x hx 0).1.1 hn
  have hCrange : ∀ x ∈ K, r x ∈ C → 0 ≤ θ x ∧ θ x < 2 * π ∧ (r x ∈ D → 0 < θ x) := by
    intro x hx h
    rcases h with h | ⟨h, -⟩
    · obtain ⟨h1, h2⟩ := hcap.mem_Ioo _ h
      refine ⟨((hsign₀ x hx).2.2 h1).le, lt_of_not_ge fun hle => ?_, fun _ => (hsign₀ x hx).2.2 h1⟩
      rcases hle.eq_or_lt with he | hlt
      · have := (hsign x hx 1).1.1 (by push_cast; linarith)
        push_cast at this
        linarith
      · have := (hsign x hx 1).2.1 (by push_cast; linarith)
        push_cast at this
        linarith
    · rw [hA0 x hx h]
      refine ⟨le_rfl, two_pi_pos, fun hD => absurd (hcap.mem_Ioo _ hD).1 ?_⟩
      rw [(hcap.subset h).2]
      exact lt_irrefl _
  -- the width of the slab
  obtain ⟨ε₁, hε₁, hε₁K⟩ := (hK.inter_right ((isClosed_closure.sdiff hV).preimage hr)
    ).exists_forall_le' (a := 0) hθc.abs.continuousOn fun x hx => abs_pos.2 fun h =>
      hx.2.2 (hAV (hVturn x hx.1 hx.2.1 ⟨0, by simp [h]⟩).2)
  obtain ⟨ε₂, hε₂, hε₂K⟩ := (hK.inter_right ((hcap.isClosed_union.sdiff hV).preimage hr)
    ).exists_forall_le' (a := 0) hθc.continuousOn fun x hx => by
      rcases hx.2.1 with h | ⟨h, -⟩
      exacts [(hCrange x hx.1 hx.2.1).2.2 h, absurd (hAV h) hx.2.2]
  obtain ⟨d, hd, hdK⟩ := (hK.inter_right (hcap.isClosed_union.preimage hr)
    ).exists_forall_le' (a := 0) (f := fun x => 2 * π - θ x)
    (continuous_const.sub hθc).continuousOn fun x hx => sub_pos.2 (hCrange x hx.1 hx.2).2.1
  set ε := min (min ε₁ ε₂) (min η 1) / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min hε₁ hε₂) (lt_min hη one_pos))
  have hεb : ε < ε₁ ∧ ε < ε₂ ∧ ε < η ∧ ε < 1 := by
    have h := half_lt_self (lt_min (lt_min hε₁ hε₂) (lt_min hη one_pos))
    refine ⟨h.trans_le ?_, h.trans_le ?_, h.trans_le ?_, h.trans_le ?_⟩ <;> simp
  set σ : ℝ → ℝ := slabStep ε
  have hσs : ContDiff ℝ ∞ σ := contDiff_slabStep ε
  have hσ0 : ∀ v, v ≤ -ε → σ v = 0 := fun v => slabStep_eq_zero hε
  have hσ1 : ∀ v, ε ≤ v → σ v = 1 := fun v => slabStep_eq_one hε
  have hσflat : ∀ v, ε < |v| → (σ v = 0 ∨ σ v = 1) ∧ ∀ᶠ z in 𝓝 v, σ z = σ v := fun v =>
    slabStep_flat hε
  -- the jumps inside and in the band
  set m₁ : N → ℝ := fun x => if r x ∈ V then σ (θ x) else 0
  set m₂ : N → ℝ := fun x => if r x ∈ V then σ (θ x) else if r x ∈ D then 1 else 0
  have hm : ∀ x, Circle.exp (-(2 * π) * m₂ x) = Circle.exp (-(2 * π) * m₁ x) := fun x => by
    simp only [m₁, m₂]
    split_ifs <;> simp [Circle.exp_two_pi]
  have hloc₁ : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, Circle.exp (-(2 * π) * m₁ y) =
      Circle.exp (-(2 * π) * (if r x ∈ closure V then σ (θ y) else 0)) := by
    intro x hx
    by_cases hxc : r x ∈ closure V
    · simp only [if_pos hxc]
      by_cases hxV : r x ∈ V
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hr.continuousAt.preimage_mem_nhds
          (hV.mem_nhds hxV))] with y hy
        simp only [m₁, if_pos (show r y ∈ V from hy)]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hθc.abs.continuousAt.eventually
          (eventually_gt_nhds (hεb.1.trans_le (hε₁K x ⟨hx, hxc, hxV⟩))))] with y hy
        simp only [m₁]
        split_ifs
        · rfl
        · rcases (hσflat _ hy).1 with h | h <;> simp [h, Circle.exp_two_pi]
    · simp only [if_neg hxc]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hr.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hxc))] with y hy
      simp only [m₁, if_neg (fun h : r y ∈ V => hy (subset_closure h))]
  set S := {x | k x ∈ Icc (-δ₀) 0}
  have hSK : S ⊆ K := fun x hx => hx.1
  have hSc : IsClosed S := isClosed_Icc.preimage hkc
  have hS0 : ∀ y ∈ S, k (r y) = 0 := fun y hy => hfoot0 y hy.1 hy.2
  have hm₂C : ∀ x ∈ K, r x ∈ C → m₂ x = σ (θ x) := fun x hx h => by
    by_cases hxV : r x ∈ V
    · simp [m₂, if_pos hxV]
    · rcases h with h | ⟨h, -⟩
      · simp only [m₂, if_neg hxV, if_pos h]
        exact (hσ1 _ (hεb.2.1.le.trans (hε₂K x ⟨hx, .inl h, hxV⟩))).symm
      · exact absurd (hAV h) hxV
  have hm₂c : ContinuousOn m₂ S := fun x hx => by
    by_cases hxV : r x ∈ V
    · have hev : ∀ᶠ y in 𝓝[S] x, r y ∈ V :=
        mem_nhdsWithin_of_mem_nhds (hr.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV))
      exact (hσs.continuous.comp hθc).continuousWithinAt.congr_of_eventuallyEq
        (hev.mono fun y hy => by simp [m₂, hy]) (by simp [m₂, hxV])
    refine (continuousWithinAt_const (b := m₂ x)).congr_of_eventuallyEq ?_ rfl
    by_cases hxc : r x ∈ closure V
    · -- off the slab the jump is read by the sign
      have hsame : ∀ y ∈ S, ε < |θ y| → r y ∈ interior {z | k z = 0 → (z ∈ D ↔ 0 < θ z)} →
          m₂ y = if 0 < θ y then 1 else 0 := fun y hy hε hW => by
        have hiff : r y ∈ D ↔ 0 < θ y :=
          (interior_subset hW (hS0 y hy)).trans (hsign₀ y hy.1).2.symm
        by_cases hyV : r y ∈ V
        · simp only [m₂, if_pos hyV]
          split_ifs with h
          · exact hσ1 _ (by rw [abs_of_pos h] at hε; exact hε.le)
          · exact hσ0 _ (by rw [abs_of_nonpos (not_lt.1 h)] at hε; linarith)
        · simp only [m₂, if_neg hyV, hiff]
      have hεx := hεb.1.trans_le (hε₁K x ⟨hx.1, hxc, hxV⟩)
      have hev : ∀ᶠ y in 𝓝[S] x, 0 < θ y ↔ 0 < θ x := by
        refine mem_nhdsWithin_of_mem_nhds ?_
        rcases lt_or_gt_of_ne (fun h : θ x = 0 => by simp [h] at hεx; linarith) with h | h
        · exact (hθc.continuousAt.eventually (eventually_lt_nhds h)).mono fun y hy =>
            iff_of_false (lt_asymm hy) (lt_asymm h)
        · exact (hθc.continuousAt.eventually (eventually_gt_nhds h)).mono fun y hy =>
            iff_of_true hy h
      filter_upwards [self_mem_nhdsWithin, hev, mem_nhdsWithin_of_mem_nhds
        (hθc.abs.continuousAt.eventually (eventually_gt_nhds hεx)),
        mem_nhdsWithin_of_mem_nhds (hr.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (hVcl hxc).1))] with y hy hyx hyε hyW
      rw [hsame y hy hyε hyW, hsame x hx hεx (hVcl hxc).1]
      simp only [hyx]
    · have hev : ∀ᶠ y in 𝓝[S] x, r y ∉ closure V := mem_nhdsWithin_of_mem_nhds
        (hr.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxc))
      by_cases hxD : r x ∈ D
      · filter_upwards [self_mem_nhdsWithin, hev, mem_nhdsWithin_of_mem_nhds
          (hr.continuousAt.eventually (hcap.eventually_mem _ hxD))] with y hy hyc hyD
        have hyV : r y ∉ V := fun h => hyc (subset_closure h)
        simp [m₂, hxV, hxD, hyV, hyD (hS0 y hy)]
      · have hxC : r x ∉ C := by
          rintro (h | ⟨h, -⟩)
          exacts [hxD h, hxV (hAV h)]
        filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (hr.continuousAt.preimage_mem_nhds
          (hcap.isClosed_union.isOpen_compl.mem_nhds hxC))] with y hyc hyC
        have hyV : r y ∉ V := fun h => hyc (subset_closure h)
        have hyD : r y ∉ D := fun h => hyC (.inl h)
        simp [m₂, hxV, hxD, hyV, hyD]
  -- the map to the circle, and its lift
  set χ : ℝ → ℝ := fun s => max 0 (min 1 (2 * (s + δ₀) / δ₀))
  have hχ1 : ∀ s, -(δ₀ / 2) ≤ s → χ s = 1 := fun s hs => by
    have : 1 ≤ 2 * (s + δ₀) / δ₀ := (le_div_iff₀ hδ₀).2 (by linarith)
    simp [χ, min_eq_left this]
  have hχ0 : ∀ s, s ≤ -δ₀ → χ s = 0 := fun s hs => by
    have : 2 * (s + δ₀) / δ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₀.le
    simp [χ, min_eq_right (this.trans zero_le_one), this]
  set W : N → Circle := fun x => if k x < 0 then
      (if -δ₀ ≤ k x then Circle.exp (-(2 * π) * (χ (k x) * m₂ x)) else 1)
    else Circle.exp (-(2 * π) * m₁ x)
  have hW₁ : ∀ x, -(δ₀ / 2) ≤ k x → W x = Circle.exp (-(2 * π) * m₁ x) := fun x hx => by
    by_cases h0 : k x < 0
    · simp only [W, if_pos h0, if_pos (show -δ₀ ≤ k x by linarith), hχ1 _ hx, one_mul, hm]
    · simp only [W, if_neg h0]
  have hW₂ : ∀ x ∈ S, W x = Circle.exp (-(2 * π) * (χ (k x) * m₂ x)) := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · rw [hW₁ x (by linarith), hχ1 _ (by linarith), one_mul, hm]
    · simp only [W, if_pos h, if_pos hx.1]
  have hWc : Continuous W := by
    rw [← continuousOn_univ, show (univ : Set N) =
      {x | 0 ≤ k x} ∪ (S ∪ {x | k x ≤ -δ₀}) from (eq_univ_of_forall fun x => by
        rcases le_total 0 (k x) with h | h
        · exact .inl h
        · rcases le_total (-δ₀) (k x) with h' | h'
          exacts [.inr (.inl ⟨h', h⟩), .inr (.inr h')]).symm]
    refine ContinuousOn.union_of_isClosed (fun x (hx : 0 ≤ k x) => ?_)
      (ContinuousOn.union_of_isClosed (ContinuousOn.congr (Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.mul (by fun_prop) hm₂c))) hW₂)
        ((continuousOn_const (c := (1 : Circle))).congr fun x (hx : k x ≤ -δ₀) => ?_) hSc
        (isClosed_le hkc continuous_const))
      (isClosed_le continuous_const hkc) (hSc.union (isClosed_le hkc continuous_const))
    · have hxK : x ∈ K := show -δ₀ ≤ k x by linarith
      refine (ContinuousAt.continuousWithinAt ?_)
      refine ContinuousAt.congr (f := fun y => Circle.exp (-(2 * π) *
        (if r x ∈ closure V then σ (θ y) else 0))) ?_ ?_
      · have := hσs.continuous
        split_ifs <;> fun_prop
      · have hn : K ∈ 𝓝 x := Filter.mem_of_superset
          ((isOpen_lt continuous_const hkc).mem_nhds (show -δ₀ < k x by linarith))
          fun y hy => le_of_lt (show -δ₀ < k y from hy)
        rw [EventuallyEq, ← nhdsWithin_eq_nhds.2 hn]
        filter_upwards [hloc₁ x hxK, mem_nhdsWithin_of_mem_nhds (hkc.continuousAt.eventually
          (eventually_gt_nhds (show -(δ₀ / 2) < k x by linarith)))] with y hy hyk
        rw [hW₁ y hyk.le, hy]
    · have h0 : k x < 0 := by linarith
      rcases hx.eq_or_lt with h | h
      · rw [hW₂ x ⟨h.ge, h0.le⟩, hχ0 _ hx]
        simp
      · simp only [W, if_pos h0, if_neg (not_le.2 h)]
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨b, hb⟩ := Circle.exp_surjective (W p₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨W, hWc⟩ p₀ b hb
  have hFW : ∀ x, Circle.exp (F x) = W x := congrFun hF
  have hSconn : IsPreconnected S := by
    have : S = (fun q : ℝ × N => Φ q.1 q.2) '' (Icc (-δ₀) 0 ×ˢ {x | k x = 0}) := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · exact ⟨(k x, r x), ⟨hx, hS0 x hx⟩, (hl.lineFoot_of_mem hx).2⟩
      · rintro _ ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩
        show k (Φ s p) ∈ Icc (-δ₀) 0
        rwa [hl.height_foot hp (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)]
    rw [this]
    exact (isPreconnected_Icc.prod hedge).image _ hl.continuous.continuousOn
  obtain ⟨n₀, hn₀⟩ := exists_eq_turn hSconn (f := fun x => F x + 2 * π * (χ (k x) * m₂ x))
    (F.continuous.continuousOn.add (continuousOn_const.mul (ContinuousOn.mul (by fun_prop) hm₂c)))
    fun x hx => by
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 ((hFW x).trans (hW₂ x hx))
      exact ⟨j, by linarith⟩
  set L : N → ℝ := fun x => F x - 2 * π * n₀
  have hLc : Continuous L := F.continuous.sub continuous_const
  have hexp : ∀ x, Circle.exp (L x) = W x := fun x => by
    refine (Circle.exp_eq_exp.2 ⟨-n₀, ?_⟩).trans (hFW x)
    simp only [L]
    push_cast
    ring
  have hLS : ∀ x ∈ S, L x = -(2 * π) * (χ (k x) * m₂ x) := fun x hx => by
    have := hn₀ x hx
    simp only [L]
    linarith
  have hband : ∀ x ∈ S, -(δ₀ / 2) ≤ k x → L x = -(2 * π) * m₂ x := fun x hx h => by
    rw [hLS x hx, hχ1 _ h, one_mul]
  -- the branch of the lift near a point inside or in the band
  have hbranch : ∀ x, -(δ₀ / 2) < k x → ∃ c : ℝ, ∀ᶠ y in 𝓝 x, L y =
      c + -(2 * π) * (if r x ∈ closure V then σ (θ y) else 0) := by
    intro x hx
    set f : N → ℝ := fun y => -(2 * π) * (if r x ∈ closure V then σ (θ y) else 0)
    have hfc : Continuous f := by
      have := hσs.continuous
      simp only [f]
      split_ifs <;> fun_prop
    refine ⟨L x - f x, ?_⟩
    have hn : K ∈ 𝓝 x := Filter.mem_of_superset
      ((isOpen_lt continuous_const hkc).mem_nhds (show -δ₀ < k x by linarith))
      fun y hy => le_of_lt (show -δ₀ < k y from hy)
    have hev : ∀ᶠ y in 𝓝 x, Circle.exp (L y) = Circle.exp (f y) := by
      have h := hloc₁ x (show -δ₀ ≤ k x by linarith)
      rw [nhdsWithin_eq_nhds.2 hn] at h
      filter_upwards [h, hkc.continuousAt.eventually (eventually_gt_nhds hx)] with y hy hyk
      rw [hexp, hW₁ y hyk.le, hy]
    filter_upwards [hev, ((hLc.sub hfc).continuousAt).eventually (Ioo_mem_nhds
      (show L x - f x - 1 < L x - f x by linarith)
      (show L x - f x < L x - f x + 1 by linarith))] with y hy hyI
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hy
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 hev.self_of_nhds
    have h1 : |((j : ℝ) - i) * (2 * π)| < 1 := by
      simp only [Pi.sub_apply] at hyI
      rw [abs_lt]
      constructor <;> nlinarith [hyI.1, hyI.2]
    rw [abs_mul, abs_of_pos two_pi_pos] at h1
    have h2 : |(j : ℝ) - i| < 1 := by nlinarith [two_le_pi, abs_nonneg ((j : ℝ) - i)]
    have h3 : j = i := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h2))
    show L y = L x - f x + f y
    rw [hj, hi, h3]
    ring
  have hLs : ∀ x, -(δ₀ / 2) < k x → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ L x := fun x hx => by
    obtain ⟨c, hc⟩ := hbranch x hx
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hc
    split_ifs
    · exact contMDiffAt_const.add (contMDiffAt_const.mul ((hσs.contMDiff.comp hθ) x))
    · exact contMDiffAt_const
  have hCA : ∀ x, k x ∈ Icc (-(δ₀ / 2)) 0 → x ∈ S ∧ (r x ∈ D ∪ A → r x ∈ C) := fun x hx =>
    have hxS : x ∈ S := ⟨by linarith [hx.1], hx.2⟩
    ⟨hxS, fun h => h.imp id fun h => ⟨h, hS0 x hxS⟩⟩
  refine ⟨ε, d, L, hε, hεb.2.2.2, hεb.2.2.1, hd, hLs, fun x hx h => ?_, fun x hx h => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxS, hC⟩ := hCA x hx
    exact ⟨(hCrange x hxS.1 (hC h)).1, by linarith [hdK x ⟨hxS.1, hC h⟩],
      by rw [hband x hxS hx.1, hm₂C x hxS.1 (hC h)]⟩
  · obtain ⟨hxS, -⟩ := hCA x hx
    rw [hband x hxS hx.1]
    by_cases hxV : r x ∈ V
    · refine .inr ⟨⟨(hVrange x hxS.1 (subset_closure hxV)).1, ?_⟩,
        by simp only [m₂, if_pos hxV]; rfl⟩
      refine lt_of_le_of_ne (le_of_not_gt fun h0 => h (.inl ((hVside _ (subset_closure hxV)
        (hS0 x hxS)).2 ((hsign₀ x hxS.1).2.1 h0)))) fun h0 => h (.inr ?_)
      exact (hVturn x hxS.1 (subset_closure hxV) ⟨0, by simp [h0]⟩).2
    · refine .inl ?_
      simp only [m₂, if_neg hxV, if_neg (fun h' : r x ∈ D => h (.inl h')), mul_zero]
  · have hr0 : r x = x := hl.lineFoot_of_nonneg hx
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 ((hexp x).trans (hW₁ x (by linarith)))
    refine ⟨j, ?_⟩
    by_cases hxV : x ∈ V
    · refine .inr ⟨by rw [hj]; simp only [m₁, hr0, if_pos hxV]; rfl, hV1 x (subset_closure hxV),
        fun h => ?_⟩
      have := (hVturn x (show -δ₀ ≤ k x by linarith) (hr0.symm ▸ subset_closure hxV) h).2
      rwa [hr0] at this
    · refine .inl ⟨by rw [hj]; simp [m₁, hr0, hxV], fun h => hxV (hAV h)⟩
  · obtain ⟨c, hc⟩ := hbranch x hx
    have hxK : x ∈ K := show -δ₀ ≤ k x by linarith
    refine ⟨c, ?_⟩
    by_cases hxc : r x ∈ closure V
    · simp only [if_pos hxc] at hc
      exact .inl ⟨hc, hVrange x hxK hxc, fun h => (hVturn x hxK hxc h).2⟩
    · simp only [if_neg hxc, mul_zero, add_zero] at hc
      exact .inr ⟨hc, fun h => hxc (subset_closure (hAV h))⟩

end Canon.Sutured

end
