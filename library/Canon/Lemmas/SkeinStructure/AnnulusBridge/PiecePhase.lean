/-
Directions of bands read off from a piece which they share with a third family.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.SameBands
import Canon.Lemmas.Skein.ComponentCount

/-!
# The phase across a piece of a band

A piece of a band outside a closed set `U` gives a map to the circle which turns once across the
piece.  A centre line which runs forward along the centre lines of that family outside `U` has
non-negative degree over it, positive if it crosses the piece.  So two families with one set
which both run along a third one have one class.

## Main results

* `SkeinStructure.BandBridge.exists_phase`: the map to the circle.
* `SkeinStructure.BandBridge.bandClass_eq_of_runsAlong`: equal classes.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein Filter Topology
open scoped ContDiff Manifold Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {l m n : ℕ} {F : Set ℂ} {b : Fin n → ℝ × ℝ → R3}

/-- A family of bands covers a closed set. -/
theorem isClosed_bandSet (hb : IsBandFamily (𝓡 3) b) : IsClosed (bandSet b) := by
  rw [bandSet_eq_iUnion]
  exact isClosed_iUnion_of_finite fun i => (hb.isCompact_band i).isClosed

/-- A continuous function on the line which is eventually not below its value to the right of
each point is monotone. -/
theorem monotone_of_eventually_le {L : ℝ → ℝ} (hL : Continuous L)
    (h : ∀ u, ∀ᶠ y in 𝓝[>] u, L u ≤ L y) : Monotone L := by
  intro a c hac
  exact ((isClosed_le continuous_const hL).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    (s := {x | L a ≤ L x}) (le_refl (L a))
    (fun x hx => (h x).mono fun y hy => le_trans hx.1 hy) ⟨hac, le_rfl⟩

/-- Lifts of one map to the circle, equal at a point up to a multiple of `2π` and both close to
their values there, differ by that same multiple. -/
theorem sub_eq_of_exp_eq {x y x₀ y₀ : ℝ} (h : Circle.exp x = Circle.exp y)
    (h₀ : Circle.exp x₀ = Circle.exp y₀) (hx : |x - x₀| < π) (hy : |y - y₀| < π) :
    x - x₀ = y - y₀ := by
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 h₀
  have hlt : |((p - q : ℤ) : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [show |((p - q : ℤ) : ℝ)| * (2 * π) = |((p - q : ℤ) : ℝ) * (2 * π)| by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]]
    push_cast
    rw [abs_lt] at hx hy ⊢
    constructor <;> linarith
  have := Int.abs_lt_one_iff.1
    (show |p - q| < 1 by exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le)
  obtain rfl : p = q := sub_eq_zero.1 this
  linarith

/-- The ramp which rises from `0` to `1` over the interval from `a` to `a + d`. -/
def ramp (a d x : ℝ) : ℝ := max 0 (min 1 ((x - a) / d))

/-- The ramp is continuous. -/
theorem continuous_ramp (a d : ℝ) : Continuous (ramp a d) := by
  unfold ramp; fun_prop

/-- The ramp increases. -/
theorem monotone_ramp {d : ℝ} (hd : 0 < d) (a : ℝ) : Monotone (ramp a d) := fun x y h => by
  unfold ramp
  gcongr

/-- Below the interval the ramp is zero, above it one. -/
theorem exp_ramp_eq_one {a d x : ℝ} (hd : 0 < d) (hx : x ≤ a ∨ a + d ≤ x) :
    Circle.exp (2 * π * ramp a d x) = 1 := by
  rcases hx with h | h
  · have : ramp a d x = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
    simp [this]
  · have : ramp a d x = 1 := by
      rw [ramp, min_eq_left ((one_le_div hd).2 (by linarith)), max_eq_right zero_le_one]
    simp [this, Circle.exp_two_pi]

/-- To the right of `u` a representative modulo `1` of an increasing function which stays near
`s` lies above `s`. -/
theorem eventually_gt_of_strictMonoOn {ρ : ℝ → ℝ} {u ε s η : ℝ} {k : ℤ} (hε : 0 < ε)
    (hρ : StrictMonoOn ρ (Ioo (u - ε) (u + ε))) (hk : ρ u = s + k) (hη : η ≤ 1 / 4)
    (hη0 : 0 < η)
    (h : ∀ η' > 0, ∀ᶠ y in 𝓝[>] u, ∃ N : ℤ, |ρ y - N - s| < η') :
    ∀ᶠ y in 𝓝[>] u, ∃ N : ℤ, |ρ y - N - s| < η ∧ s < ρ y - N := by
  have huI : u ∈ Ioo (u - ε) (u + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h η hη0).and (Ioo_mem_nhdsGT (show u < u + ε by linarith)))
  have hI : ∀ {y}, y ∈ Ioo u c → y ∈ Ioo (u - ε) (u + ε) := fun hy =>
    ⟨by linarith [(hcs hy).2.1], (hcs hy).2.2⟩
  classical
  let P : ℕ → Prop := fun p => ∃ y ∈ Ioo u c, |ρ y - ((k + p : ℤ) : ℝ) - s| < η
  have hrep : ∀ y ∈ Ioo u c, ∃ p : ℕ, |ρ y - ((k + p : ℤ) : ℝ) - s| < η := by
    intro y hy
    obtain ⟨N, hN⟩ := (hcs hy).1
    have h1 := hρ huI (hI hy) hy.1
    have h2 := (abs_lt.1 hN).2
    have : (k : ℝ) - 1 < N := by linarith
    have hkN : k ≤ N := by
      have : k - 1 < N := by exact_mod_cast this
      omega
    exact ⟨(N - k).toNat, by rw [Int.toNat_of_nonneg (by omega)]; simpa using hN⟩
  have hex : ∃ p, P p := by
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 (show u < c from hc)
    exact (hrep y hy).imp fun p hp => ⟨y, hy, hp⟩
  obtain ⟨y₀, hy₀, hp₀⟩ := Nat.find_spec hex
  set N₀ : ℤ := k + Nat.find hex with hN₀
  -- the representative is constant on the interval up to `y₀`
  have hconst : ∀ y ∈ Ioc u y₀, |ρ y - N₀ - s| < η := by
    intro y hy
    have hy' : y ∈ Ioo u c := ⟨hy.1, hy.2.trans_lt hy₀.2⟩
    obtain ⟨p, hp⟩ := hrep y hy'
    have hle : Nat.find hex ≤ p := Nat.find_min' hex ⟨y, hy', hp⟩
    have h1 := hρ.monotoneOn (hI hy') (hI hy₀) hy.2
    have hge : p ≤ Nat.find hex := by
      have h2 := (abs_lt.1 hp).1
      have h3 := (abs_lt.1 hp₀).2
      rw [hN₀] at h3
      push_cast at h2 h3
      have : (p : ℝ) < (Nat.find hex : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    rw [hN₀, le_antisymm hle hge]
    exact hp
  -- there it cannot come to `s` from below
  have habove : ∀ y ∈ Ioc u y₀, s < ρ y - N₀ := by
    intro y hy
    by_contra hle
    rw [not_lt] at hle
    set w := (u + y) / 2 with hw
    have hwI : w ∈ Ioc u y₀ := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
    have hIy : ∀ {x}, x ∈ Ioc u y₀ → x ∈ Ioo (u - ε) (u + ε) := fun hx =>
      hI ⟨hx.1, hx.2.trans_lt hy₀.2⟩
    have hwy := hρ (hIy hwI) (hIy hy) (by linarith [hy.1])
    obtain ⟨x, ⟨N, hN⟩, hx⟩ := ((h (s - (ρ w - N₀)) (by linarith)).and
      (Ioo_mem_nhdsGT hwI.1)).exists
    have hxI : x ∈ Ioc u y₀ := ⟨hx.1, hx.2.le.trans hwI.2⟩
    have hxw := hρ (hIy hxI) (hIy hwI) hx.2
    have h4 := abs_lt.1 (hconst x hxI)
    have h5 := abs_lt.1 hN
    have h6 := abs_lt.1 (hconst w hwI)
    have hNN : N = N₀ := by
      have h7 : |((N - N₀ : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [abs_lt]
        constructor <;> linarith
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h7))
    rw [hNN] at h5
    linarith
  filter_upwards [Ioc_mem_nhdsGT hy₀.1] with y hy
  exact ⟨N₀, hconst y hy, habove y hy⟩

/-- **The phase across a piece.**  A piece of a band of `b` outside a closed set `U` gives a map
to the circle on a closed set `S` with `S \ U` in the bands, over which every path in `S` that
runs forward along the centre lines outside `U` has non-negative degree, positive if it crosses
the middle of the piece. -/
theorem exists_phase (hb : IsBandFamily (𝓡 3) b) (i₀ : Fin n) {a d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {U S : Set R3} (hU : IsClosed U) (hS : IsClosed S) (hSU : S \ U ⊆ bandSet b)
    (hP : ∀ x t, x ∈ Icc a (a + d) → |t| ≤ 1 → b i₀ (x, t) ∉ U) :
    ∃ Θ : R3 → Circle, ContinuousOn Θ S ∧ ∀ γ : ℝ → R3, Continuous γ → (∀ u, γ u ∈ S) →
      Periodic γ 1 → (∀ u, γ u ∉ U → ∃ (j : Fin n) (ε : ℝ) (ρ : ℝ → ℝ), 0 < ε ∧
        StrictMonoOn ρ (Ioo (u - ε) (u + ε)) ∧
        ∀ v ∈ Ioo (u - ε) (u + ε), b j (ρ v, 0) = γ v) →
      ∀ k, HasDegree (fun u => Θ (γ u)) k →
        0 ≤ k ∧ ((∃ u, γ u = b i₀ (a + d / 2, 0)) → 0 < k) := by
  classical
  have hbc : ∀ j, Continuous (b j) := fun j => (hb.1 j).continuous
  set K : Set (ℝ × ℝ) := Icc a (a + d) ×ˢ Icc (-1) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set P : Set R3 := b i₀ '' K with hPdef
  have hPc : IsClosed P := (hKc.image (hbc i₀)).isClosed
  set Θ : R3 → Circle := fun x =>
    if h : ∃ p ∈ K, b i₀ p = x then Circle.exp (2 * π * ramp a d h.choose.1) else 1 with hΘ
  have hone : ∀ x, x ∉ P → Θ x = 1 := fun x hx =>
    dif_neg fun ⟨p, hp, hpx⟩ => hx ⟨p, hp, hpx⟩
  -- the value at a point of the band
  have hval : ∀ x t, a + d - 1 < x → x < a + 1 → |t| ≤ 1 →
      Θ (b i₀ (x, t)) = Circle.exp (2 * π * ramp a d x) := by
    intro x t hx₁ hx₂ ht
    by_cases h : ∃ p ∈ K, b i₀ p = b i₀ (x, t)
    · simp only [hΘ, dif_pos h]
      obtain ⟨hp, hpx⟩ := h.choose_spec
      generalize h.choose = p at hp hpx ⊢
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨-, -, q, hq⟩ := hb.2.2.2.1 i₀ i₀ _ _ x t (abs_le.2 hp.2) ht hpx
      have h0 : q = 0 := Int.abs_lt_one_iff.1 (by
        have : |(q : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]
        exact_mod_cast this)
      rw [hq, h0, Int.cast_zero, add_zero]
    · simp only [hΘ, dif_neg h]
      refine (exp_ramp_eq_one hd ?_).symm
      by_contra hne
      rw [not_or, not_le, not_le] at hne
      exact h ⟨(x, t), ⟨⟨hne.1.le, hne.2.le⟩, abs_le.1 ht⟩, rfl⟩
  -- the rest of `S`
  set J : Fin n → Set ℝ := fun j => if j = i₀ then Icc (a + d) (a + 1) else Icc 0 1 with hJ
  set rest : Set R3 := (S ∩ U) ∪ ⋃ j, b j '' (J j ×ˢ Icc (-1) 1) with hrest
  have hrc : IsClosed rest := (hS.inter hU).union <| isClosed_iUnion_of_finite fun j => by
    refine (IsCompact.image (IsCompact.prod ?_ isCompact_Icc) (hbc j)).isClosed
    simp only [hJ]; split <;> exact isCompact_Icc
  have hcover : S ⊆ P ∪ rest := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inr (Or.inl ⟨hx, hxU⟩)
    obtain ⟨j, s, t, ht, rfl⟩ := hSU ⟨hx, hxU⟩
    by_cases hj : j = i₀
    · subst hj
      obtain ⟨hf₁, hf₂⟩ : 0 ≤ Int.fract (s - a) ∧ Int.fract (s - a) < 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have he : b j (a + Int.fract (s - a), t) = b j (s, t) := by
        rw [Int.fract, show a + (s - a - ⌊s - a⌋) = s + ((-⌊s - a⌋ : ℤ) : ℝ) by push_cast; ring]
        exact hb.apply_add_int j s t _
      by_cases hle : Int.fract (s - a) ≤ d
      · exact Or.inl ⟨_, ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, he⟩
      · refine Or.inr (Or.inr (mem_iUnion.2 ⟨j, _, ⟨?_, abs_le.1 ht⟩, he⟩))
        simp only [hJ, if_pos]
        constructor <;> linarith
    · refine Or.inr (Or.inr (mem_iUnion.2 ⟨j, (Int.fract s, t), ⟨?_, abs_le.1 ht⟩, ?_⟩))
      · simp only [hJ, if_neg hj]
        exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      · rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
        exact hb.apply_add_int j s t _
  have hrest1 : ∀ x ∈ rest, Θ x = 1 := by
    intro x hx
    by_cases hxP : x ∈ P
    · obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩ := hxP
      rw [hval p₁ p₂ (by linarith [hp₁.1]) (by linarith [hp₁.2]) (abs_le.2 hp₂)]
      refine exp_ramp_eq_one hd ?_
      rcases hx with ⟨-, hxU⟩ | hx
      · exact absurd hxU (hP p₁ p₂ hp₁ (abs_le.2 hp₂))
      obtain ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, he⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, -, q, hq⟩ := hb.2.2.2.1 j i₀ s t p₁ p₂ (abs_le.2 ht) (abs_le.2 hp₂) he
      simp only [hJ, if_pos] at hs
      rcases le_or_gt 0 q with hq0 | hq0
      · have : (0 : ℝ) ≤ q := by exact_mod_cast hq0
        right; linarith [hs.1]
      · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        left; linarith [hs.2]
    · exact hone x hxP
  have hcP : ContinuousOn Θ P := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨b i₀ '' (K ∩ (fun p : ℝ × ℝ => Circle.exp (2 * π * ramp a d p.1)) ⁻¹' C),
        ((hKc.inter_right (hC.preimage (Circle.exp.continuous.comp (continuous_const.mul
          ((continuous_ramp a d).comp continuous_fst))))).image (hbc i₀)).isClosed, ?_⟩
    have hv : ∀ p ∈ K, Θ (b i₀ p) = Circle.exp (2 * π * ramp a d p.1) := fun p hp =>
      hval p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2]) (abs_le.2 hp.2)
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by rwa [mem_preimage, ← hv p hp]⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpC⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hv p hp], p, hp, rfl⟩
  refine ⟨Θ, ((hcP.union_of_isClosed
    ((continuousOn_const (c := (1 : Circle))).congr hrest1) hPc hrc).mono hcover),
    fun γ hγ hγS hγp hrun k ⟨L, hL, hLγ, hLk⟩ => ?_⟩
  have hLnear : ∀ u, ∀ᶠ y in 𝓝[>] u, |L y - L u| < π := fun u =>
    (((hL.continuousAt.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (show |L u - L u| < π by simp [Real.pi_pos])))).filter_mono nhdsWithin_le_nhds
  have hkey : ∀ u, ∀ᶠ y in 𝓝[>] u,
      L u ≤ L y ∧ (γ u = b i₀ (a + d / 2, 0) → L u < L y) := by
    intro u
    by_cases hu : γ u ∈ P
    swap
    · filter_upwards [hLnear u,
        (hγ.continuousAt.eventually (hPc.isOpen_compl.mem_nhds hu)).filter_mono
          nhdsWithin_le_nhds] with y hy hyP
      have := sub_eq_of_exp_eq (x := L y) (y := (0 : ℝ)) (x₀ := L u) (y₀ := (0 : ℝ))
        (by simp [hLγ, hone _ hyP]) (by simp [hLγ, hone _ hu]) hy
        (by simp [Real.pi_pos])
      exact ⟨by linarith, fun he => absurd
        (he ▸ ⟨(a + d / 2, 0), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩) hu⟩
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hsu⟩ := hu
    obtain ⟨j, ε, ρ, hε, hρ, hρe⟩ := hrun u (hsu ▸ hP s t hs (abs_le.2 ht))
    have huI : u ∈ Ioo (u - ε) (u + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨hij, ht0, q, hq⟩ := hb.2.2.2.1 i₀ j s t (ρ u) 0 (abs_le.2 ht) (by simp)
      (hsu.trans (hρe u huI).symm)
    subst hij ht0
    -- near `u` the parameter is near `s` modulo one
    have hnear : ∀ η' > 0, ∀ᶠ y in 𝓝[>] u, ∃ N : ℤ, |ρ y - N - s| < η' := by
      intro η' hη'
      set C := b i₀ '' (Icc (s + η') (s + 1 - η') ×ˢ ({0} : Set ℝ)) with hC
      have hCc : IsClosed C := ((isCompact_Icc.prod isCompact_singleton).image (hbc i₀)).isClosed
      have hnot : γ u ∉ C := by
        rintro ⟨⟨x, y⟩, ⟨hx, rfl⟩, hxy⟩
        obtain ⟨-, -, r, hr⟩ := hb.2.2.2.1 i₀ i₀ x 0 s 0 (by simp) (by simp) (hxy.trans hsu.symm)
        rcases le_or_gt 0 r with hr0 | hr0
        · have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
          linarith [hx.1]
        · have : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
          linarith [hx.2]
      filter_upwards [Ioo_mem_nhdsGT (show u < u + ε by linarith),
        (hγ.continuousAt.eventually (hCc.isOpen_compl.mem_nhds hnot)).filter_mono
          nhdsWithin_le_nhds] with y hy hyC
      have hye := hρe y ⟨by linarith [hy.1], hy.2⟩
      by_contra hne
      push Not at hne
      refine hyC ⟨(s + Int.fract (ρ y - s), 0), ⟨?_, rfl⟩, ?_⟩
      · have h1 := hne ⌊ρ y - s⌋
        have h2 := hne (⌊ρ y - s⌋ + 1)
        rw [show ρ y - (⌊ρ y - s⌋ : ℝ) - s = Int.fract (ρ y - s) by rw [Int.fract]; ring,
          abs_of_nonneg (Int.fract_nonneg _)] at h1
        rw [show ρ y - ((⌊ρ y - s⌋ + 1 : ℤ) : ℝ) - s = Int.fract (ρ y - s) - 1 by
          rw [Int.fract]; push_cast; ring,
          abs_of_nonpos (by linarith [Int.fract_lt_one (ρ y - s)])] at h2
        constructor <;> linarith
      · rw [← hye, Int.fract,
          show s + (ρ y - s - ⌊ρ y - s⌋) = ρ y + ((-⌊ρ y - s⌋ : ℤ) : ℝ) by push_cast; ring]
        exact hb.apply_add_int i₀ _ _ _
    set η := min (d / 4) ((1 - d) / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    filter_upwards [hLnear u, Ioo_mem_nhdsGT (show u < u + ε by linarith),
      eventually_gt_of_strictMonoOn hε hρ hq ((min_le_left _ _).trans (by linarith)) hη0 hnear]
      with y hy hyI ⟨N, hN, hNs⟩
    have hN' := abs_lt.1 hN
    have hη1 : η ≤ d / 4 := min_le_left _ _
    have hη2 : η ≤ (1 - d) / 2 := min_le_right _ _
    have hyγ : γ y = b i₀ (ρ y - N, 0) := by
      rw [← hρe y ⟨by linarith [hyI.1], hyI.2⟩, sub_eq_add_neg, ← Int.cast_neg,
        hb.apply_add_int]
    have hlip : |ramp a d (ρ y - N) - ramp a d s| ≤ 1 / 4 := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      simp only [sub_self, abs_zero]
      refine max_le (by norm_num) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      simp only [sub_self, abs_zero]
      refine max_le (by norm_num) ?_
      rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
      rw [show ρ y - ↑N - a - (s - a) = ρ y - N - s by ring]
      linarith
    have heq := sub_eq_of_exp_eq (x := L y) (y := 2 * π * ramp a d (ρ y - N)) (x₀ := L u)
      (y₀ := 2 * π * ramp a d s)
      (by simp only [hLγ]; rw [hyγ, hval _ 0 (by linarith [hs.1]) (by linarith [hs.2]) (by simp)])
      (by simp only [hLγ]; rw [← hsu, hval _ 0 (by linarith [hs.1]) (by linarith [hs.2]) (by simp)])
          hy
      (by
        rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos, hlip])
    have hmono := monotone_ramp hd a hNs.le
    refine ⟨by nlinarith [Real.pi_pos], fun he => ?_⟩
    obtain ⟨-, -, r, hr⟩ := hb.2.2.2.1 i₀ i₀ s 0 (a + d / 2) 0 (by simp) (by simp)
      (hsu.trans he)
    have hr0 : r = 0 := Int.abs_lt_one_iff.1 (by
      have : |(r : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
      exact_mod_cast this)
    rw [hr0, Int.cast_zero, add_zero] at hr
    have e1 : ramp a d s = 1 / 2 := by
      rw [← hr, ramp, show (a + d / 2 - a) / d = 1 / 2 by field_simp; ring]
      norm_num
    have e2 : 1 / 2 < ramp a d (ρ y - N) := by
      refine lt_max_of_lt_right (lt_min (by norm_num) ?_)
      rw [lt_div_iff₀ hd]
      linarith
    nlinarith [Real.pi_pos]
  have hmono : Monotone L := monotone_of_eventually_le hL fun u => (hkey u).mono fun y => And.left
  refine ⟨?_, fun ⟨u, hu⟩ => ?_⟩
  · have h := hmono (show (0 : ℝ) ≤ 0 + 1 by norm_num)
    rw [hLk] at h
    have : (0 : ℝ) ≤ k := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · obtain ⟨y, hy, hyu⟩ := ((hkey u).and (Ioo_mem_nhdsGT (lt_add_one u))).exists
    have h := hy.2 hu
    have h' := hmono hyu.2.le
    rw [hLk] at h'
    have : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    exact_mod_cast this

/-- **Two families with one set which run forward along a third one have one class**, if every
band of the first meets the centre lines of the third outside the closed set `U`, which meets a
segment across the third family only if it meets its middle. -/
theorem bandClass_eq_of_runsAlong {b₁ : Fin m → ℝ × ℝ → R3} {b₂ : Fin l → ℝ × ℝ → R3}
    (h₁ : IsBandsIn F b₁) (h₂ : IsBandsIn F b₂) (hb : IsBandFamily (𝓡 3) b) {U : Set R3}
    (hU : IsClosed U) (hset : bandSet b₁ = bandSet b₂) (hsub : bandSet b₁ \ U ⊆ bandSet b)
    (hmid : ∀ j x t, |t| ≤ 1 → b j (x, t) ∈ U → b j (x, 0) ∈ U)
    (hr₁ : RunsAlong U b₁ b) (hr₂ : RunsAlong U b₂ b) (hout : ∀ i, ∃ u, b₁ i (u, 0) ∉ U) :
    bandClass F b₁ h₁ = bandClass F b₂ h₂ := by
  refine bandClass_eq_of_bandSet_eq h₁ h₂ hset fun i => ?_
  obtain ⟨u, hu⟩ := hout i
  obtain ⟨j, ε, ρ, hε, -, hρe⟩ := hr₁ i u hu
  have hx := hρe u ⟨by linarith, by linarith⟩
  -- an interval of whole segments outside `U`
  have hxU : ∀ t, |t| ≤ 1 → b j (ρ u, t) ∉ U := fun t ht h => hu (hx ▸ hmid j _ t ht h)
  obtain ⟨d, hd, hdU⟩ : ∃ d > 0, ∀ x t, |x - ρ u| < d → |t| ≤ 1 → b j (x, t) ∉ U := by
    obtain ⟨w₁, w₂, hw₁, hw₂, h1, h2, h3⟩ := generalized_tube_lemma
      (isCompact_singleton (x := ρ u)) (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (hU.isOpen_compl.preimage (hb.1 j).continuous)
      (by rintro ⟨x, t⟩ ⟨rfl, ht⟩; exact hxU t (abs_le.2 ht))
    obtain ⟨d, hd, hsub'⟩ := Metric.isOpen_iff.1 hw₁ (ρ u) (h1 rfl)
    exact ⟨d, hd, fun x t hx ht => h3 ⟨hsub' (by rwa [Metric.mem_ball, Real.dist_eq]),
      h2 (abs_le.1 ht)⟩⟩
  set e := min d (1 / 2) with he
  have he0 : 0 < e := lt_min hd (by norm_num)
  have he1 : e ≤ d := min_le_left _ _
  have he2 : e ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Θ, hΘ, hdeg⟩ := exists_phase hb j (a := ρ u - e / 2) he0 (by linarith) hU
    (isClosed_bandSet h₁.1) hsub fun x t hx ht =>
      hdU x t (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) ht
  refine ⟨Θ, hΘ, fun k hk => ?_, fun i' k hk => ?_⟩
  · exact (hdeg _ ((h₁.1.1 i).continuous.comp (Continuous.prodMk_left 0))
      (fun v => ⟨i, v, 0, by simp, rfl⟩) (fun v => h₁.1.2.1 i v 0) (hr₁ i) k hk).2
        ⟨u, by rw [show ρ u - e / 2 + e / 2 = ρ u by ring]; exact hx.symm⟩
  · exact (hdeg _ ((h₂.1.1 i').continuous.comp (Continuous.prodMk_left 0))
      (fun v => hset ▸ ⟨i', v, 0, by simp, rfl⟩) (fun v => h₂.1.2.1 i' v 0) (hr₂ i') k hk).1

end SkeinStructure.BandBridge
