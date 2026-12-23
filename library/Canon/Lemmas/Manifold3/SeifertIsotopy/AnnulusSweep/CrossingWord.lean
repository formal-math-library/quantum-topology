/-
The word of a loop that meets the core of a band twice.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CurveGroups

/-!
# A loop with two crossings

Let a band have connected outside, and let a loop meet the core twice. Pushed off the half of the
strip next to the core, the loop runs outside the strip except in two windows inside the band, so
under a homomorphism that kills the core it reads a product of values of loops outside the strip
and at most two powers `0`, `1` or `-1` of a crossing loop.

## Main results

* `Manifold3.SeifertIsotopy.exists_crossing_word`
-/

open Function Set Topology Surface FundamentalGroup FramedCover
open DefectTQFT.AGS (bandPush bandPush_apply bandPush_of_notMem bandPush_zero continuous_bandPush)
open Path.Homotopic.Quotient (mk)
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {Φ : Circle × ℝ → M} [T2Space M]

/-- **The word of two crossings.** Let the outside of a strip be path connected, let a
homomorphism kill the core and let a loop meet the core twice. The loop reads, up to
conjugation, values of loops outside the strip and two powers of a crossing loop, which with
those loops generates. -/
theorem exists_crossing_word (hΦ : IsOpenEmbedding Φ)
    (hA : IsPathConnected (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ)
    (hx : Φ (1, 0) ∈ (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ) :
    ∃ g, loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx ⊔ Subgroup.zpowers g = ⊤ ∧
      ∀ {G : Type*} [Group G] (ρ : FundamentalGroup M (Φ (1, 0)) →* G),
        (∀ v ∈ loopsIn (Φ '' (univ ×ˢ {0}))
          (show Φ (1, 0) ∈ Φ '' (univ ×ˢ {(0 : ℝ)}) from ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩),
          ρ v = 1) →
        ∀ (c : C(Circle, M)) (z₁ z₂ : Circle), z₁ ≠ z₂ →
          (∀ z, c z ∈ Φ '' (univ ×ˢ {0}) ↔ z = z₁ ∨ z = z₂) →
          ∀ w, RepresentsLoop w c → ∃ h₁ h₂ h₃, (h₁ ∈ loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx ∧
            h₂ ∈ loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx ∧
            h₃ ∈ loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx) ∧ ∃ i j : ℤ, |i| ≤ 1 ∧
              IsConj (ρ w) (ρ h₁ * ρ g ^ i * ρ h₂ * ρ g ^ j * ρ h₃) := by
  classical
  set A := (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ
  set x₀ := Φ (1, 0)
  set V := Φ '' (univ ×ˢ Ioo (-1 : ℝ) 3)
  set H := loopsIn A hx
  have hmem : ∀ p, Φ p ∈ A ↔ p.2 ∉ Ioo (0 : ℝ) 2 := fun p => by
    simp [A, hΦ.injective.eq_iff]
  -- the two halves of the band outside the strip
  have hlev : ∀ T : Set ℝ, Convex ℝ T → T.Nonempty →
      IsPathConnected (Φ '' (univ ×ˢ T)) := fun T hT hne =>
    ((isPathConnected_univ (X := Circle)).prod (hT.isPathConnected hne)).image hΦ.continuous
  have hx2 : Φ (1, 2) ∈ A := by simp [hmem]
  obtain ⟨β, hβ⟩ : ∃ β : Path x₀ (Φ (1, 2)), ∀ t, β t ∈ V :=
    have h := (hlev _ (convex_Ioo (-1 : ℝ) 3) ⟨0, by norm_num⟩).joinedIn _
      ⟨(1, 0), ⟨trivial, by norm_num⟩, rfl⟩ _ ⟨(1, 2), ⟨trivial, by norm_num⟩, rfl⟩
    ⟨h.somePath, h.somePath_mem⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Path x₀ (Φ (1, 2)), ∀ t, κ t ∈ A :=
    ⟨_, (hA.joinedIn _ hx _ hx2).somePath_mem⟩
  set g := between (mk β) (mk κ)
  refine ⟨g, eq_top_of_band_crossing hΦ hA hx β κ hβ hκ, ?_⟩
  intro G _ ρ hker c₀ z₁ z₂ hne hcross w hw
  -- loops in the band die
  have hloopV : ∀ q : Path x₀ x₀, (∀ t, q t ∈ V) → ρ (fromPath (mk q)) = 1 := by
    intro q hq
    obtain ⟨φ, hφ, h0, h00, h1⟩ := exists_levelPush
    refine hker _ (mk_mem_loopsIn_of_deform _ (continuous_bandPush hΦ hφ h0)
      (fun y => bandPush_zero hΦ.injective _ y)
      (fun s => by simp [x₀, bandPush_apply hΦ.injective, h00]) q fun t => ?_)
    obtain ⟨⟨z, r⟩, ⟨-, hr⟩, e⟩ := hq t
    rw [← e, bandPush_apply hΦ.injective, one_mul]
    exact ⟨_, ⟨trivial, mem_singleton_iff.2 (h1 r hr)⟩, rfl⟩
  have hloopA : ∀ {y : M} (p q : Path x₀ y), (∀ t, p t ∈ A) → (∀ t, q t ∈ A) →
      between (mk p) (mk q) ∈ H := fun p q hp hq => by
    rw [between, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    exact mk_mem_loopsIn hx _ (range_subset_iff.1 (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.2 hp) (range_subset_iff.2 hq)))
  have hsides : ∀ y ∈ A, y ∈ V → ∃ U T : Path x₀ y, (∀ t, U t ∈ V) ∧ (∀ t, T t ∈ A) ∧
      ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ between (mk U) (mk T) = g ^ e := by
    rintro _ hyA ⟨⟨z, r⟩, ⟨-, hr⟩, rfl⟩
    rcases not_and_or.1 ((hmem _).1 hyA) with h | h <;> rw [not_lt] at h
    · have hj := (hlev (Ioc (-1) 0) (convex_Ioc _ _) ⟨0, by norm_num⟩).joinedIn x₀
        ⟨(1, 0), ⟨trivial, by norm_num⟩, rfl⟩ _ ⟨(z, r), ⟨trivial, hr.1, h⟩, rfl⟩
      refine ⟨hj.somePath, hj.somePath, fun t => ?_, fun t => ?_, 0, Or.inl rfl, by simp⟩ <;>
        obtain ⟨q, ⟨-, hq⟩, e⟩ := hj.somePath_mem t <;> rw [← e]
      · exact ⟨q, ⟨trivial, hq.1, by linarith [hq.2]⟩, rfl⟩
      · exact (hmem q).2 fun h' => by linarith [h'.1, hq.2]
    · have hj := (hlev (Ico 2 3) (convex_Ico _ _) ⟨2, by norm_num⟩).joinedIn (Φ (1, 2))
        ⟨(1, 2), ⟨trivial, by norm_num⟩, rfl⟩ _ ⟨(z, r), ⟨trivial, h, hr.2⟩, rfl⟩
      refine ⟨β.trans hj.somePath, κ.trans hj.somePath, range_subset_iff.1 ?_,
        range_subset_iff.1 ?_, 1, Or.inr rfl, by
          rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, between_trans,
            zpow_one]⟩ <;> rw [Path.trans_range] <;> refine union_subset ?_ ?_
      · exact range_subset_iff.2 hβ
      · rintro _ ⟨t, rfl⟩
        obtain ⟨q, ⟨-, hq⟩, e⟩ := hj.somePath_mem t
        exact ⟨q, ⟨trivial, by linarith [hq.1], hq.2⟩, e⟩
      · exact range_subset_iff.2 hκ
      · rintro _ ⟨t, rfl⟩
        obtain ⟨q, ⟨-, hq⟩, e⟩ := hj.somePath_mem t
        rw [← e]
        exact (hmem q).2 fun h' => by linarith [h'.2, hq.1]
  -- a window
  have hwindow : ∀ {u v : M}, u ∈ A → v ∈ A → ∀ r : Path u v, (∀ t, r t ∈ V) →
      ∀ (P : Path x₀ u) (Q : Path x₀ v), (∀ t, P t ∈ A) → (∀ t, Q t ∈ A) →
      ∃ h h', h ∈ H ∧ h' ∈ H ∧ ∃ i : ℤ, |i| ≤ 1 ∧
        ρ (between ((mk P).trans (mk r)) (mk Q)) = ρ h * ρ g ^ i * ρ h' := by
    intro u v hu hv r hr P Q hP hQ
    obtain ⟨Uu, Tu, hUu, hTu, eu, heu, hgu⟩ := hsides u hu (by simpa using hr 0)
    obtain ⟨Uv, Tv, hUv, hTv, ev, hev, hgv⟩ := hsides v hv (by simpa using hr 1)
    refine ⟨between (mk Tv) (mk Q), between (mk P) (mk Tu), hloopA _ _ hTv hQ, hloopA _ _ hP hTu,
      ev - eu, abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    have hk : ρ (between ((mk Uu).trans (mk r)) (mk Uv)) = 1 := by
      rw [between, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      refine hloopV _ (range_subset_iff.1 ?_)
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (union_subset (range_subset_iff.2 hUu) (range_subset_iff.2 hr))
        (range_subset_iff.2 hUv)
    rw [← between_mul ((mk P).trans (mk r)) (mk Tv) (mk Q),
      ← between_mul ((mk P).trans (mk r)) (mk Uv) (mk Tv),
      ← between_mul ((mk P).trans (mk r)) ((mk Uu).trans (mk r)) (mk Uv), between_trans,
      ← between_mul (mk P) (mk Tu) (mk Uu), hgv, ← inv_between (mk Uu) (mk Tu), hgu]
    simp only [map_mul, map_inv, map_zpow, hk, one_mul, zpow_sub]
    group
  -- the times of the two crossings
  obtain ⟨z₀, hz₁, hz₂⟩ : ∃ z₀ : Circle, z₁ ≠ z₀ ∧ z₂ ≠ z₀ := by
    have : Nontrivial Circle := ⟨1, Circle.exp π, fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h'⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    obtain ⟨z₀, hz₀⟩ := ((finite_singleton z₂).insert z₁).exists_notMem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz₀
    exact ⟨z₀, hz₀.1 ∘ Eq.symm, hz₀.2 ∘ Eq.symm⟩
  set K₀ := Φ '' (univ ×ˢ {(0 : ℝ)})
  let f : ℝ → M := fun t => c₀ (z₀ * Circle.exp (2 * π * t))
  have hf : Continuous f := by fun_prop
  have htime : ∀ z, z ≠ z₀ → ∃ t ∈ Ioo (0 : ℝ) 1, z₀ * Circle.exp (2 * π * t) = z := by
    intro z hz
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z₀⁻¹ * z)
    have he : Circle.exp (2 * π * Int.fract (θ / (2 * π))) = z₀⁻¹ * z := by
      rw [← hθ, Circle.exp_eq_exp]
      refine ⟨-⌊θ / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    refine ⟨_, ⟨(Int.fract_nonneg _).lt_of_ne fun h => hz ?_, Int.fract_lt_one _⟩,
      by rw [he, mul_inv_cancel_left]⟩
    rw [← h] at he
    simp only [mul_zero, Circle.exp_zero] at he
    exact (inv_mul_eq_one.1 he.symm).symm
  have honce : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      Circle.exp (2 * π * t) = Circle.exp (2 * π * u) → t = u := by
    intro t ht u hu h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h2 : t = u + m := mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))
    have hm0 : m = 0 := by
      have h3 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    simpa [hm0] using h2
  obtain ⟨s, t, hs, hst, ht, hfs, hft, honly⟩ : ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ f s ∈ K₀ ∧
      f t ∈ K₀ ∧ ∀ u ∈ Icc (0 : ℝ) 1, f u ∈ K₀ → u = s ∨ u = t := by
    obtain ⟨s, hs, hsz⟩ := htime z₁ hz₁
    obtain ⟨t, ht, htz⟩ := htime z₂ hz₂
    have hst : s ≠ t := fun h => hne (by rw [← hsz, h, htz])
    have hsK : f s ∈ K₀ := (hcross _).2 (Or.inl hsz)
    have htK : f t ∈ K₀ := (hcross _).2 (Or.inr htz)
    have honly : ∀ u ∈ Icc (0 : ℝ) 1, f u ∈ K₀ → u = s ∨ u = t := fun u hu h => by
      rcases (hcross _).1 h with h | h
      · exact Or.inl (honce u hu s hs (mul_left_cancel (h.trans hsz.symm)))
      · exact Or.inr (honce u hu t ht (mul_left_cancel (h.trans htz.symm)))
    rcases hst.lt_or_gt with h | h
    exacts [⟨s, t, hs.1, h, ht.2, hsK, htK, honly⟩,
      ⟨t, s, ht.1, h, hs.2, htK, hsK, fun u hu hu' => (honly u hu hu').symm⟩]
  -- windows in the middle of the band
  obtain ⟨ε, hε, hεs, hεt, hεst, hwin⟩ : ∃ ε, 0 < ε ∧ ε < s ∧ ε < 1 - t ∧ ε + ε < t - s ∧
      ∀ u, |u - s| ≤ ε ∨ |u - t| ≤ ε → f u ∈ Φ '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    have hO : IsOpen (f ⁻¹' (Φ '' (univ ×ˢ Ioo (-1 : ℝ) 1))) :=
      (hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage hf
    have hK : ∀ u, f u ∈ K₀ → u ∈ f ⁻¹' (Φ '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
      rintro u ⟨p, ⟨-, hp⟩, e⟩
      exact ⟨p, ⟨trivial, by rw [show p.2 = 0 from hp]; norm_num⟩, e⟩
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hO s (hK s hfs)
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hO t (hK t hft)
    set m := min (min ε₁ ε₂) (min (min s (1 - t)) ((t - s) / 2))
    have hm : 0 < m :=
      lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hs (by linarith)) (by linarith))
    have l1 : m ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have l2 : m ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have l3 : m ≤ s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have l4 : m ≤ 1 - t := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have l5 : m ≤ (t - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨m / 2, half_pos hm, by linarith, by linarith, by linarith, ?_⟩
    rintro u (hu | hu)
    · exact h₁ (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
    · exact h₂ (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  -- off the windows the loop keeps away from the core
  set Z := Icc 0 (s - ε) ∪ Icc (s + ε) (t - ε) ∪ Icc (t + ε) 1
  obtain ⟨η, hη, hη1, hfar⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧
      ∀ u ∈ Z, ∀ p, Φ p = f u → p.2 ∈ Icc (0 : ℝ) 2 → η ≤ p.2 := by
    have hZ : IsCompact Z := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
    set S := Prod.snd '' ((univ ×ˢ Icc (0 : ℝ) 2) ∩ Φ ⁻¹' (f '' Z))
    have hS : IsCompact S := ((isCompact_univ.prod isCompact_Icc).inter_right
      ((hZ.image hf).isClosed.preimage hΦ.continuous)).image continuous_snd
    have h0 : (0 : ℝ) ∉ S := by
      rintro ⟨p, ⟨-, u, hu, he⟩, hp⟩
      have hu' : u ∈ Icc (0 : ℝ) 1 := by
        rcases hu with (hu | hu) | hu <;> constructor <;> linarith [hu.1, hu.2]
      rcases honly u hu' ⟨p, ⟨trivial, hp⟩, he.symm⟩ with h | h <;>
        rcases hu with (hu | hu) | hu <;> linarith [hu.1, hu.2]
    obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0
    refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun u hu p hp hp2 => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hη' (show p.2 ∈ Metric.ball (0 : ℝ) η by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp2.1]
      exact hlt.trans_le (min_le_left _ _)) ⟨p, ⟨⟨trivial, hp2⟩, u, hu, hp.symm⟩, rfl⟩
  -- the push
  let m : ℝ → ℝ := fun h => min h 0 + max 0 (min 2 (2 * h / η)) + max (h - 2) 0
  have hm_neg : ∀ h, h ≤ 0 → m h = h := fun h hh => by
    have : 2 * h / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simp only [m]
    rw [min_eq_left hh, max_eq_left (min_le_of_right_le this), max_eq_right (by linarith)]
    ring
  have hm_big : ∀ h, η ≤ h → h ≤ 2 → m h = 2 := fun h hh hh2 => by
    have : 2 ≤ 2 * h / η := by rw [le_div_iff₀ hη]; linarith
    simp only [m]
    rw [min_eq_right (by linarith), min_eq_left this, max_eq_right (by norm_num),
      max_eq_right (by linarith)]
    ring
  have hm_top : ∀ h, 2 ≤ h → m h = h := fun h hh => by
    have : 2 ≤ 2 * h / η := by rw [le_div_iff₀ hη]; nlinarith
    simp only [m]
    rw [min_eq_right (by linarith), min_eq_left this, max_eq_right (by norm_num),
      max_eq_left (by linarith)]
    ring
  have hm_mid : ∀ h, 0 ≤ h → h ≤ 2 → m h ∈ Icc (0 : ℝ) 2 := fun h hh hh2 => by
    simp only [m]
    rw [min_eq_right hh, max_eq_right (by linarith : h - 2 ≤ 0), zero_add, add_zero]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hφ0 : ∀ h, h ∉ Icc (0 : ℝ) 2 → m h - h = 0 := fun h hh => by
    rcases not_and_or.1 hh with hh | hh <;> rw [not_le] at hh
    · rw [hm_neg h hh.le, sub_self]
    · rw [hm_top h hh.le, sub_self]
  have hP := continuous_bandPush hΦ (by fun_prop : Continuous fun h => m h - h) hφ0
  set P := bandPush Φ fun h => m h - h
  have hPΦ : ∀ p, P 1 (Φ p) = Φ (p.1, m p.2) := fun p => by simp [P, bandPush_apply hΦ.injective]
  let c : C(Circle, M) := ⟨fun z => P 1 (c₀ (z₀ * z)),
    hP.comp (continuous_const.prodMk (by fun_prop))⟩
  have hPc : ∀ u : I, circleLoop c u = P 1 (f u) := fun u => rfl
  have hhom : c₀.Homotopic c := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective z₀
    exact ⟨{ toFun := fun q => P q.1 (c₀ (Circle.exp ((q.1 : ℝ) * θ) * q.2))
             continuous_toFun := hP.comp ((continuous_subtype_val.comp continuous_fst).prodMk
               (by fun_prop))
             map_zero_left := fun z => by simp [P, bandPush_zero hΦ.injective]
             map_one_left := fun z => by simp [c, hθ] }⟩
  have hout : ∀ u ∈ Z, P 1 (f u) ∈ A := by
    intro u hu
    by_cases hr : f u ∈ range Φ
    · obtain ⟨p, hp⟩ := hr
      rw [← hp, hPΦ, hmem]
      show m p.2 ∉ Ioo (0 : ℝ) 2
      by_cases h2 : p.2 ∈ Icc (0 : ℝ) 2
      · rw [hm_big _ (hfar u hu p hp h2) h2.2]
        exact fun h => lt_irrefl 2 h.2
      · rcases not_and_or.1 h2 with h | h <;> rw [not_le] at h
        · rw [hm_neg _ h.le]
          exact fun h' => by linarith [h'.1]
        · rw [hm_top _ h.le]
          exact fun h' => by linarith [h'.2]
    · rw [show P 1 (f u) = f u from bandPush_of_notMem _ _ hr]
      exact fun ⟨q, _, e⟩ => hr ⟨q, e⟩
  have hband : ∀ u, |u - s| ≤ ε ∨ |u - t| ≤ ε → P 1 (f u) ∈ V := by
    intro u hu
    obtain ⟨p, ⟨-, hp⟩, he⟩ := hwin u hu
    rw [← he, hPΦ]
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    show m p.2 ∈ Ioo (-1 : ℝ) 3
    rcases le_total p.2 0 with h | h
    · rw [hm_neg _ h]
      exact ⟨hp.1, by linarith⟩
    · have := hm_mid _ h (by linarith [hp.2])
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- the cut loop
  let γ := circleLoop c
  let a₁ : I := ⟨s - ε, by linarith, by linarith⟩
  let a₂ : I := ⟨s + ε, by linarith, by linarith⟩
  let a₃ : I := ⟨t - ε, by linarith, by linarith⟩
  let a₄ : I := ⟨t + ε, by linarith, by linarith⟩
  let τ : ℕ → I := fun k => [0, a₁, a₂, a₃, a₄].getD k 1
  have hZA : ∀ u : I, (u : ℝ) ∈ Z → γ u ∈ A := fun u hu => hout _ hu
  have hτ : ∀ k, (τ k : ℝ) ∈ Z := fun k => by
    have hZ0 : (0 : ℝ) ∈ Z := Or.inl (Or.inl ⟨le_rfl, by linarith⟩)
    have hZ1 : (1 : ℝ) ∈ Z := Or.inr ⟨by linarith, le_rfl⟩
    match k with
    | 0 => exact hZ0
    | 1 => exact Or.inl (Or.inl ⟨by simp [τ, a₁]; linarith, by simp [τ, a₁]⟩)
    | 2 => exact Or.inl (Or.inr ⟨by simp [τ, a₂], by simp [τ, a₂]; linarith⟩)
    | 3 => exact Or.inl (Or.inr ⟨by simp [τ, a₃]; linarith, by simp [τ, a₃]⟩)
    | 4 => exact Or.inr ⟨by simp [τ, a₄], by simp [τ, a₄]; linarith⟩
    | k + 5 => simpa [τ] using hZ1
  let C : ∀ k, Path x₀ (γ (τ k)) := fun k => (hA.joinedIn _ hx _ (hZA _ (hτ k))).somePath
  have hC : ∀ k t, C k t ∈ A := fun k => JoinedIn.somePath_mem _
  let p₀ : Path x₀ (c 1) := (C 0).cast rfl γ.source.symm
  -- the class of the loop
  have hrep : RepresentsLoop (between ((mk p₀).trans (mk γ)) (mk p₀)) c := by
    refine ⟨p₀, ?_⟩
    rw [fundamentalGroupMulEquivOfPath_apply, between]
    show (mk p₀.symm).trans ((((mk p₀).trans (mk γ)).trans (mk p₀).symm).trans (mk p₀)) = mk γ
    simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hconj : IsConj (ρ w) (ρ (between ((mk p₀).trans (mk γ)) (mk p₀))) :=
    ρ.map_isConj ((hw.of_homotopic hhom).isConj hrep)
  have h05 : between ((mk p₀).trans (mk γ)) (mk p₀) =
      between ((mk (C 0)).trans (mk (γ.subpath (τ 0) (τ 5)))) (mk (C 5)) := by
    have e5 : ∀ t, C 5 t = C 0 t := by
      have key : ∀ (y y' : M) (h : y ∈ A) (h' : y' ∈ A), y = y' → ∀ t,
          (hA.joinedIn _ hx _ h).somePath t = (hA.joinedIn _ hx _ h').somePath t := by
        rintro y _ h h' rfl t
        rfl
      exact key (γ (τ 5)) (γ (τ 0)) (hZA _ (hτ 5)) (hZA _ (hτ 0)) (γ.target.trans γ.source.symm)
    have e : γ.subpath (τ 0) (τ 5) = γ.cast γ.source γ.target := Path.subpath_zero_one γ
    rw [e, between, between]
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg (fun q => fromPath (mk q)) (Path.ext (funext fun u => ?_))
    simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, p₀, e5]
    split_ifs with h₁ h₂ <;> first
      | rfl
      | (refine (Eq.trans ?_ (Path.trans_apply (C 0) (γ.cast γ.source γ.target) _).symm)
         simp only [h₂, dite_true, dite_false]; rfl)
  rw [h05, between_subpath_eq_prod γ τ (fun k => mk (C k)) 5] at hconj
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, map_mul] at hconj
  -- the five pieces
  have hpiece : ∀ k, (Icc (τ k : ℝ) (τ (k + 1)) ⊆ Z) → τ k ≤ τ (k + 1) →
      between ((mk (C k)).trans (mk (γ.subpath (τ k) (τ (k + 1))))) (mk (C (k + 1))) ∈ H := by
    intro k hk hle
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine hloopA _ _ (range_subset_iff.1 ?_) (hC _)
    rw [Path.trans_range, Path.range_subpath_of_le _ _ _ hle]
    refine union_subset (range_subset_iff.2 (hC k)) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hZA u (hk ⟨hu.1, hu.2⟩)
  have hjump : ∀ k, τ k ≤ τ (k + 1) → (∀ u : ℝ, u ∈ Icc (τ k : ℝ) (τ (k + 1)) →
      |u - s| ≤ ε ∨ |u - t| ≤ ε) → ∃ h h', h ∈ H ∧ h' ∈ H ∧ ∃ i : ℤ, |i| ≤ 1 ∧
        ρ (between ((mk (C k)).trans (mk (γ.subpath (τ k) (τ (k + 1))))) (mk (C (k + 1)))) =
          ρ h * ρ g ^ i * ρ h' := by
    intro k hle hk
    refine hwindow (hZA _ (hτ k)) (hZA _ (hτ _)) _ (range_subset_iff.1 ?_) _ _ (hC k) (hC _)
    rw [Path.range_subpath_of_le _ _ _ hle]
    rintro _ ⟨u, hu, rfl⟩
    exact hband u (hk u ⟨hu.1, hu.2⟩)
  have h0 := hpiece 0 (fun u hu => Or.inl (Or.inl hu)) (show (0 : ℝ) ≤ s - ε by linarith)
  obtain ⟨a, b, ha, hb, i, hi, h1⟩ := hjump 1 (show s - ε ≤ s + ε by linarith)
    fun u (hu : u ∈ Icc (s - ε) (s + ε)) =>
      Or.inl (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have h2 := hpiece 2 (fun u hu => Or.inl (Or.inr hu)) (show s + ε ≤ t - ε by linarith)
  obtain ⟨a', b', ha', hb', j, hj, h3⟩ := hjump 3 (show t - ε ≤ t + ε by linarith)
    fun u (hu : u ∈ Icc (t - ε) (t + ε)) =>
      Or.inr (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have h4 := hpiece 4 (fun u hu => Or.inr hu) (show t + ε ≤ 1 by linarith)
  rw [h1, h3] at hconj
  refine ⟨_, _, _, ⟨mul_mem h4 ha', mul_mem (mul_mem hb' h2) ha, mul_mem hb h0⟩, j, i, hj, ?_⟩
  simpa only [map_mul, mul_assoc] using hconj

end Manifold3.SeifertIsotopy

end
