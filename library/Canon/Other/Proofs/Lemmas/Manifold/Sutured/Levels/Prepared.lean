import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Carries
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChainLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildSlab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildWindow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Nudge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Straighten

/-!
# A sheet prepared for the levels of a chain

Before the critical values on the sheet are moved next to the levels of a chain the sheet is made
radial, in position at the levels, and given witnesses along its rim of the signs of the slabs.
All this is a matter of the sheet near the edge, and it holds near each level.

## Main definitions

* `Canon.Sutured.Prepared`, `Canon.Sutured.IsHeightRegular`, `Canon.Sutured.collar`

## Main results

* `Canon.Sutured.Prepared.congr`, `Canon.Sutured.Prepared.exists_good`
* `Canon.Sutured.Prepared.eventually_slab`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- The height is regular at the point of the sheet. -/
def IsHeightRegular (φ : SphereThree → ℂ) (x : SphereThree) : Prop :=
  Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, levelHeight y)) x)

/-- Regularity of the height is local. -/
theorem IsHeightRegular.of_eventuallyEq {ψ ψ' : SphereThree → ℂ} {x : SphereThree}
    (h : IsHeightRegular ψ x) (he : ψ' =ᶠ[𝓝 x] ψ) : IsHeightRegular ψ' x := by
  have hev : (fun y => ((ψ' y).im, levelHeight y)) =ᶠ[𝓝 x] fun y => ((ψ y).im, levelHeight y) :=
    he.mono fun y hy => by
      show ((ψ' y).im, levelHeight y) = _
      rw [hy]
  rw [IsHeightRegular, hev.mfderiv_eq]
  exact h

/-- A vector along the sheet that raises the height makes it regular. -/
theorem isHeightRegular_of_witness (hφ : Q.IsSheet φ) {x : SphereThree} (hx : x ∈ Q.sheet φ)
    {w : TangentSpace (𝓡 3) x} (hz : mvfderiv (𝓡 3) levelHeight x w = 1)
    (hw : mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0) : IsHeightRegular φ x :=
  surjective_mfderiv_pair ((hφ.contMDiff_im x).mdifferentiableAt (by simp))
    ((contMDiff_levelHeight x).mdifferentiableAt (by simp)) (hφ.regular x hx.1 hx.2) hw
    (fun h => one_ne_zero (α := ℝ) (hz.symm.trans h))

/-- Where the height is regular a vector along the sheet raises it at unit speed. -/
theorem exists_witness_of_regular (hφ : Q.IsSheet φ) {x : SphereThree}
    (h : IsHeightRegular φ x) : ∃ w : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) levelHeight x w = 1 ∧ mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 := by
  obtain ⟨w, hw⟩ := h ((0 : ℝ), (1 : ℝ))
  have hw' := (mfderiv_pair_apply ((hφ.contMDiff_im x).mdifferentiableAt (by simp))
    ((contMDiff_levelHeight x).mdifferentiableAt (by simp)) w).symm.trans hw
  exact ⟨w, congrArg Prod.snd hw', congrArg Prod.fst hw'⟩

/-- The sheet is prepared: radial in the window, in position at levels `t` of a chain, and with
witnesses of the sign `σ` of each slab along its rim. -/
structure Prepared (W : Window K) (P Q : Piece SphereThree) (φ ψ : SphereThree → ℂ) (n : ℕ)
    (t σ : ℕ → ℝ) : Prop where
  carries : Carries K P Q φ ψ
  radial : IsRadialIn W Q ψ
  chain : IsLevelChain W Q n t
  positioned : ∀ i ≤ n, IsPositionedAt Q ψ (t i)
  sq : ∀ k, σ k ^ 2 = 1
  first : σ 0 = 1
  last : σ (n + 1) = -1
  slab : ∀ k < n + 2, IsMonotoneSlab levelHeight Q.height (σ k) (allLevels W n t k)
    (allLevels W n t (k + 1))
  witness : ∀ k < n + 2, Q.HasRimWitness ψ levelHeight (σ k) (allLevels W n t k)
    (allLevels W n t (k + 1))

variable {n : ℕ} {t σ : ℕ → ℝ}

/-- Preparation is a matter of the sheet near the edge. -/
theorem Prepared.congr {ψ' : SphereThree → ℂ}
    (h : Prepared W P Q φ ψ n t σ) (hk : Kept K P Q φ ψ ψ') :
    Prepared W P Q φ ψ' n t σ := by
  obtain ⟨hc, U, hU, hEU, he⟩ := hk
  refine ⟨hc, h.radial.congr_edge ⟨U, hU, hEU, he⟩, h.chain,
    fun i hi => (h.positioned i hi).congr h.carries.isSheet hc.isSheet (he.mono hEU),
    h.sq, h.first, h.last, h.slab, fun k hk x hx hz => ?_⟩
  have hxU := hEU (show x ∈ Q.edge from hx.1)
  obtain ⟨w, h1, h2, h3⟩ := h.witness k hk x ⟨hx.1, (he hxU).symm.trans hx.2⟩ hz
  refine ⟨w, h1, ?_, h3⟩
  have hev : (fun y => (ψ' y).im) =ᶠ[𝓝 x] fun y => (ψ y).im :=
    (he.eventuallyEq_of_mem (hU.mem_nhds hxU)).fun_comp Complex.im
  rw [mvfderiv, hev.mfderiv_eq]
  exact h2

/-- The signs are `1` and `-1`. -/
theorem Prepared.sigma_cases (h : Prepared W P Q φ ψ n t σ) (k : ℕ) : σ k = 1 ∨ σ k = -1 :=
  sq_eq_one_iff.1 (h.sq k)

/-- Along the rim the height is regular in the window. -/
theorem Prepared.regular_rim (h : Prepared W P Q φ ψ n t σ) {x : SphereThree} (hx : x ∈ Q.rim ψ)
    (hz : levelHeight x ∈ Icc W.low W.high) : IsHeightRegular ψ x := by
  obtain ⟨k, hk, hkz⟩ := exists_mem_slab (n := n) (t := t) hz
  obtain ⟨w, h1, h2, -⟩ := h.witness k hk x hx hkz
  exact isHeightRegular_of_witness h.carries.isSheet
    ⟨(show Q.height x = 0 from hx.1).ge, hx.2⟩ h1 h2

/-- The collar of the slab `k`. -/
def collar (W : Window K) (n : ℕ) (t σ : ℕ → ℝ) (η : ℝ) (k : ℕ) : Set ℝ :=
  if σ k = 1 then Ioo (allLevels W n t (k + 1) - η) (allLevels W n t (k + 1))
  else Ioo (allLevels W n t k) (allLevels W n t k + η)

private theorem eventually_width {p : ℝ → Prop} (h : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, p ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε :=
  have ⟨_, hε₀, h⟩ := h
  mem_of_superset (Ioc_mem_nhdsGT hε₀) h

/-- A slab of the rounded cuts without critical values inside or at its ends. -/
theorem Prepared.eventually_slab (h : Prepared W P Q φ ψ n t σ) {S : Finset ℝ}
    (hS : ∀ x ∈ Q.sheet ψ, levelHeight x ∈ Icc W.low W.high → levelHeight x ∉ (S : Set ℝ) →
      IsHeightRegular ψ x) {a b : ℝ} {k : ℕ} (hk : k < n + 2)
    (hab : Icc a b ⊆ Icc (allLevels W n t k) (allLevels W n t (k + 1)))
    (hfree : ∀ c ∈ S, c ∉ Icc a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (Q.cutHeight ψ ε) (σ k) a b := by
  refine eventually_width (h.carries.isSheet.exists_isMonotoneSlab_cutHeight contMDiff_levelHeight
    (fun h0 => by simpa [h0] using h.sq k) ((h.slab k hk).mono hab) fun x hx hz => ?_)
  by_cases h0 : Q.height x = 0
  · obtain ⟨w, h1, h2, h3⟩ := h.witness k hk x ⟨h0, hx.2⟩ (hab hz)
    exact ⟨w, h1, h2, fun _ => h3⟩
  · have hwin : levelHeight x ∈ Icc W.low W.high :=
      ⟨(h.chain.allLevels_mem (by omega : k ≤ n + 2)).1.trans (hab hz).1,
        (hab hz).2.trans (h.chain.allLevels_mem (by omega : k + 1 ≤ n + 2)).2⟩
    obtain ⟨w, h1, h2⟩ := exists_witness_of_regular h.carries.isSheet
      (hS x hx hwin fun hc => hfree _ hc hz)
    exact ⟨w, h1, h2, fun h => absurd h h0⟩

/-- A point of a collar is near the level at its inner end. -/
theorem Prepared.exists_near (h : Prepared W P Q φ ψ n t σ) {η c : ℝ} {k : ℕ} (hk : k < n + 2)
    (hc : c ∈ collar W n t σ η k) : ∃ i ≤ n, |c - t i| < η := by
  unfold collar at hc
  split_ifs at hc with hσ
  · have hkn : k ≤ n := by
      by_contra hne
      rw [show k = n + 1 from by omega, h.last] at hσ
      norm_num at hσ
    rw [allLevels_succ W t hkn] at hc
    exact ⟨k, hkn, abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.1, hc.2]⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0, h.first] at hσ
      exact hσ rfl
    rw [allLevels_succ W t (by omega : j ≤ n)] at hc
    exact ⟨j, by omega, abs_lt.2 ⟨by linarith [hc.1, hc.2], by linarith [hc.2]⟩⟩

/-- Good levels about those of the chain. -/
theorem Prepared.exists_good (h : Prepared W P Q φ ψ n t σ) :
    ∃ ρ > (0 : ℝ), ∀ i ≤ n, ∀ c, |c - t i| < ρ →
      c ∈ Ioo W.bottom W.top ∧ Q.IsRegularLevel levelHeight c ∧
      (∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) ∧
      Q.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      IsPositionedAt Q ψ c := by
  have hev : ∀ i ≤ n, ∀ᶠ c in 𝓝 (t i), c ∈ Ioo W.bottom W.top ∧
      Q.IsRegularLevel levelHeight c ∧
      (∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) ∧
      Q.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      IsPositionedAt Q ψ c := fun i hi => by
    have hm := h.chain.mem_Ioo hi
    filter_upwards [Ioo_mem_nhds hm.1 hm.2, h.chain.eventually hi,
      (h.positioned i hi).eventually h.carries.isSheet (h.chain.regular i hi)
        (h.chain.sutures_transverse i hi)] with c h1 h2 h3
    exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h3⟩
  have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (n + 1), ∀ c, |c - t i| < ρ →
      c ∈ Ioo W.bottom W.top ∧ Q.IsRegularLevel levelHeight c ∧
      (∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) ∧
      Q.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      IsPositionedAt Q ψ c := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hev i (by simp at hi; omega))
    filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ c hc
    exact hr' (by rw [Real.dist_eq]; exact hc.trans_le hρ.2)
  obtain ⟨ρ, hρ, hρ0⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ0, fun i hi => hρ i (Finset.mem_range.2 (by omega))⟩

end Canon.Sutured

end
