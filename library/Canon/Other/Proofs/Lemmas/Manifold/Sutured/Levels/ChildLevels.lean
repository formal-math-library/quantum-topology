import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildIndex
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.CollarSaddle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MovedLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PreparedExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PreparedPhases
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ThinSutures

/-!
# The levels of children in a window

From a sheet in final position the thin children have levels in the window: those of the chain
and, at each critical value `c` on the sheet, `c - η`, `c` and `c + η`. The slabs between them are
monotone for the rounded cuts, the indices are at most those of the piece, and the filled sutures
lie in the product. So all children have levels up to a move that fixes the knot.

## Main results

* `Canon.Sutured.Prepared.eventually_hasLevels`
* `Canon.Sutured.HasLevels.exists_children`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ ψ : SphereThree → ℂ} {n : ℕ}
  {t σ : ℕ → ℝ}

private theorem eventually_width {p : ℝ → Prop} (h : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, p ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε :=
  have ⟨_, hε₀, h⟩ := h
  mem_of_superset (Ioc_mem_nhdsGT hε₀) h

/-- All the children of small width have levels, from a sheet in the final position. -/
theorem Prepared.eventually_hasLevels (h : Prepared W P Q φ ψ n t σ) {η ρ : ℝ} {S : Finset ℝ}
    (hη : 0 < η) (hηρ : 2 * η ≤ ρ)
    (hgood : ∀ i ≤ n, ∀ c, |c - t i| < ρ →
      c ∈ Ioo W.bottom W.top ∧ Q.IsRegularLevel levelHeight c ∧
      (∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) ∧
      Q.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 ∧
      IsPositionedAt Q ψ c)
    (hS : ∀ c ∈ S, ∃ k < n + 2, c ∈ collar W n t σ η k)
    (hmorse : ∀ c ∈ Icc W.low W.high, Q.IsMorseLevel ψ levelHeight c)
    (hregS : ∀ x ∈ Q.sheet ψ, levelHeight x ∈ Icc W.low W.high → levelHeight x ∉ (S : Set ℝ) →
      IsHeightRegular ψ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R, Q.IsChildOfWidth ψ ε R →
      ∃ R', R.HasSameSets R' ∧ HasLevels W R' := by
  classical
  have hφ := h.carries.isSheet
  have hwin : ∀ {c}, c ∈ Ioo W.bottom W.top → c ∈ Icc W.low W.high := fun {c} hc =>
    ⟨(W.low_lt_bottom.trans hc.1).le, (hc.2.trans W.top_lt_high).le⟩
  have hSgood : ∀ c ∈ S, ∃ i ≤ n, |c - t i| < η := fun c hc =>
    have ⟨k, hk, hkc⟩ := hS c hc
    h.exists_near hk hkc
  have hScrit : ∀ c ∈ S, ∀ᶠ η' in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMonotoneSlab levelHeight (Q.cutHeight ψ ε) (-1) (c - η') c ∧
      IsMonotoneSlab levelHeight (Q.cutHeight ψ ε) 1 c (c + η') := fun c hc => by
    obtain ⟨i, hi, hci⟩ := hSgood c hc
    obtain ⟨hI, hl, -, -, hp⟩ := hgood i hi c (by linarith)
    obtain ⟨η₀, hη₀, hev⟩ := hφ.exists_isMonotoneSlab_critical contMDiff_levelHeight hl
      (fun x hx hxc => hp.rim x hx.1 hx.2 hxc) (hmorse c (hwin hI))
    filter_upwards [Ioc_mem_nhdsGT hη₀] with η' hη'
    exact (eventually_width hev).mono fun ε hε =>
      ⟨hε.1.mono (Icc_subset_Icc (by linarith [hη'.2]) le_rfl),
        hε.2.mono (Icc_subset_Icc le_rfl (by linarith [hη'.2]))⟩
  have hSapart : ∀ c ∈ S, ∀ᶠ η' in 𝓝[>] (0 : ℝ), ∀ d ∈ S, d ≠ c → 2 * η' < |d - c| := fun c _ =>
    (Filter.eventually_all_finset S).2 fun d _ => by
      by_cases hd : d = c
      · exact Eventually.of_forall fun _ h => absurd hd h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.2 (sub_ne_zero.2 hd)))] with η' h' _
        linarith [h'.2]
  obtain ⟨η', ⟨⟨hcrit, hapart⟩, hη'⟩, hη'0⟩ := (((((Filter.eventually_all_finset S).2 hScrit).and
    ((Filter.eventually_all_finset S).2 hSapart)).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hη))).and (self_mem_nhdsWithin (α := ℝ) (s := Ioi (0 : ℝ)))).exists
  replace hη'0 : (0 : ℝ) < η' := hη'0
  -- the new levels
  set L : Finset ℝ := (Finset.range (n + 1)).image t ∪ S ∪ S.image (· - η') ∪ S.image (· + η')
  have hLt : ∀ i ≤ n, t i ∈ L := fun i hi => by
    simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact .inl (.inl (.inl ⟨i, by omega, rfl⟩))
  have hLS : ∀ c ∈ S, c ∈ L ∧ c - η' ∈ L ∧ c + η' ∈ L := fun c hc => by
    simp only [L, Finset.mem_union, Finset.mem_image]
    exact ⟨.inl (.inl (.inr hc)), .inl (.inr ⟨c, hc, rfl⟩), .inr ⟨c, hc, rfl⟩⟩
  have hLnear : ∀ c ∈ L, ∃ i ≤ n, |c - t i| < ρ := fun c hc => by
    simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hc
    rcases hc with ((⟨i, hi, rfl⟩ | hc) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact ⟨i, by omega, by simp; linarith⟩
    · obtain ⟨i, hi, h'⟩ := hSgood c hc; exact ⟨i, hi, by linarith⟩
    · obtain ⟨i, hi, h'⟩ := hSgood d hd
      exact ⟨i, hi, by rw [abs_lt] at h' ⊢; constructor <;> linarith⟩
    · obtain ⟨i, hi, h'⟩ := hSgood d hd
      exact ⟨i, hi, by rw [abs_lt] at h' ⊢; constructor <;> linarith⟩
  have hLgood := fun c (hc : c ∈ L) => have ⟨i, hi, h'⟩ := hLnear c hc; hgood i hi c h'
  -- a gap lies in one slab
  have hgap : ∀ a b, a < b → a ∈ Icc W.low W.high → b ∈ Icc W.low W.high →
      (∀ c ∈ L, c ∉ Ioo a b) → ∃ s : ℝ, s ^ 2 = 1 ∧
        (a = W.low → s = 1) ∧ (b = W.high → s = -1) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (Q.cutHeight ψ ε) s a b := by
    intro a b hab ha hb hempty
    by_cases haS : a ∈ S
    · have hbη : b ≤ a + η' := by
        by_contra h'
        exact hempty _ (hLS a haS).2.2 ⟨by linarith, not_le.1 h'⟩
      refine ⟨1, one_pow 2, fun _ => rfl, fun hb' => ?_,
        (hcrit a haS).mono fun ε hε => hε.2.mono (Icc_subset_Icc le_rfl hbη)⟩
      have := (hLgood _ (hLS a haS).2.2).1.2
      linarith [W.top_lt_high]
    by_cases hbS : b ∈ S
    · have haη : b - η' ≤ a := by
        by_contra h'
        exact hempty _ (hLS b hbS).2.1 ⟨not_le.1 h', by linarith⟩
      refine ⟨-1, neg_one_sq, fun ha' => ?_, fun _ => rfl,
        (hcrit b hbS).mono fun ε hε => hε.1.mono (Icc_subset_Icc haη le_rfl)⟩
      have := (hLgood _ (hLS b hbS).2.1).1.1
      linarith [W.low_lt_bottom]
    obtain ⟨k, hk, hkm⟩ := exists_mem_slab (W := W) (n := n) (t := t)
      (c := (a + b) / 2) ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hno : ∀ j ≤ n + 2, allLevels W n t j ∉ Ioo a b := fun j hj hjab => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : allLevels W n t 0 = W.low := by simp [allLevels]
        linarith [hjab.1, ha.1]
      by_cases hjn : j ≤ n + 1
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [allLevels_succ W t (by omega : i ≤ n)] at hjab
        exact hempty _ (hLt i (by omega)) hjab
      · rw [show j = n + 2 from by omega, IsLevelChain.allLevels_last] at hjab
        linarith [hjab.2, hb.2]
    have hka : allLevels W n t k ≤ a := by
      by_contra h'
      exact hno k (by omega) ⟨not_le.1 h', hkm.1.trans_lt (by linarith)⟩
    have hkb : b ≤ allLevels W n t (k + 1) := by
      by_contra h'
      exact hno (k + 1) (by omega) ⟨lt_of_lt_of_le (by linarith) hkm.2, not_le.1 h'⟩
    refine ⟨σ k, h.sq k, fun ha' => ?_, fun hb' => ?_,
      h.eventually_slab hregS hk (Icc_subset_Icc hka hkb) fun c hc hcab => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact h.first
      · have h0 := h.chain.allLevels_lt (show 0 < n + 2 by omega)
        have h1 := h.chain.allLevels_mono (Nat.succ_le_of_lt hk0) (by omega : k ≤ n + 2)
        have h2 : allLevels W n t 0 = W.low := by simp [allLevels]
        simp only [Nat.zero_add] at h0
        linarith
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hk1
      · exact h.last
      · have h0 := h.chain.allLevels_lt (show n + 1 < n + 2 by omega)
        have h1 := h.chain.allLevels_mono (show k + 1 ≤ n + 1 by omega) (by omega)
        have h2 : allLevels W n t (n + 1 + 1) = W.high := IsLevelChain.allLevels_last
        linarith
    · rcases eq_or_lt_of_le hcab.1 with rfl | hca
      · exact haS hc
      rcases eq_or_lt_of_le hcab.2 with rfl | hcb
      · exact hbS hc
      · exact hempty c (hLS c hc).1 ⟨hca, hcb⟩
  -- the sorted levels
  have hLne : L.Nonempty := ⟨_, hLt 0 (Nat.zero_le n)⟩
  obtain ⟨m, hm⟩ : ∃ m, L.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hLne.card_ne_zero
  set f := L.orderEmbOfFin hm
  let s : ℕ → ℝ := fun i => if hi : i < m + 1 then f ⟨i, hi⟩ else 0
  have hsf : ∀ i (hi : i < m + 1), s i = f ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hsL : ∀ i ≤ m, s i ∈ L := fun i hi => by
    rw [hsf i (by omega)]; exact L.orderEmbOfFin_mem hm _
  have hssurj : ∀ c ∈ L, ∃ i ≤ m, s i = c := fun c hc => by
    have : c ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, by omega, hsf i hi⟩
  have hsmono : ∀ i j, i < j → j ≤ m → s i < s j := fun i j hij hj => by
    rw [hsf i (by omega), hsf j (by omega)]
    exact f.strictMono hij
  have hsgap : ∀ i < m, ∀ c ∈ L, c ∉ Ioo (s i) (s (i + 1)) := fun i hi c hc hc' => by
    obtain ⟨j, hj, rfl⟩ := hssurj c hc
    rcases le_or_gt j i with hji | hji
    · rcases eq_or_lt_of_le hji with rfl | hlt
      · exact lt_irrefl _ hc'.1
      · exact lt_asymm hc'.1 (hsmono j i hlt (by omega))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with rfl | hlt
      · exact lt_irrefl _ hc'.2
      · exact lt_asymm hc'.2 (hsmono (i + 1) j hlt hj)
  have hfirst : ∀ c ∈ L, c ∉ Ioo W.low (s 0) := fun c hc hc' => by
    obtain ⟨j, hj, rfl⟩ := hssurj c hc
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact lt_irrefl _ hc'.2
    · exact lt_asymm hc'.2 (hsmono 0 j hj0 hj)
  have hlast : ∀ c ∈ L, c ∉ Ioo (s m) W.high := fun c hc hc' => by
    obtain ⟨j, hj, rfl⟩ := hssurj c hc
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact lt_irrefl _ hc'.1
    · exact lt_asymm hc'.1 (hsmono j m hlt le_rfl)
  have hbtm := fun i (hi : i ≤ m) => (hLgood _ (hsL i hi)).1
  have hlh : W.low ≤ W.high := (hwin (hbtm 0 (Nat.zero_le m))).1.trans
    (hwin (hbtm 0 (Nat.zero_le m))).2
  obtain ⟨σ₀, -, hσ₀, -, hlow⟩ :=
    hgap W.low (s 0) (W.low_lt_bottom.trans (hbtm 0 (Nat.zero_le m)).1)
    (left_mem_Icc.2 hlh) (hwin (hbtm 0 (Nat.zero_le m))) hfirst
  obtain ⟨σ₁, -, -, hσ₁, hhigh⟩ := hgap (s m) W.high ((hbtm m le_rfl).2.trans W.top_lt_high)
    (hwin (hbtm m le_rfl)) (right_mem_Icc.2 hlh) hlast
  rw [hσ₀ rfl] at hlow
  rw [hσ₁ rfl] at hhigh
  choose! τ hτ _ _ hmid using fun i (hi : i < m) => hgap (s i) (s (i + 1))
    (hsmono i (i + 1) (Nat.lt_succ_self i) hi) (hwin (hbtm i hi.le)) (hwin (hbtm (i + 1) hi))
    (hsgap i hi)
  -- small widths
  have hlevel : ∀ c ∈ L, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R, Q.IsChildOfWidth ψ ε R →
      R.IsRegularLevel levelHeight c ∧
      (∀ x, R.height x = 0 → R.sign x = 0 → levelHeight x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (R.height y, R.sign y, levelHeight y)) x)) ∧
      R.levelIndex levelHeight c ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 := fun c hc => by
    obtain ⟨hI, hl, hst, hidx, hp⟩ := hLgood c hc
    filter_upwards [eventually_width (Piece.exists_levelIndex_child_le (Ioo_subset_Icc_self hI) hφ
      h.carries.meetsEdge h.carries.normalRim h.radial h.carries.nonempty h.carries.isTaut
      h.carries.childTaut h.carries.childSutures hl hst hp
      (hmorse c (hwin hI))), eventually_width (hφ.eventually_sutures_transverse
        contMDiff_levelHeight hp.rim hst hp.off_triple)] with ε h1 h2 R hR
    exact ⟨(h1 R hR).1, h2 R hR, (h1 R hR).2.trans hidx⟩
  filter_upwards [eventually_width (h.radial.eventually_isInWindow hφ), hlow, hhigh,
    (Filter.eventually_all_finset L).2 hlevel,
    (Filter.eventually_all_finset (Finset.range m)).2
      fun i hi => hmid i (Finset.mem_range.1 hi)] with ε hw hl' hh' hlev hmid' R hR
  obtain ⟨R', U, C, hR', hsame, hC, hU, hEU, heh, hes⟩ := hR.exists_sameSets hφ
  have hslab : ∀ {s' a b : ℝ}, IsMonotoneSlab levelHeight (Q.cutHeight ψ ε) s' a b →
      IsMonotoneSlab levelHeight R'.height s' a b := fun hm' x hx hz => by
    have he : R'.height =ᶠ[𝓝 x] Q.cutHeight ψ ε :=
      heh.eventuallyEq_of_mem (hU.mem_nhds (hEU hx))
    obtain ⟨w, h1, h2⟩ := hm' x (he.self_of_nhds.symm.trans hx) hz
    exact ⟨w, h1, by rwa [mvfderiv, he.mfderiv_eq]⟩
  exact ⟨R', hsame, hw R' hR' U C hC hU hEU heh hes, m, s,
    { bottom_lt := (hbtm 0 (Nat.zero_le m)).1
      lt_top := (hbtm m le_rfl).2
      lt_succ := fun i hi => hsmono i (i + 1) (Nat.lt_succ_self i) hi
      regular := fun i hi => (hlev _ (hsL i hi) R' hR').1
      sutures_transverse := fun i hi => (hlev _ (hsL i hi) R' hR').2.1
      index_le := fun i hi => (hlev _ (hsL i hi) R' hR').2.2
      slab := fun i hi => ⟨τ i, hτ i hi, hslab (hmid' i (Finset.mem_range.2 hi))⟩
      slab_low := hslab hl'
      slab_high := hslab hh' }⟩

/-- The children along a sheet of a piece with the sets of one with levels in a window have moved
levels. -/
theorem HasLevels.exists_children (h : HasLevels W Q) (hPQ : P.HasSameSets Q) (htP : P.IsTaut)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hn : P.HasNormalRim φ) (hb : P.HasBandRim φ)
    (ht : ∀ P', P.IsChild φ P' → P'.IsTaut) (hsu : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty)
    (hf : P.filled.Nonempty) {P' : Piece SphereThree} (hP' : P.IsChild φ P') :
      HasMovedLevels W P' := by
  obtain ⟨Q₁, ψ, n, t, σ, h₁⟩ := exists_prepared h hPQ htP hφ hm hn hb ht hsu hf
  obtain ⟨ρ, hρ, hgood⟩ := h₁.exists_good
  have hη : (0 : ℝ) < ρ / 2 := half_pos hρ
  have hηρ : 2 * (ρ / 2) ≤ ρ := by linarith
  obtain ⟨ψ₂, hk₂, hreg₂⟩ := h₁.exists_regular
  obtain ⟨ψ₃, hk₃, hreg₃⟩ := (h₁.congr hk₂).exists_squeezed hη hreg₂
  obtain ⟨ψ₄, S, hk₄, hS, hmorse, hreg₄⟩ :=
    ((h₁.congr hk₂).congr hk₃).exists_morse_collars hreg₃
  have hk := (hk₂.trans hk₃).trans hk₄
  have h₄ := h₁.congr hk
  have hgood₄ : ∀ i ≤ n, ∀ c, |c - t i| < ρ → _ := fun i hi c hc =>
    have ⟨a1, a2, a3, a4, a5⟩ := hgood i hi c hc
    have ⟨_, _, _, hEU, he⟩ := hk
    (show _ ∧ _ ∧ _ ∧ _ ∧ IsPositionedAt Q₁ ψ₄ c from
      ⟨a1, a2, a3, a4, a5.congr h₁.carries.isSheet h₄.carries.isSheet (he.mono hEU)⟩)
  obtain ⟨ε₀, hε₀, hchild⟩ := h₄.carries.sameChildren P' hP'
  obtain ⟨ε, hlev, hε⟩ := ((h₄.eventually_hasLevels hη hηρ hgood₄ hS hmorse hreg₄).and
    (Ioc_mem_nhdsGT hε₀)).exists
  obtain ⟨e, R, he, hR, hsame⟩ := hchild ε hε
  obtain ⟨R', hRR', hR'⟩ := hlev R hR
  exact ⟨e, R', fun x hx => he x (not_not_intro hx), hsame.trans hRR', hR'⟩

end Canon.Sutured

end
