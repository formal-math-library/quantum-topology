import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# The band cut out of a product of a circle by a curve that crosses it twice

A product of a circle with an interval in a surface, cut by a closed set in which each level is
crossed exactly twice near the middle, meets the part on one side of that set in a band whose
ends run along it.

## Main results

* `Canon.exists_band_of_crossings`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon

/-- A continuous path in `[0, 1]` over a curve in the image of a circle parametrisation. -/
private theorem exists_lift {X : Type*} [TopologicalSpace X] [T2Space X] {Λ : ℝ → X}
    (hΛ : ContinuousOn Λ (Icc 0 1)) (hinj : InjOn Λ (Ico 0 1)) (h01 : Λ 0 = Λ 1) {J : Set ℝ}
    (hJ : IsCompact J) {ρ : ℝ → X} (hρ : ContinuousOn ρ J)
    (hmem : ∀ c ∈ J, ρ c ∈ Λ '' Icc 0 1 ∧ ρ c ≠ Λ 0) :
    ∃ v : ℝ → ℝ, ContinuousOn v J ∧ ∀ c ∈ J, v c ∈ Ioo (0 : ℝ) 1 ∧ Λ (v c) = ρ c := by
  have huniq : ∀ c ∈ J, ∀ w ∈ Icc (0 : ℝ) 1, Λ w = ρ c → w ∈ Ioo (0 : ℝ) 1 := by
    intro c hc w hw e
    refine ⟨hw.1.lt_of_ne fun h => (hmem c hc).2 ?_, hw.2.lt_of_ne fun h => (hmem c hc).2 ?_⟩
    · rw [← e, ← h]
    · rw [← e, h, ← h01]
  choose! v hv hve using fun c hc => (hmem c hc).1
  refine ⟨v, ?_, fun c hc => ⟨huniq c hc _ (hv c hc) (hve c hc), hve c hc⟩⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨Prod.fst '' {q : ℝ × ℝ | q ∈ J ×ˢ (Icc 0 1 ∩ C) ∧ Λ q.2 = ρ q.1}, ?_, ?_⟩
  · have hK : IsCompact (J ×ˢ (Icc (0 : ℝ) 1 ∩ C)) := hJ.prod (isCompact_Icc.inter_right hC)
    refine ((hK.of_isClosed_subset ?_ fun q hq => hq.1).image continuous_fst).isClosed
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (Λ q.2, ρ q.1)) (J ×ˢ (Icc (0 : ℝ) 1 ∩ C)) :=
      (hΛ.comp continuousOn_snd fun q hq => hq.2.1).prodMk (hρ.comp continuousOn_fst fun q hq => hq.1)
    exact h1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_diagonal (X := X))
  · ext c
    constructor
    · rintro ⟨hcC, hc⟩
      exact ⟨⟨(c, v c), ⟨⟨hc, hv c hc, hcC⟩, hve c hc⟩, rfl⟩, hc⟩
    · rintro ⟨⟨⟨c', w⟩, ⟨⟨hc', hw, hwC⟩, e⟩, rfl⟩, hc⟩
      refine ⟨?_, hc⟩
      rwa [mem_preimage, hinj (Ioo_subset_Ico_self (huniq c' hc' _ (hv c' hc') (hve c' hc')))
        (Ioo_subset_Ico_self (huniq c' hc' w hw e)) ((hve c' hc').trans e.symm)]

/-- The value at `a` of the affine function with values `x` at `-1` and `y` at `1`. -/
private def lerp (x y a : ℝ) : ℝ := ((1 - a) * x + (1 + a) * y) / 2

private theorem lerp_neg_one (x y : ℝ) : lerp x y (-1) = x := by unfold lerp; ring

private theorem lerp_one (x y : ℝ) : lerp x y 1 = y := by unfold lerp; ring

private theorem lerp_lt_lerp {x y x' y' a : ℝ} (hx : x < x') (hy : y < y')
    (ha : a ∈ Icc (-1 : ℝ) 1) : lerp x y a < lerp x' y' a := by
  have h1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have h2 : 0 ≤ 1 + a := by linarith [ha.1]
  unfold lerp
  rcases h1.eq_or_lt with h | h
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hy.le h2, mul_lt_mul_of_pos_left hx h]

private theorem lerp_mem {x y a : ℝ} {S : Set ℝ} (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (ha : a ∈ Icc (-1 : ℝ) 1) : lerp x y a ∈ S := by
  have h := hS hx hy (show 0 ≤ (1 - a) / 2 by linarith [ha.2])
    (show 0 ≤ (1 + a) / 2 by linarith [ha.1]) (by ring)
  rw [smul_eq_mul, smul_eq_mul] at h
  unfold lerp
  convert h using 1
  ring

/-- The place of `v` in the interval from `x` to `y`. -/
private def place (x y v : ℝ) : ℝ := (2 * v - x - y) / (y - x)

private theorem lerp_place {x y v : ℝ} (h : x ≠ y) : lerp x y (place x y v) = v := by
  have : y - x ≠ 0 := sub_ne_zero.2 h.symm
  unfold lerp place
  field_simp
  ring

private theorem place_lerp {x y a : ℝ} (h : x ≠ y) : place x y (lerp x y a) = a := by
  have : y - x ≠ 0 := sub_ne_zero.2 h.symm
  unfold lerp place
  field_simp
  ring

private theorem place_mem_iff {x y v : ℝ} (h : x ≠ y) :
    place x y v ∈ Icc (-1 : ℝ) 1 ↔ v ∈ uIcc x y := by
  constructor
  · intro ha
    rw [← lerp_place (v := v) h]
    exact lerp_mem (convex_uIcc x y) left_mem_uIcc right_mem_uIcc ha
  · intro hv
    unfold place
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [uIcc_of_le hlt.le] at hv
      constructor
      · rw [le_div_iff₀ (sub_pos.2 hlt)]; linarith [hv.1]
      · rw [div_le_iff₀ (sub_pos.2 hlt)]; linarith [hv.2]
    · rw [uIcc_of_ge hgt.le] at hv
      constructor
      · rw [le_div_iff_of_neg (sub_neg.2 hgt)]; linarith [hv.2]
      · rw [div_le_iff_of_neg (sub_neg.2 hgt)]; linarith [hv.1]

/-- The band cut out of a product of a circle with an interval by a set which crosses each level
twice near the middle, once near each of its two points on the circle. -/
theorem exists_band_of_crossings {X : Type*} [TopologicalSpace X] [T2Space X]
    {B Top Low : Set X} (hTop : IsClosed Top) (hLow : IsClosed Low) (hB : B = Top ∪ Low)
    {Λ : ℝ → X} (hΛ : ContinuousOn Λ (Icc 0 1)) (hΛi : InjOn Λ (Ico 0 1)) (h01 : Λ 0 = Λ 1)
    (hstart : Λ 0 ∉ Top) {p : X} (hp : p ∈ Λ '' Icc 0 1) (hpLow : p ∉ Low)
    {slab : X × ℝ → X} (hslab : ContinuousOn slab ((Λ '' Icc 0 1) ×ˢ Icc (-1) 1))
    (hslabi : InjOn slab ((Λ '' Icc 0 1) ×ˢ Icc (-1) 1))
    (hslabB : MapsTo slab ((Λ '' Icc 0 1) ×ˢ Icc (-1) 1) B)
    (hslab0 : ∀ x ∈ Λ '' Icc 0 1, slab (x, 0) = x)
    (hslabo : ∀ V : Set (X × ℝ), IsOpen V → ∃ O : Set X, IsOpen O ∧
      slab '' (((Λ '' Icc 0 1) ×ˢ Ioo (-1) 1) ∩ V) = O ∩ B)
    {r : Bool → X} (hr : r false ≠ r true)
    (hcross : (Λ '' Icc 0 1) ∩ (Top ∩ Low) = {r false, r true})
    {ρ : Bool → ℝ → X} {W : Bool → Set X} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hρc : ∀ b, ContinuousOn (ρ b) (Icc (-c₀) c₀))
    (hρmem : ∀ b, ∀ c ∈ Icc (-c₀) c₀, ρ b c ∈ Λ '' Icc 0 1 ∧ slab (ρ b c, c) ∈ Top ∩ Low)
    (hρ0 : ∀ b, ρ b 0 = r b) (hW : ∀ b, IsOpen (W b) ∧ r b ∈ W b)
    (huniq : ∀ b, ∀ x ∈ Λ '' Icc 0 1, ∀ c ∈ Icc (-c₀) c₀,
      slab (x, c) ∈ Top ∩ Low → slab (x, c) ∈ W b → x = ρ b c)
    {F : Bool → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hFc : ∀ b, ContinuousOn (F b) (Icc (-δ) δ))
    (hFm : ∀ b, StrictMonoOn (F b) (Icc (-δ) δ)) (hF0 : ∀ b, F b 0 = 0) :
    ∃ η ∈ Ioc 0 δ, ∃ ω : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → X,
      Continuous ω ∧ Injective ω ∧ range ω ⊆ Top ∧
      (∃ O : Set X, IsOpen O ∧ ω '' {q | |(q.2 : ℝ)| < 1} = O ∩ Top) ∧
      (∀ q, ω q ∈ Low ↔ |(q.1 : ℝ)| = 1) ∧
      (∀ (b : Bool) (t : Icc (-1 : ℝ) 1), F b (η * t) ∈ Icc (-c₀) c₀ ∧
        ω (⟨if b then 1 else -1, by cases b <;> norm_num⟩, t) =
          slab (ρ b (F b (η * t)), F b (η * t))) ∧
      range (fun a => ω (a, ⟨0, by norm_num⟩)) = Λ '' Icc 0 1 ∩ Top ∧
      ∀ q, ∃ x ∈ Λ '' Icc 0 1, ∃ c ∈ Icc (-1 : ℝ) 1, ω q = slab (x, c) ∧
        (0 < (q.2 : ℝ) → 0 < c) ∧ ((q.2 : ℝ) < 0 → c < 0) := by
  set K := Λ '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hΛ
  have hmid : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hΛK : ∀ v ∈ Icc (0 : ℝ) 1, Λ v ∈ K := fun v hv => mem_image_of_mem _ hv
  have hcont : ∀ x ∈ K, ContinuousOn (fun c => slab (x, c)) (Icc (-1) 1) := fun x hx =>
    hslab.comp (by fun_prop) fun c hc => ⟨hx, hc⟩
  -- heights at which the crossings are the only ones
  have hev : ∀ᶠ c : ℝ in 𝓝 0, c ∈ Icc (-c₀) c₀ ∧ ρ false c ≠ ρ true c ∧
      slab (Λ 0, c) ∉ Top ∧ slab (p, c) ∉ Low ∧
      ∀ x ∈ K, slab (x, c) ∈ Top ∩ Low → x = ρ false c ∨ x = ρ true c := by
    have h0 : ∀ᶠ c : ℝ in 𝓝 0, c ∈ Icc (-c₀) c₀ :=
      Icc_mem_nhds (by linarith) hc₀
    have hne : ∀ᶠ c : ℝ in 𝓝 0, ρ false c ≠ ρ true c := by
      have hcb : ∀ b, ContinuousAt (ρ b) 0 := fun b => (hρc b).continuousAt (Icc_mem_nhds (by linarith) hc₀)
      have := (hcb false).prodMk_nhds (hcb true)
      exact this.eventually_mem ((isClosed_diagonal (X := X)).isOpen_compl.mem_nhds
        (show (ρ false 0, ρ true 0) ∈ (diagonal X)ᶜ by simpa [hρ0] using hr))
    have hside : ∀ {x : X}, x ∈ K → ∀ {C : Set X}, IsClosed C → x ∉ C →
        ∀ᶠ c : ℝ in 𝓝 0, slab (x, c) ∉ C := fun {x} hx {C} hC hxC => by
      have h := (hcont x hx).continuousAt (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
      exact h.eventually_mem (hC.isOpen_compl.mem_nhds (by rwa [mem_compl_iff, hslab0 x hx]))
    have hfar : ∀ᶠ c : ℝ in 𝓝 0, ∀ x ∈ K, c ∈ Icc (-c₀) c₀ →
        slab (x, c) ∈ Top ∩ Low → x = ρ false c ∨ x = ρ true c := by
      set Bad := (K ×ˢ Icc (-c₀) c₀) ∩ slab ⁻¹' (Top ∩ Low ∩ (W false ∪ W true)ᶜ)
      have hBad : IsCompact Bad := (hK.prod isCompact_Icc).of_isClosed_subset
        ((hslab.mono (prod_mono subset_rfl (Icc_subset_Icc (by linarith) hc₀1))).preimage_isClosed_of_isClosed
          (hK.prod isCompact_Icc).isClosed
          ((hTop.inter hLow).inter ((hW false).1.union (hW true).1).isClosed_compl)) inter_subset_left
      have h0 : (0 : ℝ) ∉ Prod.snd '' Bad := by
        rintro ⟨⟨x, c⟩, ⟨⟨hx, -⟩, hx', hnW⟩, rfl : c = 0⟩
        rw [hslab0 x hx] at hx' hnW
        rcases (hcross ▸ (show x ∈ K ∩ (Top ∩ Low) from ⟨hx, hx'⟩) : x ∈ ({r false, r true} : Set X))
          with rfl | rfl
        exacts [hnW (.inl (hW false).2), hnW (.inr (hW true).2)]
      filter_upwards [(hBad.image continuous_snd).isClosed.isOpen_compl.mem_nhds h0] with c hc x hx
        hcc hxc
      by_cases hnW : slab (x, c) ∈ W false ∪ W true
      · exact hnW.imp (huniq false x hx c hcc hxc) (huniq true x hx c hcc hxc)
      · exact absurd ⟨(x, c), ⟨⟨hx, hcc⟩, hxc, hnW⟩, rfl⟩ hc
    filter_upwards [h0, hne, hside (hΛK 0 (left_mem_Icc.2 zero_le_one)) hTop hstart,
      hside hp hLow hpLow, hfar] with c h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, fun x hx hxc => h5 x hx h1 hxc⟩
  obtain ⟨c₁, hc₁, hsmall⟩ : ∃ c₁ > 0, ∀ c ∈ Icc (-c₁) c₁, c ∈ Icc (-c₀) c₀ ∧
      ρ false c ≠ ρ true c ∧ slab (Λ 0, c) ∉ Top ∧ slab (p, c) ∉ Low ∧
      ∀ x ∈ K, slab (x, c) ∈ Top ∩ Low → x = ρ false c ∨ x = ρ true c := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε / 2, half_pos hε, fun c hc => h (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hc.1, hc.2])⟩
  have hJ1 : ∀ c ∈ Icc (-c₁) c₁, c ∈ Icc (-1 : ℝ) 1 := fun c hc =>
    ⟨by linarith [(hsmall c hc).1.1], by linarith [(hsmall c hc).1.2]⟩
  choose u huc hu using fun b => exists_lift hΛ hΛi h01 isCompact_Icc
    ((hρc b).mono fun c hc => (hsmall c hc).1)
    fun c (hc : c ∈ Icc (-c₁) c₁) => ⟨(hρmem b c (hsmall c hc).1).1, fun e =>
      (hsmall c hc).2.2.1 (e ▸ (hρmem b c (hsmall c hc).1).2.1)⟩
  have hune : ∀ c ∈ Icc (-c₁) c₁, u false c ≠ u true c := fun c hc e =>
    (hsmall c hc).2.1 (by rw [← (hu false c hc).2, ← (hu true c hc).2, e])
  -- the part between the crossings is in `Top`
  have hbetween : ∀ c ∈ Icc (-c₁) c₁, ∀ v ∈ Icc (0 : ℝ) 1,
      (slab (Λ v, c) ∈ Top ↔ v ∈ uIcc (u false c) (u true c)) ∧
      (slab (Λ v, c) ∈ Top ∩ Low ↔ v = u false c ∨ v = u true c) := by
    intro c hc
    obtain ⟨hcc, hne, hstartc, hpc, hfar⟩ := hsmall c hc
    have hR : ∀ v ∈ Icc (0 : ℝ) 1,
        (slab (Λ v, c) ∈ Top ∩ Low ↔ v = u false c ∨ v = u true c) := by
      intro v hv
      constructor
      · intro h
        have hv0 : v ≠ 0 := fun e => hstartc (e ▸ h.1)
        have hv1 : v ≠ 1 := fun e => hstartc (by rw [e, ← h01] at h; exact h.1)
        have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.lt_of_ne hv1⟩
        exact (hfar _ (hΛK v hv) h).imp
          (fun e => hΛi hv' (Ioo_subset_Ico_self (hu false c hc).1) (e.trans (hu false c hc).2.symm))
          (fun e => hΛi hv' (Ioo_subset_Ico_self (hu true c hc).1) (e.trans (hu true c hc).2.symm))
      · rintro (rfl | rfl) <;> rw [(hu _ c hc).2]
        exacts [(hρmem false c hcc).2, (hρmem true c hcc).2]
    have hg : ContinuousOn (fun v => slab (Λ v, c)) (Icc (0 : ℝ) 1) :=
      hslab.comp (hΛ.prodMk continuousOn_const) fun v hv => ⟨hΛK v hv, hJ1 c hc⟩
    have hdich : ∀ {U : Set ℝ}, U ⊆ Icc 0 1 → IsPreconnected U → u false c ∉ U → u true c ∉ U →
        ∀ {v₀ v}, v₀ ∈ U → v ∈ U → (slab (Λ v₀, c) ∈ Top ↔ slab (Λ v, c) ∈ Top) := by
      intro U hU hUc hf ht v₀ v hv₀ hv
      have hcov : ∀ w ∈ U, slab (Λ w, c) ∈ Top ∨ slab (Λ w, c) ∈ Low := fun w hw =>
        (hB ▸ hslabB ⟨hΛK w (hU hw), hJ1 c hc⟩ : slab (Λ w, c) ∈ Top ∪ Low)
      have hno : ∀ w ∈ U, ¬ (slab (Λ w, c) ∈ Top ∧ slab (Λ w, c) ∈ Low) := fun w hw h =>
        ((hR w (hU hw)).1 h).elim (fun e => hf (e ▸ hw)) fun e => ht (e ▸ hw)
      have key : ∀ {a b}, a ∈ U → b ∈ U → slab (Λ a, c) ∈ Top → slab (Λ b, c) ∈ Top := by
        intro a b ha hb hat
        by_contra hbt
        obtain ⟨_, ⟨w, hw, rfl⟩, hw1, hw2⟩ := isPreconnected_closed_iff.1
          (hUc.image _ (hg.mono hU)) Top Low hTop hLow
          (by rintro _ ⟨w, hw, rfl⟩; exact hcov w hw)
          ⟨_, mem_image_of_mem _ ha, hat⟩ ⟨_, mem_image_of_mem _ hb, (hcov b hb).resolve_left hbt⟩
        exact hno w hw ⟨hw1, hw2⟩
      exact ⟨key hv₀ hv, key hv hv₀⟩
    set lo := min (u false c) (u true c)
    set hi := max (u false c) (u true c)
    have hlo : 0 < lo := lt_min (hu false c hc).1.1 (hu true c hc).1.1
    have hhi : hi < 1 := max_lt (hu false c hc).1.2 (hu true c hc).1.2
    have hnot : ∀ {U : Set ℝ}, (∀ w ∈ U, w < lo ∨ (lo < w ∧ w < hi) ∨ hi < w) →
        u false c ∉ U ∧ u true c ∉ U := by
      intro U hU
      have h : u false c = lo ∧ u true c = hi ∨ u false c = hi ∧ u true c = lo := by
        rcases le_total (u false c) (u true c) with h | h
        · exact .inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
        · exact .inr ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
      have hll : lo ≤ hi := min_le_max
      constructor <;> intro hm <;> rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases hU _ hm with h1 | ⟨h1, h2⟩ | h1 <;> linarith
    have hlow : ∀ v ∈ Icc (0 : ℝ) 1, v < lo ∨ hi < v → slab (Λ v, c) ∉ Top := by
      rintro v hv (h | h) hT
      · obtain ⟨h1, h2⟩ := hnot (U := Ico 0 lo) fun w hw => .inl hw.2
        exact hstartc ((hdich (Ico_subset_Icc_self.trans (Icc_subset_Icc_right
          ((min_le_left _ _).trans (hu false c hc).1.2.le))) isPreconnected_Ico h1 h2
          (left_mem_Ico.2 hlo) ⟨hv.1, h⟩).2 hT)
      · obtain ⟨h1, h2⟩ := hnot (U := Ioc hi 1) fun w hw => .inr (.inr hw.1)
        exact hstartc (h01 ▸ (hdich (fun w hw => ⟨(hu false c hc).1.1.le.trans
          ((le_max_left _ _).trans hw.1.le), hw.2⟩) isPreconnected_Ioc h1 h2
          (right_mem_Ioc.2 hhi) ⟨h, hv.2⟩).2 hT)
    refine fun v hv => ⟨⟨fun hT => ?_, fun hvm => ?_⟩, hR v hv⟩
    · by_contra hvm
      refine hlow v hv ?_ hT
      rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at hvm
      exact hvm
    · obtain ⟨vp, hvp, rfl⟩ := hp
      have hpT : slab (Λ vp, c) ∈ Top :=
        ((hB ▸ hslabB ⟨hΛK vp hvp, hJ1 c hc⟩ : slab (Λ vp, c) ∈ Top ∪ Low)).resolve_right hpc
      have hne' : ∀ {w}, slab (Λ w, c) ∉ Top ∩ Low → w ∈ Icc (0:ℝ) 1 → w ≠ lo ∧ w ≠ hi := by
        intro w hw hw01
        constructor <;> rintro rfl
        · exact hw ((hR _ hw01).2 (by
            rcases min_choice (u false c) (u true c) with e | e <;> [exact .inl e; exact .inr e]))
        · exact hw ((hR _ hw01).2 (by
            rcases max_choice (u false c) (u true c) with e | e <;> [exact .inl e; exact .inr e]))
      obtain ⟨hpl, hph⟩ := hne' (fun h => hpc h.2) hvp
      have hpm : lo < vp ∧ vp < hi := by
        by_contra h
        rw [not_and_or, not_lt, not_lt] at h
        exact hlow vp hvp (h.imp (fun h => h.lt_of_ne hpl) fun h => h.lt_of_ne hph.symm) hpT
      by_cases hve : v = lo ∨ v = hi
      · refine ((hR v hv).2 ?_).1
        rcases hve with rfl | rfl
        · rcases min_choice (u false c) (u true c) with e | e <;> [exact .inl e; exact .inr e]
        · rcases max_choice (u false c) (u true c) with e | e <;> [exact .inl e; exact .inr e]
      · rw [not_or] at hve
        obtain ⟨h1, h2⟩ := hnot (U := Ioo lo hi) fun w hw => .inr (.inl hw)
        exact (hdich (Ioo_subset_Icc_self.trans (Icc_subset_Icc hlo.le hhi.le)) isPreconnected_Ioo
          h1 h2 hpm ⟨hvm.1.lt_of_ne' hve.1, hvm.2.lt_of_ne hve.2⟩).1 hpT
  -- the scale
  obtain ⟨η, hη, hηδ, hFη⟩ : ∃ η, 0 < η ∧ η ≤ δ ∧
      ∀ b, ∀ x ∈ Icc (-η) η, F b x ∈ Ioo (-c₁) c₁ := by
    have h : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ b, F b x ∈ Ioo (-c₁) c₁ := eventually_all.2 fun b =>
      ((hFc b).continuousAt (Icc_mem_nhds (by linarith) hδ)).eventually_mem
        (Ioo_mem_nhds (by rw [hF0]; linarith) (by rw [hF0]; linarith))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, min_le_right _ _, fun b x hx => h ?_ b⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2, min_le_left (ε / 2) δ]
  have hηt : ∀ t : Icc (-1 : ℝ) 1, η * (t : ℝ) ∈ Icc (-η) η := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hηδ' : ∀ t : Icc (-1 : ℝ) 1, η * (t : ℝ) ∈ Icc (-δ) δ := fun t =>
    ⟨by linarith [(hηt t).1], by linarith [(hηt t).2]⟩
  let lev : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → ℝ := fun q =>
    lerp (F false (η * q.2)) (F true (η * q.2)) q.1
  have hlev : ∀ q, lev q ∈ Ioo (-c₁) c₁ := fun q =>
    lerp_mem (convex_Ioo _ _) (hFη false _ (hηt q.2)) (hFη true _ (hηt q.2)) q.1.2
  have hlevI : ∀ q, lev q ∈ Icc (-c₁) c₁ := fun q => Ioo_subset_Icc_self (hlev q)
  have hlevmono : ∀ {a t t'}, t < t' → lev (a, t) < lev (a, t') := fun {a t t'} h => by
    have h' : η * (t : ℝ) < η * t' := mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 h) hη
    exact lerp_lt_lerp (hFm false (hηδ' t) (hηδ' t') h') (hFm true (hηδ' t) (hηδ' t') h') a.2
  have hlev0 : ∀ a, lev (a, ⟨0, hmid⟩) = 0 := fun a => by simp [lev, lerp, hF0]
  let par : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → ℝ := fun q =>
    lerp (u false (lev q)) (u true (lev q)) q.1
  have hparu : ∀ q, par q ∈ uIcc (u false (lev q)) (u true (lev q)) := fun q =>
    lerp_mem (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc q.1.2
  have hpar : ∀ q, par q ∈ Ioo (0 : ℝ) 1 := fun q =>
    ordConnected_Ioo.uIcc_subset (hu false _ (hlevI q)).1 (hu true _ (hlevI q)).1 (hparu q)
  have hparI : ∀ q, par q ∈ Icc (0 : ℝ) 1 := fun q => Ioo_subset_Icc_self (hpar q)
  let ω : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → X := fun q => slab (Λ (par q), lev q)
  have hωmem : ∀ q, (Λ (par q), lev q) ∈ K ×ˢ Icc (-1 : ℝ) 1 := fun q =>
    ⟨hΛK _ (hparI q), hJ1 _ (hlevI q)⟩
  have hlevc : Continuous lev := by
    have hF : ∀ b, Continuous fun q : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 => F b (η * q.2) := fun b =>
      (hFc b).comp_continuous (by fun_prop) fun q => hηδ' q.2
    simp only [lev, lerp]
    exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hF false)).add
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul (hF true)))).div_const 2
  have hωc : Continuous ω := by
    have hu' : ∀ b, Continuous fun q => u b (lev q) := fun b =>
      (huc b).comp_continuous hlevc hlevI
    have hparc : Continuous par := by
      simp only [par, lerp]
      exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hu' false)).add ((continuous_const.add
          (continuous_subtype_val.comp continuous_fst)).mul (hu' true)))).div_const 2
    exact hslab.comp_continuous ((hΛ.comp_continuous hparc hparI).prodMk hlevc) hωmem
  have hωinj : Injective ω := by
    rintro ⟨a, t⟩ ⟨a', t'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hslabi (hωmem _) (hωmem _) e)
    replace e1 := hΛi (Ioo_subset_Ico_self (hpar _)) (Ioo_subset_Ico_self (hpar _)) e1
    have ha : (a : ℝ) = a' := by
      simp only [par] at e1
      rw [← show lev (a, t) = lev (a', t') from e2] at e1
      have := congrArg (place (u false (lev (a, t))) (u true (lev (a, t)))) e1
      rwa [place_lerp (hune _ (hlevI _)), place_lerp (hune _ (hlevI _))] at this
    obtain rfl : a = a' := Subtype.ext ha
    rcases lt_trichotomy t t' with h | rfl | h
    exacts [absurd e2 (hlevmono h).ne, rfl, absurd e2 (hlevmono h).ne']
  have hωTop : range ω ⊆ Top := range_subset_iff.2 fun q =>
    (hbetween _ (hlevI q) _ (hparI q)).1.2 (hparu q)
  refine ⟨η, ⟨hη, hηδ⟩, ω, hωc, hωinj, hωTop, ?_, fun q => ?_, fun b t => ⟨?_, ?_⟩, ?_,
    fun q => ⟨_, (hωmem q).1, lev q, (hωmem q).2, rfl, fun h => ?_, fun h => ?_⟩⟩
  · -- the open inside
    let pl : ℝ → ℝ → ℝ := fun v c => place (u false c) (u true c) v
    let bd : ℝ → ℝ → ℝ → ℝ := fun e v c => lerp (F false e) (F true e) (pl v c)
    have hpl : ContinuousOn (fun z : ℝ × ℝ => pl z.1 z.2) (univ ×ˢ Icc (-c₁) c₁) := by
      have h : ∀ b, ContinuousOn (fun z : ℝ × ℝ => u b z.2) (univ ×ˢ Icc (-c₁) c₁) := fun b =>
        (huc b).comp continuousOn_snd fun z hz => hz.2
      simp only [pl, place]
      exact (((continuousOn_const.mul continuousOn_fst).sub (h false)).sub (h true)).div
        ((h true).sub (h false)) fun z hz => sub_ne_zero.2 (hune _ hz.2).symm
    have hbd : ∀ e, ContinuousOn (fun z : ℝ × ℝ => bd e z.1 z.2) (univ ×ˢ Icc (-c₁) c₁) := fun e => by
      simp only [bd, lerp]
      exact (((continuousOn_const.sub hpl).mul continuousOn_const).add
        ((continuousOn_const.add hpl).mul continuousOn_const)).div_const 2
    set Z : Set (ℝ × ℝ) := {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-c₁) c₁ |
      bd (-η) z.1 z.2 < z.2 ∧ z.2 < bd η z.1 z.2} with hZdef
    have hZ : IsOpen Z := by
      have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-c₁) c₁ ⊆ univ ×ˢ Icc (-c₁) c₁ :=
        prod_mono (subset_univ _) Ioo_subset_Icc_self
      have ho : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-c₁) c₁) := isOpen_Ioo.prod isOpen_Ioo
      rw [show Z = (Ioo (0 : ℝ) 1 ×ˢ Ioo (-c₁) c₁ ∩ (fun z => bd (-η) z.1 z.2 - z.2) ⁻¹' Iio 0) ∩
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (-c₁) c₁ ∩ (fun z => z.2 - bd η z.1 z.2) ⁻¹' Iio 0) by
        ext z; simp [hZdef, sub_neg]; tauto]
      exact ((((hbd _).mono hsub).sub continuousOn_snd).isOpen_inter_preimage ho isOpen_Iio).inter
        ((continuousOn_snd.sub ((hbd _).mono hsub)).isOpen_inter_preimage ho isOpen_Iio)
    -- the points of the product with coordinates in `Z` form a relatively open set
    let out : Set (X × ℝ) := Prod.map Λ id '' ((Icc (0 : ℝ) 1 ×ˢ Icc (-c₁) c₁) \ Z)
    have hout : IsCompact out := ((isCompact_Icc.prod isCompact_Icc).diff hZ).image_of_continuousOn
      ((hΛ.prodMap (continuousOn_id (s := univ))).mono fun z hz => ⟨hz.1.1, trivial⟩)
    obtain ⟨O, hO, hOeq⟩ := hslabo ((univ ×ˢ Ioo (-c₁) c₁) ∩ outᶜ)
      ((isOpen_univ.prod isOpen_Ioo).inter hout.isClosed.isOpen_compl)
    refine ⟨O, hO, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, hωTop (mem_range_self q)⟩
      have hm : ω q ∈ O ∩ B := by
        rw [← hOeq]
        refine ⟨_, ⟨⟨(hωmem q).1, ?_⟩, ⟨trivial, hlev q⟩, ?_⟩, rfl⟩
        · have h := hlev q
          obtain ⟨h1, h2⟩ := hJ1 _ (right_mem_Icc.2 (by linarith : -c₁ ≤ c₁))
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        rintro ⟨⟨w, c⟩, ⟨⟨hw, hc⟩, hwZ⟩, e⟩
        obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
        obtain rfl : w = par q := by
          by_cases hw1 : w = 1
          · exfalso
            refine (hsmall _ hc).2.2.1 ?_
            rw [h01, ← hw1, show Λ w = Λ (par q) from e1]
            exact hωTop (mem_range_self q)
          · exact hΛi ⟨hw.1, hw.2.lt_of_ne hw1⟩ (Ioo_subset_Ico_self (hpar q)) e1
        refine hwZ ⟨⟨hpar q, hlev q⟩, ?_⟩
        have hq' := abs_lt.1 (show |(q.2 : ℝ)| < 1 from hq)
        obtain ⟨a, t⟩ := q
        have hpla : pl (par (a, t)) (lev (a, t)) = a := place_lerp (hune _ (hlevI _))
        simp only [bd, hpla]
        have key : ∀ e' : Icc (-1 : ℝ) 1,
            lerp (F false (η * e')) (F true (η * e')) a = lev (a, e') := fun e' => rfl
        have h1 := hlevmono (a := a) (show (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1) < t from hq'.1)
        have h2 := hlevmono (a := a) (show t < (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1) from hq'.2)
        rw [← key] at h1
        rw [← key (⟨1, by norm_num⟩)] at h2
        simpa [mul_neg, mul_one] using And.intro h1 h2
      exact hm.1
    · rintro x ⟨hxO, hxT⟩
      obtain ⟨⟨y, c⟩, ⟨⟨hy, -⟩, ⟨-, hc⟩, hno⟩, rfl⟩ :=
        hOeq.ge ⟨hxO, hB ▸ Or.inl hxT⟩
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨⟨-, hlo, hhi⟩⟩ : Nonempty ((v, c) ∈ Z) :=
        ⟨by_contra fun h => hno ⟨(v, c), ⟨⟨hv, Ioo_subset_Icc_self hc⟩, h⟩, rfl⟩⟩
      have hcI := Ioo_subset_Icc_self hc
      have ha : pl v c ∈ Icc (-1 : ℝ) 1 :=
        (place_mem_iff (hune c hcI)).2 ((hbetween c hcI v hv).1.1 hxT)
      let a : Icc (-1 : ℝ) 1 := ⟨pl v c, ha⟩
      have hcont' : ContinuousOn (fun e => lerp (F false e) (F true e) (pl v c)) (Icc (-η) η) := by
        have hsub : Icc (-η) η ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) hηδ
        simp only [lerp]
        exact ((continuousOn_const.mul ((hFc false).mono hsub)).add
          (continuousOn_const.mul ((hFc true).mono hsub))).div_const 2
      obtain ⟨e, he, hec⟩ := intermediate_value_Ioo (by linarith) hcont' ⟨hlo, hhi⟩
      let t : Icc (-1 : ℝ) 1 := ⟨e / η, by rw [le_div_iff₀ hη]; linarith [he.1],
        by rw [div_le_iff₀ hη]; linarith [he.2]⟩
      have het : η * (t : ℝ) = e := mul_div_cancel₀ e hη.ne'
      have hlt : lev (a, t) = c := by
        show lerp (F false (η * t)) (F true (η * t)) (pl v c) = c
        rw [het]; exact hec
      refine ⟨(a, t), ?_, ?_⟩
      · show |e / η| < 1
        rw [abs_div, abs_of_pos hη, div_lt_one hη, abs_lt]
        exact he
      · show slab (Λ (par (a, t)), lev (a, t)) = slab (Λ v, c)
        simp only [par, hlt, a, pl, lerp_place (hune c hcI)]
  · obtain ⟨a, t⟩ := q
    have hab := hune _ (hlevI (a, t))
    constructor
    · intro hL
      rcases (hbetween _ (hlevI (a, t)) _ (hparI (a, t))).2.1 ⟨hωTop (mem_range_self _), hL⟩
        with h | h <;> have h' := congrArg (place (u false (lev (a, t))) (u true (lev (a, t)))) h <;>
        simp only [par, place_lerp hab] at h'
      · rw [h', show place (u false (lev (a, t))) (u true (lev (a, t))) (u false (lev (a, t))) = -1
          from (congrArg _ (lerp_neg_one _ _)).symm.trans (place_lerp hab)]
        norm_num
      · rw [h', show place (u false (lev (a, t))) (u true (lev (a, t))) (u true (lev (a, t))) = 1
          from (congrArg _ (lerp_one _ _)).symm.trans (place_lerp hab)]
        norm_num
    · intro h
      refine ((hbetween _ (hlevI (a, t)) _ (hparI (a, t))).2.2 ?_).2
      rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inr (by simp only [par, show (a : ℝ) = 1 from h, lerp_one])
      · exact .inl (by simp only [par, show (a : ℝ) = -1 from h, lerp_neg_one])
  · exact (hsmall _ (Ioo_subset_Icc_self (hFη b _ (hηt t)))).1
  · have hFI := Ioo_subset_Icc_self (hFη b _ (hηt t))
    cases b
    · have hl : lev (⟨-1, by norm_num⟩, t) = F false (η * t) := lerp_neg_one _ _
      show slab (Λ (par _), lev _) = _
      simp only [par, Bool.false_eq_true, if_false, lerp_neg_one, hl, (hu false _ hFI).2]
    · have hl : lev (⟨1, by norm_num⟩, t) = F true (η * t) := lerp_one _ _
      show slab (Λ (par _), lev _) = _
      simp only [par, if_true, lerp_one, hl, (hu true _ hFI).2]
  · have h0 : (0 : ℝ) ∈ Icc (-c₁) c₁ := ⟨by linarith, hc₁.le⟩
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨?_, hωTop (mem_range_self _)⟩
      show slab (_, lev (a, _)) ∈ K
      rw [hlev0, hslab0 _ (hΛK _ (hparI _))]
      exact hΛK _ (hparI _)
    · rintro ⟨⟨v, hv, rfl⟩, hT⟩
      have hT' : slab (Λ v, 0) ∈ Top := by rwa [hslab0 _ (hΛK v hv)]
      refine ⟨⟨place (u false 0) (u true 0) v,
        (place_mem_iff (hune 0 h0)).2 ((hbetween 0 h0 v hv).1.1 hT')⟩, ?_⟩
      show slab (Λ (par _), lev _) = Λ v
      simp only [par, hlev0, lerp_place (hune 0 h0), hslab0 _ (hΛK v hv)]
  · obtain ⟨a, t⟩ := q
    exact (hlev0 a).symm.trans_lt (hlevmono (show (⟨0, hmid⟩ : Icc (-1 : ℝ) 1) < t from h))
  · obtain ⟨a, t⟩ := q
    exact (hlevmono (show t < (⟨0, hmid⟩ : Icc (-1 : ℝ) 1) from h)).trans_eq (hlev0 a)

end Canon

end
