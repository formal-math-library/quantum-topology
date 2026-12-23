/-
Periodic curves in a plane or a strip have two sides.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Manifold3.Pattern.LevelLines
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The two sides of a periodic curve

A horizontally periodic curve between inner levels of a strip is a level line.  If it does not
meet its translates it goes round a Jordan curve under the exponential, so by the Jordan curve
theorem every point off it is above or below it.

## Main results

* `Manifold3.Pattern.isLevelLine_range`: a periodic curve is a level line.
* `Manifold3.Pattern.mem_aboveLine_or_mem_belowLine`: it has no third side.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Metric Topology Function
open scoped Real

namespace Manifold3.Pattern

variable {I : Set ℝ} {θ : ℝ → ℝ × ℝ} {τ : ℝ}

private theorem periodic_snd (hper : ∀ s, θ (s + 1) = θ s + (τ, 0)) :
    Periodic (fun s => (θ s).2) 1 := fun s => by simp [hper s]

/-- Whole numbers of periods. -/
private theorem apply_add_int (hper : ∀ s, θ (s + 1) = θ s + (τ, 0)) (r : ℝ) (n : ℤ) :
    θ (r + n) = θ r + ((n : ℝ) * τ, 0) := by
  have hg : Periodic (fun s : ℝ => θ s - (s * τ, 0)) 1 := fun s => by
    simp [hper s, Prod.ext_iff, add_mul]
  have h := hg.int_mul n r
  rw [mul_one] at h
  rw [sub_eq_iff_eq_add.1 h]
  refine Prod.ext ?_ (by simp)
  simp [add_mul]
  ring

/-- **A periodic curve is a level line.** -/
theorem isLevelLine_range (hθ : Continuous θ) (hper : ∀ s, θ (s + 1) = θ s + (τ, 0)) (hτ : τ ≠ 0)
    (hint : ∀ s, (θ s).2 ∈ interior I) (hcl : IsClosed (range θ)) :
    IsLevelLine I (range θ) := by
  have hnat : ∀ n : ℕ, (θ n).1 = (θ 0).1 + n * τ := fun n => by
    simpa using congrArg Prod.fst (apply_add_int hper 0 n)
  have hneg : ∀ n : ℕ, (θ (-n)).1 = (θ 0).1 - n * τ := fun n => by
    simpa [sub_eq_add_neg] using congrArg Prod.fst (apply_add_int hper 0 (-n))
  have hbig : ∀ N : ℝ, ∃ n : ℕ, N < n * |τ| := fun N => by
    obtain ⟨n, hn⟩ := exists_nat_gt (N / |τ|)
    exact ⟨n, by rwa [div_lt_iff₀ (abs_pos.2 hτ)] at hn⟩
  have hboth : ∀ N : ℝ, (∃ z ∈ range θ, z.1 < N) ∧ ∃ z ∈ range θ, N < z.1 := fun N => by
    obtain ⟨n, hn⟩ := hbig (|N| + |(θ 0).1| + 1)
    have h1 := hnat n
    have h2 := hneg n
    have := le_abs_self N; have := neg_abs_le N
    have := le_abs_self (θ 0).1; have := neg_abs_le (θ 0).1
    rcases lt_or_gt_of_ne hτ with h | h
    · rw [abs_of_neg h] at hn
      exact ⟨⟨θ n, mem_range_self _, by linarith⟩, ⟨θ (-n), mem_range_self _, by linarith⟩⟩
    · rw [abs_of_pos h] at hn
      exact ⟨⟨θ (-n), mem_range_self _, by linarith⟩, ⟨θ n, mem_range_self _, by linarith⟩⟩
  have hlev : range (fun s => (θ s).2) = (fun s => (θ s).2) '' Icc 0 1 := by
    rw [← (periodic_snd hper).image_Icc one_pos 0, zero_add]
  obtain ⟨s₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (continuous_snd.comp hθ).continuousOn
  obtain ⟨s₁, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (continuous_snd.comp hθ).continuousOn
  refine
    { isClosed := hcl
      isPreconnected := isPreconnected_range hθ
      exists_lt := fun N => (hboth N).1
      exists_gt := fun N => (hboth N).2
      exists_bounds := ⟨(θ s₀).2, (θ s₁).2, hint _, hint _, ?_, ?_⟩ }
  · obtain ⟨u, hu, hu'⟩ := hlev.le ⟨s₀, rfl⟩
    exact hu'.symm.le.trans (hmax hu)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨u, hu, hu'⟩ := hlev.le ⟨s, rfl⟩
    exact ⟨(hmin hu).trans hu'.le, hu'.symm.le.trans (hmax hu)⟩

/-- The exponential that turns a period into a turn. -/
private def turn (k : ℝ) (v : ℝ × ℝ) : ℂ := Complex.exp ⟨-(k * v.2), k * v.1⟩

private theorem norm_turn (k : ℝ) (v : ℝ × ℝ) : ‖turn k v‖ = Real.exp (-(k * v.2)) := by
  simp [turn, Complex.norm_exp]

private theorem continuous_turn (k : ℝ) : Continuous (turn k) := by
  have h : turn k = fun v : ℝ × ℝ => Complex.exp (-((k * v.2 : ℝ) : ℂ) + ((k * v.1 : ℝ) : ℂ) *
      Complex.I) := by
    ext v
    rw [turn]
    congr 1
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

private theorem turn_eq_iff {k : ℝ} (hk : k ≠ 0) {u v : ℝ × ℝ} :
    turn k u = turn k v ↔ ∃ n : ℤ, u = v + (n * (2 * π / k), 0) := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, h⟩
    have h1 : -(k * u.2) = -(k * v.2) := by simpa using congrArg Complex.re h
    have h2 : k * u.1 = k * v.1 + n * (2 * π) := by simpa using congrArg Complex.im h
    refine ⟨n, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add]
      field_simp
      linarith
    · simp only [Prod.snd_add, add_zero]
      exact mul_left_cancel₀ hk (neg_injective h1)
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    apply Complex.ext
    · simp
    · simp
      field_simp

/-- A path in the annulus of a band of levels lifts into the band. -/
private theorem exists_lift_band {k : ℝ} (hk : 0 < k) {lo hi t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc t₁ t₂))
    (hband : ∀ t ∈ Icc t₁ t₂, ‖γ t‖ ∈ Icc (Real.exp (-(k * hi))) (Real.exp (-(k * lo))))
    {x : ℝ × ℝ} (hx : turn k x = γ t₁) :
    ∃ F : ℝ → ℝ × ℝ, ContinuousOn F (Icc t₁ t₂) ∧ F t₁ = x ∧
      ∀ t ∈ Icc t₁ t₂, turn k (F t) = γ t ∧ (F t).2 ∈ Icc lo hi := by
  have : ContractibleSpace (Icc t₁ t₂) :=
    (convex_Icc t₁ t₂).contractibleSpace (nonempty_Icc.2 ht)
  have : LocallyPathConnectedSpace (Icc t₁ t₂) := (convex_Icc t₁ t₂).locallyPathConnectedSpace
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨(Icc t₁ t₂).domRestrict γ, hγ.domRestrict⟩ (a₀ := ⟨t₁, left_mem_Icc.2 ht⟩)
    (e₀ := (⟨-(k * x.2), k * x.1⟩ : ℂ)) (show turn k x = γ t₁ from hx)
    fun t h0 => (Real.exp_pos _).ne' (le_antisymm
      ((hband t t.2).1.trans_eq (by rw [show γ t = 0 from h0, norm_zero]))
      (Real.exp_pos _).le)
  set F : ℝ → ℝ × ℝ := fun t =>
    ((G (projIcc t₁ t₂ ht t)).im / k, -(G (projIcc t₁ t₂ ht t)).re / k)
  refine ⟨F, Continuous.continuousOn (by fun_prop), ?_, fun t htI => ?_⟩
  · simp [F, hG0, hk.ne']
  have h2 : turn k (F t) = γ t := by
    have h : Complex.exp (G (projIcc t₁ t₂ ht t)) = γ (projIcc t₁ t₂ ht t) :=
      congrFun hG (projIcc t₁ t₂ ht t)
    rw [projIcc_of_mem ht htI] at h
    rw [← h, turn]
    congr 1
    apply Complex.ext <;> simp [F, projIcc_of_mem ht htI] <;> field_simp
  refine ⟨h2, ?_⟩
  have h3 := hband t htI
  rw [← h2, norm_turn] at h3
  obtain ⟨ha, hb⟩ := h3
  rw [Real.exp_le_exp, neg_le_neg_iff] at ha hb
  exact ⟨le_of_mul_le_mul_left hb hk, le_of_mul_le_mul_left ha hk⟩

/-- **A periodic curve has no third side**, if it meets none of its translates. -/
theorem mem_aboveLine_or_mem_belowLine (hθ : Continuous θ)
    (hper : ∀ s, θ (s + 1) = θ s + (τ, 0)) (hτ : τ ≠ 0) (hI : I.OrdConnected)
    (hint : ∀ s, (θ s).2 ∈ interior I) (hcl : IsClosed (range θ))
    (hsimple : ∀ s s' : ℝ, ∀ m : ℤ, θ s = θ s' + (m * τ, 0) → ∃ n : ℤ, s - s' = n)
    {x : ℝ × ℝ} (hxI : x.2 ∈ I) (hx : x ∉ range θ) :
    x ∈ aboveLine I (range θ) ∨ x ∈ belowLine I (range θ) := by
  wlog hpos : 0 < τ generalizing θ τ
  · have e : range (fun s => θ (-s)) = range θ := by
      ext z
      exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by simpa using hs⟩⟩
    rw [← e]
    refine this (θ := fun s => θ (-s)) (τ := -τ) (hθ.comp continuous_neg) (fun s => ?_)
      (neg_ne_zero.2 hτ) (fun s => hint _) (e ▸ hcl) (fun s s' m h => ?_) (e ▸ hx)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hτ))
    · have h := hper (-(s + 1))
      rw [show -(s + 1) + 1 = -s by ring] at h
      rw [h]
      ext <;> simp
    · obtain ⟨n, hn⟩ := hsimple (-s) (-s') (-m) (by simpa using h)
      exact ⟨-n, by push_cast; linarith⟩
  have hl := isLevelLine_range hθ hper hτ hint hcl
  obtain ⟨a, b, ha, hb, hab, hlev⟩ := hl.exists_bounds
  obtain ⟨hi, hhiI, hhi⟩ := exists_gt_level hb
  obtain ⟨lo, hloI, hlo⟩ := exists_lt_level ha
  by_cases hxhi : b < x.2
  · exact .inl (mem_aboveLine_of_lt hxI hxhi fun l hl => (hlev l hl).2)
  by_cases hxlo : x.2 < a
  · exact .inr (mem_belowLine_of_lt hxI hxlo fun l hl => (hlev l hl).1)
  push Not at hxhi hxlo
  set k := 2 * π / τ with hkdef
  have hk : 0 < k := by positivity
  have hperk : 2 * π / k = τ := by rw [hkdef]; field_simp
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  -- the Jordan curve
  set J := turn k '' range θ
  have hJ : Jordan.IsJordanCurve J := by
    set f : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 (fun s => turn k (θ s))
    have hend : turn k (θ 0) = turn k (θ (0 + 1)) :=
      ((turn_eq_iff hk.ne').2 ⟨1, by rw [hper, hperk]; simp⟩).symm
    have hfc : Continuous f :=
      AddCircle.liftIco_continuous hend ((continuous_turn k).comp hθ).continuousOn
    have hfcoe : ∀ t ∈ Ico (0 : ℝ) (0 + 1), f (t : AddCircle (1 : ℝ)) = turn k (θ t) :=
      fun t ht => AddCircle.liftIco_coe_apply ht
    have hsurj : ∀ z : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : AddCircle (1 : ℝ)) = z :=
      fun z => (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge (mem_univ z)
    have hinj : Injective f := by
      intro u v huv
      obtain ⟨s, hs, rfl⟩ := hsurj u
      obtain ⟨t, ht, rfl⟩ := hsurj v
      rw [hfcoe s hs, hfcoe t ht, turn_eq_iff hk.ne', hperk] at huv
      obtain ⟨m, hm⟩ := huv
      obtain ⟨n, hn⟩ := hsimple s t m hm
      have hn0 : n = 0 := by
        have h1 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
        have h2 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
        have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
        have h2' : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hn0, Int.cast_zero, sub_eq_zero] at hn
      rw [hn]
    refine ⟨f ∘ (AddCircle.homeomorphCircle one_ne_zero).symm, hfc.comp (Homeomorph.continuous _),
      hinj.comp (Homeomorph.injective _), ?_⟩
    rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj u
      exact ⟨θ t, mem_range_self _, (hfcoe t ht).symm⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨((Int.fract s : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [hfcoe _ ⟨Int.fract_nonneg s, by simpa using Int.fract_lt_one s⟩]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, θ (Int.fract s) = θ s + ((n : ℝ) * τ, 0) :=
        ⟨-⌊s⌋, by rw [← apply_add_int hper, Int.fract]; push_cast; ring_nf⟩
      exact (turn_eq_iff hk.ne').2 ⟨n, by rw [hperk]; exact hn⟩
  have hoffJ : ∀ {v}, turn k v ∉ J → v ∉ range θ := fun h h' => h (mem_image_of_mem _ h')
  have hxJ : turn k x ∉ J := by
    rintro ⟨_, ⟨s, rfl⟩, he⟩
    obtain ⟨m, hm⟩ := (turn_eq_iff hk.ne').1 he.symm
    rw [hperk] at hm
    exact hx ⟨s + m, (apply_add_int hper s m).trans hm.symm⟩
  set rh := Real.exp (-(k * hi))
  set rl := Real.exp (-(k * lo))
  have hlevel : ∀ {v : ℝ × ℝ} {c : ℝ}, ‖turn k v‖ = Real.exp (-(k * c)) → v.2 = c := by
    intro v c h
    rw [norm_turn] at h
    exact mul_left_cancel₀ hk.ne' (neg_injective (Real.exp_injective h))
  have hrlh : rh < rl := Real.exp_lt_exp.2 (by nlinarith)
  have hJband : ∀ z ∈ J, rh < ‖z‖ ∧ ‖z‖ < rl := by
    rintro _ ⟨v, hv, rfl⟩
    rw [norm_turn]
    have := hlev v hv
    exact ⟨Real.exp_lt_exp.2 (by nlinarith [this.2]), Real.exp_lt_exp.2 (by nlinarith [this.1])⟩
  have hbandI : ∀ {v : ℝ × ℝ}, v.2 ∈ Icc lo hi → v.2 ∈ I := fun h => hI.out hloI hhiI h
  -- no path off the curve crosses the band
  have h0J : (0 : ℂ) ∉ J := fun h => (hJband 0 h).1.not_ge (by simp [rh, (Real.exp_pos _).le])
  set far : ℂ := ((rl + 1 : ℝ) : ℂ)
  have hrl : 0 ≤ rl := (Real.exp_pos _).le
  have hfar : ‖far‖ = rl + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hfarout : far ∈ Jordan.outside J := Jordan.compl_closedBall_subset_outside (c := 0) (R := rl)
    (fun z hz => by simpa using (hJband z hz).2.le) (by simp [mem_closedBall, hfar])
  have h0in : (0 : ℂ) ∈ Jordan.inside J := by
    rcases Jordan.mem_inside_or_mem_outside h0J with h | h
    · exact h
    exfalso
    obtain ⟨γ, hγ⟩ := (hJ.isOpen_outside.isConnected_iff_isPathConnected.1
      hJ.isConnected_outside).joinedIn 0 h far hfarout
    set g : ℝ → ℂ := fun t => γ.extend t
    have hg : Continuous g := γ.extend.continuous
    have hgout : ∀ t, g t ∈ Jordan.outside J := fun t => hγ _
    set T := Icc (0 : ℝ) 1 ∩ {t | ‖g t‖ ≤ rh}
    have hTc : IsCompact T :=
      isCompact_Icc.inter_right (isClosed_le hg.norm continuous_const)
    obtain ⟨t₁, ⟨ht₁, ht₁h⟩, ht₁max⟩ := hTc.exists_isGreatest
      ⟨0, left_mem_Icc.2 zero_le_one, by simp [g, rh, (Real.exp_pos _).le]⟩
    set T' := Icc t₁ 1 ∩ {t | rl ≤ ‖g t‖}
    have hT'c : IsCompact T' := isCompact_Icc.inter_right (isClosed_le continuous_const hg.norm)
    obtain ⟨t₂, ⟨ht₂, ht₂h⟩, ht₂min⟩ := hT'c.exists_isLeast
      ⟨1, right_mem_Icc.2 ht₁.2, by simp [g, hfar]⟩
    have hlt : t₁ < t₂ := lt_of_le_of_ne ht₂.1 fun e => by
      subst e
      exact (lt_of_lt_of_le hrlh ht₂h).not_ge ht₁h
    have heq₁ : ‖g t₁‖ = rh := by
      refine le_antisymm ht₁h (not_lt.1 fun h => ?_)
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hlt.le hg.norm.continuousOn
        ⟨h.le, hrlh.le.trans ht₂h⟩
      have hu1 : u = t₁ := le_antisymm
        (ht₁max ⟨⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩, hu'.le⟩) hu.1
      exact h.ne (hu1 ▸ hu')
    have hband : ∀ t ∈ Icc t₁ t₂, ‖g t‖ ∈ Icc rh rl := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rcases ht.1.eq_or_lt with rfl | h
        · exact heq₁.ge
        · exact not_lt.1 fun h' => h.not_ge
            (ht₁max ⟨⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩, h'.le⟩)
      · refine not_lt.1 fun h' => ?_
        obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ht.1 hg.norm.continuousOn
          ⟨heq₁.le.trans hrlh.le, h'.le⟩
        have hu2 := ht₂min ⟨⟨hu.1, hu.2.trans (ht.2.trans ht₂.2)⟩, hu'.ge⟩
        have hut : u = t := le_antisymm hu.2 (ht.2.trans hu2)
        exact h'.ne (hut ▸ hu').symm
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ × ℝ, turn k x₁ = g t₁ := by
      have h0 : g t₁ ≠ 0 := fun h => by
        rw [h, norm_zero] at heq₁
        exact (Real.exp_pos _).ne heq₁
      refine ⟨((Complex.log (g t₁)).im / k, -(Complex.log (g t₁)).re / k), ?_⟩
      conv_rhs => rw [← Complex.exp_log h0]
      rw [turn]
      congr 1
      apply Complex.ext <;> simp <;> field_simp
    obtain ⟨F, hF, hF1, hF'⟩ := exists_lift_band hk hlt.le hg.continuousOn hband hx₁
    have hd : Disjoint (F '' Icc t₁ t₂) (range θ) := disjoint_left.2 fun v ⟨t, ht, hv⟩ =>
      hoffJ (by rw [← hv, (hF' t ht).1]; exact (hgout t).1)
    refine not_isPreconnected_crossing hl.isClosed hl.isPreconnected hl.exists_lt hl.exists_gt hlev
      hd (mem_image_of_mem F (right_mem_Icc.2 hlt.le))
      (mem_image_of_mem F (left_mem_Icc.2 hlt.le)) ?_ ?_ (isPreconnected_Icc.image F hF)
    · rw [hlevel (c := lo) (by
        rw [(hF' _ (right_mem_Icc.2 hlt.le)).1]
        exact le_antisymm (hband _ (right_mem_Icc.2 hlt.le)).2 ht₂h)]
      exact hlo
    · rw [hlevel (c := hi) (by rw [(hF' _ (left_mem_Icc.2 hlt.le)).1]; exact heq₁)]
      exact hhi
  -- from the point a path off the curve leaves the band
  obtain ⟨z₁, hz₁, γ, hγ⟩ : ∃ z₁, ‖z₁‖ ∉ Ioo rh rl ∧ JoinedIn Jᶜ (turn k x) z₁ := by
    rcases Jordan.mem_inside_or_mem_outside hxJ with h | h
    · exact ⟨0, fun h' => (norm_zero (E := ℂ) ▸ h'.1).not_ge (Real.exp_pos _).le,
        ((hJ.isOpen_inside.isConnected_iff_isPathConnected.1 hJ.isConnected_inside).joinedIn _ h _
          h0in).mono Jordan.inside_subset_compl⟩
    · exact ⟨far, fun h' => by linarith [h'.2, hfar],
        ((hJ.isOpen_outside.isConnected_iff_isPathConnected.1 hJ.isConnected_outside).joinedIn _ h _
          hfarout).mono Jordan.outside_subset_compl⟩
  set g : ℝ → ℂ := fun t => γ.extend t
  have hg : Continuous g := γ.extend.continuous
  set T := Icc (0 : ℝ) 1 ∩ {t | ‖g t‖ ∉ Ioo rh rl}
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (isOpen_Ioo.isClosed_compl.preimage hg.norm)
  obtain ⟨t₂, ⟨ht₂, ht₂h⟩, ht₂min⟩ := hTc.exists_isLeast
    ⟨1, right_mem_Icc.2 zero_le_one, by simpa [g] using hz₁⟩
  have hg0 : g 0 = turn k x := by simp [g]
  have hin0 : ‖g 0‖ ∈ Ioo rh rl := by
    rw [hg0, norm_turn]
    exact ⟨Real.exp_lt_exp.2 (by nlinarith), Real.exp_lt_exp.2 (by nlinarith)⟩
  have hband : ∀ t ∈ Icc 0 t₂, ‖g t‖ ∈ Icc rh rl := by
    have hlt : ∀ t ∈ Ico 0 t₂, ‖g t‖ ∈ Icc rh rl := fun t ht => Ioo_subset_Icc_self
      (not_not.1 fun h => ht.2.not_ge (ht₂min ⟨⟨ht.1, ht.2.le.trans ht₂.2⟩, h⟩))
    have h0 : 0 < t₂ := lt_of_le_of_ne ht₂.1 fun e => ht₂h (e ▸ hin0)
    intro t ht
    have hcl : IsClosed ((fun t => ‖g t‖) ⁻¹' Icc rh rl) := isClosed_Icc.preimage hg.norm
    exact closure_minimal hlt hcl (by rwa [closure_Ico h0.ne])
  obtain ⟨F, hF, hF0, hF'⟩ := exists_lift_band hk ht₂.1 hg.continuousOn hband hg0.symm
  have hU : IsPreconnected (F '' Icc 0 t₂) := isPreconnected_Icc.image F hF
  have hxU : x ∈ F '' Icc 0 t₂ := hF0 ▸ mem_image_of_mem F (left_mem_Icc.2 ht₂.1)
  have hUD : F '' Icc 0 t₂ ⊆ univ ×ˢ I := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_univ _, hbandI (hF' t ht).2⟩
  have hd : Disjoint (F '' Icc 0 t₂) (range θ) := disjoint_left.2 fun v ⟨t, ht, hv⟩ =>
    hoffJ (by rw [← hv, (hF' t ht).1]; exact hγ _)
  have hend := mem_image_of_mem F (right_mem_Icc.2 ht₂.1)
  have hn := hband t₂ (right_mem_Icc.2 ht₂.1)
  by_cases h : rh < ‖g t₂‖
  · refine .inr ⟨_, hUD, hU, hd, hxU, _, hend, a, ?_, fun l hl => (hlev l hl).1⟩
    rw [hlevel (c := lo) (by
      rw [(hF' _ (right_mem_Icc.2 ht₂.1)).1]
      exact le_antisymm hn.2 (not_lt.1 fun h' => ht₂h ⟨h, h'⟩))]
    exact hlo
  · refine .inl ⟨_, hUD, hU, hd, hxU, _, hend, b, ?_, fun l hl => (hlev l hl).2⟩
    rw [hlevel (c := hi) (by
      rw [(hF' _ (right_mem_Icc.2 ht₂.1)).1]
      exact le_antisymm (not_lt.1 h) hn.1)]
    exact hhi

end Manifold3.Pattern
