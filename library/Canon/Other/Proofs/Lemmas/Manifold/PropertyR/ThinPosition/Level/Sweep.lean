import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.Linarith

/-!
# The sweep between a minimum and a maximum

A surface carries parallel copies, named by a parameter, and a level is *regular* for a copy when
it misses its critical values. Two open conditions on the pairs of a copy and a level, such as
"there is a low disc" and "there is a high disc", cover every regular pair and are never met at
one level, by one copy or by two. If at each critical value of the first copy some nearby copy has
its critical values to one side of it, then the first copy has the same kind at all regular levels
of an interval.

## Main results

* `Canon.forall_mem_or_forall_mem_of_isPreconnected`;
* `Canon.not_both_kinds_of_sweep`.
-/

open Set Filter
open scoped Topology

namespace Canon

/-- Two open sets that cover a preconnected set and do not meet on it do not share it. -/
theorem forall_mem_or_forall_mem_of_isPreconnected {X : Type*} [TopologicalSpace X] {S L U : Set X}
    (hS : IsPreconnected S) (hL : IsOpen L) (hU : IsOpen U) (hcover : S ⊆ L ∪ U)
    (hdisj : ∀ x ∈ S, x ∈ L → x ∉ U) : S ⊆ L ∨ S ⊆ U := by
  by_contra h
  simp only [not_or, not_subset] at h
  obtain ⟨⟨x, hx, hxL⟩, y, hy, hyU⟩ := h
  obtain ⟨z, hz, hzL, hzU⟩ := hS L U hL hU hcover ⟨y, hy, (hcover hy).resolve_right hyU⟩
    ⟨x, hx, (hcover hx).resolve_left hxL⟩
  exact hdisj z hz hzL hzU

/-- The sweep. The sets `L` and `U` of pairs of a copy and a level are open; at a regular pair one
of them holds and not both; two copies never have `L` and `U` at one level. Away from the finite
set `C` the levels in `(a, b)` are regular for copy `0`. At `c ∈ C` some copy `η` keeps `c - ε` and
`c + ε` regular on the way and is regular from one of them to beyond `c`. Then copy `0` has no
`L` level in `(a, b)` together with a `U` level. -/
theorem not_both_kinds_of_sweep {R L U : Set (ℝ × ℝ)} {a b : ℝ} {C : Finset ℝ}
    (hL : IsOpen L) (hU : IsOpen U) (hcover : R ⊆ L ∪ U)
    (hexcl : ∀ t t' r, (t, r) ∈ R → (t', r) ∈ R → (t, r) ∈ L → (t', r) ∉ U)
    (hreg : ∀ r ∈ Ioo a b, r ∉ C → ((0 : ℝ), r) ∈ R)
    (hcrit : ∀ c ∈ C, c ∈ Ioo a b → ∃ ε η : ℝ, 0 < ε ∧ 0 ≤ η ∧
      (∀ s ∈ Icc (c - ε) (c + ε), s ≠ c → ((0 : ℝ), s) ∈ R) ∧
      (∀ t ∈ Icc 0 η, (t, c - ε) ∈ R ∧ (t, c + ε) ∈ R) ∧
      ∃ r ∈ Ioo (c - ε) (c + ε), (r < c ∧ ∀ s ∈ Icc r (c + ε), (η, s) ∈ R) ∨
        (c < r ∧ ∀ s ∈ Icc (c - ε) r, (η, s) ∈ R))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b)
    (h₁ : ((0 : ℝ), r₁) ∈ L) (h₂ : ((0 : ℝ), r₂) ∈ U) : False := by
  have hline : Continuous fun r : ℝ => ((0 : ℝ), r) := by fun_prop
  set A : Set ℝ := {r | ∀ᶠ s in 𝓝[≠] r, ((0 : ℝ), s) ∈ L}
  set B : Set ℝ := {r | ∀ᶠ s in 𝓝[≠] r, ((0 : ℝ), s) ∈ U}
  have hopen : ∀ {W : Set (ℝ × ℝ)}, IsOpen {r : ℝ | ∀ᶠ s in 𝓝[≠] r, ((0 : ℝ), s) ∈ W} := by
    intro W
    refine isOpen_iff_eventually.2 fun r hr => ?_
    have := eventually_nhdsWithin_iff.1 hr
    filter_upwards [this.eventually_nhds] with q hq
    rcases eq_or_ne q r with rfl | hne
    · exact hr
    · refine nhdsWithin_le_nhds ?_
      filter_upwards [hq, eventually_ne_nhds hne] with s hs hsr using hs hsr
  have hdisj : ∀ r ∈ Ioo a b, r ∈ A → r ∉ B := by
    intro r hr hA hB
    have hev : ∀ᶠ s in 𝓝[≠] r, s ∈ Ioo a b ∧ s ∉ C := by
      refine Eventually.and (nhdsWithin_le_nhds (Ioo_mem_nhds hr.1 hr.2)) ?_
      filter_upwards [nhdsNE_le_cofinite r C.finite_toSet.compl_mem_cofinite] with s hs
      exact hs
    have hA' : ∀ᶠ s in 𝓝[≠] r, ((0 : ℝ), s) ∈ L := hA
    obtain ⟨s, ⟨hs, hsC⟩, hsA, hsB⟩ := (hev.and (hA'.and hB)).exists
    exact hexcl 0 0 s (hreg s hs hsC) (hreg s hs hsC) hsA hsB
  have hcov : Ioo a b ⊆ A ∪ B := by
    intro r hr
    by_cases hrC : r ∈ C
    · obtain ⟨ε, η, hε, hη, hR₀, hRt, r', hr', hbeyond⟩ := hcrit r hrC hr
      have hkind : ∀ {S : Set (ℝ × ℝ)}, IsPreconnected S → S ⊆ R → S ⊆ L ∨ S ⊆ U :=
        fun hS hSR => forall_mem_or_forall_mem_of_isPreconnected hS hL hU (hSR.trans hcover)
          fun p hp => hexcl p.1 p.1 p.2 (hSR hp) (hSR hp)
      have hflip : ∀ {p : ℝ × ℝ}, p ∈ R → p ∈ L → p ∉ U := fun {p} hp => hexcl p.1 p.1 p.2 hp hp
      have hdown := hkind
        ((isPreconnected_Ico (a := r - ε) (b := r)).image _ hline.continuousOn) <| by
          rintro _ ⟨s, hs, rfl⟩
          exact hR₀ s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne
      have hup := hkind
        ((isPreconnected_Ioc (a := r) (b := r + ε)).image _ hline.continuousOn) <| by
          rintro _ ⟨s, hs, rfl⟩
          exact hR₀ s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne'
      have hmove : ∀ e : ℝ, (∀ t ∈ Icc 0 η, (t, e) ∈ R) →
          (((0 : ℝ), e) ∈ L → (η, e) ∈ L) ∧ (((0 : ℝ), e) ∈ U → (η, e) ∈ U) := fun e he => by
        have hk := hkind ((isPreconnected_Icc (a := (0 : ℝ)) (b := η)).image (fun t => (t, e))
          (by fun_prop)) (by rintro _ ⟨t, ht, rfl⟩; exact he t ht)
        have h0 : ((0 : ℝ), e) ∈ (fun t => (t, e)) '' Icc 0 η := ⟨0, left_mem_Icc.2 hη, rfl⟩
        have h1 : (η, e) ∈ (fun t => (t, e)) '' Icc 0 η := ⟨η, right_mem_Icc.2 hη, rfl⟩
        exact ⟨fun h => hk.elim (fun hk => hk h1) fun hk => absurd (hk h0) (hflip (he 0
            (left_mem_Icc.2 hη)) h),
          fun h => hk.elim (fun hk => absurd h (hflip (he 0 (left_mem_Icc.2 hη)) (hk h0)))
            fun hk => hk h1⟩
      have hside : ∀ W : Set (ℝ × ℝ), (fun s => ((0 : ℝ), s)) '' Ico (r - ε) r ⊆ W →
          (fun s => ((0 : ℝ), s)) '' Ioc r (r + ε) ⊆ W →
          ∀ᶠ s in 𝓝[≠] r, ((0 : ℝ), s) ∈ W := fun W hl hu => by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (sub_lt_self r hε) (lt_add_of_pos_right r hε)] with s hs hne
        rcases (show s ≠ r from hne).lt_or_gt with hlt | hgt
        · exact hl ⟨s, ⟨hs.1.le, hlt⟩, rfl⟩
        · exact hu ⟨s, ⟨hgt, hs.2.le⟩, rfl⟩
      have hlo := hmove _ fun t ht => (hRt t ht).1
      have hhi := hmove _ fun t ht => (hRt t ht).2
      have hlo0 : ((0 : ℝ), r - ε) ∈ (fun s => ((0 : ℝ), s)) '' Ico (r - ε) r :=
        ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
      have hhi0 : ((0 : ℝ), r + ε) ∈ (fun s => ((0 : ℝ), s)) '' Ioc r (r + ε) :=
        ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
      have hboth : (((fun s => ((0 : ℝ), s)) '' Ico (r - ε) r ⊆ L ∧
            (fun s => ((0 : ℝ), s)) '' Ioc r (r + ε) ⊆ L) ∨
          ((fun s => ((0 : ℝ), s)) '' Ico (r - ε) r ⊆ U ∧
            (fun s => ((0 : ℝ), s)) '' Ioc r (r + ε) ⊆ U)) := by
        rcases hbeyond with ⟨hrlt, hη'⟩ | ⟨hrgt, hη'⟩
        · have hk := hkind ((isPreconnected_Icc (a := r') (b := r + ε)).image (fun s => (η, s))
            (by fun_prop)) (by rintro _ ⟨s, hs, rfl⟩; exact hη' s hs)
          have hηr : (η, r') ∈ R := hη' r' (left_mem_Icc.2 hr'.2.le)
          have h0r : ((0 : ℝ), r') ∈ R := hR₀ r' ⟨hr'.1.le, hr'.2.le⟩ hrlt.ne
          have m1 : (η, r') ∈ (fun s => (η, s)) '' Icc r' (r + ε) :=
            ⟨r', left_mem_Icc.2 hr'.2.le, rfl⟩
          have m2 : (η, r + ε) ∈ (fun s => (η, s)) '' Icc r' (r + ε) :=
            ⟨r + ε, right_mem_Icc.2 hr'.2.le, rfl⟩
          have m3 : ((0 : ℝ), r') ∈ (fun s => ((0 : ℝ), s)) '' Ico (r - ε) r :=
            ⟨r', ⟨hr'.1.le, hrlt⟩, rfl⟩
          have hRe := (hRt η (right_mem_Icc.2 hη)).2
          rcases hdown with hd | hd <;> rcases hup with hu | hu
          · exact .inl ⟨hd, hu⟩
          · exact hk.elim (fun hk => absurd (hhi.2 (hu hhi0)) (hflip hRe (hk m2)))
              fun hk => absurd (hk m1) (hexcl _ _ _ h0r hηr (hd m3))
          · exact hk.elim (fun hk => absurd (hd m3) (hexcl _ _ _ hηr h0r (hk m1)))
              fun hk => absurd (hk m2) (hflip hRe (hhi.1 (hu hhi0)))
          · exact .inr ⟨hd, hu⟩
        · have hk := hkind ((isPreconnected_Icc (a := r - ε) (b := r')).image (fun s => (η, s))
            (by fun_prop)) (by rintro _ ⟨s, hs, rfl⟩; exact hη' s hs)
          have hηr : (η, r') ∈ R := hη' r' (right_mem_Icc.2 hr'.1.le)
          have h0r : ((0 : ℝ), r') ∈ R := hR₀ r' ⟨hr'.1.le, hr'.2.le⟩ hrgt.ne'
          have m1 : (η, r') ∈ (fun s => (η, s)) '' Icc (r - ε) r' :=
            ⟨r', right_mem_Icc.2 hr'.1.le, rfl⟩
          have m2 : (η, r - ε) ∈ (fun s => (η, s)) '' Icc (r - ε) r' :=
            ⟨r - ε, left_mem_Icc.2 hr'.1.le, rfl⟩
          have m3 : ((0 : ℝ), r') ∈ (fun s => ((0 : ℝ), s)) '' Ioc r (r + ε) :=
            ⟨r', ⟨hrgt, hr'.2.le⟩, rfl⟩
          have hRe := (hRt η (right_mem_Icc.2 hη)).1
          rcases hdown with hd | hd <;> rcases hup with hu | hu
          · exact .inl ⟨hd, hu⟩
          · exact hk.elim (fun hk => absurd (hu m3) (hexcl _ _ _ hηr h0r (hk m1)))
              fun hk => absurd (hk m2) (hflip hRe (hlo.1 (hd hlo0)))
          · exact hk.elim (fun hk => absurd (hlo.2 (hd hlo0)) (hflip hRe (hk m2)))
              fun hk => absurd (hk m1) (hexcl _ _ _ h0r hηr (hu m3))
          · exact .inr ⟨hd, hu⟩
      exact hboth.imp (fun h => hside L h.1 h.2) fun h => hside U h.1 h.2
    · exact (hcover (hreg r hr hrC)).imp
        (fun h => nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds (hL.mem_nhds h)))
        fun h => nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds (hU.mem_nhds h))
  rcases forall_mem_or_forall_mem_of_isPreconnected isPreconnected_Ioo hopen hopen hcov hdisj
    with hA | hB
  · exact hdisj r₂ hr₂ (hA hr₂)
      (nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds (hU.mem_nhds h₂)))
  · exact hdisj r₁ hr₁
      (nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds (hL.mem_nhds h₁))) (hB hr₁)

end Canon
