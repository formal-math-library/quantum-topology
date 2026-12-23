/-
Surgery on the parameter windows of a tangle, for the proof that Reidemeister moves of tangle
diagrams do not change the isotopy class (Khovanov, A functor-valued invariant of tangles,
Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.Windowing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Surgery on windows

Two tangles `T` and `T'` in the same box agree off a region `V` of the plane, and over `V` each
of them consists of finitely many parameter windows (`TangleB.IsWindowing`).  If the windows of
`T` are matched with those of `T'` by changes of parameter which, just outside the windows, carry
`T` to `T'`, then `T` can be operated on: on each window its component is replaced by the
corresponding piece of `T'`.  The result is a tangle with the image of `T'` and with the
parametrisation of `T` off the windows.

## Main statements

* `TangleB.contDiff_indicator_Icc`: a smooth curve that vanishes just outside a closed interval
  stays smooth when it is cut off outside the interval.
* `TangleB.exists_windowSurgery`: surgery on windows.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

/-- Near a point of the interval `[u, v]`, a map that vanishes just before `u` and just after `v`
agrees with its cut-off outside the interval. -/
theorem indicator_Icc_eventuallyEq {E : Type*} [Zero E] {D : ℝ → E} {u v : ℝ}
    (hl : ∀ᶠ t in 𝓝[≤] u, D t = 0) (hr : ∀ᶠ t in 𝓝[≥] v, D t = 0) {t : ℝ}
    (ht : t ∈ Icc u v) : (Icc u v).indicator D =ᶠ[𝓝 t] D := by
  have key : ∀ᶠ s in 𝓝 t, s ∈ Icc u v ∨ D s = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | hut
    · rcases eq_or_lt_of_le ht.2 with rfl | huv
      · rw [← nhdsLE_sup_nhdsGT, eventually_sup]
        refine ⟨hl.mono fun s hs => Or.inr hs, ?_⟩
        have h2 : ∀ᶠ s in 𝓝[>] u, D s = 0 := hr.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
        exact h2.mono fun s hs => Or.inr hs
      · rw [← nhdsLE_sup_nhdsGT, eventually_sup]
        refine ⟨hl.mono fun s hs => Or.inr hs, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT huv] with s hs
        exact Or.inl ⟨hs.1.le, hs.2.le⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | htv
      · rw [← nhdsLT_sup_nhdsGE, eventually_sup]
        refine ⟨?_, hr.mono fun s hs => Or.inr hs⟩
        filter_upwards [Ioo_mem_nhdsLT hut] with s hs
        exact Or.inl ⟨hs.1.le, hs.2.le⟩
      · filter_upwards [Icc_mem_nhds hut htv] with s hs
        exact Or.inl hs
  filter_upwards [key] with s hs
  by_cases hmem : s ∈ Icc u v
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    exact (hs.resolve_left hmem).symm

/-- A smooth map that vanishes just before `u` and just after `v` stays smooth when it is cut off
outside the interval `[u, v]`. -/
theorem contDiff_indicator_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ → E}
    {u v : ℝ} (hD : ContDiff ℝ ∞ D) (hl : ∀ᶠ t in 𝓝[≤] u, D t = 0)
    (hr : ∀ᶠ t in 𝓝[≥] v, D t = 0) : ContDiff ℝ ∞ ((Icc u v).indicator D) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Icc u v
  · exact hD.contDiffAt.congr_of_eventuallyEq (indicator_Icc_eventuallyEq hl hr ht)
  · have h0 : (Icc u v).indicator D =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
      exact indicator_of_notMem hs D
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A smooth map of the line whose derivative is positive everywhere, or negative everywhere, is
injective, and it carries the interval between two points onto the interval between their
images. -/
theorem injective_and_surjOn_of_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {u v x y : ℝ}
    (huv : u ≤ v)
    (h : ((∀ t, 0 < deriv φ t) ∧ φ u = x ∧ φ v = y) ∨ ((∀ t, deriv φ t < 0) ∧ φ u = y ∧ φ v = x)) :
    Function.Injective φ ∧ MapsTo φ (Icc u v) (Icc x y) ∧ SurjOn φ (Icc u v) (Icc x y) := by
  have hc : Continuous φ := hφ.continuous
  rcases h with ⟨hpos, rfl, rfl⟩ | ⟨hneg, rfl, rfl⟩
  · have hm : StrictMono φ := strictMono_of_deriv_pos hpos
    refine ⟨hm.injective, fun t ht => ⟨hm.monotone ht.1, hm.monotone ht.2⟩, ?_⟩
    exact intermediate_value_Icc huv hc.continuousOn
  · have hm : StrictAnti φ := strictAnti_of_deriv_neg hneg
    refine ⟨hm.injective, fun t ht => ⟨hm.antitone ht.2, hm.antitone ht.1⟩, ?_⟩
    exact intermediate_value_Icc' huv hc.continuousOn

variable {a c k : ℕ}

/-- **Surgery on windows.**  The tangles `T` and `T'` have the same image off `V`; over `V` they
consist of the windows `[t₀ j, t₁ j]` of the components `κ j`, respectively `[s₀ j, s₁ j]` of
`κ' j`; the smooth monotone map `φ j` carries the first window onto the second, and just outside
the window of `T` it is a change of parameter from `T` to `T'`.  Then replacing, on each window,
the component of `T` by the component of `T'` read through `φ j` gives a tangle, which has the
image of `T'` and agrees with `T` at the parameters outside the windows. -/
theorem exists_windowSurgery {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) {V : Set (ℝ × ℝ)} {κ κ' : Fin k → Fin a ⊕ Fin c}
    {t₀ t₁ s₀ s₁ : Fin k → ℝ} (hW : IsWindowing T V κ t₀ t₁) (hW' : IsWindowing T' V κ' s₀ s₁)
    (hout : T.carrier \ proj ⁻¹' V = T'.carrier \ proj ⁻¹' V)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hφ' : ∀ j, ((∀ t, 0 < deriv (φ j) t) ∧ φ j (t₀ j) = s₀ j ∧ φ j (t₁ j) = s₁ j) ∨
      ((∀ t, deriv (φ j) t < 0) ∧ φ j (t₀ j) = s₁ j ∧ φ j (t₁ j) = s₀ j))
    (hl : ∀ j, ∀ᶠ t in 𝓝[≤] t₀ j, T'.comp (κ' j) (φ j t) = T.comp (κ j) t)
    (hr : ∀ j, ∀ᶠ t in 𝓝[≥] t₁ j, T'.comp (κ' j) (φ j t) = T.comp (κ j) t) :
    ∃ T'' : TangleB a c, T''.width = T.width ∧ T''.height = T.height ∧
      T''.carrier = T'.carrier ∧
      (∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), T''.comp (κ j) =ᶠ[𝓝 t] fun s => T'.comp (κ' j) (φ j s)) ∧
      ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, (∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j)) →
        T''.comp κ₀ t = T.comp κ₀ t := by
  classical
  -- the difference of the two curves on the window `j`, and its cut-off
  obtain ⟨D, hD⟩ : ∃ D : Fin k → ℝ → ℝ × ℝ × ℝ,
      D = fun j t => T'.comp (κ' j) (φ j t) - T.comp (κ j) t := ⟨_, rfl⟩
  have hDapp : ∀ j t, D j t = T'.comp (κ' j) (φ j t) - T.comp (κ j) t := fun j t => by rw [hD]
  have hDs : ∀ j, ContDiff ℝ ∞ (D j) := by
    intro j
    have h1 : ContDiff ℝ ∞ fun t => T'.comp (κ' j) (φ j t) := (T'.comp_contDiff (κ' j)).comp (hφ j)
    have h2 : D j = fun t => T'.comp (κ' j) (φ j t) - T.comp (κ j) t := by rw [hD]
    rw [h2]
    exact h1.sub (T.comp_contDiff (κ j))
  have hDl : ∀ j, ∀ᶠ t in 𝓝[≤] t₀ j, D j t = 0 := fun j =>
    (hl j).mono fun t ht => by rw [hDapp, ht, sub_self]
  have hDr : ∀ j, ∀ᶠ t in 𝓝[≥] t₁ j, D j t = 0 := fun j =>
    (hr j).mono fun t ht => by rw [hDapp, ht, sub_self]
  obtain ⟨B, hB⟩ : ∃ B : Fin k → ℝ → ℝ × ℝ × ℝ,
      B = fun j => (Icc (t₀ j) (t₁ j)).indicator (D j) := ⟨_, rfl⟩
  have hBapp : ∀ j, B j = (Icc (t₀ j) (t₁ j)).indicator (D j) := fun j => by rw [hB]
  have hBs : ∀ j, ContDiff ℝ ∞ (B j) := fun j => by
    rw [hBapp]
    exact contDiff_indicator_Icc (hDs j) (hDl j) (hDr j)
  have hBD : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), B j =ᶠ[𝓝 t] D j := fun j t ht => by
    rw [hBapp]
    exact indicator_Icc_eventuallyEq (hDl j) (hDr j) ht
  have hB0 : ∀ j t, t ∉ Icc (t₀ j) (t₁ j) → B j t = 0 := fun j t ht => by
    rw [hBapp]
    exact indicator_of_notMem ht _
  -- the displacement of the components and the sets of parameters where it lives
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ,
      Δ = fun κ₀ t => ∑ j, if κ₀ = κ j then B j t else 0 := ⟨_, rfl⟩
  have hΔapp : ∀ κ₀ t, Δ κ₀ t = ∑ j, if κ₀ = κ j then B j t else 0 := fun κ₀ t => by rw [hΔ]
  obtain ⟨W, hWdef⟩ : ∃ W : Fin a ⊕ Fin c → Set ℝ,
      W = fun κ₀ => ⋃ j, {t | κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j)} := ⟨_, rfl⟩
  have hWmem : ∀ κ₀ t, t ∈ W κ₀ ↔ ∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j) := fun κ₀ t => by
    rw [hWdef]
    exact mem_iUnion
  have hWclosed : ∀ κ₀, IsClosed (W κ₀) := by
    intro κ₀
    rw [hWdef]
    refine isClosed_iUnion_of_finite fun j => ?_
    by_cases hκ : κ₀ = κ j
    · have : {t | κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j)} = Icc (t₀ j) (t₁ j) := by
        ext t
        simp [hκ]
      rw [this]
      exact isClosed_Icc
    · have : {t | κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j)} = ∅ := by
        ext t
        simp [hκ]
      rw [this]
      exact isClosed_empty
  have hW01 : ∀ κ₀, W κ₀ ⊆ Ioo (0 : ℝ) 1 := by
    intro κ₀ t ht
    obtain ⟨j, -, hj⟩ := (hWmem κ₀ t).1 ht
    exact hW.Icc_subset j hj
  have hΔs : ∀ κ₀, ContDiff ℝ ∞ (Δ κ₀) := by
    intro κ₀
    have h2 : Δ κ₀ = fun t => ∑ j, if κ₀ = κ j then B j t else 0 := by rw [hΔ]
    rw [h2]
    refine ContDiff.sum fun j _ => ?_
    by_cases hκ : κ₀ = κ j
    · simp only [if_pos hκ]
      exact hBs j
    · simp only [if_neg hκ]
      exact contDiff_const
  have hΔ0 : ∀ κ₀ t, t ∉ W κ₀ → Δ κ₀ t = 0 := by
    intro κ₀ t ht
    rw [hΔapp]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hκ : κ₀ = κ j
    · rw [if_pos hκ]
      exact hB0 j t fun hj => ht ((hWmem κ₀ t).2 ⟨j, hκ, hj⟩)
    · rw [if_neg hκ]
  -- near a parameter of the window `j` the displacement is the difference of the two curves
  have hΔD : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), Δ (κ j) =ᶠ[𝓝 t] D j := by
    intro j t ht
    have hother : ∀ l, ∀ᶠ s in 𝓝 t, l ≠ j → κ j = κ l → s ∉ Icc (t₀ l) (t₁ l) := by
      intro l
      by_cases hlj : l = j
      · exact Eventually.of_forall fun s h => absurd hlj h
      · by_cases hκ : κ j = κ l
        · have hn : t ∉ Icc (t₀ l) (t₁ l) := fun h =>
            (hW.disjoint j l (Ne.symm hlj) hκ).le_bot ⟨ht, h⟩
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with s hs _ _ using hs
        · exact Eventually.of_forall fun s _ h => absurd h hκ
    filter_upwards [hBD j t ht, eventually_all.2 hother] with s hs1 hs2
    rw [hΔapp, Finset.sum_eq_single j]
    · rw [if_pos rfl, hs1]
    · intro l _ hlj
      by_cases hκ : κ j = κ l
      · rw [if_pos hκ]
        exact hB0 l s (hs2 l hlj hκ)
      · rw [if_neg hκ]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hev : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j),
      (fun s => T.comp (κ j) s + Δ (κ j) s) =ᶠ[𝓝 t] fun s => T'.comp (κ' j) (φ j s) := by
    intro j t ht
    filter_upwards [hΔD j t ht] with s hs
    rw [hs, hDapp]
    abel
  have hpt : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j),
      T.comp (κ j) t + Δ (κ j) t = T'.comp (κ' j) (φ j t) := fun j t ht =>
    (hev j t ht).eq_of_nhds
  -- the changes of parameter
  have hφfacts : ∀ j, Function.Injective (φ j) ∧
      MapsTo (φ j) (Icc (t₀ j) (t₁ j)) (Icc (s₀ j) (s₁ j)) ∧
      SurjOn (φ j) (Icc (t₀ j) (t₁ j)) (Icc (s₀ j) (s₁ j)) := fun j =>
    injective_and_surjOn_of_deriv (hφ j) (hW.lt j).le (hφ' j)
  have hφne : ∀ j t, deriv (φ j) t ≠ 0 := by
    intro j t
    rcases hφ' j with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact (h t).ne'
    · exact (h t).ne
  have hφmem : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), φ j t ∈ Ioo (0 : ℝ) 1 := fun j t ht =>
    hW'.Icc_subset j ((hφfacts j).2.1 ht)
  -- the three hypotheses of the displacement lemma
  have hd : ∀ κ₀, ∀ t ∈ W κ₀, deriv (T.comp κ₀) t + deriv (Δ κ₀) t ≠ 0 := by
    intro κ₀ t ht
    obtain ⟨j, rfl, hj⟩ := (hWmem κ₀ t).1 ht
    have e1 : deriv (T.comp (κ j)) t + deriv (Δ (κ j)) t =
        deriv (fun s => T.comp (κ j) s + Δ (κ j) s) t :=
      (deriv_add ((T.comp_contDiff (κ j)).differentiable (by simp) t)
        ((hΔs (κ j)).differentiable (by simp) t)).symm
    have e2 : deriv (fun s => T'.comp (κ' j) (φ j s)) t =
        deriv (φ j) t • deriv (T'.comp (κ' j)) (φ j t) :=
      deriv.scomp t ((T'.comp_contDiff (κ' j)).differentiable (by simp) (φ j t))
        ((hφ j).differentiable (by simp) t)
    rw [e1, (hev j t hj).deriv_eq, e2]
    exact smul_ne_zero (hφne j t)
      (T'.comp_deriv_ne_zero (κ' j) (Ioo_subset_Icc_self (hφmem j t hj)))
  have hbox : ∀ κ₀, ∀ t ∈ W κ₀, T.comp κ₀ t + Δ κ₀ t ∈ openBox T.width T.height := by
    intro κ₀ t ht
    obtain ⟨j, rfl, hj⟩ := (hWmem κ₀ t).1 ht
    rw [hpt j t hj, hw, hh]
    exact T'.comp_mem_openBox (κ' j) (hφmem j t hj)
  have hinj : ∀ κ₀, ∀ t ∈ W κ₀, ∀ κ₁, ∀ t' ∈ Icc (0 : ℝ) 1,
      T.comp κ₀ t + Δ κ₀ t = T.comp κ₁ t' + Δ κ₁ t' → κ₀ = κ₁ ∧ t = t' := by
    intro κ₀ t ht κ₁ t' ht' h
    obtain ⟨j, rfl, hj⟩ := (hWmem κ₀ t).1 ht
    rw [hpt j t hj] at h
    by_cases htW' : t' ∈ W κ₁
    · obtain ⟨l, rfl, hl'⟩ := (hWmem κ₁ t').1 htW'
      rw [hpt l t' hl'] at h
      obtain ⟨e1, e2⟩ := T'.comp_injective (hφmem j t hj)
        (Ioo_subset_Icc_self (hφmem l t' hl')) h
      have hjl : j = l := by
        by_contra hne
        exact (hW'.disjoint j l hne e1).le_bot
          ⟨(hφfacts j).2.1 hj, e2 ▸ (hφfacts l).2.1 hl'⟩
      subst hjl
      exact ⟨rfl, (hφfacts j).1 e2⟩
    · rw [hΔ0 κ₁ t' htW', add_zero] at h
      have h1 : proj (T'.comp (κ' j) (φ j t)) ∈ V := hW'.proj_mem j ((hφfacts j).2.1 hj)
      have h2 : proj (T.comp κ₁ t') ∉ V :=
        hW.proj_notMem ht' fun l hl hl' => htW' ((hWmem κ₁ t').2 ⟨l, hl, hl'⟩)
      rw [h] at h1
      exact absurd h1 h2
  obtain ⟨T'', hw'', hh'', hT''⟩ := exists_modify T Δ W hWclosed hW01 hΔs hΔ0 hd hbox hinj
  refine ⟨T'', hw'', hh'', ?_, ?_, ?_⟩
  · -- the image
    ext p
    rw [T''.mem_carrier_iff_comp, T'.mem_carrier_iff_comp]
    constructor
    · rintro ⟨κ₀, t, ht, rfl⟩
      rw [hT'' κ₀ t ht]
      by_cases htW : t ∈ W κ₀
      · obtain ⟨j, rfl, hj⟩ := (hWmem κ₀ t).1 htW
        exact ⟨κ' j, φ j t, Ioo_subset_Icc_self (hφmem j t hj), (hpt j t hj).symm⟩
      · rw [hΔ0 κ₀ t htW, add_zero]
        have h1 : T.comp κ₀ t ∈ T.carrier \ proj ⁻¹' V :=
          ⟨T.mem_carrier_iff_comp.2 ⟨κ₀, t, ht, rfl⟩,
            hW.proj_notMem ht fun l hl hl' => htW ((hWmem κ₀ t).2 ⟨l, hl, hl'⟩)⟩
        rw [hout] at h1
        exact T'.mem_carrier_iff_comp.1 h1.1
    · rintro ⟨κ₁, s, hs, rfl⟩
      by_cases hV : proj (T'.comp κ₁ s) ∈ V
      · obtain ⟨j, rfl, hj⟩ := (hW'.mem_iff κ₁ s hs).1 hV
        obtain ⟨t, ht, rfl⟩ := (hφfacts j).2.2 hj
        refine ⟨κ j, t, Ioo_subset_Icc_self (hW.Icc_subset j ht), ?_⟩
        rw [hT'' (κ j) t (Ioo_subset_Icc_self (hW.Icc_subset j ht)), hpt j t ht]
      · have h1 : T'.comp κ₁ s ∈ T'.carrier \ proj ⁻¹' V :=
          ⟨T'.mem_carrier_iff_comp.2 ⟨κ₁, s, hs, rfl⟩, hV⟩
        rw [← hout] at h1
        obtain ⟨κ₀, t, ht, e⟩ := T.mem_carrier_iff_comp.1 h1.1
        have htW : t ∉ W κ₀ := by
          intro htW
          obtain ⟨j, rfl, hj⟩ := (hWmem κ₀ t).1 htW
          exact h1.2 (e ▸ hW.proj_mem j hj)
        exact ⟨κ₀, t, ht, by rw [hT'' κ₀ t ht, hΔ0 κ₀ t htW, add_zero, e]⟩
  · -- on the windows
    intro j t ht
    have h01 := hW.Icc_subset j ht
    filter_upwards [hev j t ht, Icc_mem_nhds h01.1 h01.2] with s hs hs01
    rw [hT'' (κ j) s hs01]
    exact hs
  · -- off the windows
    intro κ₀ t ht hoff
    have htW : t ∉ W κ₀ := fun htW => by
      obtain ⟨j, hj, hj'⟩ := (hWmem κ₀ t).1 htW
      exact hoff j hj hj'
    rw [hT'' κ₀ t ht, hΔ0 κ₀ t htW, add_zero]

end TangleB
