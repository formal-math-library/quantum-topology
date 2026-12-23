/-
Connected sublevel sets and levels of functions without local minima.
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Connected sublevel sets and levels

On a compact space the sublevel sets of a function without local minima off a connected set
are connected, and a level is connected when the thin slabs about it are.

## Main results

* `isPreconnected_sublevel_of_forall_not_isLocalMin`: sublevel sets.
* `isPreconnected_lt_of_forall_not_isLocalMin`: strict ones.
* `isPreconnected_level_of_forall_slab`: levels.
-/

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {F : X → ℝ} {c : ℝ} {K : Set X}

/-- **Connected sublevel sets**: if the set `K` below the level is connected and no point off it
below the level is a local minimum, the sublevel set is connected. -/
theorem isPreconnected_sublevel_of_forall_not_isLocalMin (hF : Continuous F) (hK : IsPreconnected K)
    (hKc : ∀ x ∈ K, F x ≤ c) (hmin : ∀ x ∉ K, F x ≤ c → ¬ IsLocalMin F x) :
    IsPreconnected {x | F x ≤ c} := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hsub hSA hSB
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : ∀ x, F x ≤ c → x ∈ A → x ∈ B → False := fun x h₁ h₂ h₃ =>
    eq_empty_iff_forall_notMem.1 hne x ⟨h₁, h₂, h₃⟩
  have key : ∀ A B : Set X, IsClosed A → IsClosed B → {x | F x ≤ c} ⊆ A ∪ B →
      ({x | F x ≤ c} ∩ B).Nonempty → (∀ x, F x ≤ c → x ∈ A → x ∈ B → False) → ¬ K ⊆ A := by
    intro A B hA hB hsub hSB hdis hKA
    obtain ⟨w, ⟨hw, hwB⟩, hwmin⟩ :=
      ((isClosed_le hF continuous_const).inter hB).isCompact.exists_isMinOn hSB hF.continuousOn
    have hwA : w ∉ A := fun h => hdis w hw h hwB
    refine hmin w (fun h => hwA (hKA h)) hw ?_
    filter_upwards [hA.isOpen_compl.mem_nhds hwA] with y hy
    by_cases hyc : F y ≤ c
    · exact hwmin ⟨hyc, (hsub hyc).resolve_left hy⟩
    · exact hw.trans (le_of_lt (not_le.1 hyc))
  by_cases hKA : K ⊆ A
  · exact key A B hA hB hsub hSB hdis hKA
  · refine key B A hB hA (union_comm A B ▸ hsub) hSA (fun x h₁ h₂ h₃ => hdis x h₁ h₃ h₂)
      fun x hx => ?_
    by_contra hxB
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hKA
    obtain ⟨z, hz, hzA, hzB⟩ := isPreconnected_closed_iff.1 hK A B hA hB
      (fun z hz => hsub (hKc z hz)) ⟨x, hx, (hsub (hKc x hx)).resolve_right hxB⟩
      ⟨y, hy, (hsub (hKc y hy)).resolve_left hyA⟩
    exact hdis z (hKc z hz) hzA hzB

/-- **Connected strict sublevel sets.** -/
theorem isPreconnected_lt_of_forall_not_isLocalMin (hF : Continuous F) (hK : IsPreconnected K)
    (hKne : K.Nonempty) (hKc : ∀ x ∈ K, F x < c)
    (hKclosed : IsCompact K) (hmin : ∀ x ∉ K, F x < c → ¬ IsLocalMin F x) :
    IsPreconnected {x | F x < c} := by
  obtain ⟨k, hk, hkmax⟩ := hKclosed.exists_isMaxOn hKne hF.continuousOn
  have e : {x | F x < c} = ⋃ r ∈ Ico (F k) c, {x | F x ≤ r} := by
    ext x
    simp only [mem_iUnion, mem_Ico, mem_ofPred_eq, exists_prop]
    exact ⟨fun hx => ⟨max (F x) (F k), ⟨le_max_right _ _, max_lt hx (hKc k hk)⟩, le_max_left _ _⟩,
      fun ⟨r, hr, hx⟩ => hx.trans_lt hr.2⟩
  rw [e, ← sUnion_image]
  refine isPreconnected_sUnion k _ (forall_mem_image.2 fun r hr => hr.1)
    (forall_mem_image.2 fun r hr => ?_)
  exact isPreconnected_sublevel_of_forall_not_isLocalMin hF hK
    (fun x hx => (hkmax hx).trans hr.1) fun x hx hxr => hmin x hx (hxr.trans_lt hr.2)

/-- **Connected levels**: a level is connected if the thin slabs about it are. -/
theorem isPreconnected_level_of_forall_slab [T2Space X] (hF : Continuous F) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (h : ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected ({x | F x < c + ε} ∩ {x | c - ε < F x})) :
    IsPreconnected {x | F x = c} := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hsub hSA hSB
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hL : IsClosed {x | F x = c} := isClosed_eq hF continuous_const
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation (hL.inter hA) (hL.inter hB)
    (disjoint_left.2 fun x hx hx' => eq_empty_iff_forall_notMem.1 hne x ⟨hx.1, hx.2, hx'.2⟩)
  obtain ⟨ε, hε, hεε₀, hεUV⟩ : ∃ ε, 0 < ε ∧ ε < ε₀ ∧
      ∀ x, F x < c + ε → c - ε < F x → x ∈ U ∪ V := by
    have hT : IsCompact (U ∪ V)ᶜ := (hU.union hV).isClosed_compl.isCompact
    rcases eq_empty_or_nonempty (U ∪ V)ᶜ with hT0 | hT0
    · exact ⟨ε₀ / 2, half_pos hε₀, half_lt_self hε₀, fun x _ _ =>
        not_not.1 fun hx => (eq_empty_iff_forall_notMem.1 hT0 x) hx⟩
    obtain ⟨t, ht, htmin⟩ := hT.exists_isMinOn hT0
      (continuous_abs.comp (hF.sub continuous_const)).continuousOn
    have hpos : 0 < |F t - c| := abs_pos.2 fun h0 => ht <| by
      rcases hsub (sub_eq_zero.1 h0) with hx | hx
      exacts [Or.inl (hAU ⟨sub_eq_zero.1 h0, hx⟩), Or.inr (hBV ⟨sub_eq_zero.1 h0, hx⟩)]
    refine ⟨min (ε₀ / 2) |F t - c|, lt_min (half_pos hε₀) hpos,
      (min_le_left _ _).trans_lt (half_lt_self hε₀), fun x h₁ h₂ => not_not.1 fun hx => ?_⟩
    have hle : |F t - c| ≤ |F x - c| := htmin hx
    have hlt : |F x - c| < |F t - c| := abs_sub_lt_iff.2
      ⟨by linarith [min_le_right (ε₀ / 2) |F t - c|], by linarith [min_le_right (ε₀ / 2) |F t - c|]⟩
    linarith
  obtain ⟨a, haL, haA⟩ := hSA
  obtain ⟨b, hbL, hbB⟩ := hSB
  have hmem : ∀ {x}, F x = c → x ∈ {x | F x < c + ε} ∩ {x | c - ε < F x} := fun {x} hx =>
    ⟨show F x < c + ε by linarith, show c - ε < F x by linarith⟩
  obtain ⟨z, -, hzU, hzV⟩ := h ε hε hεε₀ U V hU hV (fun x hx => hεUV x hx.1 hx.2)
    ⟨a, hmem haL, hAU ⟨haL, haA⟩⟩ ⟨b, hmem hbL, hBV ⟨hbL, hbB⟩⟩
  exact disjoint_left.1 hUV hzU hzV
