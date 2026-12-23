/-
Cutting levels of a generic diagram over a surface, by compactness.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Transport

/-!
# Levels of generic diagrams

Let a finite family of curves and squares in `M × ℝ` depend continuously on a parameter. Where
the height of each curve has only finitely many critical points and each square is a point, every
level meets the family in a finite set, which lies in a member of a fine family of open subsets of
`M`. By compactness the heights in `[0, 1]` then have, at all nearby parameters, a finite set of
regular cutting levels such that the part of the family between two consecutive ones lies over a
member of the fine family.

## Main results

* `RibbonGraphB.eventually_exists_levels`: the cutting levels exist near a set of such parameters.
* `RibbonGraphB.finite_level_of_finite_critical`: the finiteness of the level sets.
-/

open Set TopologicalSpace Function
open scoped Topology

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] {Λ : Type*} [TopologicalSpace Λ]

/-- A continuous function on an interval with finitely many critical points takes each value
finitely often. -/
theorem finite_level_of_finite_critical {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hcrit : {s ∈ Icc a b | deriv g s = 0}.Finite) (h : ℝ) :
    {s ∈ Icc a b | g s = h}.Finite := by
  classical
  let F : ℝ → ℕ := fun s => (hcrit.toFinset.filter fun c => c < s).card
  have hmono : StrictMonoOn F {s ∈ Icc a b | g s = h} := by
    intro s hs s' hs' hlt
    obtain ⟨c, hc, hc0⟩ :=
      exists_deriv_eq_zero hlt hg.continuousOn (hs.2.trans hs'.2.symm)
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨c, ?_, ?_⟩)
    · exact Finset.monotone_filter_right _ fun _ _ hx => lt_trans hx hlt
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨⟨hs.1.1.trans hc.1.le, hc.2.le.trans hs'.1.2⟩, hc0⟩, hc.2⟩
    · simp only [Finset.mem_filter, not_and, not_lt]
      exact fun _ => hc.1.le
  refine Set.Finite.of_finite_image ((Set.finite_Iic hcrit.toFinset.card).subset ?_) hmono.injOn
  rintro _ ⟨s, -, rfl⟩
  exact Finset.card_filter_le _ _

/-- If an open set contains the points of a compact piece of a family at a height, then it
contains, at nearby parameters, those at nearby heights. -/
theorem eventually_mem_of_height {Y : Type*} [TopologicalSpace Y] {f : Λ → Y → M × ℝ}
    (hf : Continuous (uncurry f)) {K : Set Y} (hK : IsCompact K) {W : Set M} (hW : IsOpen W)
    {l₀ : Λ} {h₀ : ℝ} (hl : ∀ y ∈ K, (f l₀ y).2 = h₀ → (f l₀ y).1 ∈ W) :
    ∀ᶠ z in 𝓝 (l₀, h₀, h₀), ∀ y ∈ K,
      (f z.1 y).2 ∈ Icc z.2.1 z.2.2 → (f z.1 y).1 ∈ W := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have hc : Continuous fun w : (Λ × ℝ × ℝ) × Y => f w.1.1 w.2 :=
    hf.comp (continuous_fst.fst.prodMk continuous_snd)
  rcases lt_trichotomy (f l₀ y).2 h₀ with he | he | he
  · filter_upwards [(isOpen_lt hc.snd continuous_fst.snd.fst).mem_nhds
      (show ((l₀, h₀, h₀), y) ∈ {w : (Λ × ℝ × ℝ) × Y | (f w.1.1 w.2).2 < w.1.2.1} from he)]
      with w hw h
    exact absurd h.1 (not_le.2 hw)
  · filter_upwards [(hW.preimage hc.fst).mem_nhds
      (show ((l₀, h₀, h₀), y) ∈ (fun w : (Λ × ℝ × ℝ) × Y => (f w.1.1 w.2).1) ⁻¹' W from
        hl y hy he)] with w hw _
    exact hw
  · filter_upwards [(isOpen_lt continuous_fst.snd.snd hc.snd).mem_nhds
      (show ((l₀, h₀, h₀), y) ∈ {w : (Λ × ℝ × ℝ) × Y | w.1.2.2 < (f w.1.1 w.2).2} from he)]
      with w hw h
    exact absurd h.2 (not_le.2 hw)

/-- Where squares are points, each nonempty open interval contains, at all nearby parameters with
finitely many critical points, a height that misses the squares and the critical values. -/
theorem eventually_exists_regular {R K : Type*} [Finite R] [Finite K]
    {γ : R → Λ → ℝ → M × ℝ} {κ : K → Λ → ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, Continuous (uncurry (κ c))) {l₀ : Λ}
    (hpt : ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c l₀ q = κ c l₀ q')
    {x y : ℝ} (hxy : x < y) :
    ∀ᶠ l in 𝓝 l₀, (∀ r, {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (γ r l y).2) s = 0}.Finite) →
      ∃ p ∈ Ioo x y, (∀ c, ∀ q ∈ unitSquare, (κ c l q).2 ≠ p) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 = p → deriv (fun y => (γ r l y).2) s ≠ 0 := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hfin : (range fun c => (κ c l₀ (0, 0)).2).Finite := finite_range _
  have hne : (Ioo x y \ range fun c => (κ c l₀ (0, 0)).2).Nonempty :=
    ((Ioo_infinite hxy).sdiff hfin).nonempty
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hfin.isClosed) p hp
  have hsub : Icc (p - ρ / 2) (p + ρ / 2) ⊆ Ioo x y \ range fun c => (κ c l₀ (0, 0)).2 := by
    intro z hz
    refine hball (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hsq : ∀ c, ∀ᶠ l in 𝓝 l₀, ∀ q ∈ unitSquare,
      (κ c l q).2 ∉ Icc (p - ρ / 2) (p + ρ / 2) := fun c => by
    refine (show IsCompact unitSquare from
      isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    refine ((isClosed_Icc.preimage (hκ c).snd).isOpen_compl).mem_nhds fun hmem => ?_
    have hmem' : (κ c l₀ q).2 ∈ Icc (p - ρ / 2) (p + ρ / 2) := hmem
    rw [hpt c q hq (0, 0) h00] at hmem'
    exact (hsub hmem').2 ⟨c, rfl⟩
  filter_upwards [Filter.eventually_all.2 hsq] with l hl hcrit
  let V : Set ℝ := ⋃ r, (fun s => (γ r l s).2) ''
    {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (γ r l y).2) s = 0}
  have hV : V.Finite := finite_iUnion fun r => (hcrit r).image _
  obtain ⟨z, hz, hzV⟩ :=
    ((Icc_infinite (show p - ρ / 2 < p + ρ / 2 by linarith)).sdiff hV).nonempty
  refine ⟨z, (hsub hz).1, fun c q hq he => hl c q hq (he ▸ hz), fun r s hs he hd => hzV ?_⟩
  exact mem_iUnion.2 ⟨r, s, ⟨hs, hd⟩, he⟩

/-- The parts between nearby levels lie over members of a fine family, uniformly near a parameter
at which the levels meet the family in finite sets. -/
theorem exists_window {U : Opens M} {P : Opens M → Prop} (hP : IsFineBasisOn U P) {R K : Type*}
    [Finite R] [Finite K] {γ : R → Λ → ℝ → M × ℝ} {κ : K → Λ → ℝ × ℝ → M × ℝ}
    (hγ : ∀ r, Continuous (uncurry (γ r))) (hκ : ∀ c, Continuous (uncurry (κ c))) {l₀ : Λ}
    (hcrit : ∀ r, {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (γ r l₀ y).2) s = 0}.Finite)
    (hpt : ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c l₀ q = κ c l₀ q')
    (hUγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l₀ s).1 ∈ U)
    (hUκ : ∀ c, ∀ q ∈ unitSquare, (κ c l₀ q).1 ∈ U)
    {ι : Type*} [Finite ι] (a b : ι → ℝ) (O : ι → Opens M)
    (hOγ : ∀ i r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l₀ s).2 ∈ Icc (a i) (b i) → (γ r l₀ s).1 ∈ O i)
    (hOκ : ∀ i c, ∀ q ∈ unitSquare, (κ c l₀ q).2 ∈ Icc (a i) (b i) → (κ c l₀ q).1 ∈ O i) :
    ∃ η > (0 : ℝ), ∀ᶠ l in 𝓝 l₀, ∀ h ∈ Icc (0 : ℝ) 1, ∀ h', h ≤ h' → h' - h < η →
      ∃ W : Opens M, P W ∧ W ≤ U ∧
        (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 ∈ Icc h h' → (γ r l s).1 ∈ W) ∧
        (∀ c, ∀ q ∈ unitSquare, (κ c l q).2 ∈ Icc h h' → (κ c l q).1 ∈ W) ∧
        ∀ i, Icc h h' ⊆ Icc (a i) (b i) → W ≤ O i := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  let Q : Λ × ℝ × ℝ → Prop := fun z => z.2.1 ≤ z.2.2 → ∃ W : Opens M, P W ∧ W ≤ U ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r z.1 s).2 ∈ Icc z.2.1 z.2.2 → (γ r z.1 s).1 ∈ W) ∧
    (∀ c, ∀ q ∈ unitSquare, (κ c z.1 q).2 ∈ Icc z.2.1 z.2.2 → (κ c z.1 q).1 ∈ W) ∧
    ∀ i, Icc z.2.1 z.2.2 ⊆ Icc (a i) (b i) → W ≤ O i
  have hdiag : ∀ h₀ : ℝ, ∀ᶠ z in 𝓝 (l₀, h₀, h₀), Q z := by
    intro h₀
    let O' : Opens M := ⟨↑U ∩ ⋂ (i) (_ : h₀ ∈ Icc (a i) (b i)), ↑(O i),
      U.isOpen.inter (isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun _ => (O i).isOpen)⟩
    let S : Set M :=
      (⋃ r, (fun s => (γ r l₀ s).1) '' {s ∈ Icc (0 : ℝ) 1 | (γ r l₀ s).2 = h₀}) ∪
        ⋃ c, (fun q => (κ c l₀ q).1) '' {q ∈ unitSquare | (κ c l₀ q).2 = h₀}
    have hS : S.Finite := by
      refine (finite_iUnion fun r => ?_).union (finite_iUnion fun c => ?_)
      · refine (finite_level_of_finite_critical ?_ (hcrit r) h₀).image _
        exact ((hγ r).comp (continuous_const.prodMk continuous_id)).snd
      · refine (finite_singleton (κ c l₀ (0, 0)).1).subset ?_
        rintro _ ⟨q, hq, rfl⟩
        exact congrArg Prod.fst (hpt c q hq.1 (0, 0) h00)
    have hSO : S ⊆ O' := by
      rintro m (hm | hm) <;> obtain ⟨j, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 hm
      · exact ⟨hUγ j w hw, mem_iInter₂.2 fun i hi => hOγ i j w hw (hw'.symm ▸ hi)⟩
      · exact ⟨hUκ j w hw, mem_iInter₂.2 fun i hi => hOκ i j w hw (hw'.symm ▸ hi)⟩
    obtain ⟨W, hPW, hWO, hSW⟩ := hP.exists_mem O' (fun m hm => hm.1) S hS hSO
    have hev₁ : ∀ᶠ z in 𝓝 (l₀, h₀, h₀), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        (γ r z.1 s).2 ∈ Icc z.2.1 z.2.2 → (γ r z.1 s).1 ∈ W :=
      Filter.eventually_all.2 fun r => eventually_mem_of_height (hγ r) isCompact_Icc W.isOpen
        fun s hs he => hSW (Or.inl (mem_iUnion.2 ⟨r, s, ⟨hs, he⟩, rfl⟩))
    have hev₂ : ∀ᶠ z in 𝓝 (l₀, h₀, h₀), ∀ c, ∀ q ∈ unitSquare,
        (κ c z.1 q).2 ∈ Icc z.2.1 z.2.2 → (κ c z.1 q).1 ∈ W :=
      Filter.eventually_all.2 fun c => eventually_mem_of_height (hκ c)
        (isCompact_Icc.prod isCompact_Icc) W.isOpen
        fun q hq he => hSW (Or.inr (mem_iUnion.2 ⟨c, q, ⟨hq, he⟩, rfl⟩))
    have hev₃ : ∀ᶠ z in 𝓝 (l₀, h₀, h₀), ∀ i,
        z.2.1 ∈ Icc (a i) (b i) → h₀ ∈ Icc (a i) (b i) := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : h₀ ∈ Icc (a i) (b i)
      · exact .of_forall fun _ _ => hi
      · filter_upwards [(isClosed_Icc.preimage continuous_snd.fst).isOpen_compl.mem_nhds
          (show (l₀, h₀, h₀) ∈ ((fun z : Λ × ℝ × ℝ => z.2.1) ⁻¹' Icc (a i) (b i))ᶜ from hi)]
          with z hz hmem
        exact absurd hmem hz
    filter_upwards [hev₁, hev₂, hev₃] with z h₁ h₂ h₃ hle
    refine ⟨W, hPW, hWO.trans fun m hm => hm.1, h₁, h₂, fun i hi => hWO.trans fun m hm => ?_⟩
    exact mem_iInter₂.1 hm.2 i (h₃ i (hi (left_mem_Icc.2 hle)))
  have hdiagK : IsCompact ((fun h : ℝ => (h, h)) '' Icc 0 1) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_id)
  obtain ⟨u, v, hu, hv, hl₀, hDv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := l₀)) hdiagK (isOpen_interior (s := {z | Q z})) (by
      rintro ⟨l, hh⟩ ⟨rfl, h, -, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hdiag h))
  obtain ⟨η, hη, hthick⟩ := hdiagK.exists_thickening_subset_open hv hDv
  refine ⟨η, hη, Filter.mem_of_superset (hu.mem_nhds (hl₀ rfl)) fun l hl h hh h' hle hlt => ?_⟩
  have hv' : (h, h') ∈ v := by
    refine hthick (Metric.mem_thickening_iff.2 ⟨(h, h), ⟨h, hh, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hη, ?_⟩
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
  exact interior_subset (s := {z | Q z}) (huv (mk_mem_prod hl hv')) hle

/-- **Cutting levels**: near a set of parameters at which the height of each curve has finitely
many critical points and the squares are points, each parameter with finitely many critical
points at which `0`, `1` and the levels of `L₀` are regular has a finite set of regular levels,
containing those, such that the part between consecutive ones lies over a member of the fine
family, inside the prescribed open sets. -/
theorem eventually_exists_levels {U : Opens M} {P : Opens M → Prop} (hP : IsFineBasisOn U P)
    {R K : Type*} [Finite R] [Finite K]
    {γ : R → Λ → ℝ → M × ℝ} {κ : K → Λ → ℝ × ℝ → M × ℝ}
    (hγ : ∀ r, Continuous (uncurry (γ r))) (hκ : ∀ c, Continuous (uncurry (κ c)))
    {Λ₀ : Set Λ}
    (hcrit : ∀ l ∈ Λ₀, ∀ r, {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (γ r l y).2) s = 0}.Finite)
    (hpt : ∀ l ∈ Λ₀, ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c l q = κ c l q')
    (hUγ : ∀ l ∈ Λ₀, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).1 ∈ U)
    (hUκ : ∀ l ∈ Λ₀, ∀ c, ∀ q ∈ unitSquare, (κ c l q).1 ∈ U)
    {ι : Type*} [Finite ι] (a b : ι → ℝ) (O : ι → Opens M)
    (hOγ : ∀ l ∈ Λ₀, ∀ i r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 ∈ Icc (a i) (b i) →
      (γ r l s).1 ∈ O i)
    (hOκ : ∀ l ∈ Λ₀, ∀ i c, ∀ q ∈ unitSquare, (κ c l q).2 ∈ Icc (a i) (b i) →
      (κ c l q).1 ∈ O i)
    (L₀ : Finset ℝ) (hL₀ : ↑L₀ ⊆ Icc (0 : ℝ) 1) :
    ∀ᶠ l in 𝓝ˢ Λ₀,
      (∀ r, {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (γ r l y).2) s = 0}.Finite) →
      (∀ h ∈ insert 0 (insert 1 L₀), (∀ c, ∀ q ∈ unitSquare, (κ c l q).2 ≠ h) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 = h → deriv (fun y => (γ r l y).2) s ≠ 0) →
      ∃ L : Finset ℝ, ↑L ⊆ Icc (0 : ℝ) 1 ∧ insert 0 (insert 1 L₀) ⊆ L ∧
        (∀ h ∈ L, (∀ c, ∀ q ∈ unitSquare, (κ c l q).2 ≠ h) ∧
          ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 = h → deriv (fun y => (γ r l y).2) s ≠ 0) ∧
        ∀ h ∈ L, ∀ h' ∈ L, h < h' → (∀ x ∈ L, x ∉ Ioo h h') →
          ∃ W : Opens M, P W ∧ W ≤ U ∧
            (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r l s).2 ∈ Icc h h' → (γ r l s).1 ∈ W) ∧
            (∀ c, ∀ q ∈ unitSquare, (κ c l q).2 ∈ Icc h h' → (κ c l q).1 ∈ W) ∧
            ∀ i, Icc h h' ⊆ Icc (a i) (b i) → W ≤ O i := by
  rw [eventually_nhdsSet_iff_forall]
  intro l₀ hl₀
  obtain ⟨η, hη, hwin⟩ := exists_window hP hγ hκ (hcrit l₀ hl₀) (hpt l₀ hl₀) (hUγ l₀ hl₀)
    (hUκ l₀ hl₀) a b O (hOγ l₀ hl₀) (hOκ l₀ hl₀)
  set d : ℝ := η / 2 with hd_def
  have hd : 0 < d := by positivity
  have hpick : ∀ j : Fin (⌈d⁻¹⌉₊ + 1), _ := fun j =>
    eventually_exists_regular (γ := γ) hκ (hpt l₀ hl₀)
      (show ((j : ℕ) : ℝ) * d < ((j : ℕ) + 1) * d by linarith)
  filter_upwards [hwin, Filter.eventually_all.2 hpick] with l hwl hpl hcl hbase
  choose p hp hpc hpr using fun j => hpl j hcl
  classical
  refine ⟨insert 0 (insert 1 L₀) ∪ (Finset.univ.image p).filter (· ∈ Icc (0 : ℝ) 1),
    ?_, Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_filter] at hx
    rcases hx with (rfl | rfl | hx) | hx
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, hL₀ hx, hx.2]
  · intro h hh
    rcases Finset.mem_union.1 hh with hh | hh
    · exact hbase h hh
    · obtain ⟨⟨j, -, rfl⟩, -⟩ := (Finset.mem_filter.trans (and_congr_left'
        Finset.mem_image)).1 hh
      exact ⟨hpc j, hpr j⟩
  intro h hh h' hh' hlt hgap
  have hI : ∀ x ∈ insert 0 (insert 1 L₀) ∪
      (Finset.univ.image p).filter (· ∈ Icc (0 : ℝ) 1), x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with (rfl | rfl | hx) | hx
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, hL₀ hx, hx.2]
  refine hwl h (hI h hh) h' hlt.le (not_le.1 fun hge => ?_)
  have h0 : 0 ≤ h / d := div_nonneg (hI h hh).1 hd.le
  have hj₁ : h ≤ (⌈h / d⌉₊ : ℝ) * d := (div_le_iff₀ hd).1 (Nat.le_ceil _)
  have hj₂ : ((⌈h / d⌉₊ : ℝ) + 1) * d ≤ h' := by
    have h₁ := (Nat.ceil_lt_add_one h0).le
    have h₂ : ((⌈h / d⌉₊ : ℝ) + 1) * d ≤ (h / d + 1 + 1) * d := by
      gcongr
    have h₃ : (h / d + 1 + 1) * d = h + η := by
      rw [add_mul, add_mul, div_mul_cancel₀ h hd.ne', hd_def]; ring
    linarith
  have hjN : ⌈h / d⌉₊ < ⌈d⁻¹⌉₊ + 1 := by
    refine Nat.lt_succ_of_le (Nat.ceil_le_ceil ?_)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 hd).le (hI h hh).2
  have hpj := hp ⟨_, hjN⟩
  have hpI : p ⟨_, hjN⟩ ∈ Ioo h h' := ⟨hj₁.trans_lt hpj.1, hpj.2.trans_le hj₂⟩
  refine hgap _ (Finset.mem_union_right _ (Finset.mem_filter.2
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩)) hpI
  · exact (hI h hh).1.trans hpI.1.le
  · exact hpI.2.le.trans (hI h' hh').2

end RibbonGraphB

end
