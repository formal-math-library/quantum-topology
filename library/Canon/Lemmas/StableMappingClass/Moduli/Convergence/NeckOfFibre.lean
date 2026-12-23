/-
The discs over a node that stays a node.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Over a node that stays a node

A map `π` of a stable curve is one to one over two punctured discs with a common centre `P`, and
its fibre over `P` is a node.  Then the part over the two closed discs is a neck: two discs
meeting in the node.

## Main results

* `StableMappingClass.Moduli.DiscPair`: the hypotheses on the map.
* `StableMappingClass.Moduli.DiscPair.isNeck_preimage_node`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

/-- The open punctured unit disc. -/
def puncturedDisc : Set ℂ :=
  ball 0 1 \ {0}

variable {g n : ℕ} {D : StableNodalCurve g n} {G : Type*} [TopologicalSpace G]

/-- The hypotheses on the map over the two discs: `τ b` parametrises the disc `b` of the nodal
curve, `ψ b` lifts it off the centre. -/
structure DiscPair (π : C(D.carrier, G)) (τ : Bool → ℂ → G) (ψ : Bool → ℂ → D.carrier) (P : G) :
    Prop where
  continuousOn_τ : ∀ b, ContinuousOn (τ b) (closedBall 0 1)
  map_zero : ∀ b, τ b 0 = P
  inj : ∀ b b' v w, v ∈ closedBall (0 : ℂ) 1 → w ∈ closedBall (0 : ℂ) 1 → v ≠ 0 →
    τ b v = τ b' w → b = b' ∧ v = w
  isOpen : IsOpen (τ false '' ball 0 1 ∪ τ true '' ball 0 1)
  continuousOn_ψ : ∀ b, ContinuousOn (ψ b) (closedBall 0 1 \ {0})
  lift : ∀ b, ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, ∀ y, π y = τ b v ↔ y = ψ b v
  notMem_special : ∀ b, ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, ψ b v ∉ D.branchSet ∪ range D.mark

namespace DiscPair

variable {π : C(D.carrier, G)} {τ : Bool → ℂ → G} {ψ : Bool → ℂ → D.carrier} {P : G}

/-- A punctured disc lies over the punctured disc it lifts. -/
theorem map_ψ (h : DiscPair π τ ψ P) {b : Bool} {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1 \ {0}) :
    π (ψ b v) = τ b v :=
  (h.lift b v hv _).2 rfl

/-- Off the centre the discs miss the centre. -/
theorem ne_centre (h : DiscPair π τ ψ P) {b : Bool} {v : ℂ}
    (hv : v ∈ closedBall (0 : ℂ) 1 \ {0}) : τ b v ≠ P := fun he =>
  hv.2 (h.inj b b v 0 hv.1 (mem_closedBall_self zero_le_one) hv.2
    (he.trans (h.map_zero b).symm)).2

/-- The two lifts are injective and disjoint. -/
theorem eq_of_ψ_eq (h : DiscPair π τ ψ P) {b b' : Bool} {v w : ℂ}
    (hv : v ∈ closedBall (0 : ℂ) 1 \ {0}) (hw : w ∈ closedBall (0 : ℂ) 1 \ {0})
    (he : ψ b v = ψ b' w) : b = b' ∧ v = w :=
  h.inj b b' v w hv.1 hw.1 hv.2 (by rw [← h.map_ψ hv, ← h.map_ψ hw, he])

/-- A lift avoids the fibre over the centre. -/
theorem notMem_fibre (h : DiscPair π τ ψ P) {b : Bool} {v : ℂ}
    (hv : v ∈ closedBall (0 : ℂ) 1 \ {0}) : π (ψ b v) ≠ P :=
  h.map_ψ hv ▸ h.ne_centre hv

/-- A punctured open disc is inside the punctured closed one. -/
theorem puncturedDisc_subset : puncturedDisc ⊆ closedBall 0 1 \ {0} :=
  sdiff_subset_sdiff_left ball_subset_closedBall

/-- What lies over two discs about the centre. -/
theorem preimage_eq (h : DiscPair π τ ψ P) {S : Set ℂ} (hS : S ⊆ closedBall 0 1) (h0 : 0 ∈ S) :
    π ⁻¹' (τ false '' S ∪ τ true '' S) =
      π ⁻¹' {P} ∪ (ψ false '' (S \ {0}) ∪ ψ true '' (S \ {0})) := by
  have key : ∀ b y, π y ∈ τ b '' S → π y = P ∨ y ∈ ψ b '' (S \ {0}) := by
    rintro b y ⟨v, hv, he⟩
    by_cases hv0 : v = 0
    · exact .inl (by rw [← he, hv0, h.map_zero])
    · exact .inr ⟨v, ⟨hv, hv0⟩, ((h.lift b v ⟨hS hv, hv0⟩ y).1 he.symm).symm⟩
  ext y
  refine ⟨fun hy => hy.elim (fun hy => (key false y hy).imp id .inl)
    (fun hy => (key true y hy).imp id .inr), ?_⟩
  rintro (hy | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact .inl ⟨0, h0, (h.map_zero false).trans hy.symm⟩
  · exact .inl ⟨v, hv.1, (h.map_ψ ⟨hS hv.1, hv.2⟩).symm⟩
  · exact .inr ⟨v, hv.1, (h.map_ψ ⟨hS hv.1, hv.2⟩).symm⟩

variable [T2Space G]

/-- The lift of a punctured open disc is open. -/
theorem isOpen_image (h : DiscPair π τ ψ P) (b : Bool) : IsOpen (ψ b '' puncturedDisc) := by
  have heq : ψ b '' puncturedDisc = π ⁻¹' (τ false '' ball 0 1 ∪ τ true '' ball 0 1) ∩
      π ⁻¹' (τ (!b) '' closedBall 0 1)ᶜ := by
    rw [h.preimage_eq ball_subset_closedBall (mem_ball_self one_pos)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, fun ⟨w, hw, he⟩ => ?_⟩
      · cases b
        exacts [.inr (.inl ⟨v, hv, rfl⟩), .inr (.inr ⟨v, hv, rfl⟩)]
      · have hv' := puncturedDisc_subset hv
        exact Bool.not_ne_self b (h.inj b (!b) v w hv'.1 hw hv'.2
          ((h.map_ψ hv').symm.trans he.symm)).1.symm
    · rintro y ⟨hy, hny⟩
      obtain hy | hy | hy := hy
      · exact absurd ⟨0, mem_closedBall_self zero_le_one, (h.map_zero _).trans hy.symm⟩ hny
      all_goals
        obtain ⟨v, hv, rfl⟩ := hy
        cases b
      any_goals exact ⟨v, hv, rfl⟩
      all_goals
        exact absurd ⟨v, (puncturedDisc_subset hv).1, (h.map_ψ (puncturedDisc_subset hv)).symm⟩ hny
  rw [heq]
  exact (h.isOpen.preimage π.continuous).inter
    ((((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_τ _)).isClosed
      ).isOpen_compl.preimage π.continuous)

/-- A preconnected set over the punctured discs is over one of them. -/
theorem exists_side (h : DiscPair π τ ψ P) {V : Set D.carrier} (hV : IsPreconnected V)
    (hsub : V ⊆ π ⁻¹' (τ false '' ball 0 1 ∪ τ true '' ball 0 1)) (hP : ∀ y ∈ V, π y ≠ P) :
    ∃ b, V ⊆ ψ b '' puncturedDisc := by
  rw [h.preimage_eq ball_subset_closedBall (mem_ball_self one_pos)] at hsub
  refine ((hV.subset_or_subset (h.isOpen_image false) (h.isOpen_image true) ?_ fun y hy =>
    (hsub hy).resolve_left (hP y hy))).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
  exact Bool.false_ne_true
    (h.eq_of_ψ_eq (puncturedDisc_subset hw) (puncturedDisc_subset hv) he).1.symm

/-- The lift of each punctured disc accumulates at the fibre over the centre. -/
theorem exists_mem_closure (h : DiscPair π τ ψ P) (b : Bool) :
    ∃ y, π y = P ∧ y ∈ closure (ψ b '' puncturedDisc) := by
  have := D.compactSpace
  obtain ⟨y, hy, he⟩ : P ∈ π '' closure (ψ b '' puncturedDisc) := by
    refine (isClosed_closure.isCompact.image π.continuous).isClosed.closure_subset_iff.2
      (image_mono subset_closure) ?_
    rw [← image_comp, image_congr (f := π ∘ ψ b) (g := τ b) fun v hv =>
      h.map_ψ (puncturedDisc_subset hv)]
    have h0 : (0 : ℂ) ∈ closure puncturedDisc := by
      rw [puncturedDisc, sdiff_eq, mem_closure_iff_nhdsWithin_neBot,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos))]
      infer_instance
    have h1 := (((h.continuousOn_τ b).continuousWithinAt
      (mem_closedBall_self zero_le_one)).mono fun v hv =>
        ball_subset_closedBall hv.1 : ContinuousWithinAt (τ b) puncturedDisc 0).mem_closure_image h0
    rwa [h.map_zero] at h1
  exact ⟨y, he, hy⟩

/-- **Over a node there are two discs meeting in it.** -/
theorem isNeck_preimage_node (h : DiscPair π τ ψ P) {p q : D.carrier}
    (hpq : s(p, q) ∈ D.nodePairs) (hfib : π ⁻¹' {P} = {p, q}) :
    IsNeck D (ψ false '' sphere 0 1) (ψ true '' sphere 0 1)
      (π ⁻¹' (τ false '' closedBall 0 1 ∪ τ true '' closedBall 0 1)) := by
  classical
  have := D.compactSpace
  have hp : p ∈ D.branchSet := mem_branchSet_iff.2 ⟨_, hpq, Sym2.mem_mk_left _ _⟩
  have hq : q ∈ D.branchSet := mem_branchSet_iff.2 ⟨_, hpq, Sym2.mem_mk_right _ _⟩
  have hne : p ≠ q := fun he => not_isDiag_of_mem_nodePairs hpq (Sym2.mk_isDiag_iff.2 he)
  have hO : IsOpen (π ⁻¹' (τ false '' ball 0 1 ∪ τ true '' ball 0 1)) :=
    h.isOpen.preimage π.continuous
  have hfibO : π ⁻¹' {P} ⊆ π ⁻¹' (τ false '' ball 0 1 ∪ τ true '' ball 0 1) := fun y hy =>
    .inl ⟨0, mem_ball_self one_pos, (h.map_zero false).trans hy.symm⟩
  have side : ∀ x x', π ⁻¹' {P} = {x, x'} → x ≠ x' → ∃ b, ∃ V ∈ 𝓝 x,
      V \ {x} ⊆ ψ b '' puncturedDisc := fun x x' hx hxx' => by
    obtain ⟨V, hVo, hxV, hVS, hVc, -⟩ := SurfaceHomogeneous.exists_nhd_diff_singleton
      (hO.inter (isOpen_compl_singleton (x := x'))) (x := x)
      ⟨hfibO (hx.symm.subset (mem_insert _ _)), hxx'⟩
    obtain ⟨b, hb⟩ := h.exists_side hVc (fun y hy => (hVS hy.1).1) fun y hy hP => by
      obtain rfl | rfl := hx.subset (show y ∈ π ⁻¹' {P} from hP)
      exacts [hy.2 rfl, (hVS hy.1).2 rfl]
    exact ⟨b, V, hVo.mem_nhds hxV, hb⟩
  obtain ⟨b, V, hV, hVb⟩ := side p q hfib hne
  obtain ⟨b', W, hW, hWb⟩ := side q p (hfib.trans (pair_comm p q)) hne.symm
  have hbb : b ≠ b' := by
    rintro rfl
    obtain ⟨y, hy, hyc⟩ := h.exists_mem_closure (!b)
    obtain rfl | rfl := hfib.subset (show y ∈ π ⁻¹' {P} from hy)
    all_goals
      obtain ⟨x, hx, v, hv, rfl⟩ := mem_closure_iff_nhds.1 hyc _ (by assumption)
      have hne' : ψ (!b) v ≠ y := fun he => h.notMem_fibre (puncturedDisc_subset hv) (he ▸ hy)
      obtain ⟨w, hw, he⟩ : ψ (!b) v ∈ ψ b '' puncturedDisc := by
        first
          | exact hVb ⟨hx, hne'⟩
          | exact hWb ⟨hx, hne'⟩
      exact Bool.not_ne_self b
        (h.eq_of_ψ_eq (puncturedDisc_subset hw) (puncturedDisc_subset hv) he).1.symm
  -- the disc on one side
  have disc : ∀ x x' b, π ⁻¹' {P} = {x, x'} → x ∈ D.branchSet →
      (∃ V ∈ 𝓝 x', V \ {x'} ⊆ ψ (!b) '' puncturedDisc) →
      IsMarkedDisc D (ψ b '' sphere 0 1) x (insert x (ψ b '' (closedBall 0 1 \ {0}))) := by
    rintro x x' b hx hxb ⟨V, hV, hVb⟩
    have hxP : π x = P := hx.symm.subset (mem_insert _ _)
    let a : closedBall (0 : ℂ) 1 → D.carrier := fun v => if (v : ℂ) = 0 then x else ψ b v
    have ha : Continuous a := continuous_iff_continuousAt.2 fun v => by
      by_cases hv : (v : ℂ) = 0
      · intro W hW
        simp only [a, hv, if_true] at hW
        obtain ⟨W', hW', hW'o, hxW⟩ := mem_nhds_iff.1 hW
        obtain ⟨V', hV', hV'o, hxV⟩ := mem_nhds_iff.1 hV
        have hKc : IsCompact ((π ⁻¹' (τ b '' closedBall 0 1)) \ (W' ∪ V')) :=
          ((((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_τ b)).isClosed
            ).preimage π.continuous).isCompact.diff (hW'o.union hV'o)
        have hP' : P ∉ π '' ((π ⁻¹' (τ b '' closedBall 0 1)) \ (W' ∪ V')) := by
          rintro ⟨y, ⟨-, hy⟩, he⟩
          obtain rfl | rfl := hx.subset (show y ∈ π ⁻¹' {P} from he)
          exacts [hy (.inl hxW), hy (.inr hxV)]
        have hcont : ContinuousAt (fun u : closedBall (0 : ℂ) 1 => τ b u) v :=
          (continuousOn_iff_continuous_domRestrict.1 (h.continuousOn_τ b)).continuousAt
        have hev := hcont.eventually_mem
          ((hKc.image π.continuous).isClosed.isOpen_compl.mem_nhds
            (by simpa only [hv, h.map_zero, mem_compl_iff] using hP'))
        refine hev.mono fun u hu => ?_
        show a u ∈ W
        by_cases hu0 : (u : ℂ) = 0
        · simp only [a, hu0, if_true]
          exact hW' hxW
        simp only [a, hu0, if_false]
        have hu' : (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := ⟨u.2, hu0⟩
        by_contra hWu
        refine hu ⟨ψ b u, ⟨⟨u, u.2, (h.map_ψ hu').symm⟩, ?_⟩, h.map_ψ hu'⟩
        rintro (h' | h')
        · exact hWu (hW' h')
        · obtain ⟨w, hw, he⟩ := hVb ⟨hV' h', fun he => h.notMem_fibre hu'
            (he ▸ hx.symm.subset (mem_insert_of_mem _ rfl))⟩
          exact Bool.not_ne_self b (h.eq_of_ψ_eq (puncturedDisc_subset hw) hu' he).1
      · refine ContinuousAt.congr (f := fun u : closedBall (0 : ℂ) 1 => ψ b u) ?_ ?_
        · refine ((h.continuousOn_ψ b).continuousWithinAt ⟨v.2, hv⟩).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩)
          filter_upwards [continuous_subtype_val.continuousAt.eventually_ne hv] with u hu
          exact ⟨u.2, hu⟩
        · filter_upwards [continuous_subtype_val.continuousAt.eventually_ne hv] with u hu
          simp only [a, hu, if_false]
    have ha0 : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) = 0 → a u = x := fun u hu => if_pos hu
    have ha1 : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ≠ 0 → a u = ψ b u := fun u hu => if_neg hu
    refine ⟨⟨a, ha⟩, fun u v he => ?_, ?_, ?_, ha0 _ rfl, ?_⟩
    · simp only [ContinuousMap.coe_mk, a] at he
      split_ifs at he with hu hv hv
      · exact Subtype.ext (hu.trans hv.symm)
      · exact absurd (he ▸ hxP) (h.notMem_fibre ⟨v.2, hv⟩)
      · exact absurd (he.symm ▸ hxP) (h.notMem_fibre ⟨u.2, hu⟩)
      · exact Subtype.ext (h.eq_of_ψ_eq ⟨u.2, hu⟩ ⟨v.2, hv⟩ he).2
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        by_cases hu : (u : ℂ) = 0
        · exact .inl (ha0 u hu)
        · exact .inr ⟨u, ⟨u.2, hu⟩, (ha1 u hu).symm⟩
      · rintro y (rfl | ⟨v, hv, rfl⟩)
        · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, ha0 _ rfl⟩
        · exact ⟨⟨v, hv.1⟩, ha1 _ hv.2⟩
    · ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨u, (hu : ‖(u : ℂ)‖ = 1), rfl⟩
        have hu0 : (u : ℂ) ≠ 0 := by rintro h0; simp [h0] at hu
        exact ⟨u, mem_sphere_zero_iff_norm.2 hu, (ha1 u hu0).symm⟩
      · rintro ⟨v, hv, rfl⟩
        have hv0 : v ≠ 0 := by rintro rfl; simp at hv
        exact ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, ha1 _ hv0⟩
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_insert _ _, .inl hxb⟩)
      rintro y ⟨rfl | ⟨v, hv, rfl⟩, hy⟩
      exacts [rfl, absurd hy (h.notMem_special b v hv)]
  have hN := h.preimage_eq (subset_refl (closedBall (0 : ℂ) 1)) (mem_closedBall_self zero_le_one)
  -- match the branches with the sides
  have main : ∀ x x', s(x, x') ∈ D.nodePairs → π ⁻¹' {P} = {x, x'} → x ∈ D.branchSet →
      x' ∈ D.branchSet → x ≠ x' → (∃ V ∈ 𝓝 x, V \ {x} ⊆ ψ false '' puncturedDisc) →
      (∃ V ∈ 𝓝 x', V \ {x'} ⊆ ψ true '' puncturedDisc) →
      IsNeck D (ψ false '' sphere 0 1) (ψ true '' sphere 0 1)
        (π ⁻¹' (τ false '' closedBall 0 1 ∪ τ true '' closedBall 0 1)) := by
    intro x x' hxx' hx hxb hxb' hne' hVx hVx'
    refine .inr ⟨x, x', _, _, hxx', ?_, ?_, disc x x' false hx hxb hVx',
      disc x' x true (hx.trans (pair_comm x x')) hxb' hVx⟩
    · refine Set.disjoint_left.2 ?_
      rintro y (rfl | ⟨v, hv, rfl⟩) (he | ⟨w, hw, he⟩)
      · exact hne' he
      · exact h.notMem_fibre hw (he ▸ (hx.symm.subset (mem_insert y _) : π y = P))
      · exact h.notMem_fibre hv
          (he ▸ (hx.symm.subset (mem_insert_of_mem _ (mem_singleton x')) : π x' = P))
      · exact Bool.false_ne_true (h.eq_of_ψ_eq hw hv he).1.symm
    · rw [hN, hx]
      simp only [insert_eq, union_union_union_comm]
  cases b <;> cases b'
  · exact absurd rfl hbb
  · exact main p q hpq hfib hp hq hne ⟨V, hV, hVb⟩ ⟨W, hW, hWb⟩
  · exact main q p (Sym2.eq_swap ▸ hpq) (hfib.trans (pair_comm p q)) hq hp hne.symm
      ⟨W, hW, hWb⟩ ⟨V, hV, hVb⟩
  · exact absurd rfl hbb

end DiscPair

end StableMappingClass.Moduli
