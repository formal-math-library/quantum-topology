import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# A standard germ at every pin

A closed curve which meets a union of circles of a necklace only at vertices, crossing them there,
is carried by an isotopy fixing these circles to one which leaves each of these vertices on the
diagonal of a circle band, so off the necklace.

## Main results

* `Canon.Necklace.exists_reaches_pin`: the pins become isolated meetings.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} (N : Necklace F n)

/-- At each time in the circles of `S` the curve passes a vertex across them, as a graph over the
turn of the band of another circle. -/
def HasPins (S : Set (ZMod n)) (β : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ t, β t ∈ ⋃ k ∈ S, N.core k → ∃ i, i ∉ S ∧ ∃ e, N.IsCircleBand e i ∧ ∃ c : ℝ → ℝ × ℝ,
    ContinuousAt c t ∧ (∀ᶠ s in 𝓝 t, β s = e (c s)) ∧ c t = 0 ∧
      deriv (fun s => (c s).1) t ≠ 0

variable {N}

/-- The times in the pinned circles are isolated. -/
theorem HasPins.eventually_notMem {S : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.HasPins S β) {t : ℝ} (ht : β t ∈ ⋃ k ∈ S, N.core k) :
    ∀ᶠ s in 𝓝[≠] t, β s ∉ ⋃ k ∈ S, N.core k := by
  obtain ⟨i, hi, e, he, c, hc, hev, hc0, hd⟩ := hβ t ht
  obtain ⟨p, -, -, a, hat, δ, hδ, -, hmono, hprop⟩ := he.exists_graph_coord hc hev hc0 hd
  have htI : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds htI), self_mem_nhdsWithin]
    with s hs hst hmem
  obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 hmem
  obtain ⟨-, ha4, hβs⟩ := hprop s hs
  rw [hβs] at hkm
  exact sin_ne_zero_of_abs_lt ha4 (fun h => hst (hmono.injOn hs htI (by simp [h, hat])))
    (he.sin_eq_zero_of_mem_core hkm fun h => hi (h ▸ hk))

omit [T2Space F] in
/-- A union of circles is compact. -/
theorem isCompact_biUnion_core (S : Set (ZMod n)) : IsCompact (⋃ k ∈ S, N.core k) := by
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  exact (Set.toFinite S).isCompact_biUnion fun k _ => N.isCompact_core k

/-- A curve crossing the pinned circles at vertices only is carried by an isotopy fixing them to
one whose times in them are isolated among its meetings with the necklace. -/
theorem exists_reaches_pin {S : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.HasPins S β) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (⋃ k ∈ S, N.core k) β γ ∧
      ∀ t, γ t ∈ ⋃ k ∈ S, N.core k → ∀ᶠ s in 𝓝[≠] t, γ s ∉ N.graph := by
  classical
  set P := ⋃ k ∈ S, N.core k
  set Z := Ico (0 : ℝ) 1 ∩ β.toFun ⁻¹' P with hZdef
  have hPc : IsClosed P := (isCompact_biUnion_core S).isClosed
  have hfin : Z.Finite := by
    refine (show (Icc (0 : ℝ) 1 ∩ β.toFun ⁻¹' P).Finite from by_contra fun hinf => ?_).subset
      fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩
    obtain ⟨x, -, hx⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc inter_subset_left
    have hxP : β x ∈ P := (hPc.preimage β.contMDiff_toFun.continuous).closure_subset
      (closure_mono inter_subset_right (mem_closure_iff_clusterPt.2 hx.clusterPt))
    exact accPt_iff_frequently_nhdsNE.1 hx
      ((hβ.eventually_notMem hxP).mono fun u hu h => hu h.2)
  obtain ⟨V, hV, hdisj⟩ := (hfin.image β.toFun).t2_separation
  obtain ⟨g, hg, hgT⟩ : ∃ g : F → F, IsSmoothlyIsotopicToId (𝓡 2) P g ∧ ∀ s ∈ hfin.toFinset,
      (s ∈ hfin.toFinset → ∀ᶠ u in 𝓝[≠] s, g (β u) ∉ N.graph) ∧
      (s ∉ hfin.toFinset → ∀ᶠ u in 𝓝 s, g (β u) = β u) := by
    suffices ∀ T ⊆ hfin.toFinset, ∃ g : F → F, IsSmoothlyIsotopicToId (𝓡 2) P g ∧
        ∀ s ∈ hfin.toFinset, (s ∈ T → ∀ᶠ u in 𝓝[≠] s, g (β u) ∉ N.graph) ∧
          (s ∉ T → ∀ᶠ u in 𝓝 s, g (β u) = β u) from this _ subset_rfl
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨id, .id P, fun s _ => ⟨fun h => absurd h (Finset.notMem_empty s),
        fun _ => .of_forall fun _ => rfl⟩⟩
    | @insert s T hsT ih =>
      obtain ⟨g, hg, hgs⟩ := ih ((Finset.subset_insert s T).trans hT)
      have hsZ : s ∈ Z := hfin.mem_toFinset.1 (hT (Finset.mem_insert_self s T))
      obtain ⟨β', hβ', hβ'g⟩ := exists_reaches β hg
      have heq : ∀ᶠ u in 𝓝 s, β' u = β u := by
        filter_upwards [(hgs s (hT (Finset.mem_insert_self s T))).2 hsT] with u hu
        rw [hβ'g, hu]
      obtain ⟨i, hi, e, he, c, hc, hev, hc0, hd⟩ := hβ s hsZ.2
      obtain ⟨k, hkV, hkP, a, hac, hat, had, hka⟩ := he.exists_germ_pin (β := β') hc
        (by filter_upwards [heq, hev] with u h1 h2; rw [h1, h2]) hc0 hd (hV (β s)).2
        (by rw [heq.self_of_nhds]; exact (hV (β s)).1) (h := id) contDiff_id rfl
      have hPi : P ⊆ ⋃ j ∈ ({i}ᶜ : Set (ZMod n)), N.core j := iUnion₂_subset fun j hj =>
        subset_biUnion_of_mem (show j ∈ ({i}ᶜ : Set (ZMod n)) from fun h => hi (h ▸ hj))
      refine ⟨k ∘ g, (hkP P (subset_union_of_subset_right hPi _)).comp hg,
        fun u hu => ⟨fun huT => ?_, fun huT => ?_⟩⟩
      · rcases Finset.mem_insert.1 huT with rfl | huT
        · have ha0 : ∀ᶠ v in 𝓝[≠] u, a v ≠ 0 :=
            (hac.differentiableAt (by simp)).hasDerivAt.eventually_ne had
          have ha4 : ∀ᶠ v in 𝓝 u, |a v| < 1 / 4 := hac.continuousAt.abs.eventually
            (gt_mem_nhds (show |a u| < 1 / 4 by rw [hat]; norm_num))
          filter_upwards [hka.filter_mono nhdsWithin_le_nhds, ha0,
            ha4.filter_mono nhdsWithin_le_nhds] with v h1 h2 h3
          show k (g (β v)) ∉ N.graph
          rw [← hβ'g, h1, he.mem_graph_iff]
          exact not_or.2 ⟨h2, sin_ne_zero_of_abs_lt h3 h2⟩
        · have hne : β u ≠ β s := fun h => hsT
            ((β.injOn_Ico 0) (by simpa using (hfin.mem_toFinset.1 hu).1) (by simpa using hsZ.1) h
              ▸ huT)
          have hnear : ∀ᶠ v in 𝓝 u, g (β v) ∈ V (β u) := by
            obtain ⟨G, G', -, -, -, -, hP', -, hg1⟩ := id hg
            have hfix : g (β u) = β u := by rw [← hg1]; exact hP' 1 _ (hfin.mem_toFinset.1 hu).2
            have hgc : Continuous fun v => g (β v) :=
              β'.contMDiff_toFun.continuous.congr hβ'g
            exact hgc.continuousAt.eventually_mem
              ((hV (β u)).2.mem_nhds (by rw [hfix]; exact (hV (β u)).1))
          filter_upwards [(hgs u hu).1 huT, hnear.filter_mono nhdsWithin_le_nhds] with v h1 h2
          show k (g (β v)) ∉ N.graph
          rwa [hkV _ fun h => disjoint_left.1 (hdisj ⟨u, (hfin.mem_toFinset.1 hu), rfl⟩
            ⟨s, hsZ, rfl⟩ hne) h2 h]
      · rw [Finset.mem_insert, not_or] at huT
        have hne : β u ≠ β s := fun h => huT.1
          ((β.injOn_Ico 0) (by simpa using (hfin.mem_toFinset.1 hu).1) (by simpa using hsZ.1) h)
        filter_upwards [(hgs u hu).2 huT.2, β.contMDiff_toFun.continuous.continuousAt.eventually_mem
          ((hV (β u)).2.mem_nhds (hV (β u)).1)] with v h1 h2
        show k (g (β v)) = β v
        rw [h1, hkV _ fun h => disjoint_left.1 (hdisj ⟨u, (hfin.mem_toFinset.1 hu), rfl⟩
          ⟨s, hsZ, rfl⟩ hne) h2 h]
  obtain ⟨γ, hγ, hγg⟩ := exists_reaches β hg
  refine ⟨γ, hγ, fun t ht => ?_⟩
  obtain ⟨u, hu, htu⟩ : ∃ u ∈ Ico (0 : ℝ) 1, ∃ m : ℤ, t = u + m :=
    ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ⌊t⌋, (Int.fract_add_floor t).symm⟩
  obtain ⟨m, rfl⟩ := htu
  have hper : ∀ x : ℝ, γ (x + m) = γ x := fun x => by simpa using γ.periodic.int_mul m x
  rw [hper, hγg] at ht
  have huZ : u ∈ Z := by
    obtain ⟨G, G', -, -, hG'G, -, hP', -, hg1⟩ := id hg
    refine ⟨hu, ?_⟩
    have h1 : G' (1, g (β u)) = g (β u) := by
      conv_lhs => rw [← hP' 1 _ ht, hG'G]
    rw [← hg1, hG'G] at h1
    show β u ∈ P
    rwa [h1, hg1]
  have := (hgT u (hfin.mem_toFinset.2 huZ)).1 (hfin.mem_toFinset.2 huZ)
  rw [eventually_nhdsWithin_iff] at this ⊢
  filter_upwards [((continuous_sub_right (m : ℝ)).tendsto' (u + m) u (by simp)).eventually this]
    with v hv hne
  rw [show v = v - m + m by ring, hper, hγg]
  exact hv fun h => hne (by simp only [mem_singleton_iff] at h ⊢; linarith)

end Canon.Necklace

end
