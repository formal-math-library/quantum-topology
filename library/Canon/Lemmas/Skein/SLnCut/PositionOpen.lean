import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnCut.SweepDefs
import Canon.Lemmas.Skein.Cut.FamilyDivide
import Canon.Lemmas.Skein.Wall.WallComponents

/-!
# Transverse position is stable

In a family of webs the times at which the web is in transverse position to a wall form an open
set: near a crossing there is exactly one crossing at nearby times, it is transversal, and
crossings at different points keep different heights or different components of the wall.

## Main results

* `Skein.SLnCut.exists_crossing_stable`: one crossing of a family of curves.
* `Skein.IsTransversePosition.eventually`: the openness.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

namespace SLnCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {A : Set S}

omit [IsManifold I ∞ S] in
/-- Near a transversal crossing of a member of a family of curves the members cross transversally
and at most once. -/
theorem exists_crossing_stable {γ : ℝ × ℝ → S} {u₀ t₀ : ℝ}
    (hγ : ∀ᶠ q in 𝓝 (u₀, t₀), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ γ q)
    (h : IsTransverseAtB I A (fun t => γ (u₀, t)) t₀) :
    ∃ δ > 0, ∀ u t t', |u - u₀| < δ → |t - t₀| < δ → |t' - t₀| < δ → γ (u, t) ∈ A →
      IsTransverseAtB I A (fun s => γ (u, s)) t ∧ (γ (u, t') ∈ A → t = t') := by
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  set g : ℝ × ℝ → ℝ := φ ∘ γ
  have hev : ∀ᶠ q in 𝓝 (u₀, t₀), ContDiffAt ℝ ∞ g q ∧ γ q ∈ interior U := by
    filter_upwards [hγ, hγ.self_of_nhds.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))] with q hq hqU
    exact ⟨((hφ.contMDiffAt (mem_interior_iff_mem_nhds.1 hqU)).comp q hq).contDiffAt, hqU⟩
  set D : ℝ × ℝ → ℝ := fun q => fderiv ℝ g q (0, 1)
  have hline : ∀ q, ContDiffAt ℝ ∞ g q → HasDerivAt (fun s => g (q.1, s)) (D q) q.2 := fun q hq =>
    (hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have hD0 : D (u₀, t₀) = d :=
    (hline (u₀, t₀) hev.self_of_nhds.1).unique hder
  have hDc : ContinuousAt D (u₀, t₀) :=
    ((hev.self_of_nhds.1.fderiv_right (m := (0 : ℕ∞)) (by simp)).clm_apply
      contDiffAt_const).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hev.and (hDc.eventually_ne (y := 0) (by rw [hD0]; exact hd)))
  have hgood : ∀ u s, |u - u₀| < δ → |s - t₀| < δ →
      (ContDiffAt ℝ ∞ g (u, s) ∧ γ (u, s) ∈ interior U) ∧ D (u, s) ≠ 0 := fun u s hu hs =>
    hball (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hu, hs⟩)
  refine ⟨δ, hδ, fun u t t' hu ht ht' htA => ?_⟩
  obtain ⟨⟨hgt, htU⟩, hDt⟩ := hgood u t hu ht
  refine ⟨⟨U, mem_interior_iff_mem_nhds.1 htU, φ, hφ, hcU, D (u, t), hDt, hline _ hgt⟩,
    fun htA' => ?_⟩
  have hzero : ∀ s, |s - t₀| < δ → γ (u, s) ∈ A → g (u, s) = 0 := fun s hs hsA =>
    (show γ (u, s) ∈ {z ∈ U | φ z = 0} from
      hcU ▸ ⟨hsA, interior_subset (hgood u s hu hs).1.2⟩).2
  by_contra hne
  suffices key : ∀ r r', r < r' → |r - t₀| < δ → |r' - t₀| < δ → γ (u, r) ∈ A →
      γ (u, r') ∈ A → False from
    (lt_or_gt_of_ne hne).elim (fun h => key t t' h ht ht' htA htA')
      fun h => key t' t h ht' ht htA' htA
  intro r r' hlt hr hr' hrA hrA'
  have hsub : ∀ s ∈ Icc r r', |s - t₀| < δ := fun s hs =>
    abs_lt.2 ⟨by linarith [(abs_lt.1 hr).1, hs.1], by linarith [(abs_lt.1 hr').2, hs.2]⟩
  obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero hlt
    (f := fun s => g (u, s)) (fun s hs => (hline (u, s)
      (hgood u s hu (hsub s hs)).1.1).continuousAt.continuousWithinAt)
    ((hzero r hr hrA).trans (hzero r' hr' hrA').symm)
  have h2 := hgood u s hu (hsub s (Ioo_subset_Icc_self hs))
  exact h2.2 ((hline (u, s) h2.1.1).deriv.symm.trans hs0)

end SLnCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {A : Set S} {n nC nE : ℕ}
  {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

open KRel in
/-- **Transverse position is stable.**  In a family of webs, the webs at the times near a time of
transverse position to a wall are in transverse position. -/
theorem IsTransversePosition.eventually [T2Space S] (hA : IsClosed A)
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ => (c p.1 i p.2).proj)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
      (univ ×ˢ Icc 0 1))
    {U : Set ℝ} {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hp : ∀ u ∈ U, IsWebParam n (c u) (e u))
    (h : IsTransversePosition A (c u₀) (e u₀)) :
    ∀ᶠ u in 𝓝[U] u₀, IsTransversePosition A (c u) (e u) := by
  set γ : Fin nC ⊕ Fin nE → ℝ × ℝ → S × ℝ :=
    Sum.elim (fun i q => (c q.1 i q.2).proj) fun j q => (e q.1 j q.2).proj
  have hcont : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousWithinAt (γ k) (univ ×ˢ Icc 0 1) (u₀, t) := by
    rintro (i | j) t ht
    exacts [(hc i).continuous.continuousWithinAt, (he j).continuousOn _ ⟨trivial, ht⟩]
  have hfst : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousWithinAt (fun q => (γ k q).1) (univ ×ˢ Icc 0 1) (u₀, t) := fun k t ht =>
    continuous_fst.continuousAt.comp_continuousWithinAt (hcont k t ht)
  -- no ends over the wall
  have hend : ∀ᶠ u in 𝓝 u₀, ∀ x, (endFrame (e u) x).proj.1 ∉ A := by
    refine eventually_all.2 fun x => ?_
    have hb : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
    have hu : ContinuousAt (fun u => (e u x.1 (endTime x.2)).proj.1) u₀ := by
      rw [← continuousWithinAt_univ]
      exact (hfst (.inr x.1) _ hb).comp (f := fun u => (u, endTime x.2))
        (continuous_id.prodMk continuous_const).continuousWithinAt fun u _ => ⟨trivial, hb⟩
    exact hu.preimage_mem_nhds (hA.isOpen_compl.mem_nhds (h.end_notMem x))
  -- crossings are stable
  have hsm : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (γ k (u₀, t)).1 ∈ A →
      (∀ᶠ q in 𝓝 (u₀, t), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => (γ k q).1) q) ∧
        IsTransverseAtB I A (fun r => (γ k (u₀, r)).1) t := by
    rintro (i | j) t ht htA
    · exact ⟨.of_forall fun q => (contMDiff_fst.comp (hc i)).contMDiffAt, h.circle i t htA⟩
    · have hint : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h' => h.end_notMem (j, false) (by subst h'; exact htA),
          lt_of_le_of_ne ht.2 fun h' => h.end_notMem (j, true) (by subst h'; exact htA)⟩
      refine ⟨?_, h.edge j t hint htA⟩
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (u₀, t) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 from ⟨trivial, hint⟩)] with q hq
      exact (contMDiff_fst.comp_contMDiffOn (he j)).contMDiffAt
        (prod_mem_nhds univ_mem (Icc_mem_nhds hq.2.1 hq.2.2))
  -- transversality
  have hout : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (γ k (u₀, t)).1 ∉ A → ∀ᶠ q in 𝓝 (u₀, t),
      q.2 ∈ Icc (0 : ℝ) 1 → (γ k q).1 ∉ A := fun k t ht htA =>
    (eventually_nhdsWithin_iff.1
      ((hfst k t ht).preimage_mem_nhdsWithin (hA.isOpen_compl.mem_nhds htA))).mono
      fun q hq hqI => hq ⟨trivial, hqI⟩
  have htrans : ∀ᶠ u in 𝓝 u₀, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      (γ k (u, t)).1 ∈ A → IsTransverseAtB I A (fun r => (γ k (u, r)).1) t := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    by_cases htA : (γ k (u₀, t)).1 ∈ A
    · obtain ⟨δ, hδ, hst⟩ := SLnCut.exists_crossing_stable (γ := fun q => (γ k q).1)
        (hsm k t ht htA).1 (hsm k t ht htA).2
      filter_upwards [Metric.ball_mem_nhds (u₀, t) hδ] with q hq
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
      exact fun _ hqA => (hst q.1 q.2 q.2 hq.1 hq.2 hq.2 hqA).1
    · filter_upwards [hout k t ht htA] with q hq hqI hqA
      exact absurd hqA (hq hqI)
  -- one crossing point near each
  have hper : ∀ u ∈ U, ∀ i (m : ℤ) t, c u i (t + m) = c u i t := fun u hu i m t => by
    have h1 : Function.Periodic (c u i) 1 := ((hp u hu).1 i).2.1
    simpa using (h1.int_mul m) t
  have hsame : ∀ k l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (γ k (u₀, t)).1 ∈ A →
      γ k (u₀, t) = γ l (u₀, t') → k = l ∧ ∃ m : ℤ, t' = t + m ∧
        ∀ u ∈ U, ∀ r, γ k (u, r + m) = γ k (u, r) := by
    obtain ⟨-, -, hcc, hce, hee, -⟩ := hp u₀ hu₀
    rintro (i | j) (i' | j') t ht t' ht' htA heq
    · obtain ⟨rfl, m, rfl⟩ := hcc i i' t t' heq
      exact ⟨rfl, m, rfl, fun u hu r => congrArg Bundle.TotalSpace.proj (hper u hu i m r)⟩
    · exact absurd heq (hce i j' t t' ht')
    · exact absurd heq.symm (hce i' j t' t ht)
    · rcases hee j j' t ht t' ht' heq with ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
      · exact ⟨rfl, 0, by simp, fun u _ r => by simp⟩
      · rcases h1 with rfl | rfl
        exacts [absurd htA (h.end_notMem (j, false)), absurd htA (h.end_notMem (j, true))]
  -- different heights
  have hheights : ∀ᶠ u in 𝓝 u₀, ∀ kl : (Fin nC ⊕ Fin nE) × (Fin nC ⊕ Fin nE),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u ∈ U → z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      (γ kl.1 (u, z.1)).1 ∈ A → (γ kl.2 (u, z.2)).1 ∈ A →
      connectedComponentIn A (γ kl.1 (u, z.1)).1 = connectedComponentIn A (γ kl.2 (u, z.2)).1 →
      (γ kl.1 (u, z.1)).2 = (γ kl.2 (u, z.2)).2 → γ kl.1 (u, z.1) = γ kl.2 (u, z.2) := by
    refine eventually_all.2 fun kl => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨k, l⟩ := kl
    obtain ⟨t, t'⟩ := z
    obtain ⟨ht, ht'⟩ := hz
    by_cases heq : (γ k (u₀, t)).1 ∈ A ∧ γ k (u₀, t) = γ l (u₀, t')
    · obtain ⟨rfl, m, rfl, hm⟩ := hsame k l t ht t' ht' heq.1 heq.2
      obtain ⟨δ, hδ, hst⟩ := SLnCut.exists_crossing_stable (γ := fun q => (γ k q).1)
        (hsm k t ht heq.1).1 (hsm k t ht heq.1).2
      filter_upwards [Metric.ball_mem_nhds (u₀, t, t + (m : ℝ)) hδ] with q hq hqU _ hq1 hq2 _ _
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
      have h2 : γ k (q.1, q.2.2) = γ k (q.1, q.2.2 - m) := by
        rw [← hm q.1 hqU (q.2.2 - m), sub_add_cancel]
      rw [h2] at hq2 ⊢
      rw [(hst q.1 q.2.1 (q.2.2 - m) hq.1 hq.2.1 (by rw [sub_sub, add_comm (m : ℝ)]; exact hq.2.2)
        hq1).2 hq2]
    · by_cases hcl : (γ k (u₀, t)).1 ∈ A ∧ (γ l (u₀, t')).1 ∈ A ∧
          connectedComponentIn A (γ k (u₀, t)).1 = connectedComponentIn A (γ l (u₀, t')).1 ∧
          (γ k (u₀, t)).2 = (γ l (u₀, t')).2
      · exact absurd ⟨hcl.1, h.heights _ (SLnCut.mem_fst_webFrames_iff.2 (by
            rcases k with i | j
            exacts [.inl ⟨i, t, rfl⟩, .inr ⟨j, t, ht, rfl⟩]))
          _ (SLnCut.mem_fst_webFrames_iff.2 (by
            rcases l with i | j
            exacts [.inl ⟨i, t', rfl⟩, .inr ⟨j, t', ht', rfl⟩]))
          hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2⟩ heq
      · have hclosed : IsClosed {p : (S × ℝ) × (S × ℝ) | (p.1.1, p.2.1) ∈
            {q : S × S | q.1 ∈ A ∧ q.2 ∈ A ∧
              connectedComponentIn A q.1 = connectedComponentIn A q.2} ∧ p.1.2 = p.2.2} :=
          ((isClosed_setOf_connectedComponentIn_eq_of_isWallChart hA hchart).preimage
            ((continuous_fst.comp continuous_fst).prodMk
              (continuous_fst.comp continuous_snd))).inter
            (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))
        have hpair : ContinuousWithinAt
            (fun q : ℝ × ℝ × ℝ => (γ k (q.1, q.2.1), γ l (q.1, q.2.2)))
            (univ ×ˢ Icc 0 1 ×ˢ Icc 0 1) (u₀, t, t') := by
          refine ((hcont k t ht).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ?_ ?_).prodMk
            ((hcont l t' ht').comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) ?_ ?_)
          exacts [by fun_prop, fun q hq => ⟨trivial, hq.2.1⟩, by fun_prop,
            fun q hq => ⟨trivial, hq.2.2⟩]
        filter_upwards [eventually_nhdsWithin_iff.1 (hpair.preimage_mem_nhdsWithin
          (hclosed.isOpen_compl.mem_nhds fun hc' => hcl ⟨hc'.1.1, hc'.1.2.1, hc'.1.2.2, hc'.2⟩))]
          with q hq _ hqI hq1 hq2 hq3 hq4
        exact absurd ⟨⟨hq1, hq2, hq3⟩, hq4⟩ (hq ⟨trivial, hqI⟩)
  -- conclusion
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hend,
    eventually_nhdsWithin_of_eventually_nhds htrans,
    eventually_nhdsWithin_of_eventually_nhds hheights, self_mem_nhdsWithin] with u hu1 hu2 hu3 huU
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hcf : ∀ i t, c u i (Int.fract t) = c u i t := fun i t => by
    rw [← hper u huU i ⌊t⌋ (Int.fract t), Int.fract_add_floor]
  refine ⟨hu1, fun i t htA => ?_, fun j t ht htA =>
    hu2 (.inr j) t (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht) htA, ?_⟩
  · have h1 := hu2 (.inl i) (Int.fract t) (hfr t) (hfr t)
      (show (c u i (Int.fract t)).proj.1 ∈ A by rw [hcf]; exact htA)
    have h2 : (fun r => (c u i r).proj.1) = fun r => (c u i (-(⌊t⌋ : ℝ) + r)).proj.1 :=
      funext fun r => by rw [← Int.cast_neg, add_comm, hper u huU i _ r]
    rw [h2]
    refine IsTransverseAtB.comp_const_add (γ := fun r => (c u i r).proj.1) ?_
    rw [show -(⌊t⌋ : ℝ) + t = Int.fract t by rw [Int.fract]; ring]
    exact h1
  · have hrep : ∀ p ∈ Sigma.fst '' webFrames (c u) (e u),
        ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, γ k (u, t) = p := fun p hp' => by
      rcases SLnCut.mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
      exacts [⟨.inl i, Int.fract t, hfr t, congrArg Bundle.TotalSpace.proj (hcf i t)⟩,
        ⟨.inr j, t, ht, rfl⟩]
    intro p hp' q hq' hpA hqA hcc hpq
    obtain ⟨k, t, ht, rfl⟩ := hrep p hp'
    obtain ⟨l, t', ht', rfl⟩ := hrep q hq'
    exact hu3 (k, l) (t, t') ⟨ht, ht'⟩ huU ⟨ht, ht'⟩ hpA hqA hcc hpq

end Skein
