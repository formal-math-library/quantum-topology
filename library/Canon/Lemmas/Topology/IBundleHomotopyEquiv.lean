/-
The projection of an interval bundle is a homotopy equivalence.
-/
import Canon.Lemmas.Topology.IBundle
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.PartitionOfUnity

/-!
# The projection of an interval bundle is a homotopy equivalence

Over a compact normal base, fibre coordinates `2 t - 1` of finitely many trivialisations, each
with the sign that makes it increase with a chosen one, are averaged by a partition of unity.
The average runs monotonically from `-1` to `1` on each fibre and changes only by a sign with the
chosen trivialisation, so the point of a fibre with `s` times the coordinate of a given one is
well defined.  It contracts each fibre to one point, and the points form a section.

## Main results

* `Canon.IBundleHomotopy.continuousOn_inverse`: the inverse of a continuous family of increasing
  homeomorphisms of intervals is continuous;
* `IsIBundle.exists_homotopyEquiv`: the projection is a homotopy equivalence.
-/

open Bundle Set Topology Filter

noncomputable section

namespace Canon.IBundleHomotopy

/-- A continuous bijection of the interval, moved to `[-1, 1]` and multiplied by its value at
`1`, is strictly increasing, `-1` at `0` and `1` at `1`. -/
theorem normalise (g : unitInterval → unitInterval) (hc : Continuous g) (hb : Function.Bijective g) :
    (2 * (g 1 : ℝ) - 1 = 1 ∨ 2 * (g 1 : ℝ) - 1 = -1) ∧
      StrictMono (fun t => (2 * (g 1 : ℝ) - 1) * (2 * (g t : ℝ) - 1)) ∧
      (2 * (g 1 : ℝ) - 1) * (2 * (g 0 : ℝ) - 1) = -1 ∧
      (2 * (g 1 : ℝ) - 1) * (2 * (g 1 : ℝ) - 1) = 1 := by
  obtain ⟨a, ha⟩ := hb.2 0
  obtain ⟨b, hb'⟩ := hb.2 1
  rcases hc.strictMono_of_inj_boundedOrder' hb.1 with hm | hm
  · have h0 : g 0 = 0 :=
      le_antisymm ((hm.monotone (bot_le : (0 : unitInterval) ≤ a)).trans_eq ha) bot_le
    have h1 : g 1 = 1 :=
      le_antisymm le_top (hb'.symm.trans_le (hm.monotone (le_top : b ≤ (1 : unitInterval))))
    refine ⟨.inl (by simp [h1]; norm_num), fun s t h => ?_, by simp [h0, h1]; norm_num,
      by simp [h1]; norm_num⟩
    have : (g s : ℝ) < g t := hm h
    simp only [h1, Icc.coe_one]
    linarith
  · have h1 : g 1 = 0 :=
      le_antisymm ((hm.antitone (le_top : a ≤ (1 : unitInterval))).trans_eq ha) bot_le
    have h0 : g 0 = 1 :=
      le_antisymm le_top (hb'.symm.trans_le (hm.antitone (bot_le : (0 : unitInterval) ≤ b)))
    refine ⟨.inr (by simp [h1]), fun s t h => ?_, by simp [h0, h1]; norm_num, by simp [h1]⟩
    have : (g t : ℝ) < g s := hm h
    simp only [h1, Icc.coe_zero]
    linarith

/-- The inverse of a continuous family of strictly increasing maps of the interval is
continuous. -/
theorem continuousOn_inverse {B : Type*} [TopologicalSpace B] {U : Set B} (hU : IsOpen U)
    {K : B × unitInterval → ℝ} (hK : ContinuousOn K (U ×ˢ univ))
    (hm : ∀ b ∈ U, StrictMono fun t => K (b, t)) {A : Set (B × ℝ)} (inv : B × ℝ → unitInterval)
    (hinv : ∀ q ∈ A, q.1 ∈ U ∧ K (q.1, inv q) = q.2) : ContinuousOn inv A := by
  rintro ⟨b₀, v₀⟩ hq
  obtain ⟨hb, hv⟩ := hinv _ hq
  have hcts : ∀ a, ContinuousAt (fun q : B × ℝ => K (q.1, a)) (b₀, v₀) := fun a =>
    (hK.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩)).comp
      (f := fun q : B × ℝ => (q.1, a)) (continuous_fst.prodMk continuous_const).continuousAt
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : K (b₀, a) < v₀ := lt_of_lt_of_eq (hm b₀ hb ha) hv
    filter_upwards [((hcts a).eventually_lt continuous_snd.continuousAt h).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h' hqA
    obtain ⟨hqU, hqv⟩ := hinv q hqA
    exact (hm q.1 hqU).lt_iff_lt.1 (h'.trans_eq hqv.symm)
  · have h : v₀ < K (b₀, a) := lt_of_eq_of_lt hv.symm (hm b₀ hb ha)
    filter_upwards [((continuous_snd.continuousAt).eventually_lt (hcts a) h).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h' hqA
    obtain ⟨hqU, hqv⟩ := hinv q hqA
    exact (hm q.1 hqU).lt_iff_lt.1 (hqv.trans_lt h')

end Canon.IBundleHomotopy

namespace IsIBundle

open Canon.IBundleHomotopy

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **The projection of an interval bundle over a compact normal base is a homotopy
equivalence.** -/
theorem exists_homotopyEquiv (h : IsIBundle p) [CompactSpace B] [T2Space B] :
    ∃ e : ContinuousMap.HomotopyEquiv E B, ∀ x, e x = p x := by
  classical
  choose e he using h
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun b : B => (e b).baseSet)
    (fun b => (e b).open_baseSet) fun b _ => mem_iUnion.2 ⟨b, he b⟩
  let U : T → Set B := fun i => (e i).baseSet
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (s := univ)
    isClosed_univ U (fun i => (e i).open_baseSet) (locallyFinite_of_finite U) (by
      intro b hb
      obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (hT hb)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hbi⟩)
  have hsum : ∀ b, ∑ i, ρ i b = 1 := fun b =>
    ρ.sum_finsupport' (mem_univ b) (Finset.subset_univ _)
  -- a fibre coordinate and the sign of one trivialisation against another
  let u : B → E → ℝ := fun i x => 2 * ((e i x).2 : ℝ) - 1
  let pt : B → B → unitInterval → E := fun j b t => (e j).toOpenPartialHomeomorph.symm (b, t)
  let σ : B → B → B → ℝ := fun i j b => u i (pt j b 1)
  let g : B → B → B → unitInterval → unitInterval := fun i j b t => (e i (pt j b t)).2
  have hpt : ∀ {j b} t, b ∈ (e j).baseSet → p (pt j b t) = b ∧ pt j b t ∈ (e j).source :=
    fun {j b} t hb => ⟨(e j).proj_symm_apply' hb,
      (e j).toOpenPartialHomeomorph.map_target ((e j).mem_target.2 hb)⟩
  have hptc : ∀ j, ContinuousOn (fun q : B × unitInterval => pt j q.1 q.2)
      ((e j).baseSet ×ˢ univ) := fun j =>
    (e j).target_eq ▸ (e j).toOpenPartialHomeomorph.continuousOn_symm
  have hg : ∀ {i j b}, b ∈ (e i).baseSet → b ∈ (e j).baseSet →
      Continuous (g i j b) ∧ Function.Bijective (g i j b) := by
    intro i j b hi hj
    have hsrc : ∀ t, pt j b t ∈ (e i).source := fun t =>
      (e i).mem_source.2 (by rw [(hpt t hj).1]; exact hi)
    have hc : Continuous fun t => pt j b t :=
      (hptc j).comp_continuous (continuous_const.prodMk continuous_id) fun t => ⟨hj, mem_univ t⟩
    have hec : Continuous (e i ∘ fun t => pt j b t) :=
      (e i).toOpenPartialHomeomorph.continuousOn.comp_continuous hc hsrc
    refine ⟨continuous_snd.comp hec, fun s t hst => ?_,
      fun t => ⟨(e j (pt i b t)).2, ?_⟩⟩
    · have h1 : e i (pt j b s) = e i (pt j b t) := Prod.ext (by
        rw [(e i).coe_fst (hsrc s), (e i).coe_fst (hsrc t), (hpt s hj).1, (hpt t hj).1]) hst
      have h2 := (e i).toOpenPartialHomeomorph.injOn (hsrc s) (hsrc t) h1
      have h3 := congrArg (fun y => (e j y).2) h2
      simpa [pt, (e j).apply_symm_apply' hj] using h3
    · have hs : pt i b t ∈ (e j).source := (e j).mem_source.2 (by rw [(hpt t hi).1]; exact hj)
      show (e i (pt j b _)).2 = t
      have h1 : pt j b (e j (pt i b t)).2 = pt i b t := by
        refine Eq.trans ?_ ((e j).toOpenPartialHomeomorph.left_inv hs)
        show (e j).toOpenPartialHomeomorph.symm _ = _
        congr 1
        exact Prod.ext (((e j).coe_fst hs).trans (hpt t hi).1).symm rfl
      rw [h1]
      exact congrArg Prod.snd ((e i).apply_symm_apply' hi)
  have hσ : ∀ {i j b}, b ∈ (e i).baseSet → b ∈ (e j).baseSet →
      (σ i j b = 1 ∨ σ i j b = -1) ∧ StrictMono (fun t => σ i j b * u i (pt j b t)) ∧
        σ i j b * u i (pt j b 0) = -1 ∧ σ i j b * u i (pt j b 1) = 1 := fun hi hj =>
    normalise _ (hg hi hj).1 (hg hi hj).2
  -- the averaged coordinate
  let K : B → B → E → ℝ := fun j b x => ∑ i : T, ρ i b * (σ i j b * u i x)
  let G : B → E → ℝ := fun j x => K j (p x) x
  have hGpt : ∀ {j b} t, b ∈ (e j).baseSet →
      G j (pt j b t) = ∑ i : T, ρ i b * (σ i j b * u i (pt j b t)) := fun t hb => by
    simp only [G, K, (hpt t hb).1]
  have hρ0 : ∀ {i : T} {b}, b ∉ (e i).baseSet → ρ i b = 0 := fun {i b} hb => by
    by_contra hne
    exact hb (hρ i (subset_closure hne))
  have hterm : ∀ (i : T) j b, b ∈ (e j).baseSet →
      Monotone (fun t => ρ i b * (σ i j b * u i (pt j b t))) ∧
      (0 < ρ i b → StrictMono (fun t => ρ i b * (σ i j b * u i (pt j b t)))) ∧
      ρ i b * (σ i j b * u i (pt j b 0)) = -ρ i b ∧
      ρ i b * (σ i j b * u i (pt j b 1)) = ρ i b := by
    intro i j b hj
    by_cases hi : b ∈ (e i).baseSet
    · obtain ⟨-, hm, h0, h1⟩ := hσ hi hj
      exact ⟨fun s t hst => mul_le_mul_of_nonneg_left (hm.monotone hst) (ρ.nonneg i b),
        fun hpos s t hst => mul_lt_mul_of_pos_left (hm hst) hpos, by rw [h0]; ring,
        by rw [h1]; ring⟩
    · simp only [hρ0 hi, zero_mul, neg_zero]
      exact ⟨monotone_const, fun h => absurd h (lt_irrefl 0), trivial, trivial⟩
  have hmono : ∀ j b, b ∈ (e j).baseSet → StrictMono (fun t => G j (pt j b t)) ∧
      G j (pt j b 0) = -1 ∧ G j (pt j b 1) = 1 := by
    intro j b hj
    simp only [hGpt _ hj]
    refine ⟨fun s t hst => ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ b)
      exact Finset.sum_lt_sum (fun k _ => (hterm k j b hj).1 hst.le)
        ⟨i, Finset.mem_univ i, (hterm i j b hj).2.1 hi hst⟩
    · rw [Finset.sum_congr rfl fun i _ => (hterm i j b hj).2.2.1, Finset.sum_neg_distrib, hsum]
    · rw [Finset.sum_congr rfl fun i _ => (hterm i j b hj).2.2.2, hsum]
  have hpc : Continuous p := (IsIBundle.continuous (p := p) fun b => ⟨e b, he b⟩)
  have hGc : ∀ j x, p x ∈ (e j).baseSet → ContinuousAt (G j) x := by
    intro j x hj
    refine tendsto_finsetSum _ fun i _ => ?_
    show ContinuousAt (fun y => ρ i (p y) * (σ i j (p y) * u i y)) x
    by_cases hi : p x ∈ tsupport (ρ i)
    · have hi' : p x ∈ (e i).baseSet := hρ i hi
      have hu : ∀ y, p y ∈ (e i).baseSet → ContinuousAt (u i) y := fun y hy =>
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).continuousAt.comp
          (f := fun y => (e i y).2) (continuous_snd.continuousAt.comp
            ((e i).toOpenPartialHomeomorph.continuousAt ((e i).mem_source.2 hy)))
      refine ((ρ i).continuous.continuousAt.comp hpc.continuousAt).mul
        (ContinuousAt.mul ?_ (hu x hi'))
      have h1 : ContinuousAt (fun b => pt j b 1) (p x) :=
        ((hptc j).continuousAt (((e j).open_baseSet.prod isOpen_univ).mem_nhds
          ⟨hj, mem_univ _⟩)).comp (f := fun b : B => (b, (1 : unitInterval)))
            (continuous_id.prodMk continuous_const).continuousAt
      exact ((hu _ (by rw [(hpt 1 hj).1]; exact hi')).comp h1).comp hpc.continuousAt
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [hpc.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hi)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  -- changing the trivialisation changes the coordinate by a sign
  have hchange : ∀ j k b, b ∈ (e j).baseSet → b ∈ (e k).baseSet →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x, p x = b → G k x = c * G j x := by
    intro j k b hj hk
    obtain ⟨hc, -, -, -⟩ := hσ hj hk
    refine ⟨σ j k b, by rcases hc with e | e <;> rw [e] <;> norm_num, fun x hx => ?_⟩
    simp only [G, K, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : b ∈ (e i).baseSet
    · suffices hs : σ i k b = σ j k b * σ i j b by rw [hs]; ring
      -- the point over the upper end is an end in every trivialisation
      have h1 : pt j b (g j k b 1) = pt k b 1 := by
        have hs' : pt k b 1 ∈ (e j).source := (e j).mem_source.2 (by rw [(hpt 1 hk).1]; exact hj)
        refine Eq.trans ?_ ((e j).toOpenPartialHomeomorph.left_inv hs')
        show (e j).toOpenPartialHomeomorph.symm _ = _
        congr 1
        exact Prod.ext (((e j).coe_fst hs').trans (hpt 1 hk).1).symm rfl
      show u i (pt k b 1) = u j (pt k b 1) * σ i j b
      rw [← h1]
      obtain ⟨hij, -, hij0, hij1⟩ := hσ hi hj
      have hself : ∀ t, u j (pt j b t) = 2 * (t : ℝ) - 1 := fun t => by
        simp only [u, pt, (e j).apply_symm_apply' hj]
      rw [hself]
      have hend : g j k b 1 = 1 ∨ g j k b 1 = 0 := by
        rcases hc with e1 | e1 <;> change 2 * (g j k b 1 : ℝ) - 1 = _ at e1
        · exact .inl (Subtype.ext (by rw [Icc.coe_one]; linarith))
        · exact .inr (Subtype.ext (by rw [Icc.coe_zero]; linarith))
      rcases hend with e1 | e1 <;> rw [e1]
      · simp [σ]
        ring
      · rcases hij with e2 | e2 <;> rw [e2] at hij0 ⊢ <;> simp <;> linarith
    · simp [hρ0 hi]
  -- the point with a given coordinate
  let inv : B → B × ℝ → unitInterval := fun j q =>
    if hq : ∃ t, G j (pt j q.1 t) = q.2 then hq.choose else 0
  have hinv : ∀ j b v, b ∈ (e j).baseSet → v ∈ Icc (-1 : ℝ) 1 →
      G j (pt j b (inv j (b, v))) = v := by
    intro j b v hj hv
    obtain ⟨hm, h0, h1⟩ := hmono j b hj
    have hc : Continuous fun t => G j (pt j b t) :=
      continuous_iff_continuousAt.2 fun t => (hGc j _ (by rw [(hpt t hj).1]; exact hj)).comp
        (((hptc j).comp_continuous (continuous_const.prodMk continuous_id)
          fun t => ⟨hj, mem_univ t⟩).continuousAt)
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc (by rw [h0, h1]; exact hv)
    have hex : ∃ t, G j (pt j b t) = v := ⟨t, ht⟩
    simp only [inv, dif_pos hex]
    exact hex.choose_spec
  let H : B → unitInterval × E → E := fun j q =>
    pt j (p q.2) (inv j (p q.2, (q.1 : ℝ) * G j q.2))
  have hGmem : ∀ j x, p x ∈ (e j).baseSet → G j x ∈ Icc (-1 : ℝ) 1 := by
    intro j x hj
    obtain ⟨hm, h0, h1⟩ := hmono j (p x) hj
    have hx : pt j (p x) (e j x).2 = x := by
      refine Eq.trans ?_ ((e j).toOpenPartialHomeomorph.left_inv ((e j).mem_source.2 hj))
      show (e j).toOpenPartialHomeomorph.symm _ = _
      congr 1
      exact Prod.ext ((e j).coe_fst ((e j).mem_source.2 hj)).symm rfl
    rw [← hx, mem_Icc, ← h0, ← h1]
    exact ⟨hm.monotone bot_le, hm.monotone le_top⟩
  have hmul : ∀ (s : unitInterval) {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → (s : ℝ) * v ∈ Icc (-1 : ℝ) 1 :=
    fun s v hv => by
      constructor <;> nlinarith [s.2.1, s.2.2, hv.1, hv.2]
  have hH : ∀ j q, p q.2 ∈ (e j).baseSet →
      p (H j q) = p q.2 ∧ G j (H j q) = (q.1 : ℝ) * G j q.2 := fun j q hj =>
    ⟨(hpt _ hj).1, hinv j _ _ hj (hmul q.1 (hGmem j _ hj))⟩
  have huniq : ∀ j x y, p x = p y → p x ∈ (e j).baseSet → G j x = G j y → x = y := by
    intro j x y hxy hj hG
    have hback : ∀ z, p z = p x → pt j (p x) (e j z).2 = z := fun z hz => by
      have hs : z ∈ (e j).source := (e j).mem_source.2 (hz ▸ hj)
      refine Eq.trans ?_ ((e j).toOpenPartialHomeomorph.left_inv hs)
      show (e j).toOpenPartialHomeomorph.symm _ = _
      congr 1
      exact Prod.ext (((e j).coe_fst hs).trans hz).symm rfl
    rw [← hback x rfl, ← hback y hxy.symm] at hG ⊢
    exact congrArg _ ((hmono j _ hj).1.injective hG)
  let Φ : unitInterval × E → E := fun q => H (p q.2) q
  have hΦ : ∀ j q, p q.2 ∈ (e j).baseSet → Φ q = H j q := by
    intro j q hj
    obtain ⟨h1, h2⟩ := hH (p q.2) q (he _)
    obtain ⟨h1', h2'⟩ := hH j q hj
    obtain ⟨c, hc0, hc⟩ := hchange (p q.2) j (p q.2) (he _) hj
    refine huniq j _ _ (h1.trans h1'.symm) (h1.symm ▸ hj) ?_
    rw [hc _ h1, h2, h2', hc _ rfl]
    ring
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    set j := p q₀.2
    set W : Set (unitInterval × E) := univ ×ˢ (p ⁻¹' (e j).baseSet)
    have hW : W ∈ 𝓝 q₀ :=
      (isOpen_univ.prod ((e j).open_baseSet.preimage hpc)).mem_nhds ⟨mem_univ _, he _⟩
    refine ContinuousAt.congr (f := H j) ?_ (by
      filter_upwards [hW] with q hq using (hΦ j q hq.2).symm)
    refine ContinuousOn.continuousAt ?_ hW
    have hK : ContinuousOn (fun q : B × unitInterval => G j (pt j q.1 q.2))
        ((e j).baseSet ×ˢ univ) := fun q hq =>
      (hGc j _ (by rw [(hpt q.2 hq.1).1]; exact hq.1)).comp_continuousWithinAt
        (f := fun q : B × unitInterval => pt j q.1 q.2) (hptc j q hq)
    have hinvc := continuousOn_inverse (e j).open_baseSet hK (fun b hb => (hmono j b hb).1)
      (A := (e j).baseSet ×ˢ Icc (-1 : ℝ) 1) (inv j)
      fun q hq => ⟨hq.1, hinv j _ _ hq.1 hq.2⟩
    have hv : ContinuousOn (fun q : unitInterval × E => (p q.2, (q.1 : ℝ) * G j q.2)) W :=
      fun q hq => ((hpc.comp continuous_snd).continuousAt.prodMk
        ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
          ((hGc j _ hq.2).comp (f := Prod.snd) continuous_snd.continuousAt))).continuousWithinAt
    exact (hptc j).comp (((hpc.comp continuous_snd).continuousOn).prodMk
      (hinvc.comp hv fun q hq => ⟨hq.2, hmul q.1 (hGmem j _ hq.2)⟩))
        fun q hq => ⟨hq.2, mem_univ _⟩
  have h1 : ∀ x, Φ (1, x) = x := fun x =>
    huniq (p x) _ _ (hH _ (1, x) (he _)).1 ((hH _ (1, x) (he _)).1.symm ▸ he _) (by
      rw [(hH _ (1, x) (he _)).2]; simp)
  have h0 : ∀ x y, p x = p y → Φ (0, x) = Φ (0, y) := fun x y hxy => by
    have hxj : p x ∈ (e (p x)).baseSet := he _
    rw [hΦ (p x) (0, x) hxj, hΦ (p x) (0, y) (show p y ∈ _ from hxy ▸ hxj)]
    simp only [H, hxy, Icc.coe_zero, zero_mul]
  have hI : IsIBundle p := fun b => ⟨e b, he b⟩
  choose lift hlift using hI.surjective
  let sec : B → E := fun b => Φ (0, lift b)
  have hsec : Continuous sec := by
    refine hI.isQuotientMap.continuous_iff.2 ((?_ : Continuous fun x => Φ (0, x)).congr fun x =>
      h0 _ _ (hlift (p x)).symm)
    exact hΦc.comp (continuous_const.prodMk continuous_id)
  have hps : ∀ b, p (sec b) = b := fun b => (hH _ (0, lift b) (he _)).1.trans (hlift b)
  refine ⟨{ toFun := ⟨p, hpc⟩
            invFun := ⟨sec, hsec⟩
            left_inv := ⟨⟨⟨Φ, hΦc⟩, fun x => ?_, fun x => ?_⟩⟩
            right_inv := ?_ }, fun x => rfl⟩
  · exact h0 _ _ (hlift (p x)).symm
  · exact h1 x
  · rw [show (⟨p, hpc⟩ : C(E, B)).comp ⟨sec, hsec⟩ = ContinuousMap.id B from
      ContinuousMap.ext hps]

end IsIBundle
