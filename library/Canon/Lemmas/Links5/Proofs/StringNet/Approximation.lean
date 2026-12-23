/-
Topological coloured graphs are moved to piecewise-linear ones.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.ArcMove
import Canon.Lemmas.Links5.Proofs.StringNet.PointMoves

/-!
# Topological graphs become piecewise linear

A topological coloured graph on an oriented piecewise-linear surface is moved to one with
piecewise-linear edges and discs, by moves as small as prescribed that fix a closed set near which
the graph is piecewise linear already. First it is moved near its vertices and near finitely many
points of its edges, then along the stretches between them.

## Main results

* `Links5.StringNet.exists_isMoveFamily_arcs`: finitely many arcs become piecewise linear.
* `Links5.StringNet.exists_isMoveFamily_pl`: topological graphs become piecewise linear.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData)
open BordismPresentation.StringNets (mapData)
open Canon.StringNet (IsMoveFamily isMoveFamily_id)

universe s v u

section Intervals

/-- The `k`-th of the intervals of length `1/M`. -/
abbrev meshInterval (M k : ℕ) : Set ℝ := Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M)

theorem meshInterval_subset {M k : ℕ} (hk : k < M) : meshInterval M k ⊆ Icc 0 1 :=
  Icc_subset_Icc (by positivity) (by
    rw [div_le_one (Nat.cast_pos.2 (Nat.zero_lt_of_lt hk))]
    exact_mod_cast hk)

theorem eq_of_mem_meshInterval {M k j : ℕ} {t : ℝ} (hk : t ∈ Ioo ((k : ℝ) / M) ((k + 1 : ℝ) / M))
    (hj : t ∈ meshInterval M j) : k = j := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp at hk
  have h1 := (div_lt_div_iff_of_pos_right (Nat.cast_pos.2 hM)).1 (hk.1.trans_le hj.2)
  have h2 := (div_lt_div_iff_of_pos_right (Nat.cast_pos.2 hM)).1 (hj.1.trans_lt hk.2)
  norm_cast at h1 h2
  omega

/-- A fine interval lies in one coarse interval. -/
theorem Icc_div_subset {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : ℕ) :
    Icc ((k : ℝ) / (N * m : ℕ)) ((k + 1 : ℝ) / (N * m : ℕ)) ⊆
      Icc (((k / m : ℕ) : ℝ) / N) (((k / m : ℕ) + 1 : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ((k / m : ℕ) : ℝ) * m ≤ k := by exact_mod_cast Nat.div_mul_le_self k m
  have h2 : (k + 1 : ℝ) ≤ ((k / m : ℕ) + 1 : ℝ) * m := by
    exact_mod_cast Nat.succ_le_of_lt (by
      have := Nat.lt_div_mul_add (a := k) hm
      rwa [add_mul, one_mul])
  refine Icc_subset_Icc ?_ ?_ <;> push_cast <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · nlinarith
  · nlinarith

theorem div_eq_of_mem {N m : ℕ} (hN : 0 < N) (hm : 0 < m) {k i : ℕ} {t : ℝ}
    (hk : t ∈ Ioo ((k : ℝ) / (N * m : ℕ)) ((k + 1 : ℝ) / (N * m : ℕ)))
    (hi : t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)) : k / m = i := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 := hi.1.trans_lt hk.2
  have h2 := hk.1.trans_le hi.2
  push_cast at h1 h2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1 h2
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have : (i * m : ℝ) < k + 1 := by nlinarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · have : (k : ℝ) < (i + 1) * m := by nlinarith
    exact_mod_cast this

end Intervals

section Paths

variable {S : Type s} [TopologicalSpace S] {γ : ℝ → S}

/-- A path that starts off a closed set stays off it for some time. -/
theorem eventually_mem_of_isClosed {c : ℝ} (hs : c ∈ Icc (0 : ℝ) 1) (hc : ContinuousOn γ (Icc 0 1))
    {K : Set S} (hK : IsClosed K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K → |t - c| ≤ δ → γ c ∈ K := by
  by_cases h : γ c ∈ K
  · exact Eventually.of_forall fun _ _ _ _ _ => h
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc c hs (hK.isOpen_compl.mem_nhds h))
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht htK htc
    exact absurd htK (hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact htc.trans_lt hδ.2, ht⟩)

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {t : ℝ}

/-- A path that is piecewise linear near a closed set is so on all short intervals near it. -/
theorem eventually_isPLBetween (hc : ContinuousOn γ (Icc 0 1)) {K : Set S} (hK : IsClosed K)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K → IsPLNear γ t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K → ∀ a b, a < b → Icc a b ⊆ Icc 0 1 →
      Icc a b ⊆ Icc (t - δ) (t + δ) → IsPLBetween γ a b := by
  have hZ : IsCompact (Icc 0 1 ∩ γ ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hK)
      inter_subset_left
  obtain ⟨δ, hδ, hp⟩ := lebesgue_number_lemma_of_metric hZ
    (c := fun p : {p : ℝ × ℝ // IsPLBetween γ p.1 p.2} =>
      interior {x | x ∈ Icc (0 : ℝ) 1 → x ∈ Icc p.1.1 p.1.2}) (fun _ => isOpen_interior)
    fun t ht => by
      obtain ⟨a, b, -, hn, -, hγ⟩ := h t ht.1 ht.2
      exact mem_iUnion.2 ⟨⟨(a, b), hγ⟩,
        mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 hn)⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε t ht htK a b hab h01 hab'
  obtain ⟨⟨⟨c, d⟩, hγ⟩, hsub⟩ := hp t ⟨ht, htK⟩
  have key : ∀ x ∈ Icc a b, x ∈ Icc c d := fun x hx => interior_subset (hsub (by
    have := hab' hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [this.1, this.2, hε.2])) (h01 hx)
  exact hγ.mono (key a (left_mem_Icc.2 hab.le)).1 hab (key b (right_mem_Icc.2 hab.le)).2

theorem IsPLNear.exists_gt (h : IsPLNear γ t) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ c > t, IsPLBetween γ t c := by
  obtain ⟨a, b, -, hn, -, hγ⟩ := h
  have h1 : 𝓝[>] t ≤ 𝓝[Icc 0 1] t := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
    exact nhdsWithin_mono _ fun x hx => ⟨ht.1.trans hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, htc⟩ := Filter.nonempty_of_mem (inter_mem (h1 hn) self_mem_nhdsWithin)
  exact ⟨c, htc, hγ.mono (mem_of_mem_nhdsWithin (Ico_subset_Icc_self ht) hn).1 htc hc.2⟩

theorem IsPLNear.exists_lt (h : IsPLNear γ t) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ c < t, IsPLBetween γ c t := by
  obtain ⟨a, b, -, hn, -, hγ⟩ := h
  have h1 : 𝓝[<] t ≤ 𝓝[Icc 0 1] t := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
    exact nhdsWithin_mono _ fun x hx => ⟨hx.1.le, hx.2.le.trans ht.2⟩
  obtain ⟨c, hc, htc⟩ := Filter.nonempty_of_mem (inter_mem (h1 hn) self_mem_nhdsWithin)
  exact ⟨c, htc, hγ.mono hc.1 htc (mem_of_mem_nhdsWithin (Ioc_subset_Icc_self ht) hn).2⟩

end Paths

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **Finitely many arcs with piecewise-linear ends become piecewise linear**, in any open sets
that contain them but for their ends and near no point of a closed set. -/
theorem exists_isMoveFamily_arcs {ι : Type*} [Finite ι] {F : Set S} (hF : IsClosed F)
    {V : ι → Set S} (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U) {γ : ι → ℝ → S} {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (hc : ∀ i, ContinuousOn (γ i) (Icc (a i) (b i)))
    (hi : ∀ i, InjOn (γ i) (Icc (a i) (b i))) (hγ : ∀ i, MapsTo (γ i) (Ioo (a i) (b i)) (V i \ F))
    (hd : ∀ i j, i ≠ j → ∀ s ∈ Ioo (a i) (b i), ∀ t ∈ Icc (a j) (b j), γ i s ≠ γ j t)
    (ha : ∀ i, ∃ c > a i, IsPLBetween (γ i) (a i) c)
    (hb : ∀ i, ∃ c < b i, IsPLBetween (γ i) c (b i)) :
    ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∃ O, IsOpen O ∧ F ⊆ O ∧ ∀ t, ∀ x ∈ O, H t x = x) ∧
      ∀ i, MapsTo (H 1 ∘ γ i) (Ioo (a i) (b i)) (V i) ∧ IsPLBetween (H 1 ∘ γ i) (a i) (b i) := by
  classical
  have := σ.t2Space
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∃ O, IsOpen O ∧ F ⊆ O ∧ ∀ t, ∀ x ∈ O, H t x = x) ∧
      (∀ i ∈ s, MapsTo (H 1 ∘ γ i) (Ioo (a i) (b i)) (V i) ∧
        IsPLBetween (H 1 ∘ γ i) (a i) (b i)) ∧
      ∀ i ∉ s, EqOn (H 1 ∘ γ i) (γ i) (Icc (a i) (b i)) by
    obtain ⟨H, hH, hO, hs, -⟩ := h Finset.univ
    exact ⟨H, hH, hO, fun i => hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => id, isMoveFamily_id, ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ => rfl⟩,
      by simp, fun _ _ _ _ => rfl⟩
  | insert i s his ih =>
    obtain ⟨H, hH, ⟨O, hO, hFO, hHO⟩, hs, hns⟩ := ih
    have hHc : Continuous (H 1) := (hH.isMove 1).continuous
    have hHi : Injective (H 1) := (hH.isMove 1).injective
    let A : Set S := ⋃ j ∈ ({i}ᶜ : Set ι), (H 1 ∘ γ j) '' Icc (a j) (b j)
    have hA : IsClosed A := (toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_Icc.image_of_continuousOn (hHc.comp_continuousOn (hc j))).isClosed
    have hW : IsOpen (V i ∩ (F ∪ A)ᶜ) := (hV i).inter (hF.union hA).isOpen_compl
    have hγW : MapsTo (γ i) (Ioo (a i) (b i)) (V i ∩ (F ∪ A)ᶜ) := fun t ht => by
      refine ⟨(hγ i ht).1, ?_⟩
      rintro (h | h)
      · exact (hγ i ht).2 h
      · simp only [A, mem_iUnion] at h
        obtain ⟨j, hj, r, hr, he⟩ := h
        exact hd i j (Ne.symm hj) t ht r hr
          (hHi ((hns i his (Ioo_subset_Icc_self ht)).trans he.symm))
    obtain ⟨c, hac, hc1⟩ := ha i
    obtain ⟨d, hdb, hd1⟩ := hb i
    have hab' := hab i
    obtain ⟨H', K, hH', hK, hKW, hHK, hpl⟩ := exists_isMoveFamily_arc (σ := σ) hW
      (inter_subset_left.trans (hVU i)) (a' := min c (a i + (b i - a i) / 3))
      (b' := max d (b i - (b i - a i) / 3))
      ((min_le_right _ _).trans_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
      (hc i) (hi i) hγW
      (hc1.mono le_rfl (lt_min hac (by linarith)) (min_le_left _ _))
      (hd1.mono (le_max_left _ _) (max_lt hdb (by linarith)) le_rfl)
    have hfix : ∀ j ≠ i, ∀ t ∈ Icc (a j) (b j), H' 1 (H 1 (γ j t)) = H 1 (γ j t) :=
      fun j hj t ht => hHK 1 _ fun h => (hKW h).2 (.inr (mem_biUnion hj ⟨t, ht, rfl⟩))
    refine ⟨fun t => H' t ∘ H t, hH'.comp hH, ⟨O ∩ Kᶜ, hO.inter hK.isClosed.isOpen_compl,
      fun x hx => ⟨hFO hx, fun h => (hKW h).2 (.inl hx)⟩, fun t x hx => ?_⟩, ?_,
      fun j hj t ht => ?_⟩
    · exact (congrArg (H' t) (hHO t x hx.1)).trans (hHK t x hx.2)
    · rw [Finset.forall_mem_insert]
      refine ⟨⟨fun t ht => ?_, hpl.congr fun t ht => congrArg (H' 1) (hns i his ht)⟩,
        fun j hj => ?_⟩
      · have h1 : H' 1 (γ i t) ∈ V i ∩ (F ∪ A)ᶜ :=
          (mem_iff_of_fix (hH'.isMove 1).injective (fun x hx => hHK 1 x fun h => hx (hKW h)) _).2
            (hγW ht)
        exact mem_of_eq_of_mem (congrArg (H' 1) (hns i his (Ioo_subset_Icc_self ht))) h1.1
      · have hji : j ≠ i := fun h => his (h ▸ hj)
        exact ⟨fun t ht => mem_of_eq_of_mem (hfix j hji t (Ioo_subset_Icc_self ht))
            ((hs j hj).1 ht),
          (hs j hj).2.congr fun t ht => hfix j hji t ht⟩
    · rw [Finset.mem_insert, not_or] at hj
      exact (hfix j hj.1 t ht).trans (hns j hj.2 ht)

/-- Close to a closed set near which the graph is piecewise linear, short intervals of its edges
are piecewise linear, and vertices on them are in the set. -/
theorem eventually_isPLBetween_meshInterval {D : GraphData C S} (hg : IsDrawnIn U D) {K : Set S}
    (hK : IsClosed K) (hKe : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ K → IsPLNear (D.edge e) t) :
    ∀ᶠ M : ℕ in atTop, ∀ e, ∀ k < M, ∀ s ∈ meshInterval M k, D.edge e s ∈ K →
      IsPLBetween (D.edge e) ((k : ℝ) / M) ((k + 1 : ℝ) / M) ∧
      ∀ t ∈ meshInterval M k, IsPLNear (D.edge e) t ∧
        ∀ v, D.vertex v = D.edge e t → D.vertex v ∈ K := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, (∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ K → ∀ a b, a < b →
      Icc a b ⊆ Icc 0 1 → Icc a b ⊆ Icc (t - δ) (t + δ) → IsPLBetween (D.edge e) a b) ∧
      ∀ c ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ K → |t - c| ≤ δ →
        D.edge e c ∈ K :=
    eventually_all.2 fun e => (eventually_isPLBetween (hg.continuousOn_edge e) hK (hKe e)).and
      ((toFinite _).eventually_all.2 fun c hc => eventually_mem_of_isClosed
        (by rcases hc with rfl | rfl <;> simp) (hg.continuousOn_edge e) hK)
  have hlim : Tendsto (fun M : ℕ => 2 / (M : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact mem_Ioi.2 (by positivity)
  filter_upwards [hlim.eventually hδ] with M hM e k hk s hs hsK
  obtain ⟨h1, h2⟩ := hM e
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  have hI := meshInterval_subset hk
  have h3 : (k + 1 : ℝ) / M = k / M + 1 / M := add_div _ _ _
  have h4 : 2 / (M : ℝ) = 1 / M + 1 / M := by ring
  have h5 : 0 < 1 / (M : ℝ) := one_div_pos.2 hM0
  refine ⟨h1 s (hI hs) hsK _ _ (by linarith) hI fun x hx => ?_, fun t ht => ?_⟩
  · constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
  have hst : |s - t| ≤ 1 / M := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨a, b, hab, hn, hsub⟩ := exists_Icc_mem_nhdsWithin (hI ht)
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self t h5) (lt_add_of_pos_right t h5)))
    refine ⟨a, b, hab, hn, hsub.trans inter_subset_left, h1 s (hI hs) hsK a b hab
      (hsub.trans inter_subset_left) fun x hx => ?_⟩
    have := (hsub hx).2
    rw [abs_le] at hst
    constructor <;> linarith [hst.1, hst.2, this.1, this.2]
  · have h01 : t ∈ ({0, 1} : Set ℝ) := by
      by_contra h
      rw [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact (hg.edge_mem e t ⟨(hI ht).1.lt_of_ne' h.1, (hI ht).2.lt_of_ne h.2⟩).2 ⟨v, hv⟩
    exact hv ▸ h2 t h01 s (hI hs) hsK (by linarith)

/-- The vertices and finitely many points of the edges of a topological graph become piecewise
linear, by moves as small as prescribed. -/
theorem exists_isMoveFamily_marks (hU : IsOpen U)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {K : Set S} (hK : IsClosed K)
    (hKv : ∀ v, D.vertex v ∈ K → HasPLStar σ U D v)
    (hKe : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ K → IsPLNear (D.edge e) t)
    {κ : Type*} [Finite κ] {A B : κ → Set S} (hA : ∀ j, IsClosed (A j))
    (hB : ∀ j, ∀ x ∈ A j, B j ∈ 𝓝 x) :
    ∀ᶠ M : ℕ in atTop, ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∀ t, ∀ x ∈ K, H t x = x) ∧ (∀ j, MapsTo (H 1) (A j) (B j)) ∧
      (∀ v, HasPLStar σ U (mapData (H 1) D) v) ∧
      ∀ e, (∀ k ≤ M, IsPLNear (H 1 ∘ D.edge e) ((k : ℝ) / M)) ∧
        ∀ k < M, ∀ s ∈ meshInterval M k, D.edge e s ∈ K →
          IsPLBetween (H 1 ∘ D.edge e) ((k : ℝ) / M) ((k + 1 : ℝ) / M) := by
  have := σ.t2Space
  have hg := isDrawnIn G hD
  filter_upwards [eventually_isPLBetween_meshInterval hg hK hKe, eventually_gt_atTop 0]
    with M hM hM0
  let p : Set (Fin D.numEdges × Fin M) := {p | ∃ s ∈ meshInterval M p.2, D.edge p.1 s ∈ K}
  have hK' : IsClosed (K ∪ ⋃ q ∈ p, D.edge q.1 '' meshInterval M q.2) :=
    hK.union ((toFinite _).isClosed_biUnion fun q _ => (isCompact_Icc.image_of_continuousOn
      ((hg.continuousOn_edge _).mono (meshInterval_subset q.2.2))).isClosed)
  have hPK : ∀ x ∈ K ∪ ⋃ q ∈ p, D.edge q.1 '' meshInterval M q.2, IsPLAt σ U D id x := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact ⟨fun v hv => hKv v (hv ▸ hxK), fun e t ht het => hKe e t ht (het ▸ hxK)⟩
    obtain ⟨q, ⟨s, hs, hsK⟩, t, ht, rfl⟩ := mem_iUnion₂.1 (hx.resolve_left hxK)
    obtain ⟨h1, h2⟩ := (hM q.1 q.2 q.2.2 s hs hsK).2 t ht
    refine ⟨fun v hv => absurd (hv ▸ h2 v hv) hxK, fun e t' ht' he => ?_⟩
    have ht0 := meshInterval_subset q.2.2 ht
    have h01 : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht0.1 ?_, lt_of_le_of_ne ht0.2 ?_⟩
      · rintro rfl
        exact hxK (hg.edge_zero q.1 ▸ h2 _ (hg.edge_zero q.1).symm)
      · rintro rfl
        exact hxK (hg.edge_one q.1 ▸ h2 _ (hg.edge_one q.1).symm)
    obtain ⟨rfl, rfl⟩ := hg.edge_inj q.1 e t h01 t' ht' he.symm
    exact h1
  obtain ⟨H, hH, hHK, hHB, hHP⟩ := exists_isMoveFamily_points hU G hD hK'
    (P := range D.vertex ∪ range fun q : Fin D.numEdges × Fin (M + 1) => D.edge q.1 ((q.2 : ℕ) / M))
    ((finite_range _).union (finite_range _)) (fun x hx => hPK x hx.2) hA hB
  refine ⟨H, hH, fun t x hx => hHK t x (.inl hx), hHB, fun v => (hHP _ (.inl ⟨v, rfl⟩)).1 v rfl,
    fun e => ⟨fun k hk => ?_, fun k hk s hs hsK => ?_⟩⟩
  · refine (hHP _ (.inr ⟨(e, ⟨k, Nat.lt_succ_of_le hk⟩), rfl⟩)).2 e _ ⟨by positivity, ?_⟩ rfl
    rw [div_le_one (Nat.cast_pos.2 hM0)]
    exact_mod_cast hk
  · exact (hM e k hk s hs hsK).1.congr fun t ht =>
      hHK 1 _ (.inr (mem_biUnion (x := (e, ⟨k, hk⟩)) ⟨s, hs, hsK⟩ ⟨t, ht, rfl⟩))

/-- **The edges of a graph become piecewise linear** when they are so at finitely many points that
cut them into short pieces, by moves inside given neighbourhoods of the pieces. -/
theorem exists_isMoveFamily_pieces (hU : IsOpen U) {D : GraphData C S} (hg : IsDrawnIn U D)
    {K : Set S} (hK : IsClosed K) {M : ℕ} (hM : 1 < M)
    (hD : ∀ e, (∀ k ≤ M, IsPLNear (D.edge e) ((k : ℝ) / M)) ∧ ∀ k < M, ∀ s ∈ meshInterval M k,
      D.edge e s ∈ K → IsPLBetween (D.edge e) ((k : ℝ) / M) ((k + 1 : ℝ) / M))
    {W : Fin D.numEdges → ℕ → Set S} (hWo : ∀ e k, IsOpen (W e k))
    (hW : ∀ e, ∀ k < M, MapsTo (D.edge e) (Ioo ((k : ℝ) / M) ((k + 1 : ℝ) / M)) (W e k)) :
    ∃ H : ℝ → S → S, IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∃ O, IsOpen O ∧ K ∪ range D.vertex ⊆ O ∧ ∀ t, ∀ x ∈ O, H t x = x) ∧
      ∀ e, (∀ t ∈ Icc (0 : ℝ) 1, H 1 (D.edge e t) = D.edge e t ∨
          ∃ k < M, t ∈ Ioo ((k : ℝ) / M) ((k + 1 : ℝ) / M) ∧ H 1 (D.edge e t) ∈ W e k) ∧
        ∀ k < M, IsPLBetween (H 1 ∘ D.edge e) ((k : ℝ) / M) ((k + 1 : ℝ) / M) := by
  have := σ.t2Space
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (zero_lt_one.trans hM)
  let ι := {q : Fin D.numEdges × Fin M // ∀ s ∈ meshInterval M q.2, D.edge q.1 s ∉ K}
  let I : ι → Set ℝ := fun q => Ioo (((q.1.2 : ℕ) : ℝ) / M) (((q.1.2 : ℕ) + 1 : ℝ) / M)
  have hI : ∀ q, I q ⊆ Ioo 0 1 := fun q =>
    Ioo_subset_Ioo (by positivity)
      (meshInterval_subset q.1.2.2 (right_mem_Icc.2 (by gcongr; simp))).2
  let T : Fin D.numEdges → Set ℝ := fun e => Icc 0 1 ∩ (⋃ q ∈ {q : ι | q.1.1 = e}, I q)ᶜ
  have hT : ∀ e, IsCompact (T e) := fun e =>
    isCompact_Icc.inter_right (isOpen_biUnion fun _ _ => isOpen_Ioo).isClosed_compl
  have hF : IsClosed (K ∪ range D.vertex ∪ ⋃ e, D.edge e '' T e) :=
    (hK.union (finite_range _).isClosed).union (isClosed_iUnion_of_finite fun e =>
      ((hT e).image_of_continuousOn ((hg.continuousOn_edge e).mono inter_subset_left)).isClosed)
  have h1 : ∀ q : ι, MapsTo (D.edge q.1.1) (I q)
      ((U ∩ W q.1.1 q.1.2) \ (K ∪ range D.vertex ∪ ⋃ e, D.edge e '' T e)) := fun q t ht => by
    have hm := hg.edge_mem q.1.1 t (hI q ht)
    refine ⟨⟨hm.1, hW _ _ q.1.2.2 ht⟩, ?_⟩
    rintro ((h | h) | h)
    · exact q.2 t (Ioo_subset_Icc_self ht) h
    · exact hm.2 h
    · obtain ⟨e, t', ht', he⟩ := mem_iUnion.1 h
      obtain ⟨h2, rfl⟩ := hg.edge_inj q.1.1 e t (hI q ht) t' ht'.1 he.symm
      exact ht'.2 (mem_biUnion h2 ht)
  have h2 : ∀ q : ι, InjOn (D.edge q.1.1) (meshInterval M q.1.2) := fun q x hx y hy h => by
    have hw : (1 : ℝ) / M < 1 := (div_lt_one hM0).2 (by exact_mod_cast hM)
    have hx' := meshInterval_subset q.1.2.2 hx
    have hy' := meshInterval_subset q.1.2.2 hy
    rw [mem_Icc, add_div] at hx hy
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx' with hx0 | hx1 | hx01
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy' with hy0 | hy1 | hy01
      · rw [hx0, hy0]
      · linarith
      · exact (hg.edge_inj _ _ y hy01 x hx' h.symm).2.symm
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy' with hy0 | hy1 | hy01
      · linarith
      · rw [hx1, hy1]
      · exact (hg.edge_inj _ _ y hy01 x hx' h.symm).2.symm
    · exact (hg.edge_inj _ _ x hx01 y hy' h).2
  have h3 : ∀ q q' : ι, q ≠ q' → ∀ s ∈ I q, ∀ t ∈ meshInterval M q'.1.2,
      D.edge q.1.1 s ≠ D.edge q'.1.1 t := fun q q' hne s hs t ht h => by
    obtain ⟨h2, rfl⟩ := hg.edge_inj _ _ s (hI q hs) t (meshInterval_subset q'.1.2.2 ht) h
    exact hne (Subtype.ext (Prod.ext h2 (Fin.ext (eq_of_mem_meshInterval hs ht))))
  obtain ⟨H, hH, ⟨O, hO, hFO, hHO⟩, hq⟩ := exists_isMoveFamily_arcs (σ := σ) (U := U) hF
    (V := fun q : ι => U ∩ W q.1.1 q.1.2) (fun q => hU.inter (hWo _ _))
    (fun q => inter_subset_left) (γ := fun q => D.edge q.1.1) (a := fun q => ((q.1.2 : ℕ) : ℝ) / M)
    (b := fun q => ((q.1.2 : ℕ) + 1 : ℝ) / M) (fun q => by gcongr; simp)
    (fun q => (hg.continuousOn_edge _).mono (meshInterval_subset q.1.2.2)) h2 h1 h3
    (fun q => ((hD _).1 _ q.1.2.2.le).exists_gt ⟨by positivity, by
      rw [div_lt_one hM0]
      exact_mod_cast q.1.2.2⟩)
    (fun q => by
      have := (hD q.1.1).1 (q.1.2 + 1) q.1.2.2
      push_cast at this
      exact this.exists_lt ⟨by positivity, by
        rw [div_le_one hM0]
        exact_mod_cast q.1.2.2⟩)
  refine ⟨H, hH, ⟨O, hO, subset_union_left.trans hFO, hHO⟩, fun e => ⟨fun t ht => ?_,
    fun k hk => ?_⟩⟩
  · by_cases h : t ∈ T e
    · exact .inl (hHO 1 _ (hFO (.inr (mem_iUnion.2 ⟨e, t, h, rfl⟩))))
    · obtain ⟨q, rfl, htq⟩ := mem_iUnion₂.1 (not_not.1 fun h' => h ⟨ht, h'⟩)
      exact .inr ⟨q.1.2, q.1.2.2, htq, ((hq q).1 htq).2⟩
  · by_cases h : ∀ s ∈ meshInterval M k, D.edge e s ∉ K
    · exact (hq ⟨(e, ⟨k, hk⟩), h⟩).2
    push Not at h
    obtain ⟨s, hs, hsK⟩ := h
    refine ((hD e).2 k hk s hs hsK).congr fun t ht => hHO 1 _ (hFO (.inr (mem_iUnion.2 ⟨e, t,
      ⟨meshInterval_subset hk ht, fun h => ?_⟩, rfl⟩)))
    obtain ⟨q, rfl, htq⟩ := mem_iUnion₂.1 h
    exact q.2 s (eq_of_mem_meshInterval htq ht ▸ hs) hsK

/-- **Topological graphs are moved to piecewise-linear ones**, by moves as small as prescribed that
fix a closed set near which the graph is piecewise linear already. -/
theorem exists_isMoveFamily_pl (hU : IsOpen U)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {K : Set S} (hK : IsClosed K)
    (hKv : ∀ v, D.vertex v ∈ K → HasPLStar σ U D v)
    (hKe : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ K → IsPLNear (D.edge e) t)
    {N : ℕ} (hN : 0 < N) {V : Fin D.numVertices → Set S} (hV : ∀ v, V v ∈ 𝓝 (D.vertex v))
    {W : Fin D.numEdges → ℕ → Set S} (hWo : ∀ e i, IsOpen (W e i))
    (hW : ∀ e (i : ℕ), MapsTo (D.edge e) (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1) (W e i)) :
    ∃ (H : ℝ → S → S) (m : ℕ), 0 < m ∧ IsMoveFamily (topOrientation σ) U ∅ H ∧
      (∀ t, ∀ x ∈ K, H t x = x) ∧ (∀ v, H 1 (D.vertex v) ∈ V v) ∧
      (∀ e (i : ℕ),
        MapsTo (H 1 ∘ D.edge e) (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1) (W e i)) ∧
      (∀ v, HasPLStar σ U (mapData (H 1) D) v) ∧
      ∀ e, ∀ i < N * m, IsPLBetween (H 1 ∘ D.edge e) ((i : ℝ) / (N * m : ℕ))
        ((i + 1 : ℝ) / (N * m : ℕ)) := by
  have := σ.t2Space
  have hg := isDrawnIn G hD
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let J : ℕ → Set ℝ := fun i => Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1
  have hJ : ∀ e i, IsClosed (D.edge e '' J i) := fun e i =>
    ((isCompact_Icc.inter isCompact_Icc).image_of_continuousOn
      ((hg.continuousOn_edge e).mono inter_subset_right)).isClosed
  have hlim : Tendsto (fun m => N * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hN) tendsto_id
  obtain ⟨m, ⟨H, hH, hHK, hHB, hHs, hHe⟩, hm⟩ := ((hlim.eventually
    (exists_isMoveFamily_marks hU G hD hK hKv hKe
      (A := Sum.elim (fun v => {D.vertex v}) fun p : Fin D.numEdges × Fin (N + 1) =>
        D.edge p.1 '' J p.2) (B := Sum.elim V fun p => W p.1 p.2)
      (Sum.forall.2 ⟨fun _ => isClosed_singleton, fun p => hJ _ _⟩)
      (Sum.forall.2 ⟨fun v x hx => hx ▸ hV v, fun p x hx =>
        (hWo _ _).mem_nhds ((hW p.1 p.2).image_subset hx)⟩))).and (eventually_gt_atTop 1)).exists
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hHW : ∀ e, ∀ i ≤ N, MapsTo (H 1 ∘ D.edge e) (J i) (W e i) := fun e i hi t ht =>
    hHB (.inr (e, ⟨i, Nat.lt_succ_of_le hi⟩)) ⟨t, ht, rfl⟩
  obtain ⟨H', hH', ⟨O, hO, hFO, hHO⟩, hq⟩ := exists_isMoveFamily_pieces (σ := σ) hU
    (hg.mapData (hH.isMove 1)) hK (hm.trans_le (Nat.le_mul_of_pos_left m hN))
    (fun e => ⟨(hHe e).1, fun k hk s hs hsK => (hHe e).2 k hk s hs
      ((hH.isMove 1).injective (hHK 1 _ hsK) ▸ hsK)⟩) (W := fun e k => W e (k / m))
    (fun e k => hWo _ _) fun e k hk t ht => hHW e _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])).le
      ⟨Icc_div_subset hN hm0 k (Ioo_subset_Icc_self ht),
        meshInterval_subset hk (Ioo_subset_Icc_self ht)⟩
  refine ⟨fun t => H' t ∘ H t, m, hm0, hH'.comp hH, fun t x hx => ?_, fun v => ?_,
    fun e i t ht => ?_, fun v => (hHs v).congr (hO.mem_nhds (hFO (.inr ⟨v, rfl⟩))) fun x hx => ?_,
    fun e i hi => (hq e).2 i hi⟩
  · exact (congrArg (H' t) (hHK t x hx)).trans (hHO t x (hFO (.inl hx)))
  · exact mem_of_eq_of_mem (hHO 1 _ (hFO (.inr ⟨v, rfl⟩))) (hHB (.inl v) rfl)
  · rcases (hq e).1 t ht.2 with h | ⟨k, hk, hkt, h⟩
    · refine mem_of_eq_of_mem h (hHW e i ?_ ht)
      have := (div_le_one hN').1 (ht.1.1.trans ht.2.2)
      exact_mod_cast this
    · exact div_eq_of_mem hN hm0 hkt ht.1 ▸ h
  · exact hx.elim (hHO 1 _) fun h => (hH'.isMove 1).injective (hHO 1 _ h)

end Graphs

end Links5.StringNet
