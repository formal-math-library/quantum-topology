/-
Limits of orderings of converging families of unordered tuples.
-/
import Canon.Lemmas.SymmetricProduct.Orderings
import Canon.Lemmas.FloerAnalysis.TRI.MovingEnds

/-!
# Limits of orderings

Let families of unordered tuples over a locally connected parameter space converge jointly in the
index and the parameter, and let each have a continuous ordering.  Near a parameter each entry of
a late ordering stays near one point of the limit tuple, so the orderings are equicontinuous: a
subsequence converges jointly to a continuous ordering of the limit, also where the limit tuple
has coincident points.

## Main results

* `SymmetricProductSpace.exists_subseq_tendsto_of_points`: values near finite sets subconverge.
* `SymmetricProductSpace.exists_subseq_tendsto_ordering`: the subsequence.
-/

open Topology Set Filter Metric

namespace SymmetricProductSpace

variable {S : Type*} [MetricSpace S] [CompactSpace S] {d : ℕ} {A : Type*} [MetricSpace A]
  [TopologicalSpace.SeparableSpace A] [LocallyConnectedSpace A]

/-- **Finite families of functions near finite sets subconverge.**  Continuous `T n` whose values
are jointly eventually near a finite set at each parameter have a subsequence that converges
jointly to a continuous map with values in these sets. -/
theorem exists_subseq_tendsto_of_points {T : ℕ → A → Fin d → S} (hT : ∀ n, Continuous (T n))
    {F : A → Set S} (hF : ∀ a, (F a).Finite)
    (hlim : ∀ a U, IsOpen U → F a ⊆ U →
      ∀ᶠ x : ℕ × A in atTop ×ˢ 𝓝 a, ∀ i, T x.1 x.2 i ∈ U) :
    ∃ (φ : ℕ → ℕ) (T₀ : A → Fin d → S), StrictMono φ ∧ Continuous T₀ ∧
      (∀ a i, T₀ a i ∈ F a) ∧
        ∀ a, Tendsto (fun x : ℕ × A => T (φ x.1) x.2) (atTop ×ˢ 𝓝 a) (𝓝 (T₀ a)) := by
  classical
  have hequi : Equicontinuous T := FloerAnalysis.equicontinuous_of_eventually hT fun a ε hε => by
    -- disjoint small balls about the points of the limit tuple
    obtain ⟨r, hr, hrε, hrd⟩ : ∃ r > 0, 2 * r ≤ ε / 2 ∧
        ∀ b ∈ F a, ∀ c ∈ F a, b ≠ c → 2 * r ≤ dist b c := by
      have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r ≤ ε / 2 ∧
          ∀ q ∈ F a ×ˢ F a, q.1 ≠ q.2 → 2 * r ≤ dist q.1 q.2 := by
        have hev : ∀ {c : ℝ}, 0 < c → ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r ≤ c := fun hc =>
          (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero 2)).eventually
            (Iic_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
        refine (hev (half_pos hε)).and (((hF a).prod (hF a)).eventually_all.2
          fun q _ => ?_)
        by_cases hq : q.1 = q.2
        · exact .of_forall fun r h' => absurd hq h'
        · exact (hev (dist_pos.2 hq)).mono fun r hr _ => hr
      obtain ⟨r, ⟨h1, h2⟩, hr0⟩ := (h.and self_mem_nhdsWithin).exists
      exact ⟨r, hr0, h1, fun b hb c hc => h2 (b, c) ⟨hb, hc⟩⟩
    set U : Set S := ⋃ b ∈ F a, ball b r
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hlim a U
      (isOpen_biUnion fun b _ => isOpen_ball) fun b hb => mem_biUnion hb (mem_ball_self hr))
    obtain ⟨O, hOQ, hO, haO, hOc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› a _ hQ
    refine ⟨O, hO.mem_nhds haO, hP.mono fun n hn y hy => ?_⟩
    refine ((dist_pi_le_iff (by positivity)).2 fun i => ?_).trans_lt (half_lt_self hε)
    set O' := (fun z => T n z i) '' O
    have hsub : O' ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact hPQ hn (hOQ hz) i
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hsub ⟨a, haO, rfl⟩)
    have hin : O' ⊆ ball b r := by
      refine (hOc.isPreconnected.image _ ((continuous_apply i).comp (hT n)).continuousOn)
        |>.subset_left_of_subset_union isOpen_ball
          (v := ⋃ c ∈ F a \ {b}, ball c r) (isOpen_biUnion fun c _ => isOpen_ball) ?_ ?_
          ⟨_, ⟨a, haO, rfl⟩, hab⟩
      · exact disjoint_iUnion₂_right.2 fun c hc => ball_disjoint_ball (by
          linarith [hrd b hb c hc.1 fun e => hc.2 e.symm])
      · intro x hx
        obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hsub hx)
        by_cases hcb : c = b
        · exact .inl (hcb ▸ hxc)
        · exact .inr (mem_biUnion ⟨hc, hcb⟩ hxc)
    have h1 := mem_ball.1 (hin ⟨a, haO, rfl⟩)
    have h2 := mem_ball.1 (hin ⟨y, hy, rfl⟩)
    linarith [dist_triangle_right (T n a i) (T n y i) b]
  obtain ⟨φ, T₀, hφ, hT₀, hloc⟩ := FloerAnalysis.exists_subseq_tendstoLocallyUniformly hequi
  have hjoint : ∀ a, Tendsto (fun x : ℕ × A => T (φ x.1) x.2) (atTop ×ˢ 𝓝 a) (𝓝 (T₀ a)) :=
    fun a => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨O, hO, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 hloc (ε / 2) (half_pos hε) a
      filter_upwards [prod_mem_prod hev (inter_mem hO
        (Metric.tendsto_nhds.1 hT₀.continuousAt (ε / 2) (half_pos hε)))] with x hx
      have h1 : dist (T₀ x.2) (T (φ x.1) x.2) < ε / 2 := hx.1 x.2 hx.2.1
      have h2 : dist (T₀ x.2) (T₀ a) < ε / 2 := hx.2.2
      linarith [dist_triangle_left (T (φ x.1) x.2) (T₀ a) (T₀ x.2)]
  refine ⟨φ, T₀, hφ, hT₀, fun a i => ?_, hjoint⟩
  by_contra hni
  have hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b ∈ F a, 2 * r < dist (T₀ a i) b :=
    ((hF a).eventually_all.2 fun b hb => ((continuous_const.mul continuous_id).tendsto'
      (0 : ℝ) 0 (mul_zero 2)).eventually (gt_mem_nhds
      (dist_pos.2 fun (e : T₀ a i = b) => hni (by rw [e]; exact hb)))
    ).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := (hd.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 := ((tendsto_pi_nhds.1 (hjoint a) i).eventually (ball_mem_nhds _ hr0))
  have h2 : ∀ᶠ x : ℕ × A in atTop ×ˢ 𝓝 a, ∀ i, T (φ x.1) x.2 i ∈ ⋃ b ∈ F a, ball b r :=
    ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd).eventually (hlim a _
      (isOpen_biUnion fun b _ => isOpen_ball) fun b hb => mem_biUnion hb (mem_ball_self hr0))
  obtain ⟨x, hx, hx'⟩ := (h1.and h2).exists
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hx' i)
  rw [mem_ball] at hxb
  change dist _ _ < r at hx
  linarith [hr b hb, dist_triangle_left (T₀ a i) b (T (φ x.1) x.2 i)]

/-- **Orderings subconverge.**  Continuous orderings `T n` of families of tuples that converge
jointly to a family `G` have a subsequence converging jointly to a continuous ordering of `G`. -/
theorem exists_subseq_tendsto_ordering {T : ℕ → A → Fin d → S} (hT : ∀ n, Continuous (T n))
    {G : A → SymmetricProductSpace S d}
    (hlim : ∀ a, Tendsto (fun x : ℕ × A => mk (T x.1 x.2)) (atTop ×ˢ 𝓝 a) (𝓝 (G a))) :
    ∃ (φ : ℕ → ℕ) (T₀ : A → Fin d → S), StrictMono φ ∧ Continuous T₀ ∧
      (∀ a, mk (T₀ a) = G a) ∧
        ∀ a, Tendsto (fun x : ℕ × A => T (φ x.1) x.2) (atTop ×ˢ 𝓝 a) (𝓝 (T₀ a)) := by
  obtain ⟨φ, T₀, hφ, hT₀, -, hjoint⟩ := exists_subseq_tendsto_of_points hT
    (F := fun a => {x | x ∈ points (G a)}) (fun a => (points (G a)).finite_toSet)
    fun a U hU hsub => ((hlim a).eventually ((isOpen_setOf_forall_mem hU).mem_nhds
      fun x hx => hsub hx)).mono fun x hx i => hx _ (mem_points_mk.2 ⟨i, rfl⟩)
  refine ⟨φ, T₀, hφ, hT₀, fun a => ?_, hjoint⟩
  refine tendsto_nhds_unique ((mk.continuous.tendsto _).comp (hjoint a)) ?_
  exact (hlim a).comp ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)

end SymmetricProductSpace
