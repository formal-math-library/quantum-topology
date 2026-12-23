/-
Lemmas only: counts at the two ends of a path whose curves group into local terms.
-/
import Canon.Lemmas.Geometry.SkeinCount.Closure
import Canon.Lemmas.SkeinCount.Invariance.Term

/-!
# Counts along a path with local terms

If along a path, near every time and for every lower bound on the Euler characteristic, the curves
fall into finitely many disjoint finite groups each with a local term, then the counts at its two
ends agree in the completed skein
(`SkeinsOnBranes.WeightedScheme.mk_eq_mk_of_hasLocalTerm`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  (S : WeightedScheme B)

/-- Near a time of a path with compact sets of curves, the curves of one Euler characteristic lie
in any open set containing those of that time. -/
theorem eventually_subset_of_isCompact {γ : ℝ → S.Param} {n : ℤ}
    (hK : IsCompact (S.moduliOver γ n)) {t : ℝ} {W : Set S.Point} (hW : IsOpen W)
    (h : ∀ c ∈ S.moduli (γ t), (S.curve c).smoothedEuler = n → c ∈ W) :
    ∀ᶠ z in 𝓝[Icc 0 1] t, ∀ c ∈ S.moduli (γ z), (S.curve c).smoothedEuler = n → c ∈ W := by
  have hC : IsClosed (Prod.fst '' (S.moduliOver γ n ∩ Prod.snd ⁻¹' Wᶜ)) :=
    ((hK.inter_right (hW.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have ht : t ∉ Prod.fst '' (S.moduliOver γ n ∩ Prod.snd ⁻¹' Wᶜ) := by
    rintro ⟨⟨_, c⟩, ⟨⟨-, hc, hn⟩, hcW⟩, rfl⟩
    exact hcW (h c hc hn)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds ht),
    self_mem_nhdsWithin] with z hz hzI c hc hn
  by_contra hcW
  exact hz ⟨(z, c), ⟨⟨hzI, hc, hn⟩, hcW⟩, rfl⟩

variable [ConnectedSpace M] {k : S.Param → S.Point → ℤ}

/-- **Equal counts at the ends of a path with local terms.**  Let `D` be a set of times dense in
the unit interval and containing both ends, at which all curves are transverse embeddings with
framed boundaries.  Suppose that near every time, for every bound, the curves of that time with
Euler characteristic above the bound lie in finitely many disjoint finite groups, each with a
local term.  Then two counts at the ends have one class in the completed skein. -/
theorem mk_eq_mk_of_hasLocalTerm (γ : ℝ → S.Param) (hK : ∀ n, IsCompact (S.moduliOver γ n))
    {Nmax : ℤ} (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), (S.curve c).smoothedEuler ≤ Nmax)
    {D : Set ℝ} (hD : D ⊆ Icc 0 1) (hdense : Icc 0 1 ⊆ closure D) (h0 : (0 : ℝ) ∈ D)
    (h1 : (1 : ℝ) ∈ D)
    (hgood : ∀ z ∈ D, ∀ c ∈ S.moduli (γ z), (S.curve c).IsEmbedded ∧
      (S.curve c).IsTransverse B (S.time (γ z)) ∧
      ∃ L, (S.curve c).HasLink B (S.time (γ z)) L)
    (hgroup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n₀ : ℤ, ∃ (K : Finset S.Point) (C : S.Point → Set S.Point),
      (K : Set S.Point).PairwiseDisjoint C ∧
      (∀ c ∈ K, (C c).Finite ∧ ∃ P, S.HasLocalTermWith k γ D t (C c) P) ∧
      {c ∈ S.moduli (γ t) | n₀ < (S.curve c).smoothedEuler} ⊆ ⋃ c ∈ K, C c)
    {f₀ f₁ : SeriesSpace IM M} (hf₀ : S.IsCountWith k (γ 0) f₀) (hf₁ : S.IsCountWith k (γ 1) f₁) :
    CompletedSkein.mk B.orientation f₀ = CompletedSkein.mk B.orientation f₁ := by
  classical
  -- a count at every time of `D`
  have hex : ∀ z ∈ D, ∃ f, S.IsCountWith k (γ z) f := by
    intro z hz
    have : Nonempty (OrientedLinkClass IM M) :=
      ⟨OrientedLinkClass.mk (n := 0) (fun i => i.elim0)
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0⟩⟩
    choose! link hlink using fun c hc => (hgood z hz c hc).2.2
    let g : ℤ → OrientedLinkClass IM M →₀ FramingRing M := fun n =>
      ∑ᶠ c ∈ {c ∈ S.moduli (γ z) | (S.curve c).smoothedEuler = -n},
        Finsupp.single (link c) (S.weight (γ z) c •
          framing M (k (γ z) c))
    have hg : g ∈ seriesSubgroup IM M := by
      refine ⟨-Nmax, fun n hn => finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_⟩
      have := hN z (hD hz) c hc.1
      have := hc.2
      omega
    exact ⟨(⟨g, hg⟩ : seriesSubgroup IM M), link, fun c hc => hlink c hc, fun n => rfl⟩
  choose! pick hpick using hex
  let f : ℝ → SeriesSpace IM M := fun z => if z = 0 then f₀ else if z = 1 then f₁ else pick z
  have hf : ∀ z ∈ D, S.IsCountWith k (γ z) (f z) := by
    intro z hz
    simp only [f]
    split_ifs with hz0 hz1
    · exact hz0 ▸ hf₀
    · exact hz1 ▸ hf₁
    · exact hpick z hz
  have hf0 : f 0 = f₀ := if_pos rfl
  have hf1 : f 1 = f₁ := by simp [f]
  rw [← hf0, ← hf1]
  refine CompletedSkein.mk_eq_mk_iff.2 fun N => ?_
  refine isPreconnected_Icc.rel_of_forall_eventually (equivalence_isCongruentBelow B.orientation N)
    hD hdense (fun t ht => ?_) h0 h1
  obtain ⟨K, C, hdisj, hKC, hcov⟩ := hgroup t ht (-N)
  choose! P hP using fun c hc => (hKC c hc).2
  obtain ⟨U, hU, hUdisj⟩ :=
    (K.finite_toSet.biUnion fun c hc => (hKC c hc).1).t2_separation
  choose! Ω hΩo hCΩ hΩU hloc using fun c hc => hP c hc (⋃ x ∈ C c, U x)
    (isOpen_biUnion fun x _ => (hU x).2) fun x hx => mem_iUnion₂.2 ⟨x, hx, (hU x).1⟩
  have hΩdisj : (K : Set S.Point).PairwiseDisjoint Ω := by
    intro c hc d hd hcd
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hΩU c hc hy)
    obtain ⟨x', hx', hxy'⟩ := mem_iUnion₂.1 (hΩU d hd hy')
    refine Set.disjoint_left.1 (hUdisj (mem_iUnion₂.2 ⟨c, hc, hx⟩) (mem_iUnion₂.2 ⟨d, hd, hx'⟩) ?_)
      hxy hxy'
    rintro rfl
    exact Set.disjoint_left.1 (hdisj hc hd hcd) hx hx'
  -- near `t` the sum over the groups is constant modulo the relations and shows the count
  have hev : ∀ᶠ z in 𝓝[D] t, ∃ x : OrientedLinkClass IM M →₀ Scalars M,
      x - ∑ c ∈ K, P c ∈ Submodule.span (Scalars M)
        (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) ∧
      ∀ n < N, coeffAt n x = (f z).coeff n := by
    have h2 : ∀ᶠ z in 𝓝[D] t, ∀ n ∈ Finset.Ioc (-N) Nmax, ∀ c ∈ S.moduli (γ z),
        (S.curve c).smoothedEuler = n → c ∈ ⋃ d ∈ K, Ω d := by
      refine (eventually_all_finset _).2 fun n hn => Eventually.filter_mono
        (nhdsWithin_mono t hD) (S.eventually_subset_of_isCompact (hK n)
          (isOpen_biUnion hΩo) fun c hc hcn => ?_)
      obtain ⟨d, hd, hcd⟩ := mem_iUnion₂.1
        (hcov ⟨hc, by rw [hcn]; exact (Finset.mem_Ioc.1 hn).1⟩)
      exact mem_iUnion₂.2 ⟨d, hd, hCΩ d hd hcd⟩
    filter_upwards [(eventually_all_finset K).2 fun c hc =>
      hloc c hc, h2, self_mem_nhdsWithin] with
      z hz hin hzD
    obtain ⟨link, hlink, hcoeff⟩ := hf z hzD
    have hterm : ∀ c ∈ K, (Ω c ∩ S.moduli (γ z)).Finite ∧
        (∑ᶠ x ∈ Ω c ∩ S.moduli (γ z), S.termWith k (γ z) x (link x)) - P c ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) :=
      fun c hc => hz c hc link fun x hx =>
        ⟨(hgood z hzD x hx.2).1, (hgood z hzD x hx.2).2.1, hlink x hx.2⟩
    refine ⟨∑ c ∈ K, ∑ᶠ x ∈ Ω c ∩ S.moduli (γ z), S.termWith k (γ z) x (link x),
      ?_, fun n hn => ?_⟩
    · have := Submodule.sum_mem _ fun c hc => (hterm c hc).2
      convert this using 1
      exact (Finset.sum_sub_distrib (fun c => ∑ᶠ x ∈ Ω c ∩ S.moduli (γ z),
        S.termWith k (γ z) x (link x)) P).symm
    · have hdisj' : (↑K : Set S.Point).PairwiseDisjoint fun c => Ω c ∩ S.moduli (γ z) :=
        hΩdisj.mono fun c => inter_subset_left
      have hsum : ∑ c ∈ K, ∑ᶠ x ∈ Ω c ∩ S.moduli (γ z), S.termWith k (γ z) x (link x) =
          ∑ᶠ x ∈ (⋃ c ∈ (K : Set S.Point), Ω c ∩ S.moduli (γ z)),
            S.termWith k (γ z) x (link x) := by
        rw [finsum_mem_biUnion hdisj' K.finite_toSet fun c hc => (hterm c hc).1,
          finsum_mem_coe_finset]
      have hUfin : (⋃ c ∈ (K : Set S.Point), Ω c ∩ S.moduli (γ z)).Finite :=
        K.finite_toSet.biUnion fun c hc => (hterm c hc).1
      rw [hsum, AddMonoidHom.map_finsum_mem _ _ hUfin, hcoeff n,
        finsum_mem_def, finsum_mem_def]
      refine finsum_congr fun x => ?_
      simp only [Set.indicator_apply, coeffAt_termWith, mem_ofPred_eq]
      by_cases hx : x ∈ S.moduli (γ z) ∧ (S.curve x).smoothedEuler = -n
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hin _ (Finset.mem_Ioc.2
          ⟨show -N < -n by omega, hx.2 ▸ hN z (hD hzD) x hx.1⟩) x hx.1 hx.2)
        rw [if_pos (mem_biUnion (t := fun c => Ω c ∩ S.moduli (γ z)) (Finset.mem_coe.2 hd)
          ⟨hxd, hx.1⟩), if_pos hx, if_pos (by rw [hx.2]; omega)]
      · rw [if_neg hx]
        split_ifs with hmem hdeg
        · obtain ⟨d, hd, -, hxm⟩ := mem_iUnion₂.1 hmem
          exact absurd ⟨hxm, by omega⟩ hx
        · rfl
        · rfl
  have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense ht)
  obtain ⟨z₁, x₁, hx₁, hc₁⟩ := hev.exists
  refine ⟨f z₁, hev.mono fun z hz => ?_⟩
  obtain ⟨x, hx, hc⟩ := hz
  refine ⟨_, linearCombination_mem_span_relators (x := x - x₁) ?_, fun n hn =>
    (coeff_linearCombination _ n).trans ((map_sub (coeffAt n) x x₁).trans
      (by rw [hc n hn, hc₁ n hn]; rfl))⟩
  convert Submodule.add_mem _ hx (Submodule.smul_mem _ (-1 : Scalars M) hx₁) using 1
  rw [neg_one_smul (R := Scalars M) (x₁ - ∑ c ∈ K, P c)]
  abel

end SkeinsOnBranes.WeightedScheme

end
