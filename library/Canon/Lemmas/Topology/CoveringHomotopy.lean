import Canon.Lemmas.Topology.ClassifyingMap

/-!
# The covering homotopy theorem for principal bundles

Let `f` be an equivariant map from a principal bundle `p` over a paracompact normal base `M` to a
principal bundle `π`, and let `h` be a homotopy that starts at the map of bases of `f`.  Then the
end of `h` is again the map of bases of an equivariant map from `p` to `π`.

Near each point of `M` the homotopy lifts to the total space of `π`, and along such a lift the
values of `f` are carried from one time to another.  A countable family of these lifts, with a
subordinate partition of unity, moves `f` to the end of the homotopy in a locally finite sequence
of steps.

So a map homotopic to a classifying map of a bundle is a classifying map of it, and two principal
bundles over `M` are isomorphic exactly when their classifying maps are homotopic.

## Main results

* `IsPrincipalBundle.exists_continuousMap_smul_of_homotopy`: the covering homotopy theorem.
* `IsPrincipalBundle.IsClassifyingMap.of_homotopic`
* `IsPrincipalBundle.IsClassifyingMap.homotopic_iff_exists_homeomorph`
-/

open Set Topology unitInterval

namespace IsPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {P B M E : Type*}
  [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace E]
  [MulAction G P] [MulAction G E] {π : P → B} {p : E → M}

/-- In a principal bundle the group element that carries a point to another point of its fibre
depends continuously on the two points. -/
theorem exists_division (h : IsPrincipalBundle G π) :
    ∃ d : P × P → G, (∀ x (g : G), d (x, g • x) = g) ∧ ContinuousOn d {z | π z.1 = π z.2} := by
  have hg (z : P × P) : ∃ g : G, ∀ g' : G, g' • z.1 = z.2 → g = g' := by
    by_cases hz : ∃ g : G, g • z.1 = z.2
    · refine hz.imp fun g hg g' hg' ↦ inv_mul_eq_one.1 (h.eq_one_of_smul_eq (p := z.1) ?_)
      rw [mul_smul, hg', ← hg, inv_smul_smul]
    · exact ⟨1, fun g hg ↦ absurd ⟨g, hg⟩ hz⟩
  choose d hd using hg
  refine ⟨d, fun x g ↦ hd _ g rfl, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨e, hx, he⟩ := h.exists_leftChart (π z₀.1)
  have h₁ : z₀.1 ∈ e.source := e.mem_source.2 hx
  have h₂ : z₀.2 ∈ e.source := e.mem_source.2 (hz₀ ▸ hx)
  have hde (z : P × P) (hz : π z.1 = π z.2) (hz₁ : z.1 ∈ e.source) :
      d z = (e z.2).2 * ((e z.1).2)⁻¹ := by
    obtain ⟨g, hg⟩ := h.exists_smul_eq hz
    rw [hd z g hg, ← hg, (he _ hz₁ _).2, mul_inv_cancel_right]
  have hc : ContinuousAt (fun z : P × P ↦ (e z.2).2 * ((e z.1).2)⁻¹) z₀ :=
    (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.snd) (e.continuousAt h₂)
      continuousAt_snd)).mul (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.fst)
        (e.continuousAt h₁) continuousAt_fst)).inv
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (hde z₀ hz₀ h₁)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((e.open_source.preimage continuous_fst).mem_nhds h₁)] with z hz hz₁ using hde z hz hz₁

omit [IsTopologicalGroup G] in
/-- A homotopy into the base of a principal bundle lifts near each point of the parameter space. -/
theorem exists_local_lift (hπ : IsPrincipalBundle G π) (h : C(M × I, B)) (m₀ : M) :
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧ ∃ L : M × I → P, ContinuousOn L (U ×ˢ univ) ∧
      ∀ m ∈ U, ∀ s, π (L (m, s)) = h (m, s) := by
  classical
  choose e he _ using hπ
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun b ↦ (fun s ↦ h (m₀, s)) ⁻¹' (e b).baseSet)
    (fun b ↦ (e b).open_baseSet.preimage (by fun_prop))
    fun s _ ↦ mem_iUnion.2 ⟨h (m₀, s), he _⟩
  suffices H : ∀ n, ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧ ∃ L : M × I → P,
      ContinuousOn L (U ×ˢ Iic (t n)) ∧ ∀ m ∈ U, ∀ s ≤ t n, π (L (m, s)) = h (m, s) by
    obtain ⟨U, hU, hm, L, hL, hLh⟩ := H N
    rw [hN N le_rfl] at hL hLh
    exact ⟨U, hU, hm, L, hL.mono fun x hx ↦ ⟨hx.1, unitInterval.le_one'⟩,
      fun m hm s ↦ hLh m hm s unitInterval.le_one'⟩
  intro n
  induction n with
  | zero =>
    let e₀ := e (h (m₀, 0))
    refine ⟨{m | h (m, 0) ∈ e₀.baseSet}, e₀.open_baseSet.preimage (by fun_prop), he _,
      fun x ↦ e₀.toOpenPartialHomeomorph.symm (h (x.1, 0), 1), ?_, fun m hm s hs ↦ ?_⟩
    · exact e₀.toOpenPartialHomeomorph.continuousOn_symm.comp (by fun_prop)
        fun x hx ↦ e₀.mem_target.2 hx.1
    · obtain rfl : s = 0 := le_antisymm (ht0 ▸ hs) unitInterval.nonneg'
      exact e₀.proj_symm_apply' hm
  | succ n ih =>
    obtain ⟨U, hU, hm, L, hL, hLh⟩ := ih
    obtain ⟨b, hb⟩ := ht n
    obtain ⟨V, W, hV, hW, hmV, htW, hVW⟩ := generalized_tube_lemma (isCompact_singleton (x := m₀))
      (isCompact_Icc (a := t n) (b := t (n + 1))) ((e b).open_baseSet.preimage h.continuous)
      (by rintro ⟨m, s⟩ ⟨rfl, hs⟩; exact hb hs)
    refine ⟨U ∩ V, hU.inter hV, ⟨hm, hmV rfl⟩, fun x ↦ if x.2 ≤ t n then L x else
      (e b).toOpenPartialHomeomorph.symm (h x, (e b (L (x.1, t n))).2), ?_, fun m hm s hs ↦ ?_⟩
    · have hW' (x : M × I) (hx : x ∈ (U ∩ V) ×ˢ Iic (t (n + 1)) ∩ {x | t n ≤ x.2}) :
          h x ∈ (e b).baseSet := hVW ⟨hx.1.1.2, htW ⟨hx.2, hx.1.2⟩⟩
      have hL' (m : M) (hm : m ∈ U ∩ V) : L (m, t n) ∈ (e b).source :=
        (e b).mem_source.2 (hLh m hm.1 _ le_rfl ▸ hVW ⟨hm.2, htW ⟨le_rfl, htm n.le_succ⟩⟩)
      refine ContinuousOn.if (fun x hx ↦ ?_) (hL.mono fun x hx ↦ ⟨hx.1.1.1, ?_⟩) ?_
      · obtain ⟨m, s⟩ := x
        obtain rfl : s = t n := frontier_le_subset_eq continuous_snd continuous_const hx.2
        rw [← hLh m hx.1.1.1 _ le_rfl, (e b).symm_apply_mk_proj (hL' m hx.1.1)]
      · exact (isClosed_le continuous_snd continuous_const).closure_subset hx.2
      · refine ((e b).toOpenPartialHomeomorph.continuousOn_symm.comp
          (h.continuous.continuousOn.prodMk (continuous_snd.comp_continuousOn
            ((e b).continuousOn_toFun.comp (hL.comp (by fun_prop)
              fun x hx ↦ ⟨hx.1.1.1, mem_Iic.2 le_rfl⟩) fun x hx ↦ hL' _ hx.1.1)))
          fun x hx ↦ (e b).mem_target.2 (hW' x hx)).mono (inter_subset_inter_right _ ?_)
        simp only [not_le]
        exact closure_lt_subset_le continuous_const continuous_snd
    · show π (if s ≤ t n then _ else _) = _
      split_ifs with hs'
      · exact hLh m hm.1 s hs'
      · exact (e b).proj_symm_apply' (hVW ⟨hm.2, htW ⟨(not_le.1 hs').le, hs⟩⟩)

/-- **The covering homotopy theorem for principal bundles.** Let `f` be an equivariant map from a
principal bundle over a paracompact normal base to a principal bundle.  If a homotopy starts at the
map of bases of `f`, then the map at its end is the map of bases of an equivariant map too. -/
theorem exists_continuousMap_smul_of_homotopy [NormalSpace M] [ParacompactSpace M]
    (hp : IsPrincipalBundle G p) (hπ : IsPrincipalBundle G π) (h : C(M × I, B)) (f : C(E, P))
    (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) (hfh : ∀ e, π (f e) = h (p e, 0)) :
    ∃ f' : C(E, P), (∀ (g : G) (e : E), f' (g • e) = g • f' e) ∧
      ∀ e, π (f' e) = h (p e, 1) := by
  classical
  have := hπ.continuousSMul
  obtain ⟨d, hd, hdc⟩ := hπ.exists_division
  choose U hU hmU L hL hLh using hπ.exists_local_lift h
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    fun m _ ↦ mem_iUnion.2 ⟨m, hmU m⟩
  obtain ⟨r, W, j, hr0, hrpos, hrfin, hW, hrW, hj⟩ := ρ.exists_seq_refinement
  -- the lifts over the sets of the countable cover
  let l (n : ℕ) (x : M × I) : P := L (j n x.1) x
  have hjU (n : ℕ) (m : M) (hm : m ∈ W n) : m ∈ U (j n m) :=
    hρ _ (subset_tsupport _ (hj n m hm).1)
  have hl (n : ℕ) : ContinuousOn (l n) (W n ×ˢ univ) := fun x hx ↦ by
    refine ContinuousAt.continuousWithinAt (((hL (j n x.1)).continuousAt
      (((hU _).prod isOpen_univ).mem_nhds ⟨hjU n _ hx.1, trivial⟩)).congr ?_)
    filter_upwards [continuousAt_fst.eventually (hj n _ hx.1).2] with y hy
    simp only [l, hy]
  have hlh (n : ℕ) (m : M) (hm : m ∈ W n) (s : I) : π (l n (m, s)) = h (m, s) :=
    hLh _ m (hjU n m hm) s
  -- the time `τ n` reached before the step `n`
  have hfin : LocallyFinite fun n ↦ Function.support (r n) := fun m ↦ by
    obtain ⟨V, hV, N, hN⟩ := hrfin m
    refine ⟨V, hV, (finite_lt_nat N).subset fun n ⟨y, hy, hyV⟩ ↦ ?_⟩
    exact not_le.1 fun hn ↦ hy (hN n hn y hyV)
  obtain ⟨τ, hτc, hτ0, hτs, hτ1⟩ : ∃ τ : ℕ → M → I, (∀ n, Continuous (τ n)) ∧ (∀ m, τ 0 m = 0) ∧
      (∀ n m, r n m = 0 → τ (n + 1) m = τ n m) ∧ ∀ m, ∀ᶠ n in Filter.atTop, τ n m = 1 := by
    have hR (m : M) : 0 < ∑ᶠ n, r n m := finsum_pos (fun n ↦ hr0 n m)
      ((hrpos m).imp fun n hn ↦ (hr0 n m).lt_of_ne' hn) (hfin.point_finite m)
    refine ⟨fun n m ↦ projIcc 0 1 zero_le_one ((∑ i ∈ Finset.range n, r i m) / ∑ᶠ n, r n m),
      fun n ↦ continuous_projIcc.comp (Continuous.div (by fun_prop)
        (continuous_finsum (fun n ↦ (r n).continuous) hfin) fun m ↦ (hR m).ne'), fun m ↦ ?_,
      fun n m hn ↦ ?_, fun m ↦ ?_⟩
    · simp
    · simp only [Finset.sum_range_succ, hn, add_zero]
    · obtain ⟨V, hV, N, hN⟩ := hrfin m
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [← finsum_eq_sum_of_support_subset (fun n ↦ r n m) (s := Finset.range n) fun i hi ↦
        Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h ↦
          hi (hN i (hn.trans h) m (mem_of_mem_nhds hV)))), div_self (hR m).ne']
      simp
  -- the map reached before the step `n`
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → E → P, F 0 = f ∧ ∀ n e, F (n + 1) e =
      if p e ∈ W n then d (l n (p e, τ n (p e)), F n e) • l n (p e, τ (n + 1) (p e)) else F n e :=
    ⟨fun n ↦ Nat.rec f (fun n Fn e ↦ if p e ∈ W n then
      d (l n (p e, τ n (p e)), Fn e) • l n (p e, τ (n + 1) (p e)) else Fn e) n, rfl, fun _ _ ↦ rfl⟩
  have hWr (n : ℕ) (m : M) (hm : m ∉ W n) : r n m = 0 := by
    by_contra hn
    exact hm (hrW n (subset_tsupport _ hn))
  have hFh (n : ℕ) (e : E) : π (F n e) = h (p e, τ n (p e)) := by
    induction n with
    | zero => rw [hF0, hτ0, hfh]
    | succ n ih =>
      rw [hFs]
      split_ifs with hm
      · rw [hπ.map_smul, hlh n _ hm]
      · rw [ih, hτs n _ (hWr n _ hm)]
  have hFl (n : ℕ) (e : E) (hm : p e ∈ W n) : ∃ g : G, g • l n (p e, τ n (p e)) = F n e :=
    hπ.exists_smul_eq ((hlh n _ hm _).trans (hFh n e).symm)
  have hstab (n : ℕ) (e : E) (h0 : r n (p e) = 0) : F (n + 1) e = F n e := by
    rw [hFs]
    split_ifs with hm
    · obtain ⟨g, hg⟩ := hFl n e hm
      rw [hτs n _ h0, ← hg, hd]
    · rfl
  have hFg (n : ℕ) (g : G) (e : E) : F n (g • e) = g • F n e := by
    induction n with
    | zero => rw [hF0, hf]
    | succ n ih =>
      rw [hFs, hFs, hp.map_smul, ih]
      split_ifs with hm
      · obtain ⟨g', hg'⟩ := hFl n e hm
        rw [← hg', ← mul_smul, hd, hd, mul_smul]
      · rfl
  have hFc (n : ℕ) : Continuous (F n) := by
    induction n with
    | zero => exact hF0 ▸ f.continuous
    | succ n ih =>
      refine continuous_iff_continuousAt.2 fun e ↦ ?_
      by_cases hm : p e ∈ W n
      · have ha (k : ℕ) : ContinuousOn (fun e ↦ l n (p e, τ k (p e))) (p ⁻¹' W n) :=
          (hl n).comp (hp.continuous.prodMk ((hτc k).comp hp.continuous)).continuousOn
            fun e he ↦ ⟨he, trivial⟩
        refine (((hdc.comp ((ha n).prodMk ih.continuousOn) fun e he ↦
          (hlh n _ he _).trans (hFh n e).symm).smul (ha (n + 1))).congr fun e he ↦ ?_).continuousAt
          (((hW n).preimage hp.continuous).mem_nhds hm)
        exact (hFs n e).trans (if_pos he)
      · refine ih.continuousAt.congr ?_
        filter_upwards [((isClosed_tsupport (r n)).isOpen_compl.preimage hp.continuous).mem_nhds
          fun h ↦ hm (hrW n h)] with e' he'
        exact (hstab n e' (image_eq_zero_of_notMem_tsupport he')).symm
  obtain ⟨Φ, hΦ⟩ := (LocallyFinite.subset (hfin.preimage_continuous hp.continuous)
    fun n e (he : F (n + 1) e ≠ F n e) h0 ↦ he (hstab n e h0)
      ).exists_forall_eventually_atTop_eventuallyEq
  refine ⟨⟨Φ, continuous_iff_continuousAt.2 fun e ↦ ?_⟩, fun g e ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hΦ e).exists
    exact (hFc n).continuousAt.congr hn
  · obtain ⟨n, hn, hn'⟩ := ((hΦ e).and (hΦ (g • e))).exists
    exact hn'.eq_of_nhds.symm.trans ((hFg n g e).trans (congrArg (g • ·) hn.eq_of_nhds))
  · obtain ⟨n, hn, hn'⟩ := ((hΦ e).and (hτ1 (p e))).exists
    exact (congrArg π hn.eq_of_nhds.symm).trans ((hFh n e).trans (by rw [hn']))

namespace IsClassifyingMap

variable [NormalSpace M] [ParacompactSpace M]

/-- A map homotopic to a classifying map of a principal bundle over a paracompact normal base is a
classifying map of the bundle. -/
theorem of_homotopic {γ₀ γ₁ : C(M, B)} (h₀ : IsClassifyingMap G π p γ₀) (h : γ₀.Homotopic γ₁) :
    IsClassifyingMap G π p γ₁ := by
  obtain ⟨hU, hp, f, hf, hc⟩ := h₀
  obtain ⟨H⟩ := h
  obtain ⟨f', hf', hc'⟩ := hp.exists_continuousMap_smul_of_homotopy
    (.of_isUniversalPrincipalBundle hU) (H.toContinuousMap.comp .prodSwap) f hf
    fun e ↦ (hc e).trans (H.apply_zero _).symm
  exact ⟨hU, hp, f', hf', fun e ↦ (hc' e).trans (H.apply_one _)⟩

/-- **Principal bundles are classified by homotopy classes.** Two principal bundles over one
paracompact normal base are isomorphic if and only if their classifying maps are homotopic. -/
theorem homotopic_iff_exists_homeomorph {E' : Type*} [TopologicalSpace E'] [MulAction G E']
    {p' : E' → M} {γ γ' : C(M, B)} (h : IsClassifyingMap G π p γ)
    (h' : IsClassifyingMap G π p' γ') :
    γ.Homotopic γ' ↔
      ∃ Φ : E ≃ₜ E', (∀ e : E, p' (Φ e) = p e) ∧ ∀ (g : G) (e : E), Φ (g • e) = g • Φ e := by
  refine ⟨fun H ↦ (h.of_homotopic H).exists_homeomorph h', fun ⟨Φ, hΦ, hΦg⟩ ↦ ?_⟩
  exact h.homotopic (h'.comp h.2.1 ⟨Φ, Φ.continuous⟩ hΦg (.id M) hΦ)

end IsClassifyingMap

end IsPrincipalBundle
