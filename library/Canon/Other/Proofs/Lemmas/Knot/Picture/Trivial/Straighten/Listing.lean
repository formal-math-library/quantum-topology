import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Slices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Steadily descending tangles are descending arcs

The pieces of a steadily descending tangle of arcs in a slice, each a path on a component of the
link that cuts out the slice, are intervals of parameters of that link, read forwards or
backwards.

## Main results

* `Link.exists_param`: a path on a link is a path of parameters of one component;
* `LinkCobordism.IsSteadyListing.exists_descendingArcs`;
* `LinkCobordism.IsSteadilyDescendingOver.exists_descendingArcs`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff unitInterval

namespace Canon

namespace Link

/-- A path on a link is a continuous path of parameters of one of its components. -/
theorem exists_param (L : Link) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ContinuousOn g (Icc 0 1)) (himg : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ L.image) :
    ∃ (i : Fin L.numComponents) (τ : ℝ → ℝ), ContinuousOn τ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, L.curve i (τ u) = g u := by
  obtain ⟨i, hi⟩ := L.exists_subset_range (isPreconnected_Icc.image g hg)
    ((nonempty_Icc.2 zero_le_one).image g) (image_subset_iff.2 himg)
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set f : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3) := (L.periodic i).lift with hf
  have hfc : Continuous f := continuous_coinduced_dom.2 (L.smooth i).continuous
  have hfi : Injective f := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    intro h
    obtain ⟨-, k, hk⟩ := L.eq_imp i i a b h
    exact (QuotientAddGroup.eq).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩)
  have hex : ∀ u : I, ∃ x, f x = g u := fun u => by
    obtain ⟨s, hs⟩ := hi ⟨u, u.2, rfl⟩
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [(hfc.isClosedEmbedding hfi).isEmbedding.continuous_iff]
    exact (hg.comp_continuous continuous_subtype_val fun u => u.2).congr fun u => (hφ u).symm
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (φ 0)
  set P := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath ⟨φ, hφc⟩ e he.symm with hP
  refine ⟨i, IccExtend zero_le_one P, P.continuous.Icc_extend'.continuousOn, fun u hu => ?_⟩
  rw [IccExtend_of_mem _ _ hu, ← hφ ⟨u, hu⟩]
  exact congrArg f (congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts _ _ he.symm)
    ⟨u, hu⟩)

end Link

namespace LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t r : ℝ} {c : ℝ × ℝ}

/-- The velocity of a slice is a horizontal tangent vector of the surface. -/
private lemma velocity_mem (hL : T.IsSliceAt t L) (i : Fin L.numComponents) (s : ℝ) :
    ((deriv (L.curve i) s, 0) : SpaceTime) ∈ tangentSpan T.carrier (L.curve i s, t) := by
  obtain ⟨w, -, hpos⟩ := hL.2 i s
  exact (mem_tangentSpan_of_isPositiveFrame T hpos).2

private lemma deriv_shadow_eq (L : Link) (i : Fin L.numComponents) (s : ℝ) :
    deriv (L.shadow i) s = shadowPoint (deriv (L.curve i) s, 0) := by
  have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv

/-- Where the surface has no vertical tangent vector the shadow of its slice moves. -/
theorem IsSliceAt.deriv_shadow_ne_zero (hL : T.IsSliceAt t L) {i : Fin L.numComponents} {s : ℝ}
    (h : T.HasNoVerticalTangent (L.curve i s, t)) : deriv (L.shadow i) s ≠ 0 := fun e =>
  L.deriv_ne_zero i s
    (congrArg Prod.fst (h _ (velocity_mem hL i s) rfl (deriv_shadow_eq L i s ▸ e)))

/-- The rim is crossed transversally by a slice: its shadow moves away from or towards the centre
there. -/
theorem radialSpeed_ne_zero (hL : T.IsSliceAt t L)
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    {i : Fin L.numComponents} {s : ℝ} (hs : L.sqDist c i s = r ^ 2) :
    L.radialSpeed c i s ≠ 0 := fun h0 => by
  refine L.deriv_ne_zero i s (congrArg Prod.fst (htr (L.curve i s, t)
    (hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) rfl hs _ (velocity_mem hL i s) rfl ?_))
  rw [Link.radialSpeed, deriv_shadow_eq] at h0
  exact h0

/-- A path of a steady listing read as a monotone parameter of a component: where its shadow
stops, the height grows in the direction of the path. -/
theorem steady_of_strictMonoOn {m : ℕ} {closed : Finset (Fin m)}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : T.IsSteadyListing t c r closed γ)
    (hL : T.IsSliceAt t L) {i : Fin m} {k : Fin L.numComponents} {τ : ℝ → ℝ} {d : ℝ}
    (hτc : ContinuousOn τ (Icc 0 1)) (hτ : ∀ u ∈ Icc (0 : ℝ) 1, L.curve k (τ u) = γ i u)
    (hmono : StrictMonoOn (fun u => d * τ u) (Icc 0 1)) (hd : d = 1 ∨ d = -1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (L.shadow k) (τ u) ≠ 0 ∨ 0 < d * deriv (fun x => L.curve k x 2) (τ u) := by
  have hv := velocity_mem hL k (τ u)
  have hD := ((L.smooth k).differentiable (by simp) (τ u)).hasDerivAt
  have hz : deriv (fun x => L.curve k x 2) (τ u) = deriv (L.curve k) (τ u) 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt _ hD).deriv
  rcases hγ.2 i u hu with hnv | ⟨-, hlevel, δ, hδ, hup⟩
  · refine .inl fun e => L.deriv_ne_zero k (τ u) ?_
    rw [deriv_shadow_eq] at e
    rw [← hτ u hu] at hnv
    exact congrArg Prod.fst (hnv _ hv rfl e)
  · refine .inr ?_
    have hne : deriv (fun x => L.curve k x 2) (τ u) ≠ 0 := by
      rw [hz]
      rw [← hτ u hu] at hlevel
      exact fun e => L.deriv_ne_zero k (τ u) (congrArg Prod.fst (hlevel _ hv rfl e))
    refine lt_of_le_of_ne ?_ (mul_ne_zero (by rcases hd with rfl | rfl <;> norm_num) hne).symm
    set l : Filter ℝ := 𝓝[Icc 0 1 \ {u}] u with hl
    have hbot : NeBot l := by
      rw [hl, ← mem_closure_iff_nhdsWithin_neBot]
      rcases hu.2.lt_or_eq with h' | h'
      · exact closure_mono (show Ioo u 1 ⊆ Icc 0 1 \ {u} from fun x hx =>
          ⟨⟨hu.1.trans hx.1.le, hx.2.le⟩, hx.1.ne'⟩)
          (by rw [closure_Ioo h'.ne]; exact left_mem_Icc.2 h'.le)
      · exact closure_mono (show Ioo 0 u ⊆ Icc 0 1 \ {u} from fun x hx =>
          ⟨⟨hx.1.le, hx.2.le.trans hu.2⟩, hx.2.ne⟩)
          (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ u)]; exact right_mem_Icc.2 hu.1)
    have hto : Tendsto τ l (𝓝[≠] τ u) := tendsto_nhdsWithin_iff.2
      ⟨(hτc u hu).mono_left (nhdsWithin_mono _ sdiff_subset), eventually_nhdsWithin_of_forall
        fun x hx e => hx.2 (hmono.injOn hx.1 hu (congrArg (d * ·) e))⟩
    have hslope := (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
      hD).tendsto_slope.comp hto).const_mul d
    refine ge_of_tendsto (by simpa [hz] using hslope) ?_
    have hwin : Icc (u - δ) (u + δ) ∈ l :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [hwin, self_mem_nhdsWithin] with x hx hx'
    simp only [Function.comp_apply, slope_def_field]
    rw [hτ x hx'.1, hτ u hu]
    have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
    rw [show d * ((γ i x 2 - γ i u 2) / (τ x - τ u)) =
      (γ i x 2 - γ i u 2) / (d * τ x - d * τ u) by
        rw [← mul_sub, div_mul_eq_div_div, mul_div_assoc', mul_comm (d)]
        congr 1
        rw [eq_div_iff (by intro e; simp [e] at hd2), mul_assoc, hd2, mul_one]]
    have hu' : u ∈ Icc 0 1 ∩ Icc (u - δ) (u + δ) := ⟨hu, by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (show x ≠ u from hx'.2) with h' | h'
    · exact div_nonneg_of_nonpos (by linarith [hup ⟨hx'.1, hx⟩ hu' h'])
        (by linarith [hmono hx'.1 hu h'])
    · exact div_nonneg (by linarith [hup hu' ⟨hx'.1, hx⟩ h'])
        (by linarith [hmono hu hx'.1 h'])

/-- The pieces of a steady listing that are not circles give descending arcs of any link made of
the components on which they lie, in the order of the listing; its rim is crossed transversally
and at no crossing. -/
theorem IsSteadyListing.exists_descendingArcs_sublink {m' m₀ : ℕ} {closed : Finset (Fin m₀)}
    {γ' : Fin m₀ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsSteadyListing t c r closed γ')
    (hL : T.IsSliceAt t L) (hr : 0 < r)
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q)
    {L' : Link} {f : Fin L'.numComponents → Fin L.numComponents} (hf : Injective f)
    (hcurve : ∀ k, L'.curve k = L.curve (f k)) (e : Fin m' ↪o Fin m₀)
    (he : ∀ i, i ∈ range e ↔ i ∉ closed)
    (himage : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, γ' (e j) u ∈ L'.image)
    (hoff : ∀ i ∈ closed, ∀ u ∈ Icc (0 : ℝ) 1, γ' i u ∉ L'.image) :
    ∃ A : L'.DescendingArcs c r m', ∀ j,
      L'.curve (A.comp j) '' Icc (A.lo j) (A.hi j) = γ' (e j) '' Icc 0 1 ∧
        (L'.curve (A.comp j) (A.lo j) = γ' (e j) 0 ∧ L'.curve (A.comp j) (A.hi j) = γ' (e j) 1 ∨
          L'.curve (A.comp j) (A.lo j) = γ' (e j) 1 ∧
            L'.curve (A.comp j) (A.hi j) = γ' (e j) 0) := by
  obtain ⟨hγ, hlist⟩ := h
  have hclosed : ∀ j, e j ∉ closed := fun j => (he _).1 ⟨j, rfl⟩
  have hshadow : ∀ k, L'.shadow k = L.shadow (f k) := fun k => funext fun s => by
    simp only [Link.shadow, hcurve]
  have hmem : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ' (e j) u, t) ∈ T.carrier ∧ (γ' (e j) u 0, γ' (e j) u 1) ∈ roundDisc c r := fun j u hu =>
    hγ.cover.symm.subset (mem_iUnion.2 ⟨e j, u, hu, rfl⟩)
  have hcar : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hrim : ∀ i s, L'.sqDist c i s = r ^ 2 → L'.radialSpeed c i s ≠ 0 := fun i s hs => by
    simpa only [Link.radialSpeed, hshadow] using radialSpeed_ne_zero hL htr (i := f i) (s := s)
      (by simpa only [Link.sqDist, hshadow] using hs)
  choose comp τ hτc hτ using fun j => L'.exists_param (hγ.continuousOn (e j)) (himage j)
  have heq : ∀ j j', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      L'.curve (comp j) (τ j u) = L'.curve (comp j') (τ j' v) → j = j' ∧ u = v :=
    fun j j' u hu v hv h => by
    rw [hτ j u hu, hτ j' v hv] at h
    obtain ⟨h1, h2 | ⟨h2, -⟩⟩ := hγ.eq_imp _ _ u hu v hv h
    exacts [⟨e.injective h1, h2⟩, absurd h2 (hclosed j)]
  have hinjτ : ∀ j, InjOn (τ j) (Icc 0 1) := fun j u hu v hv h =>
    (heq j j u hu v hv (by rw [h])).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set lo := fun j => min (τ j 0) (τ j 1) with hlo
  set hi := fun j => max (τ j 0) (τ j 1) with hhi
  set dir := fun j => if τ j 0 < τ j 1 then (1 : ℝ) else -1 with hdir
  -- the lift is a monotone bijection onto the interval of parameters
  have hmono : ∀ j, StrictMonoOn (fun u => dir j * τ j u) (Icc 0 1) := fun j => by
    rcases lt_or_gt_of_ne (fun e => zero_ne_one (hinjτ j h0 h1 e)) with h | h
    · simp only [hdir, h, if_true, one_mul]
      exact (hτc j).strictMonoOn_of_injOn_Icc zero_le_one h.le (hinjτ j)
    · simp only [hdir, h.not_gt, if_false, neg_one_mul]
      exact ((hτc j).strictAntiOn_of_injOn_Icc zero_le_one h.le (hinjτ j)).neg
  have hrange : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, τ j u ∈ Icc (lo j) (hi j) := fun j u hu => by
    have e0 := (hmono j).monotoneOn h0 hu hu.1
    have e1 := (hmono j).monotoneOn hu h1 hu.2
    simp only [hdir] at e0 e1
    split_ifs at e0 e1 with h
    · simp only [hlo, hhi, min_eq_left h.le, max_eq_right h.le]; constructor <;> linarith
    · simp only [hlo, hhi, min_eq_right (le_of_not_gt h), max_eq_left (le_of_not_gt h)]
      constructor <;> linarith
  have hsurj : ∀ j, ∀ s ∈ Icc (lo j) (hi j), ∃ u ∈ Icc (0 : ℝ) 1, τ j u = s := fun j s hs => by
    have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := τ j)
      (by rw [uIcc_of_le zero_le_one]; exact hτc j) hs
    rwa [uIcc_of_le zero_le_one] at this
  have hend : ∀ j, ∀ s ∈ ({lo j, hi j} : Set ℝ), L'.sqDist c (comp j) s = r ^ 2 := by
    intro j s hs
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ({0, 1} : Set ℝ), τ j u = s := by
      rcases hs with rfl | rfl
      · rcases min_choice (τ j 0) (τ j 1) with e | e
        exacts [⟨0, .inl rfl, e.symm⟩, ⟨1, .inr rfl, e.symm⟩]
      · rcases max_choice (τ j 0) (τ j 1) with e | e
        exacts [⟨0, .inl rfl, e.symm⟩, ⟨1, .inr rfl, e.symm⟩]
    have := hγ.rim (e j) (hclosed j) u hu
    rw [← hτ j u (by rcases hu with rfl | rfl <;> [exact h0; exact h1])] at this
    exact this
  have hle : ∀ j, ∀ s ∈ Icc (lo j) (hi j), L'.sqDist c (comp j) s ≤ r ^ 2 := fun j s hs => by
    obtain ⟨u, hu, rfl⟩ := hsurj j s hs
    have := (hmem j u hu).2
    rw [← hτ j u hu] at this
    exact this
  have hlohi : ∀ j, lo j < hi j := fun j =>
    min_lt_max.2 fun e => zero_ne_one (hinjτ j h0 h1 e)
  refine ⟨{
    comp := comp
    lo := lo
    hi := hi
    dir := dir
    dir_eq := fun j => by simp only [hdir]; split_ifs <;> simp
    radius_pos := hr
    lo_lt := hlohi
    hi_lt := fun j => ?_
    cover := fun i s hs => ?_
    inj := fun j j' s hs u hu h => ?_
    mem_open := fun j s hs => ?_
    sqDist_lo := fun j => hend j _ (.inl rfl)
    sqDist_hi := fun j => hend j _ (.inr rfl)
    speed_lo := fun j => ?_
    speed_hi := fun j => ?_
    rim_injective := fun j j' s hs u hu h => ?_
    later_higher := fun j j' s hs u hu hord h => ?_
    steady := fun j s hs => ?_ }, fun j => ?_⟩
  rotate_right
  · refine ⟨?_, ?_⟩
    swap
    · simp only [hlo, hhi]
      rcases le_total (τ j 0) (τ j 1) with g | g
      · exact .inl ⟨by rw [min_eq_left g]; exact hτ j 0 h0, by rw [max_eq_right g]; exact hτ j 1 h1⟩
      · exact .inr ⟨by rw [min_eq_right g]; exact hτ j 1 h1, by rw [max_eq_left g]; exact hτ j 0 h0⟩
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hsurj j s hs
      exact ⟨u, hu, (hτ j u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hrange j u hu, hτ j u hu⟩
  · by_contra! hge
    obtain ⟨u, hu, e⟩ := hsurj j (lo j + 1) ⟨by linarith, hge⟩
    obtain ⟨v, hv, e'⟩ := hsurj j (lo j) (left_mem_Icc.2 (hlohi j).le)
    have := (heq j j u hu v hv (by rw [e, e', L'.periodic])).2
    rw [this, e'] at e
    linarith
  · obtain ⟨i₀, u, hu, e'⟩ := mem_iUnion.1 (hγ.cover.subset
      (show L'.curve i s ∈ _ from ⟨by rw [hcurve]; exact hcar _ _, hs⟩))
    obtain ⟨j, rfl⟩ := (he i₀).2 fun hi => hoff i₀ hi u hu (e' ▸ mem_iUnion.2 ⟨i, s, rfl⟩)
    rw [← hτ j u hu] at e'
    obtain ⟨rfl, k, hk⟩ := L'.eq_imp (comp j) i (τ j u) s e'
    exact ⟨j, rfl, -k, by push_cast; rw [hk, add_neg_cancel_right]; exact hrange j u hu⟩
  · obtain ⟨a, ha, rfl⟩ := hsurj j s hs
    obtain ⟨b, hb, rfl⟩ := hsurj j' u hu
    obtain ⟨rfl, rfl⟩ := heq j j' a ha b hb h
    exact ⟨rfl, rfl⟩
  · refine (hle j s (Ioo_subset_Icc_self hs)).lt_of_ne fun he => hrim _ _ he ?_
    have hmax : IsLocalMax (L'.sqDist c (comp j)) s := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact (hle j x (Ioo_subset_Icc_self hx)).trans he.ge
    linarith [hmax.hasDerivAt_eq_zero (L'.hasDerivAt_sqDist_self c (comp j) s)]
  · refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (hrim _ _ (hend j _ (.inl rfl)))
    have hev := (L'.hasDerivAt_sqDist_self c (comp j) (lo j)).tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE (lo j)) |>.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith))
    obtain ⟨x, hx, hx1, hx2⟩ := (hev.and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hlohi j))))).exists
    rw [slope_def_field, hend j _ (.inl rfl), div_pos_iff] at hx
    have hx1 : lo j < x := hx1
    rcases hx with ⟨a, -⟩ | ⟨-, b⟩ <;> linarith [hle j x ⟨hx1.le, hx2.le⟩]
  · refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (hrim _ _ (hend j _ (.inr rfl))).symm
    have hev := (L'.hasDerivAt_sqDist_self c (comp j) (hi j)).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE (hi j)) |>.eventually (gt_mem_nhds (show _ < (0 : ℝ) by linarith))
    obtain ⟨x, hx, hx1, hx2⟩ := (hev.and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (hlohi j))))).exists
    rw [slope_def_field, hend j _ (.inr rfl), div_neg_iff] at hx
    have hx1 : x < hi j := hx1
    rcases hx with ⟨a, -⟩ | ⟨-, b⟩ <;> linarith [hle j x ⟨hx2.le, hx1.le⟩]
  · have hs' : s ∈ Icc (lo j) (hi j) := by
      rcases hs with rfl | rfl <;> simp [(hlohi j).le]
    have hu' : u ∈ Icc (lo j') (hi j') := by
      rcases hu with rfl | rfl <;> simp [(hlohi j').le]
    obtain ⟨a, ha, rfl⟩ := hsurj j s hs'
    obtain ⟨b, hb, rfl⟩ := hsurj j' u hu'
    have e' : ((L'.curve (comp j) (τ j a), t) : SpaceTime) = (L'.curve (comp j') (τ j' b), t) :=
      hinj _ (by rw [hcurve]; exact hcar _ _) _ (by rw [hcurve]; exact hcar _ _) rfl
        (hend j _ hs) rfl h
    obtain ⟨rfl, rfl⟩ := heq j j' a ha b hb (congrArg Prod.fst e')
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hsurj j s hs
    obtain ⟨b, hb, rfl⟩ := hsurj j' u hu
    have hord' : j < j' ∨ j = j' ∧ a < b := hord.imp_right fun ⟨e, h'⟩ => by
      subst e; exact ⟨rfl, ((hmono j).lt_iff_lt ha hb).1 h'⟩
    rw [hτ j a ha, hτ j' b hb]
    refine hγ.later_higher (e j) (e j') a ha b hb
      (hord'.imp e.lt_iff_lt.2 (And.imp_left (congrArg e))) ?_ fun e => ?_
    · rw [← hτ j a ha, ← hτ j' b hb]; exact h
    · obtain ⟨rfl, rfl⟩ := heq j j' a ha b hb (by rw [hτ j a ha, hτ j' b hb, e])
      rcases hord' with h' | ⟨-, h'⟩ <;> exact lt_irrefl _ h'
  · obtain ⟨u, hu, rfl⟩ := hsurj j s hs
    have := steady_of_strictMonoOn ⟨hγ, hlist⟩ (i := e j) hL (k := f (comp j)) (τ := τ j) (d := dir j) (hτc j)
      (fun v hv => (congrFun (hcurve _) _).symm.trans (hτ j v hv)) (hmono j)
      (by simp only [hdir]; split_ifs <;> simp) hu
    simpa only [hshadow, hcurve] using this

/-- A steady listing of arcs in a slice, its rim crossed transversally and at no crossing, gives
descending arcs of the link that cuts out the slice, in the same order, through the same points
and between the same ends. -/
theorem IsSteadyListing.exists_descendingArcs {m : ℕ}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsSteadyListing t c r ∅ γ)
    (hL : T.IsSliceAt t L) (hr : 0 < r)
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q) :
    ∃ A : L.DescendingArcs c r m, ∀ j,
      L.curve (A.comp j) '' Icc (A.lo j) (A.hi j) = γ j '' Icc 0 1 ∧
        (L.curve (A.comp j) (A.lo j) = γ j 0 ∧ L.curve (A.comp j) (A.hi j) = γ j 1 ∨
          L.curve (A.comp j) (A.lo j) = γ j 1 ∧ L.curve (A.comp j) (A.hi j) = γ j 0) :=
  h.exists_descendingArcs_sublink hL hr htr hinj injective_id (fun _ => rfl)
    (RelEmbedding.refl _) (fun i => iff_of_true ⟨i, rfl⟩ (Finset.notMem_empty i))
    (fun j u hu => hL.1.subset (h.1.cover.symm.subset (mem_iUnion.2 ⟨j, u, hu, rfl⟩)).1)
    fun i hi => absurd hi (Finset.notMem_empty i)

/-- A steadily descending tangle of arcs in a slice, its rim crossed transversally and at no
crossing, gives descending arcs of the link that cuts out the slice. -/
theorem IsSteadilyDescendingOver.exists_descendingArcs
    (h : T.IsSteadilyDescendingOver t c r 0) (hL : T.IsSliceAt t L) (hr : 0 < r)
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q) :
    ∃ m, Nonempty (L.DescendingArcs c r m) := by
  obtain ⟨m, closed, γ, hn, hγ⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hn
  exact ⟨m, ⟨(IsSteadyListing.exists_descendingArcs hγ hL hr htr hinj).choose⟩⟩

end LinkCobordism

end Canon

end
