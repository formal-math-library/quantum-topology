import Canon.Other.Proofs.Lemmas.Analysis.TransversalMeeting
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReparam

/-!
# The code of a tangle with a generic projection

A generic projection of a tangle has finitely many double points, and the crossings, the ends and
the pieces between them make a code.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- A double point of an arc is no end. -/
lemma IsDoublePoint.mem_Ioo {a : Fin T.numArcs} {t : ℝ} (h : T.IsDoublePoint (.inl a, t))
    (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ b : Fin 2, t ≠ ((b : ℕ) : ℝ) := fun b e =>
    T.not_isDoublePoint_boundaryParam (stripBoundaryEquiv n m (T.endpoint (a, b)))
      (by simpa [boundaryParam, ← e] using h)
  exact ⟨ht.1.lt_of_ne' (by simpa using key 0), ht.2.lt_of_ne (by simpa using key 1)⟩

/-- In the domain a double point is a parameter with another one over it. -/
lemma isDoublePoint_iff_exists_ne {p : T.Component × ℝ} (hp : p.2 ∈ T.domain p.1) :
    T.IsDoublePoint p ↔ ∃ q, q.2 ∈ T.domain q.1 ∧ q ≠ p ∧ T.Meets q p := by
  refine ⟨fun ⟨q, hq, hne, hm⟩ => ⟨q, hq, fun e => hne ⟨congrArg Prod.fst e, 0, by simp [e]⟩, hm⟩,
    fun ⟨q, hq, hne, hm⟩ => ⟨q, hq, fun ⟨hc, k, hk⟩ => hne ?_, hm⟩⟩
  obtain ⟨c, t⟩ := p
  obtain ⟨d, s⟩ := q
  obtain rfl : d = c := hc
  refine Prod.ext rfl ?_
  simp only at hk hp hq
  rcases d with a | a
  · by_contra hts
    have hend : ∃ b b' : Fin 2, b ≠ b' ∧ s = ((b : ℕ) : ℝ) ∧ t = ((b' : ℕ) : ℝ) := by
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        exact ⟨1, 0, by decide, by simp; linarith [hp.1, hq.2], by simp; linarith [hp.1, hq.2]⟩
      · exact absurd (by simpa using hk.symm) hts
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        exact ⟨0, 1, by decide, by simp; linarith [hp.2, hq.1], by simp; linarith [hp.2, hq.1]⟩
    obtain ⟨b, b', hbb, rfl, rfl⟩ := hend
    have h₀ : T.arc a ((b : ℕ) : ℝ) 0 = T.arc a ((b' : ℕ) : ℝ) 0 := congrArg Prod.fst hm
    have h₂ : T.arc a ((b : ℕ) : ℝ) 2 = T.arc a ((b' : ℕ) : ℝ) 2 := congrArg Prod.snd hm
    rw [T.arc_endpoint, T.arc_endpoint] at h₀ h₂
    exact hbb (Prod.ext_iff.1 (T.endpoint.injective (tangleBoundaryPoint_shadow_injective h₀ h₂))).2
  · exact eq_of_mem_domain hq hp (k := -k) (by push_cast; linarith) (by simp)

/-- A generic projection has finitely many double points. -/
theorem IsGeneric.finite_doublePoints (hT : T.IsGeneric) :
    {p : T.Component × ℝ | p.2 ∈ T.domain p.1 ∧ T.IsDoublePoint p}.Finite := by
  let S (c d : T.Component) : Set (ℝ × ℝ) := {y | y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1 ∧
    T.shadow c y.1 = T.shadow d y.2 ∧ T.curve c y.1 ≠ T.curve d y.2}
  have hg := isGeneric_iff_isGenericOff.1 hT
  have hd : ∀ c, ContDiff ℝ ∞ (T.shadow c) := fun c =>
    T.shadow_eq c ▸ frontProjection.contDiff.comp (T.contDiff_curve c)
  have hS : ∀ c d, (S c d).Finite := fun c d => by
    refine ((isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun K : Set (ℝ × ℝ) => (K ∩ S c d).Finite) (by simp)
      (fun K K' hKK' h => h.subset (inter_subset_inter_left _ hKK'))
      (fun K K' h h' => by rw [union_inter_distrib_right]; exact h.union h')
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun x hx => ?_).subset fun y hy => ⟨⟨hy.1, hy.2.1⟩, hy⟩
    suffices ∀ᶠ y in 𝓝 x, y ∈ S c d → y = x by
      obtain ⟨U, hU, hUx⟩ := this.exists_mem
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU,
        (finite_singleton x).subset fun y hy => hUx y hy.1 hy.2⟩
    by_cases hm : T.shadow c x.1 = T.shadow d x.2
    swap
    · filter_upwards [(((hd c).continuous.comp continuous_fst).continuousAt.sub
        (((hd d).continuous.comp continuous_snd).continuousAt)).eventually_ne
          (sub_ne_zero.2 hm)] with y hy hyS
      exact absurd (sub_eq_zero.2 hyS.2.2.1) hy
    by_cases he : T.curve c x.1 = T.curve d x.2
    · obtain ⟨rfl, k, hk, hxk⟩ := T.admits_curve.eq_imp c d _ hx.1 _ hx.2 he
      have hlim : Tendsto (fun p : Unit × ℝ => deriv (T.shadow c) p.2)
          ((⊤ : Filter Unit) ×ˢ 𝓝[univ] x.1) (𝓝 (deriv (T.shadow c) x.1)) :=
        ((((hd c).continuous_deriv (by simp)).tendsto _).mono_left nhdsWithin_le_nhds).comp
          tendsto_snd
      have hinj := eventually_injective_near (f := fun _ : Unit => T.shadow c) ordConnected_univ
        (Eventually.of_forall fun _ => (hd c).differentiable (by simp)) hlim
        (T.deriv_shadow_eq c x.1 ▸ hg.immersed c x.1 hx.1 (notMem_empty _))
      have hmap : Tendsto (fun y : ℝ × ℝ => ((), y.1, y.2 - (k : ℝ))) (𝓝 x)
          ((⊤ : Filter Unit) ×ˢ (𝓝[univ] x.1 ×ˢ 𝓝[univ] x.1)) := by
        rw [nhdsWithin_univ, ← nhds_prod_eq]
        exact tendsto_top.prodMk (Continuous.tendsto' (by fun_prop) _ _ (by simp [hxk]))
      filter_upwards [hmap.eventually hinj] with y hy hyS
      have e := T.shadow_add_period hk (y.2 - (k : ℝ))
      rw [sub_add_cancel] at e
      refine absurd ?_ hyS.2.2.2
      rw [show y.1 = y.2 - (k : ℝ) from hy (hyS.2.2.1.trans e)]
      simpa using (T.curve_add_period hk (y.2 - (k : ℝ))).symm
    · have hv : ∀ c s, partialParam (fun z : ℝ × ℝ => T.shadow c z.2) (0, s) =
          deriv (T.shadow c) s := fun c s =>
        ((hasDerivAt_param (f := fun z : ℝ × ℝ => T.shadow c z.2)
          (((hd c).comp contDiff_snd).differentiable (by simp) (0, s))).deriv).symm
      obtain ⟨P, Q, hP, hQ, -, -, -, huniq⟩ := exists_meeting_continuation
        (f := fun z => T.shadow c z.2) (g := fun z => T.shadow d z.2)
        ((hd c).comp contDiff_snd) ((hd d).comp contDiff_snd) (τ₀ := 0) hm
        (by
          rw [hv, hv, T.deriv_shadow_eq, T.deriv_shadow_eq]
          exact hg.transverse (c, x.1) (d, x.2) hx.1 hx.2 (fun h => h.1.elim) hm he)
      have hmap : Tendsto (fun y : ℝ × ℝ => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x.1, x.2)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [hmap.eventually huniq] with y hy hyS
      obtain ⟨e₁, e₂⟩ := hy hyS.2.2.1
      exact Prod.ext (e₁.trans hP) (e₂.trans hQ)
  refine ((finite_iUnion fun c : T.Component => finite_iUnion fun d =>
    (hS c d).image fun y : ℝ × ℝ => (c, y.1))).subset ?_
  rintro ⟨c, s⟩ ⟨hs, hsd⟩
  obtain ⟨⟨d, t⟩, ht, hne, hm⟩ := (isDoublePoint_iff_exists_ne hs).1 hsd
  have hI : ∀ c, T.domain c ⊆ Icc (0 : ℝ) 1 := fun c => by
    cases c
    exacts [subset_rfl, Ico_subset_Icc_self]
  exact mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨d, (s, t), ⟨hI c hs, hI d ht, Eq.symm hm,
    fun e => hne (T.injOn ht hs e.symm)⟩, rfl⟩⟩

/-- A tangle with a generic projection is the projection of a code. -/
theorem IsGeneric.exists_isProjectionOf (hT : T.IsGeneric) :
    ∃ D : VirtualTangleDiagram (n + m), D.IsProjectionOf T := by
  classical
  -- a crossing is given by its upper branch
  let R (p : T.Component × ℝ) : Prop := p.2 ∈ T.domain p.1 ∧
    ∃ q, q.2 ∈ T.domain q.1 ∧ q ≠ p ∧ T.Meets p q ∧ T.IsOver p q
  have hR : {p | R p}.Finite := hT.finite_doublePoints.subset fun p ⟨hp, q, hq, hne, hm, _⟩ =>
    ⟨hp, (isDoublePoint_iff_exists_ne hp).2 ⟨q, hq, hne, hm.symm⟩⟩
  have : Finite {p // R p} := hR.to_subtype
  have := Fintype.ofFinite {p // R p}
  let N := Fintype.card {p // R p}
  let e := (Fintype.equivFin {p // R p}).symm
  choose low hlow hlne hlmeet hlover using fun p : {p // R p} => p.2.2
  let v : Fin N × Bool → T.Component × ℝ := fun x => if x.2 then (e x.1).1 else low (e x.1)
  have hv : ∀ x, (v x).2 ∈ T.domain (v x).1 ∧ T.IsDoublePoint (v x) := by
    rintro ⟨c, _ | _⟩
    · exact ⟨hlow (e c), (isDoublePoint_iff_exists_ne (hlow (e c))).2
        ⟨(e c).1, (e c).2.1, (hlne (e c)).symm, hlmeet (e c)⟩⟩
    · exact ⟨(e c).2.1, (isDoublePoint_iff_exists_ne (e c).2.1).2
        ⟨low (e c), hlow (e c), hlne (e c), (hlmeet (e c)).symm⟩⟩
  -- a branch meets at most one other
  have huniq : ∀ p q r : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      r.2 ∈ T.domain r.1 → T.Meets p q → T.Meets p r → q ≠ p → r ≠ p → q = r :=
    fun p q r hp hq hr h₁ h₂ hq' hr' => ((hT.double p q r hp hq hr h₁ h₂).resolve_left
      (Ne.symm hq')).resolve_left (Ne.symm hr')
  have hmix : ∀ a b : {p // R p}, a.1 ≠ low b := fun a b he => by
    have := huniq a.1 (low a) b.1 a.2.1 (hlow a) b.2.1 (hlmeet a) (he ▸ (hlmeet b).symm)
      (hlne a) (he ▸ (hlne b).symm)
    have h₁ : T.curve a.1.1 a.1.2 1 < T.curve (low a).1 (low a).2 1 := hlover a
    have h₂ : T.curve b.1.1 b.1.2 1 < T.curve (low b).1 (low b).2 1 := hlover b
    rw [this] at h₁
    rw [← he] at h₂
    exact lt_asymm h₁ h₂
  have hvinj : Function.Injective v := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;>
      simp only [v, Bool.false_eq_true, if_false, if_true] at h
    · have := huniq (low (e a)) (e a).1 (e b).1 (hlow _) (e a).2.1 (e b).2.1 (hlmeet _).symm
        (h ▸ (hlmeet (e b)).symm) (hlne _).symm (h ▸ (hlne (e b)).symm)
      rw [e.injective (Subtype.ext this)]
    · exact absurd h.symm (hmix _ _)
    · exact absurd h (hmix _ _)
    · rw [e.injective (Subtype.ext h)]
  have hvsurj : ∀ p : T.Component × ℝ, p.2 ∈ T.domain p.1 → T.IsDoublePoint p →
      ∃ x, v x = p := by
    intro p hp hd
    obtain ⟨q, hq, hne, hm⟩ := (isDoublePoint_iff_exists_ne hp).1 hd
    have hy : T.curve p.1 p.2 1 ≠ T.curve q.1 q.2 1 := fun hy => hne (T.injOn hq hp (by
      show T.curve q.1 q.2 = T.curve p.1 p.2
      ext i
      fin_cases i
      exacts [congrArg Prod.fst hm, hy.symm, congrArg Prod.snd hm]))
    rcases hy.lt_or_gt with hlt | hlt
    · exact ⟨(e.symm ⟨p, hp, q, hq, hne, hm.symm, hlt⟩, true), by simp [v]⟩
    · let r : {p // R p} := ⟨q, hq, p, hp, hne.symm, hm, hlt⟩
      refine ⟨(e.symm r, false), ?_⟩
      simpa [v] using huniq q (low r) p hq (hlow r) hp (hlmeet r) hm (hlne r) hne.symm
  -- the events along the components: the visits and, for each arc, its pair of ends
  let w : (Fin N × Bool) ⊕ Fin T.numArcs → T.Component × ℝ :=
    Sum.elim v fun i => (.inl i, 0)
  have hends : ∀ (x : Fin N × Bool) (i : Fin T.numArcs) (k : ℤ),
      (v x).1 = .inl i → (v x).2 ≠ k := fun x i k hxi hxk => by
    obtain ⟨hx, hxd⟩ := hv x
    rcases hvx : v x with ⟨c, t⟩
    simp only [hvx] at hxi hxk hx hxd
    subst hxi
    obtain ⟨h₀, h₁⟩ := hxd.mem_Ioo hx
    rw [hxk] at h₀ h₁
    have a₀ : (0 : ℤ) < k := by exact_mod_cast h₀
    have a₁ : k < 1 := by exact_mod_cast h₁
    omega
  have hwinj : ∀ x y, (w x).1 = (w y).1 → (∃ k : ℤ, (w x).2 = (w y).2 + k) → x = y := by
    rintro (x | i) (y | j) h₁ ⟨k, hk⟩ <;> simp only [w, Sum.elim_inl, Sum.elim_inr] at h₁ hk
    · rcases hc : (v y).1 with a | a
      · have h' : (v x).1 = .inl a := h₁.trans hc
        have hx' := IsDoublePoint.mem_Ioo (a := a) (t := (v x).2)
          (by rw [← h']; exact (hv x).2) (by have := (hv x).1; rwa [h'] at this)
        have hy' := IsDoublePoint.mem_Ioo (a := a) (t := (v y).2)
          (by rw [← hc]; exact (hv y).2) (by have := (hv y).1; rwa [hc] at this)
        have a₀ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hx'.1, hy'.2]
        have a₁ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hx'.2, hy'.1]
        rw [Int.cast_lt] at a₀ a₁
        obtain rfl : k = 0 := by omega
        rw [hvinj (Prod.ext h₁ (by simpa using hk))]
      · refine congrArg Sum.inl (hvinj (Prod.ext h₁ ?_))
        exact eq_of_mem_domain (hv x).1 (by rw [h₁]; exact (hv y).1) hk
          fun b hb => absurd ((hb.symm.trans h₁).trans hc) Sum.inl_ne_inr
    · exact absurd (by rw [hk, zero_add]) (hends x j k h₁)
    · exact absurd (by push_cast; linarith) (hends y i (-k) h₁.symm)
    · rw [Sum.inl.inj h₁]
  obtain ⟨s, hs⟩ := exists_equiv_next w hwinj
  let p : Fin N → Bool := fun c => decide (0 < Link.planeCross
    (deriv (T.shadow (v (c, true)).1) (v (c, true)).2)
    (deriv (T.shadow (v (c, false)).1) (v (c, false)).2))
  let sideEquiv : Bool ≃ Fin 2 :=
    ⟨fun o => if o then 0 else 1, fun b => decide (b = 0), by decide, by decide⟩
  let E : ((Fin N × Bool) ⊕ Fin T.numArcs) × Bool ≃ (Fin N × Fin 4) ⊕ Fin (n + m) :=
    (Equiv.sumProdDistrib _ _ _).trans
      (Equiv.sumCongr (Equiv.ofBijective _ (LinkDiagram.slotOfVisit_bijective p))
        (((Equiv.prodCongr (Equiv.refl _) sideEquiv).trans T.endpoint).trans
          (stripBoundaryEquiv n m)))
  let g : ((Fin N × Bool) ⊕ Fin T.numArcs) × Bool → ((Fin N × Bool) ⊕ Fin T.numArcs) × Bool :=
    fun x => if x.2 then (s x.1, false) else (s.symm x.1, true)
  have hg : Function.Involutive g := by rintro ⟨x, _ | _⟩ <;> simp [g]
  have hgo : ∀ x, (g x).2 = !x.2 := by rintro ⟨x, _ | _⟩ <;> simp [g]
  let inward : Fin (n + m) → Bool := fun i =>
    decide ((T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2 = 0)
  let leaves : (Fin N × Fin 4) ⊕ Fin (n + m) → Bool :=
    Sum.elim (fun y => ![false, p y.1, true, !p y.1] y.2) inward
  have hout : ∀ x, leaves (E x) = x.2 := by
    rintro ⟨⟨c, β⟩ | i, o⟩
    · show ![false, p c, true, !p c] _ = o
      simp only [Equiv.ofBijective_apply, LinkDiagram.slotOfVisit]
      generalize p c = q
      revert q β o
      decide
    · show inward (stripBoundaryEquiv n m (T.endpoint (i, sideEquiv o))) = o
      simp only [inward, Equiv.symm_apply_apply, sideEquiv, Equiv.coe_fn_mk]
      cases o <;> rfl
  let D : VirtualTangleDiagram (n + m) :=
    { numCrossings := N
      numFreeCircles := Nat.card {i : Fin T.numCircles // ∀ x, (v x).1 ≠ Sum.inr i}
      edge := (E.symm.trans hg.toPerm).trans E
      edge_edge := fun x => by simp [hg (E.symm x)]
      edge_ne := fun x hx => by
        have := congrArg E.symm hx
        simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, Equiv.symm_apply_apply]
          at this
        simpa [hgo] using congrArg Prod.snd this
      isPositive := p
      isInward := inward
      edge_outgoing := fun x => by
        show leaves _ = !leaves x
        obtain ⟨y, rfl⟩ := E.surjective x
        simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, Equiv.symm_apply_apply,
          hout, hgo] }
  refine ⟨D, hT, v, hvinj, fun q => ⟨?_, fun h => hvsurj q h.1 h.2⟩,
    fun c => ⟨by simpa [v] using hlmeet (e c), by simpa [v] using hlover (e c), by simp [D, p]⟩,
    fun i => ?_, ?_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact hv x
  · show inward i = true ↔ ((((T.endpoint.symm _).2 : Fin 2) : ℕ) : ℝ) = 0
    simp [inward, ← Fin.val_eq_zero_iff]
  intro pos z hz
  -- the place and parameter of an event
  let par : ((Fin N × Bool) ⊕ Fin T.numArcs) × Bool → T.Component × ℝ := fun y =>
    Sum.elim v (fun i => (.inl i, if y.2 then 0 else 1)) y.1
  have hpos : ∀ y, pos (E y) = par y := by
    rintro ⟨⟨c, β⟩ | i, o⟩
    · show v (c, decide (((LinkDiagram.slotOfVisit p ((c, β), o)).2 : ℕ) % 2 = 1)) = v (c, β)
      simp only [LinkDiagram.slotOfVisit]
      generalize p c = q
      congr 2
      revert q β o
      decide
    · show T.boundaryParam (stripBoundaryEquiv n m (T.endpoint (i, sideEquiv o))) = _
      cases o <;> simp [boundaryParam, par, sideEquiv]
  obtain ⟨⟨x, o⟩, rfl⟩ := E.surjective z
  obtain rfl : o = true := (hout (x, o)).symm.trans hz
  have hedge : D.edge (E (x, true)) = E (s x, false) := by simp [D, g]
  simp only [hedge, hpos]
  obtain ⟨hs₁, hs₂⟩ := hs x
  have hw : par (x, true) = w x := by rcases x with x | i <;> rfl
  obtain ⟨l, hl, hl₀⟩ : ∃ l : ℤ, (par (s x, false)).2 = (w (s x)).2 + l ∧
      (par (s x, false)).1 = (w (s x)).1 := by
    rcases s x with y | i
    exacts [⟨0, by simp [par, w], rfl⟩, ⟨1, by simp [par, w], rfl⟩]
  rw [hw]
  set δ := circleGap (w x).2 (w (s x)).2
  obtain ⟨k, hk⟩ := exists_add_circleGap (w x).2 (w (s x)).2
  have hδ := circleGap_pos (w x).2 (w (s x)).2
  have hwd : ∀ y, (w y).2 ∈ T.domain (w y).1 := by
    rintro (y | i)
    exacts [(hv y).1, left_mem_Icc.2 zero_le_one]
  -- on an arc the next event is no further than the end
  have harc : ∀ a, (w x).1 = .inl a →
      (w x).2 ∈ Ico (0 : ℝ) 1 ∧ δ ≤ 1 - (w x).2 ∧ (par (s x, false)).2 ∈ Ioc (0 : ℝ) 1 := by
    intro a ha
    have hx : (w x).2 ∈ Ico (0 : ℝ) 1 := by
      rcases x with y | i
      · have hy : (v y).1 = .inl a := ha
        have := IsDoublePoint.mem_Ioo (a := a) (t := (v y).2) (by rw [← hy]; exact (hv y).2)
          (by have := (hv y).1; rwa [hy] at this)
        exact ⟨this.1.le, this.2⟩
      · exact ⟨le_rfl, zero_lt_one⟩
    refine ⟨hx, ?_, ?_⟩
    · have := hs₂ (.inr a) (by rw [ha]; rfl)
      rwa [circleGap_eq (d := 1 - (w x).2) (by linarith [hx.2]) (by linarith [hx.1])
        ⟨1, by simp [w]⟩] at this
    · have hy₁ : (w (s x)).1 = .inl a := hs₁.trans ha
      rcases hsx : s x with y | i
      · rw [hsx] at hy₁
        have hy : (v y).1 = .inl a := hy₁
        exact Ioo_subset_Ioc_self (IsDoublePoint.mem_Ioo (a := a) (t := (v y).2)
          (by rw [← hy]; exact (hv y).2) (by have := (hv y).1; rwa [hy] at this))
      · exact ⟨zero_lt_one, le_rfl⟩
  refine ⟨hl₀.trans hs₁, δ, k - l, hδ, circleGap_le_one _ _, by push_cast; linarith,
    fun a ha => ?_, fun u hu hd => ?_⟩
  · obtain ⟨hx, hle, hy⟩ := harc a ha
    have a₀ : ((-1 : ℤ) : ℝ) < ((k - l : ℤ) : ℝ) := by push_cast; linarith [hx.1, hy.2]
    have a₁ : ((k - l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hy.1]
    rw [Int.cast_lt] at a₀ a₁
    omega
  · obtain ⟨y, hy₁, j, hy₂⟩ : ∃ y, (v y).1 = (w x).1 ∧ ∃ j : ℤ, (v y).2 = u + j := by
      rcases hc : (w x).1 with a | a <;> rw [hc] at hd
      · obtain ⟨hx, hle, -⟩ := harc a hc
        obtain ⟨y, hy⟩ := hvsurj (.inl a, u)
          ⟨hx.1.trans hu.1.le, by linarith [hu.2]⟩ hd
        exact ⟨y, by simp [hy], 0, by simp [hy]⟩
      · obtain ⟨y, hy⟩ := hvsurj (.inr a, Int.fract u)
          ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ (by
            rw [← T.isDoublePoint_add_int a _ ⌊u⌋, Int.fract_add_floor]; exact hd)
        exact ⟨y, by simp [hy], -⌊u⌋, by simp [hy, Int.fract, sub_eq_add_neg]⟩
    have := hs₂ (.inl y) hy₁
    rw [show circleGap (w x).2 (w (.inl y)).2 = u - (w x).2 from circleGap_eq
      (by linarith [hu.1]) (by linarith [hu.2, circleGap_le_one (w x).2 (w (s x)).2])
      ⟨-j, by simp only [w, Sum.elim_inl, hy₂]; push_cast; ring⟩] at this
    linarith [hu.2]

end Canon.Tangle
