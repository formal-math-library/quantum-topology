import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.FlatTangle
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# The columns of handles

A little larger than the disc of a handle of a cobordism there is a column over which no two
points of the surface lie at one time, with trivial tangles at both ends, and over which the time
is stationary only inside the handle, at times strictly between the ends. A birth has a minimum
of the time there, a death a maximum.

## Main results

* `LinkCobordism.IsHandlePiece.exists_trivialColumn`;
* `LinkCobordism.IsCirclePiece.exists_trivialColumn`,
  `LinkCobordism.IsSaddlePiece.exists_trivialColumn`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.LinkCobordism

variable {L₀ L₁ L La Lb : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {c : ℝ × ℝ} {r₀ : ℝ}
  {D Da Db : LinkDiagram}

/-- A local extremum of the time on the surface is critical if it is off the ends or the time is
constant near it. -/
private theorem isCriticalPoint_of_isLocalExtrOn {p : SpaceTime} (hp : p ∈ T.carrier)
    (hext : IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier p)
    (h : p.2 ∈ Ioo (0 : ℝ) 1 ∨ ∀ᶠ q in 𝓝[T.carrier] p, q.2 = p.2) : T.IsCriticalPoint p := by
  refine ⟨hp, ?_⟩
  rcases h with hint | hconst
  · obtain ⟨v₀, v₁, -, hspan, hcurves⟩ := T.exists_curves hp
    have hzero : ∀ v ∈ ({v₀, v₁} : Set SpaceTime), v.2 = 0 := fun v hv => by
      obtain ⟨γ, hγ0, hγ, hev⟩ := hcurves hint v hv
      have ht : Tendsto γ (𝓝 0) (𝓝[T.carrier] p) :=
        hγ0 ▸ tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hev⟩
      have hloc : IsLocalExtr (fun r => (γ r).2) 0 := hext.imp
        (fun h => (ht.eventually h).mono fun r hr => show (γ 0).2 ≤ _ by rw [hγ0]; exact hr)
        fun h => (ht.eventually h).mono fun r hr => show _ ≤ (γ 0).2 by rw [hγ0]; exact hr
      exact hloc.hasDerivAt_eq_zero (by
        simpa [comp_def] using (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
          ).hasFDerivAt.comp_hasDerivAt 0 hγ)
    intro v hv
    rw [hspan, Submodule.mem_span_pair] at hv
    obtain ⟨x, y, rfl⟩ := hv
    simp [hzero v₀ (by simp), hzero v₁ (by simp)]
  · exact fun v hv => tangentSpan_le_ker (S := T.carrier)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const p.2)
      (hconst.mono fun q hq => by simp [hq]) hv

/-- A regular point after time `0` is no minimum of the time on the surface. -/
theorem not_isLocalMinOn_time {p : SpaceTime} (hp : p ∈ T.carrier)
    (hreg : ¬ T.IsCriticalPoint p) (h0 : 0 < p.2) :
    ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p := fun hmin => by
  refine hreg (isCriticalPoint_of_isLocalExtrOn hp hmin.isExtr ?_)
  rcases (T.mem_slab p hp).2.eq_or_lt with h1 | h1
  · refine .inr ((hmin.and eventually_mem_nhdsWithin).mono fun q hq => ?_)
    exact le_antisymm (by linarith [(T.mem_slab q hq.2).2]) hq.1
  · exact .inl ⟨h0, h1⟩

/-- A regular point before time `1` is no maximum of the time on the surface. -/
theorem not_isLocalMaxOn_time {p : SpaceTime} (hp : p ∈ T.carrier)
    (hreg : ¬ T.IsCriticalPoint p) (h1 : p.2 < 1) :
    ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := fun hmax => by
  refine hreg (isCriticalPoint_of_isLocalExtrOn hp hmax.isExtr ?_)
  rcases (T.mem_slab p hp).1.eq_or_lt with h0 | h0
  · refine .inr ((hmax.and eventually_mem_nhdsWithin).mono fun q hq => ?_)
    exact le_antisymm hq.1 (by linarith [(T.mem_slab q hq.2).1])
  · exact .inl ⟨h0, h1⟩

/-- Discs grow with the radius. -/
private theorem roundDisc_mono (c : ℝ × ℝ) {r r' : ℝ} (h₀ : 0 ≤ r) (h : r ≤ r') :
    roundDisc c r ⊆ roundDisc c r' := fun _ hx => le_trans hx (pow_le_pow_left₀ h₀ h 2)

/-- A little larger disc holds the same components whole. -/
private theorem eventually_components_eq (L : Link) (c : ℝ × ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∀ᶠ r in 𝓝[>] r₀, ∀ i,
      (∀ s, L.shadow i s ∈ roundDisc c r) ↔ ∀ s, L.shadow i s ∈ roundDisc c r₀ := by
  refine eventually_all.2 fun i => ?_
  by_cases h : ∀ s, L.shadow i s ∈ roundDisc c r₀
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ < r)
    exact iff_of_true (fun s => roundDisc_mono c hr₀ hr.le (h s)) h
  push Not at h
  obtain ⟨s, hs⟩ := h
  have hlt : r₀ ^ 2 < ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 := not_le.1 hs
  filter_upwards [(((continuous_pow 2).tendsto r₀).eventually
    (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds] with r hr
  exact iff_of_false (fun h => not_lt.2 (h s) hr) fun h => hs (h s)

/-- A link that misses a closed disc misses the discs a little larger. -/
private theorem eventually_missed (L : Link) (c : ℝ × ℝ) {r₀ : ℝ}
    (h : ∀ i s, L.shadow i s ∉ roundDisc c r₀) :
    ∀ᶠ r in 𝓝[>] r₀, ∀ i s, L.shadow i s ∉ roundDisc c r := by
  refine eventually_all.2 fun i => ?_
  have key := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun r s => L.shadow i s ∉ roundDisc c r) (x₀ := r₀) fun s _ => by
      have hc : Continuous fun u : ℝ =>
          ((L.shadow i u).1 - c.1) ^ 2 + ((L.shadow i u).2 - c.2) ^ 2 :=
        ((((L.contDiff_shadow_infty i).continuous).fst.sub continuous_const).pow 2).add
          ((((L.contDiff_shadow_infty i).continuous).snd.sub continuous_const).pow 2)
      exact (((continuous_fst.pow 2).tendsto (r₀, s)).eventually_lt
        ((hc.comp continuous_snd).tendsto (r₀, s)) (not_le.1 (h i s))).mono
          fun q hq => not_le.2 hq
  filter_upwards [key.filter_mono nhdsWithin_le_nhds] with r hr s
  rw [← Int.fract_add_floor s, L.shadow_add_int]
  exact hr _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- A little larger than the disc of a handle, at whose ends no crossing is drawn over the disc,
there is a column with nothing double over it and trivial tangles at its ends, and with the
stationary points of the time inside the handle; its radius may be asked any property that all
radii close enough above have. -/
theorem IsHandlePiece.exists_trivialColumn (hh : T.IsHandlePiece a b L c r₀) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (ha : T.IsSliceAt a La) (hb : T.IsSliceAt b Lb)
    (Va : Da.Drawing La) (Vb : Db.Drawing Lb)
    (hVa : ∀ x, Va.crossingPoint x ∉ roundDisc c r₀) {P : ℝ → Prop}
    (hP : ∀ᶠ r in 𝓝[>] r₀, P r) :
    ∃ r, r₀ < r ∧ P r ∧ T.IsColumn c r a b ∧
      InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) ∧
      T.IsSteadilyDescendingOver a c r
        (Nat.card {i : Fin La.numComponents // ∀ s, La.shadow i s ∈ roundDisc c r₀}) ∧
      T.IsSteadilyDescendingOver b c r
        (Nat.card {i : Fin Lb.numComponents // ∀ s, Lb.shadow i s ∈ roundDisc c r₀}) ∧
      ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
        shadowPoint p ∈ openRoundDisc c r₀ ∧ p.2 ∈ Ioo a b := by
  obtain ⟨hr₀, hout, -⟩ := id hh
  have habs : |r₀| = r₀ := abs_of_pos hr₀
  have hga := ha.isGenericOver_of_drawing Va
  have hgb := hb.isGenericOver_of_drawing Vb
  have houtA : ∀ t ∈ Icc a b, T.slice t \ cylinderOver (openRoundDisc c r₀) =
      La.image \ cylinderOver (openRoundDisc c r₀) := fun t ht => by
    rw [hout t ht, ← hout a (left_mem_Icc.2 hab.le), show T.slice a = La.image from ha.1]
  obtain ⟨ρ, hρ, hcomp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((eventually_components_eq La c hr₀.le).and (eventually_components_eq Lb c hr₀.le)).and hP)
  obtain ⟨r, hr, hcol, hc⟩ := exists_column_of_slices_eq hab hsub hga hgb Va
    (fun x => .inr (hVa x)) houtA (habs.symm ▸ hρ : |r₀| < ρ)
  rw [habs] at hr
  obtain ⟨⟨hA, hB⟩, hPr⟩ := hcomp hr
  have hinj : InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) := by
    rintro p ⟨hp, hpr, hpt⟩ q ⟨hq, -, -⟩ e
    simp only [Prod.mk.injEq] at e
    by_contra hne
    have hin := PlaneDiagram.openRoundDisc_subset c r₀
      (hc p hp q hq hpt e.2.symm hne e.1 hpr)
    exact hne (hh.injOn ⟨hp, hin, hpt⟩
      ⟨hq, (show shadowPoint q ∈ roundDisc c r₀ from e.1 ▸ hin), e.2 ▸ hpt⟩ (Prod.ext e.1 e.2))
  have hdesc : ∀ {t : ℝ} {L' : Link}, t ∈ Icc a b → T.IsSliceAt t L' → T.IsGenericOver t univ →
      T.IsSteadilyDescendingOver t c r
        (Nat.card {i : Fin L'.numComponents // ∀ s, L'.shadow i s ∈ roundDisc c r}) :=
    fun {t L'} ht hs hg => hs.isSteadilyDescendingOver_of_injective hg
      (hcol.radialSpeed_ne_zero ht hs) fun i j s u hsr e => congrArg Prod.fst
        (hinj (x₁ := (L'.curve i s, t)) (x₂ := (L'.curve j u, t))
          ⟨hs.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩), hsr, ht⟩
          ⟨hs.1.superset (mem_iUnion.2 ⟨j, u, rfl⟩), show L'.shadow j u ∈ _ from e ▸ hsr, ht⟩
          (Prod.ext e rfl))
  have hla := hdesc (left_mem_Icc.2 hab.le) ha hga
  have hlb := hdesc (right_mem_Icc.2 hab.le) hb hgb
  rw [Nat.card_congr (Equiv.subtypeEquivRight hA)] at hla
  rw [Nat.card_congr (Equiv.subtypeEquivRight hB)] at hlb
  refine ⟨r, hr.1, hPr, hcol, hinj, hla, hlb, fun p ⟨hp, _, hpt⟩ hcrit => ⟨?_, ?_, ?_⟩⟩
  · -- outside the handle the surface holds the vertical line through the point
    by_contra hpo
    have hw : ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier p := by
      refine mem_tangentSpan_of_hasDerivWithinAt (A := Icc a b) (γ := fun t => (p.1, t))
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
        (uniqueDiffOn_Icc hab p.2 hpt).accPt fun t ht => ?_
      have h1 : p.1 ∈ La.image \ cylinderOver (openRoundDisc c r₀) :=
        (houtA p.2 hpt).subset ⟨hp, hpo⟩
      exact ((houtA t ht).superset h1).1
    exact one_ne_zero (hcrit.2 _ hw)
  · exact hpt.1.lt_of_ne fun e => (hga.1 p ⟨hp, e.symm, mem_univ _⟩).1 hcrit
  · exact hpt.2.lt_of_ne fun e => (hgb.1 p ⟨hp, e, mem_univ _⟩).1 hcrit

variable {L' : Link}

/-- Of the components of the larger link of a circle piece the new circle alone is within the
disc. -/
private theorem card_components_within {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hmiss : ∀ i s, L.shadow i s ∉ roundDisc c r₀) (hr₀ : r₀ ≠ 0)
    (hA : V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x)
      (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))))
    (hlast : ∀ s, L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈
      openRoundDisc c r₀) :
    Nat.card {i : Fin L'.numComponents // ∀ s, L'.shadow i s ∈ roundDisc c r₀} = 1 := by
  have hin := PlaneDiagram.openRoundDisc_subset c r₀
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨_, fun s => hin (hlast s)⟩, fun ⟨i, hi⟩ => ?_⟩
  refine Subtype.ext ?_
  by_cases hfree : ∀ x, (V'.strand x).1 ≠ i
  · obtain ⟨k, hk⟩ := V'.freeCircle.surjective ⟨i, hfree⟩
    induction k using Fin.lastCases with
    | last => exact (congrArg Subtype.val hk).symm
    | cast k =>
      obtain ⟨p, p', -, hp', hpo, e⟩ := hA.2.2.2.1 k
      have hpi : p'.1 = i := (show p'.1 = (V'.freeCircle k.castSucc).1 from hp').trans
        (congrArg Subtype.val hk)
      have hd : L'.shadow p'.1 p'.2 ∈ roundDisc c r₀ := by rw [hpi]; exact hi p'.2
      rw [Link.shadow, ← e] at hd
      exact absurd hd (hmiss _ _)
  · push Not at hfree
    obtain ⟨⟨x, β⟩, rfl⟩ := hfree
    have hx : V'.crossingPoint x ∈ roundDisc c r₀ := by
      cases β with
      | true => exact hi _
      | false => rw [LinkDiagram.Drawing.crossingPoint, V'.meets]; exact hi _
    obtain ⟨-, hout, e⟩ := hA.1 x (Finset.notMem_empty _)
    exact absurd (roundDisc_subset_closure_openRoundDisc c hr₀ (e ▸ hx)) hout

/-- A birth or a death has a column with nothing double over it, trivial tangles at its ends and
a minimum or maximum of the time inside. -/
theorem IsCirclePiece.exists_trivialColumn {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsCirclePiece a b V V') :
    ∃ c r₀ r, T.IsHandlePiece a b L c r₀ ∧ r₀ < r ∧ (∀ i s, L.shadow i s ∉ roundDisc c r) ∧
      V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x)
        (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) ∧
      (∀ s, L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈ openRoundDisc c r₀) ∧
      T.IsColumn c r a b ∧
      InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) ∧
      (∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
        shadowPoint p ∈ openRoundDisc c r₀ ∧ p.2 ∈ Ioo a b) ∧
      ∃ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p ∧
        (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
            T.IsSteadilyDescendingOver a c r 0 ∧ T.IsSteadilyDescendingOver b c r 1 ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
            T.IsSteadilyDescendingOver a c r 1 ∧ T.IsSteadilyDescendingOver b c r 0) := by
  obtain ⟨hs, c, r₀, hh, hmiss, hA, hlast⟩ := h
  obtain ⟨hr₀, hout, -⟩ := id hh
  have hin := PlaneDiagram.openRoundDisc_subset c r₀
  have hnone : IsEmpty {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ roundDisc c r₀} :=
    ⟨fun i => hmiss i.1 0 (i.2 0)⟩
  -- the piece over the closed disc keeps off the rim
  have hrim : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ roundDisc c r₀ →
      shadowPoint p ∈ openRoundDisc c r₀ := fun p hp hpt hpd => by
    by_contra hpo
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hout p.2 hpt).subset ⟨hp, hpo⟩).1
    exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hpd)
  have hV : ∀ x, V.crossingPoint x ∉ roundDisc c r₀ := fun x => hmiss _ _
  set K := T.columnPiece c r₀ a b
  have hK : IsCompact K := T.isCompact.inter_right
    (((isCompact_roundDisc c r₀).isClosed.preimage (by unfold shadowPoint; fun_prop)).inter
      (isClosed_Icc.preimage continuous_snd))
  set i₀ := (V'.freeCircle (Fin.last D.numFreeCircles)).1
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hr, hfar, hcol, hinj, hla, hlb, hcrit⟩ :=
      hh.exists_trivialColumn hab hsub ha hb V V' hV (eventually_missed L c hmiss)
    rw [Nat.card_of_isEmpty] at hla
    rw [card_components_within hmiss hr₀.ne' hA hlast] at hlb
    have hq : ((L'.curve i₀ 0, b) : SpaceTime) ∈ K :=
      ⟨hb.1.superset (mem_iUnion.2 ⟨_, _, rfl⟩), hin (hlast 0), right_mem_Icc.2 hab.le⟩
    obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn ⟨_, hq⟩ continuous_snd.continuousOn
    obtain ⟨hp, hpd, hpt⟩ := hpK
    have hgt : a < p.2 := hpt.1.lt_of_ne fun e => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (ha.1.subset (show (p.1, a) ∈ T.carrier by rwa [e]))
      exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hpd)
    have hloc : IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((isOpen_openRoundDisc c r₀).preimage (by unfold shadowPoint; fun_prop)).inter
          (isOpen_Ioi.preimage continuous_snd) |>.mem_nhds
            (show p ∈ shadowPoint ⁻¹' openRoundDisc c r₀ ∩ Prod.snd ⁻¹' Ioi a from
              ⟨hrim p hp hpt hpd, hgt⟩))] with q hqT hqU
      rcases le_or_gt q.2 b with e | e
      exacts [hpmin ⟨hqT, hin hqU.1, hqU.2.le, e⟩, hpt.2.trans e.le]
    refine ⟨c, r₀, r, hh, hr, hfar, hA, hlast, hcol, hinj, hcrit, p,
      ⟨hp, roundDisc_mono c hr₀.le hr.le hpd, hpt⟩, ?_, .inl ⟨hloc, hla, hlb⟩⟩
    by_contra hn
    exact not_isLocalMinOn_time hp hn ((hsub (left_mem_Icc.2 hab.le)).1.trans_lt hgt) hloc
  · obtain ⟨r, hr, hfar, hcol, hinj, hla, hlb, hcrit⟩ :=
      hh.exists_trivialColumn hab hsub ha hb V' V (fun x hx => by
        obtain ⟨-, hout', e⟩ := hA.1 x (Finset.notMem_empty _)
        exact hV x (e ▸ hx)) (eventually_missed L c hmiss)
    rw [Nat.card_of_isEmpty] at hlb
    rw [card_components_within hmiss hr₀.ne' hA hlast] at hla
    have hq : ((L'.curve i₀ 0, a) : SpaceTime) ∈ K :=
      ⟨ha.1.superset (mem_iUnion.2 ⟨_, _, rfl⟩), hin (hlast 0), left_mem_Icc.2 hab.le⟩
    obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨_, hq⟩ continuous_snd.continuousOn
    obtain ⟨hp, hpd, hpt⟩ := hpK
    have hlt : p.2 < b := hpt.2.lt_of_ne fun e => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hb.1.subset (show (p.1, b) ∈ T.carrier by rwa [← e]))
      exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hpd)
    have hloc : IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((isOpen_openRoundDisc c r₀).preimage (by unfold shadowPoint; fun_prop)).inter
          (isOpen_Iio.preimage continuous_snd) |>.mem_nhds
            (show p ∈ shadowPoint ⁻¹' openRoundDisc c r₀ ∩ Prod.snd ⁻¹' Iio b from
              ⟨hrim p hp hpt hpd, hlt⟩))] with q hqT hqU
      rcases le_or_gt a q.2 with e | e
      exacts [hpmax ⟨hqT, hin hqU.1, e, hqU.2.le⟩, e.le.trans hpt.1]
    refine ⟨c, r₀, r, hh, hr, hfar, hA, hlast, hcol, hinj, hcrit, p,
      ⟨hp, roundDisc_mono c hr₀.le hr.le hpd, hpt⟩, ?_, .inr ⟨hloc, hla, hlb⟩⟩
    by_contra hn
    exact not_isLocalMaxOn_time hp hn (hlt.trans_le (hsub (right_mem_Icc.2 hab.le)).2) hloc

/-- No component of a link with two arcs over a disc is within it. -/
private theorem isEmpty_components_within {V : D.Drawing L}
    {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : V.HasTwoArcsOver c r₀ z z') :
    IsEmpty {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ roundDisc c r₀} := by
  obtain ⟨p, q, -, -, -, -, hp, hq, -, hcover⟩ := h
  refine ⟨fun ⟨i, hi⟩ => ?_⟩
  have key : ∀ j u, L.curve i 0 ∈
      connectedComponentIn (L.image ∩ cylinderOver (roundDisc c r₀)) (L.curve j u) → j = i := by
    intro j u hj
    have hsub : range (L.curve i) ⊆ L.image ∩ cylinderOver (roundDisc c r₀) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hi s⟩
    have hC : range (L.curve i) ⊆
        connectedComponentIn (L.image ∩ cylinderOver (roundDisc c r₀)) (L.curve j u) := by
      rw [connectedComponentIn_eq hj]
      exact (isPreconnected_range (L.smooth i).continuous).subset_connectedComponentIn ⟨0, rfl⟩
        hsub
    have hju : L.curve j u ∈ connectedComponentIn (L.image ∩ cylinderOver (roundDisc c r₀))
        (L.curve j u) := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hj⟩)
    by_contra hne
    have hcl : IsClosed (⋃ k : {k // k ≠ i}, range (L.curve k.1)) :=
      isClosed_iUnion_of_finite fun k => (L.isCompact_range_curve k.1).isClosed
    have hdisj : range (L.curve i) ∩ (⋃ k : {k // k ≠ i}, range (L.curve k.1)) = ∅ :=
      disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨s, rfl⟩ := hx
        obtain ⟨k, s', e⟩ := mem_iUnion.1 hx'
        exact k.2 (L.eq_imp _ _ _ _ e).1)
    have hcov : connectedComponentIn (L.image ∩ cylinderOver (roundDisc c r₀)) (L.curve j u) ⊆
        range (L.curve i) ∪ ⋃ k : {k // k ≠ i}, range (L.curve k.1) := fun x hx => by
      obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hx).1
      by_cases hk : k = i
      · subst hk; exact .inl ⟨s, rfl⟩
      · exact .inr (mem_iUnion.2 ⟨⟨k, hk⟩, s, rfl⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn
        (F := L.image ∩ cylinderOver (roundDisc c r₀)) (x := L.curve j u))
      _ _ (L.isCompact_range_curve i).isClosed hcl hcov
      (by rw [hdisj, inter_empty]) with h1 | h1
    · obtain ⟨s, e⟩ := h1 hju
      exact hne (L.eq_imp _ _ _ _ e).1.symm
    · obtain ⟨k, s, e⟩ := mem_iUnion.1 (h1 (hC ⟨0, rfl⟩))
      exact k.2 (L.eq_imp _ _ _ _ e).1
  rcases hcover ⟨mem_iUnion.2 ⟨i, 0, rfl⟩, hi 0⟩ with h | h
  · obtain ⟨s, hs⟩ := hp; exact hs (key _ _ h ▸ hi s)
  · obtain ⟨s, hs⟩ := hq; exact hs (key _ _ h ▸ hi s)

/-- A saddle has a column with nothing double over it and trivial tangles of arcs at its ends. -/
theorem IsSaddlePiece.exists_trivialColumn {band : D.SaddleBand} {V : D.Drawing L}
    {V' : (D.saddle band).Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsSaddlePiece a b band V V') :
    ∃ c r₀ r, T.IsHandlePiece a b L c r₀ ∧ r₀ < r ∧
      V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x) (fun k => band.point (.inr k)) ∧
      V.HasTwoArcsOver c r₀ band.ends.1 band.ends.2 ∧
      V'.HasTwoArcsOver c r₀ band.newEnds.1 band.newEnds.2 ∧
      (∀ p, T.IsCriticalPoint p → p.1 ∈ cylinderOver (roundDisc c r₀) → p.2 ∈ Icc a b →
        ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier p) ∧
      T.IsColumn c r a b ∧
      InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) ∧
      (∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
        shadowPoint p ∈ openRoundDisc c r₀ ∧ p.2 ∈ Ioo a b) ∧
      T.IsSteadilyDescendingOver a c r 0 ∧ T.IsSteadilyDescendingOver b c r 0 := by
  obtain ⟨⟨ha, hb⟩, c, r₀, hh, hno, hA, h2, h2', hext⟩ := h
  obtain ⟨r, hr, -, hcol, hinj, hla, hlb, hcrit⟩ :=
    hh.exists_trivialColumn hab hsub ha hb V V' (fun x => (hno x).1)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have := isEmpty_components_within h2
  have := isEmpty_components_within h2'
  rw [Nat.card_of_isEmpty] at hla hlb
  exact ⟨c, r₀, r, hh, hr, hA, h2, h2', hext, hcol, hinj, hcrit, hla, hlb⟩

end Canon.LinkCobordism
