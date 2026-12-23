import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MoveEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfFine
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.IsotopyWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseWindow
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner

/-!
# Small columns about the events of a fine surface

At a singular time a fine surface has its event over one place, and all other pictures near that
time are in general position. So small windows about the place are columns, and between the
events there are empty columns far away from the picture.

## Main results

* `LinkCobordism.IsFine.exists_eventPlace`;
* `LinkCobordism.IsFine.exists_eventColumn`, `LinkCobordism.exists_emptyColumn`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t a b r : ℝ} {x : ℝ × ℝ}

/-- A slice with a generic link is a picture in general position. -/
theorem IsSliceAt.isGenericOver_univ (h : T.IsSliceAt t L) (hL : L.IsGeneric) :
    T.IsGenericOver t univ :=
  h.isGenericOver (fun i s _ => hL.immersed i s)
    (fun _ _ hne he _ => hL.planeCross_ne_zero hne he) fun _ _ _ hq hr _ => hL.sameParam_or hq hr

/-- The event of a singular time of a fine surface takes place over one point of the plane: the
picture is in general position outside it, and there it has either regular points only or a
non-degenerate critical point. -/
theorem IsFine.exists_eventPlace (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ¬ T.IsGenericOver t univ) :
    t ∈ Ioo (0 : ℝ) 1 ∧ ∃ x, T.IsGenericOver t {x}ᶜ ∧ ¬ T.IsGenericOver t {x} ∧
      ((∀ p ∈ T.carrier, p.2 = t → ¬ T.IsCriticalPoint p) ∨
        ∃ p, p.2 = t ∧ shadowPoint p = x ∧ T.IsNondegenerateCriticalPoint p ∧
          T.HasNoVerticalTangent p) := by
  have hinner : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' fun h0 => h (h0 ▸ hT.generic_zero),
    ht.2.lt_of_ne fun h1 => h (h1 ▸ hT.generic_one)⟩
  have hover : ∀ y : ℝ × ℝ, T.IsGenericOver t {y}ᶜ → ¬ T.IsGenericOver t {y} := fun y hy hy' =>
    h (union_compl_self {y} ▸ hy'.union hy)
  refine ⟨hinner, ?_⟩
  rcases hT.event t ht h with ⟨p, hp, hnd, hv, -, hgen⟩ | ⟨a, b, F, s, hF, hs, he, hev⟩
  · exact ⟨_, hgen, hover _ hgen, .inr ⟨p, hp, rfl, hnd, hv⟩⟩
  subst he
  have hI := Ioo_subset_Icc_self hs
  have hreg : ∀ p ∈ T.carrier, p.2 = a + s * (b - a) → ¬ T.IsCriticalPoint p :=
    fun p _ hp => hF.not_isCriticalPoint hs hp
  suffices ∃ y, T.IsGenericOver (a + s * (b - a)) {y}ᶜ from
    let ⟨y, hy⟩ := this
    ⟨y, hy, hover y hy, .inl hreg⟩
  have hsh : ∀ i u, (F.link hI).shadow i u = F.plane i (s, u) := fun i u =>
    congrFun (CurveFamily.link_shadow hI i) u
  have hmeet : ∀ {p q : Fin F.numComponents × ℝ},
      (F.link hI).shadow p.1 p.2 = (F.link hI).shadow q.1 q.2 → ¬ SameParam p q →
        F.IsMeeting s p q := fun {p q} he hne =>
    ⟨(CurveFamily.link_shadow_eq_iff hI p q).1 he, hne⟩
  have hnoTriple : F.HasNoTriple s → ∀ p q r : Fin F.numComponents × ℝ,
      (F.link hI).shadow p.1 p.2 = (F.link hI).shadow q.1 q.2 →
      (F.link hI).shadow p.1 p.2 = (F.link hI).shadow r.1 r.2 →
        SameParam p q ∨ SameParam p r ∨ SameParam q r := fun hno p q r hq hr => by
    by_contra hcon
    rw [not_or, not_or] at hcon
    exact hcon.2.2 (hno p q r (hmeet hq hcon.1) (hmeet hr hcon.2.1))
  rcases hev with ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, y, z, hx⟩
  · refine ⟨F.plane x.1 (s, x.2), (hF.2 s hI).isGenericOver
      (fun (i : Fin F.numComponents) u hU h0 => ?_)
      (fun p q hne he _ => (CurveFamily.planeCross_link hI p q).trans_ne
        (hx.cross_ne p q (hmeet he hne))) fun p q r hq hr _ => hnoTriple hx.noTriple p q r hq hr⟩
    rw [CurveFamily.deriv_link_shadow] at h0
    exact hU ((hsh i u).trans (CurveFamily.plane_eq_of_sameParam (hx.sameParam (i, u) h0) s))
  · refine ⟨F.plane x.1 (s, x.2), (hF.2 s hI).isGenericOver
      (fun i u _ => (CurveFamily.deriv_link_shadow hI i u).symm ▸ hx.immersed i u)
      (fun (p q : Fin F.numComponents × ℝ) hne he hU h0 => ?_)
      fun p q r hq hr _ => hnoTriple hx.noTriple p q r hq hr⟩
    rw [CurveFamily.planeCross_link] at h0
    refine hU ((hsh p.1 p.2).trans ?_)
    rcases hx.sameParam p q (hmeet he hne) h0 with ⟨e, -⟩ | ⟨e, -⟩
    · exact CurveFamily.plane_eq_of_sameParam e s
    · exact (CurveFamily.plane_eq_of_sameParam e s).trans hx.isMeeting.1.symm
  · refine ⟨F.plane x.1 (s, x.2), (hF.2 s hI).isGenericOver
      (fun i u _ => (CurveFamily.deriv_link_shadow hI i u).symm ▸ hx.immersed i u)
      (fun p q hne he _ => (CurveFamily.planeCross_link hI p q).trans_ne
        (hx.cross_ne p q (hmeet he hne))) fun (p q r : Fin F.numComponents × ℝ) hq hr hU => ?_⟩
    by_contra hcon
    rw [not_or, not_or] at hcon
    refine hU ((hsh p.1 p.2).trans ?_)
    rcases hx.sameParam p q r (hmeet hq hcon.1) (hmeet hr hcon.2.1) hcon.2.2 with e | e | e
    · exact CurveFamily.plane_eq_of_sameParam e s
    · exact (CurveFamily.plane_eq_of_sameParam e s).trans hx.isMeeting_top_middle.1.symm
    · exact (CurveFamily.plane_eq_of_sameParam e s).trans hx.isMeeting_top_bottom.1.symm

/-- A window about the one place of special pictures is a column. -/
theorem IsWindow.isColumn (hw : T.IsWindow x r a b) (ha : T.IsGenericOver a univ)
    (hb : T.IsGenericOver b univ) (hnear : ∀ τ ∈ Icc a b, T.IsGenericOver τ {x}ᶜ) :
    T.IsColumn x r a b :=
  ⟨hw.radius_pos, hw.lt, hw.subset, ha, hb, fun τ hτ => (hnear τ hτ).mono fun y hy hyx => hy <| by
    rw [mem_singleton_iff.1 hyx]
    show (x.1 - x.1) ^ 2 + (x.2 - x.2) ^ 2 < r ^ 2
    simpa using pow_pos hw.radius_pos 2, hw.rim_transverse, hw.rim_injective⟩

/-- About the event of a singular time there are columns with discs and intervals as small as
desired, with an isotopy or one Morse event over the disc. -/
theorem IsFine.exists_eventColumn (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ¬ T.IsGenericOver t univ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {x} ∧ T.IsColumn x r a b ∧
        (T.IsIsotopyWindow x r a b ∨ T.IsMorseWindow x r a b) := by
  obtain ⟨hinner, x, hgen, hover, hkind⟩ := hT.exists_eventPlace ht h
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_isGenericOver hinner)
  set δ' := min δ ε
  have hδ' : 0 < δ' := lt_min hδ hε
  have hcol : ∀ {r a b : ℝ}, t - δ' < a → a < t → t < b → b < t + δ' → T.IsWindow x r a b →
      T.IsColumn x r a b := fun {r a b} h₁ h₂ h₃ h₄ hw => by
    have htime : ∀ τ ∈ Icc a b, τ ≠ t → T.IsGenericOver τ univ := fun τ hτ hne =>
      (hnear (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hτ.1, hτ.2, min_le_right δ ε])).2 hne
    refine hw.isColumn (htime a (left_mem_Icc.2 (by linarith)) h₂.ne)
      (htime b (right_mem_Icc.2 (by linarith)) h₃.ne') fun τ hτ => ?_
    rcases eq_or_ne τ t with rfl | hne
    exacts [hgen, (htime τ hτ hne).mono (subset_univ _)]
  have hle : δ' ≤ δ := min_le_left _ _
  rcases hkind with hreg | ⟨p, rfl, rfl, hp, hv⟩
  · obtain ⟨r, a, b, hr, h₁, h₄, h₂', h₃', -, hw⟩ := T.exists_isIsotopyWindow ht
      (fun p hp hpt _ => hreg p hp hpt) (fun p _ _ _ c hc => hT.cusp hc)
      (fun p q c d hc hd => hT.contact hc hd) hδ'
    have h₂ : a < t := h₂'.elim id fun h => h ▸ hinner.1
    have h₃ : t < b := h₃'.elim id fun h => h ▸ hinner.2
    exact ⟨x, r, a, b, hr.trans_le hle, by linarith, h₂, h₃, by linarith, hover,
      hcol h₁ h₂ h₃ h₄ hw.toIsWindow, .inl hw⟩
  · obtain ⟨r, a, b, hr, h₁, h₂, h₃, h₄, hw⟩ := exists_isLayeredWindow hT.isNice hp hv hδ'
    exact ⟨_, r, a, b, hr.trans_le hle, by linarith, h₂, h₃, by linarith, hover,
      hcol h₁ h₂ h₃ h₄ hw.toIsWindow, .inr hw.toIsMorseWindow⟩

/-- During times of general position the picture misses a small disc far away, which gives a
column with nothing over it. -/
theorem exists_emptyColumn (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) (R : ℝ) (hr : 0 < r) :
    ∃ x : ℝ × ℝ, R ≤ ‖x‖ ∧ T.IsColumn x r a b ∧
      ∀ p ∈ T.carrier, shadowPoint p ∉ roundDisc x r := by
  obtain ⟨M, hM⟩ := T.isCompact.bddAbove_image (f := fun p : SpaceTime => p.1 0) (by fun_prop)
  set x : ℝ × ℝ := (|R| + |M| + r + 1, 0)
  have hfar : ∀ p ∈ T.carrier, shadowPoint p ∉ roundDisc x r := fun p hp hd => by
    have hd' : (p.1 0 - (|R| + |M| + r + 1)) ^ 2 + (p.1 1 - 0) ^ 2 ≤ r ^ 2 := hd
    have := hM (mem_image_of_mem (fun p : SpaceTime => p.1 0) hp)
    have h₁ := abs_le_of_sq_le_sq (show (p.1 0 - (|R| + |M| + r + 1)) ^ 2 ≤ r ^ 2 by
      nlinarith [sq_nonneg (p.1 1)]) hr.le
    linarith [(abs_le.1 h₁).1, le_abs_self M, abs_nonneg R]
  have hrim : ∀ p ∈ T.carrier, (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 → False :=
    fun p hp he => hfar p hp he.le
  refine ⟨x, ?_, ⟨hr, hab, hsub, hgen a (left_mem_Icc.2 hab.le), hgen b (right_mem_Icc.2 hab.le),
    fun τ hτ => (hgen τ hτ).mono (subset_univ _), fun p hp _ he => (hrim p hp he).elim,
    fun p hp q _ _ he => (hrim p hp he).elim⟩, hfar⟩
  calc R ≤ |(|R| + |M| + r + 1)| := by
        linarith [le_abs_self R, le_abs_self (|R| + |M| + r + 1), abs_nonneg M]
    _ ≤ ‖x‖ := le_max_left _ _

end Canon.LinkCobordism
