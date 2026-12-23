/-
Classes of the bundle over a band disc of a layer are leaves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.BandLemma
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DiscPart
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleLeaf
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerRim

/-!
# Classes over the disc of a layer

Let the gaps above the frontier of a band disc of a best surface not be parallel, and let a class
of the bundle lie above the disc only. If it has an inward gap it is a leaf. Otherwise each of its
gaps lies above one point, and these points form a part of the disc. A component of the rest is a
band disc beside parallel gaps, so by the band disc lemma it holds all frontier sides of the disc.
The rest is then connected, so the part is a disc with two lake ends at most, and the class is a
leaf.

## Main results

* `Pattern.IsBandDisc.leafTest_of_upperGap_mem`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- The marked inner lake points of a part are among those of the whole. -/
private theorem card_inner_le {E : Point P.count → Prop} (hEA : ∀ p, E p → A p) :
    Nat.card {p // E p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner E p} ≤
      Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p} :=
  Nat.card_le_card_of_injective (fun p => ⟨p.1, hEA p.1 p.2.1, p.2.2.1, p.2.2.2.1,
    fun q hq => hEA q (p.2.2.2.2 q hq)⟩) fun _ _ e =>
      Subtype.ext (congrArg (fun u : {p // A p ∧ _} => u.1) e)

/-- Two lake ends and the marks inside a part of a band disc are three at most. -/
private theorem IsBandDisc.marks_part (h : P.IsBandDisc s A) {E : Point P.count → Prop}
    (hEA : ∀ p, E p → A p) (hE : P.lakeEnds E ≤ 2) :
    P.lakeEnds E + Nat.card {p // E p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧
      P.IsInner E p} ≤ 5 ∧ P.lakeEnds E + P.innerMarks E ≤ 3 := by
  by_cases hlt : P.lakeEnds A < 2
  · have hno : ∀ p, E p → C.kind p.1 ≠ .lake := fun p hp =>
      kind_ne_lake_of_lakeEnds_lt h.arc h.flip h.connected h.exists_frontier h.openEuler_eq
        h.crossings_le hlt (hEA p hp)
    have h₁ : P.lakeEnds E = 0 :=
      Nat.card_eq_zero.2 (.inl ⟨fun p => hno p.1 p.2.1 p.2.2.1⟩)
    have h₂ : Nat.card {p // E p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧
        P.IsInner E p} = 0 := Nat.card_eq_zero.2 (.inl ⟨fun p => hno p.1 p.2.1 p.2.2.1⟩)
    rw [innerMarks, h₁, h₂]
    omega
  · have hc := h.crossings_le
    have := card_inner_le (P := P) hEA
    rw [innerMarks] at hc ⊢
    omega

/-- The points of a band disc below the gaps of a class without inward gaps. -/
private structure IsLowerPart (P : C.Pattern) (s : Point P.count → Bool) (A : Point P.count → Prop)
    (x : Place P.count) (L : Point P.count → Prop) : Prop where
  /-- The part consists of the points of the disc with upper gap in the class. -/
  mem_iff : ∀ p, L p ↔ A p ∧ P.bundleSetoid x (P.upperGap s p)
  /-- The gaps of the class are parallel. -/
  parallel : ∀ z, P.bundleSetoid x z → P.IsParallelGap z
  /-- The gaps of the class are not inward. -/
  not_inward : ∀ z, P.bundleSetoid x z → ¬ P.IsInwardGap s z
  /-- Each gap of the class is above a point of the part. -/
  exists_below : ∀ z, P.bundleSetoid x z → ∃ q, L q ∧ P.upperGap s q = z
  /-- The part follows the arcs. -/
  arc : ∀ p, L (P.arc p) ↔ L p
  /-- The part follows the flips. -/
  flip : ∀ p, L (P.flipPoint p) ↔ L p
  /-- The part has no frontier side of the disc. -/
  glue_mem : ∀ p, L p → A (P.gluePoint p)
  /-- The part is connected within itself. -/
  connected : ∀ p q, L p → L q →
    Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) p q

/-- In a class above the disc only, not inward on either side, each gap is above one point. -/
private theorem exists_below (h : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p)) {x : Place P.count}
    (hx : P.IsParallelGap x) (hin : ¬ P.IsInwardGap s x)
    (hin' : ¬ P.IsInwardGap (fun p => !s p) x) (hinside : ∀ q, P.upperGap s q = x → A q)
    {z : Place P.count} (hz : P.bundleSetoid x z) :
    ¬ P.IsInwardGap s z ∧ ∃ q, A q ∧ P.upperGap s q = z := by
  let T : Place P.count → Prop := fun z =>
    ¬ P.IsInwardGap s z ∧ ¬ P.IsInwardGap (fun p => !s p) z ∧ ∀ q, P.upperGap s q = z → A q
  have hstep : ∀ u v, P.IsBundleStep u v → T u → T v := by
    rintro u v ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ ⟨h₁, h₂, h₃⟩
    · refine ⟨fun e => h₁ ?_, fun e => h₂ ?_, fun q hq => (h.flip q).1 (h₃ _ ?_)⟩
      · simpa only [P.flipGap_flipGap] using e.flipGap hs
      · simpa only [P.flipGap_flipGap] using e.flipGap hs.not
      · rw [upperGap_flipPoint hs, hq, P.flipGap_flipGap]
    · refine ⟨fun e => h₁ ?_, fun e => h₂ ?_, fun q hq => (h.arc q).1 (h₃ _ ?_)⟩
      · simpa only [hu.isStrip.stripMate.2] using e.stripMate hs hv.isStrip
      · simpa only [hu.isStrip.stripMate.2] using e.stripMate hs.not hv.isStrip
      · rw [upperGap_arc hs (by rw [hq]; exact hv.isStrip), hq, hu.isStrip.stripMate.2]
    · have hk' : C.kind (P.glueGap u).1 = .glued := by rw [fst_glueGap, C.kind_glue, hk]
      refine ⟨fun e => h₁ ?_, fun e => h₂ ?_, fun q hq => by_contra fun hA => ?_⟩
      · simpa only [P.glueGap_glueGap] using e.glueGap hs hk'
      · simpa only [P.glueGap_glueGap] using e.glueGap hs.not hk'
      · have hkq : C.kind q.1 = .glued := by rw [← kind_upperGap (s := s) q, hq, hk']
        have hg : P.upperGap s (P.gluePoint q) = u := by
          rw [upperGap_gluePoint hs hkq, hq, P.glueGap_glueGap]
        exact hrim _ ⟨h₃ _ hg, by rwa [P.gluePoint_gluePoint]⟩ (by rwa [hg])
  have key : ∀ u v, P.bundleSetoid u v → (T u ↔ T v) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      refine ⟨hstep u v e, hstep v u ?_⟩
      obtain ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ := e
      · exact ⟨hv, hu, .inl (P.flipGap_flipGap u).symm⟩
      · exact ⟨hv, hu, .inr (.inl hu.isStrip.stripMate.2.symm)⟩
      · exact ⟨hv, hu, .inr (.inr ⟨(C.kind_glue u.1).trans hk, (P.glueGap_glueGap u).symm⟩)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨h₁, h₂, h₃⟩ := (key x z hz).1 ⟨hin, hin', hinside⟩
  refine ⟨h₁, ?_⟩
  have hpar : P.IsParallelGap z := by
    rcases bundleSetoid_eq_or hz with rfl | hz'
    exacts [hx, hz'.2]
  obtain ⟨a, b, ha, hb, -, -⟩ := hpar.isStrip
  cases hsa : s a
  · cases hsb : s b
    · exact ⟨b, h₃ b ((upperGap_of_down hsb).trans hb), (upperGap_of_down hsb).trans hb⟩
    · exact absurd ⟨a, b, ha, hb, by simp [hsa], by simp [hsb]⟩ h₂
  · exact ⟨a, h₃ a ((upperGap_of_up hsa).trans ha), (upperGap_of_up hsa).trans ha⟩

/-- The points below such a class make a connected part of the disc. -/
private theorem isLowerPart (h : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p)) {x : Place P.count}
    (hx : P.IsParallelGap x) (hin : ¬ P.IsInwardGap s x)
    (hin' : ¬ P.IsInwardGap (fun p => !s p) x) (hinside : ∀ q, P.upperGap s q = x → A q) :
    P.IsLowerPart s A x fun p => A p ∧ P.bundleSetoid x (P.upperGap s p) := by
  have hpar : ∀ {z}, P.bundleSetoid x z → P.IsParallelGap z := fun {z} hz => by
    rcases bundleSetoid_eq_or hz with rfl | hz'
    exacts [hx, hz'.2]
  have hlow := fun z (hz : P.bundleSetoid x z) => exists_below h hs hrim hx hin hin' hinside hz
  have huniq : ∀ {p q}, P.bundleSetoid x (P.upperGap s p) →
      P.upperGap s p = P.upperGap s q → q = p := fun hp he =>
    eq_of_upperGap_eq (hlow _ hp).1 he
  let L : Point P.count → Prop := fun p => A p ∧ P.bundleSetoid x (P.upperGap s p)
  have hLbundle : ∀ {p z}, L p → P.IsBundleStep (P.upperGap s p) z → P.bundleSetoid x z :=
    fun hp e => Setoid.trans' _ hp.2 (.rel _ _ e)
  have hLflip₁ : ∀ p, L p → L (P.flipPoint p) := fun p hp => by
    refine ⟨(h.flip p).2 hp.1, ?_⟩
    rw [upperGap_flipPoint hs]
    exact hLbundle hp ⟨hpar hp.2, (hpar hp.2).flipGap, .inl rfl⟩
  have hLarc₁ : ∀ p, L p → L (P.arc p) := fun p hp => by
    refine ⟨(h.arc p).2 hp.1, ?_⟩
    rw [upperGap_arc hs (hpar hp.2).isStrip]
    exact hLbundle hp ⟨hpar hp.2, (hpar hp.2).stripMate, .inr (.inl rfl)⟩
  have hLarc : ∀ p, L (P.arc p) ↔ L p := fun p =>
    ⟨fun e => P.arc_arc p ▸ hLarc₁ _ e, hLarc₁ p⟩
  have hLflip : ∀ p, L (P.flipPoint p) ↔ L p := fun p =>
    ⟨fun e => P.flipPoint_flipPoint p ▸ hLflip₁ _ e, hLflip₁ p⟩
  have hLA : ∀ p, L p → A (P.gluePoint p) := fun p hp =>
    by_contra fun hA => hrim p ⟨hp.1, hA⟩ (hpar hp.2)
  let R : Point P.count → Point P.count → Prop := fun u v =>
    P.IsPieceStep A u v ∧ (L u ↔ L v)
  have hLR : ∀ p q, L p → L q → Relation.EqvGen R p q := by
    have key : ∀ u v, P.bundleSetoid u v → P.bundleSetoid x u → ∀ p q, A p → A q →
        P.upperGap s p = u → P.upperGap s q = v → Relation.EqvGen R p q := by
      intro u v huv
      induction huv with
      | rel u v e =>
        intro hu p q hAp hAq hp hq
        have hLp : L p := ⟨hAp, hp ▸ hu⟩
        have hLq : L q := ⟨hAq, hq ▸ Setoid.trans' _ hu (.rel _ _ e)⟩
        refine .rel _ _ ⟨⟨hAp, hAq, ?_⟩, iff_of_true hLp hLq⟩
        obtain ⟨hpu, -, rfl | rfl | ⟨hk, rfl⟩⟩ := e
        · refine .inr (.inl (huniq (hLflip₁ p hLp).2 ?_))
          rw [upperGap_flipPoint hs, hp, hq]
        · refine .inl (huniq (hLarc₁ p hLp).2 ?_)
          rw [upperGap_arc hs (hp ▸ hpu.isStrip), hp, hq]
        · have he : P.upperGap s (P.gluePoint p) = P.glueGap u := by
            rw [upperGap_gluePoint hs (by rw [← kind_upperGap (s := s) p, hp, hk]), hp]
          exact .inr (.inr (huniq (he.symm ▸ hq ▸ hLq.2) (he.trans hq.symm)))
      | refl u =>
        intro hu p q _ _ hp hq
        rw [huniq (hp.symm ▸ hu) (hp.trans hq.symm)]
        exact .refl _
      | symm u v huv ih =>
        exact fun hv p q hAp hAq hp hq =>
          .symm _ _ (ih (Setoid.trans' _ hv (Setoid.symm' _ huv)) q p hAq hAp hq hp)
      | trans u v w huv _ ih ih' =>
        intro hu p q hAp hAq hp hq
        have hv := Setoid.trans' _ hu huv
        obtain ⟨r, hAr, hr⟩ := (hlow v hv).2
        exact .trans _ r _ (ih hu p r hAp hAr hp hr) (ih' hv r q hAr hAq hr hq)
    exact fun p q hp hq =>
      key _ _ (Setoid.trans' _ (Setoid.symm' _ hp.2) hq.2) hp.2 p q hp.1 hq.1 rfl rfl
  refine ⟨fun p => Iff.rfl, fun z => hpar, fun z hz => (hlow z hz).1, fun z hz => ?_, hLarc,
    hLflip, hLA, hLR⟩
  obtain ⟨q, hq, hqz⟩ := (hlow z hz).2
  exact ⟨q, ⟨hq, hqz ▸ hz⟩, hqz⟩

variable {x : Place P.count} {L : Point P.count → Prop}

/-- No frontier side of the disc is in the part. -/
private theorem IsLowerPart.not_frontier (hL : P.IsLowerPart s A x L) {f : Point P.count}
    (hf : P.IsFrontier A f) : ¬ L f := fun h => hf.2 (hL.glue_mem f h)

/-- The class of a point of the rest and what is left of the disc are each connected. -/
private theorem IsLowerPart.eqvGen_join (hL : P.IsLowerPart s A x L) (h : P.IsBandDisc s A)
    {e p₀ : Point P.count} (hp₀ : A p₀) (hL₀ : L p₀)
    (hE : ∀ p, Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p →
      A p ∧ ¬ L p) :
    let E := fun p => Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p
    ∀ p q, A p → A q → (E p ↔ E q) →
      Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (E u ↔ E v)) p q := by
  intro E p q hp hq hpq
  let R : Point P.count → Point P.count → Prop := fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)
  let RE : Point P.count → Point P.count → Prop := fun u v =>
    P.IsPieceStep A u v ∧ (E u ↔ E v)
  have hmono : ∀ {u v}, Relation.EqvGen R u v → Relation.EqvGen RE u v := fun huv =>
    huv.mono fun u v huv => ⟨huv.1, fun hu => .trans _ _ _ hu (.rel _ _ huv),
      fun hv => .trans _ _ _ hv (.symm _ _ (.rel _ _ huv))⟩
  have key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v →
      ((E u ∨ Relation.EqvGen RE p₀ u) ↔ (E v ∨ Relation.EqvGen RE p₀ v)) := by
    intro u v huv
    induction huv with
    | rel u v hst =>
      by_cases hEuv : E u ↔ E v
      · refine or_congr hEuv ⟨fun e' => .trans _ _ _ e' (.rel _ _ ⟨hst, hEuv⟩),
          fun e' => .trans _ _ _ e' (.symm _ _ (.rel _ _ ⟨hst, hEuv⟩))⟩
      · have hdiff : ¬ (L u ↔ L v) := fun e' =>
          hEuv ⟨fun hu => .trans _ _ _ hu (.rel _ _ ⟨hst, e'⟩),
            fun hv => .trans _ _ _ hv (.symm _ _ (.rel _ _ ⟨hst, e'⟩))⟩
        by_cases hu : E u
        · have hv : L v := by_contra fun hv => hdiff (iff_of_false (hE u hu).2 hv)
          exact iff_of_true (.inl hu) (.inr (hmono (hL.connected p₀ v hL₀ hv)))
        · have hv : E v := by_contra fun hv => hEuv (iff_of_false hu hv)
          have hu' : L u := by_contra fun hu' => hdiff (iff_of_false hu' (hE v hv).2)
          exact iff_of_true (.inr (hmono (hL.connected p₀ u hL₀ hu'))) (.inl hv)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  by_cases hEp : E p
  · exact .trans _ _ _ (.symm _ _ (hmono hEp)) (hmono (hpq.1 hEp))
  · have hp' := ((key _ _ (h.connected p₀ p hp₀ hp)).1 (.inr (.refl _))).resolve_left hEp
    have hq' := ((key _ _ (h.connected p₀ q hp₀ hq)).1 (.inr (.refl _))).resolve_left
      (mt hpq.2 hEp)
    exact .trans _ _ _ (.symm _ _ hp') hq'

/-- The class of a point of the rest is beside the part. -/
private theorem IsLowerPart.exists_glue_mem (hL : P.IsLowerPart s A x L) (h : P.IsBandDisc s A)
    {e p₀ : Point P.count} (he : A e) (hp₀ : A p₀) (hL₀ : L p₀)
    (hE : ∀ p, Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p →
      A p ∧ ¬ L p) :
    ∃ p, Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p ∧
      L (P.gluePoint p) := by
  let E : Point P.count → Prop := fun p =>
    Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p
  have hE₀ : ¬ E p₀ := fun e' => (hE p₀ e').2 hL₀
  have hnext : ∀ {u v}, E u → P.IsPieceStep A u v → ¬ L v → E v := fun hu hst hv =>
    .trans _ _ _ hu (.rel _ _ ⟨hst, iff_of_false (hE _ hu).2 hv⟩)
  by_contra! hno
  have key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v → (E u ↔ E v) := by
    have one : ∀ u v, P.IsPieceStep A u v → E u → E v := fun u v hst hu => by
      refine hnext hu hst fun hv => ?_
      rcases hst.2.2 with rfl | rfl | rfl
      · exact (hE u hu).2 ((hL.arc u).1 hv)
      · exact (hE u hu).2 ((hL.flip u).1 hv)
      · exact hno u hu hv
    intro u v huv
    induction huv with
    | rel u v hst =>
      refine ⟨one u v hst, one v u ⟨hst.2.1, hst.1, ?_⟩⟩
      rcases hst.2.2 with rfl | rfl | rfl
      exacts [.inl (P.arc_arc u).symm, .inr (.inl (P.flipPoint_flipPoint u).symm),
        .inr (.inr (P.gluePoint_gluePoint u).symm)]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hE₀ ((key _ _ (h.connected e p₀ he hp₀)).1 (.refl e))

/-- A class of steps on either side of a part is connected within itself. -/
private theorem eqvGen_isPieceStep_class {e u v : Point P.count}
    (hu : Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e u)
    (hv : Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e v) :
    Relation.EqvGen (P.IsPieceStep fun p =>
      Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p) u v :=
  (eqvGen_isPieceStep_split ((Relation.EqvGen.trans _ _ _ (.symm _ _ hu) hv).mono
    fun _ _ hab => ⟨hab.1, fun ha => .trans _ _ _ ha (.rel _ _ hab),
      fun hb => .trans _ _ _ hb (.symm _ _ (.rel _ _ hab))⟩)).2.1 hu

/-- The component of a point of the rest is a band disc beside parallel gaps, which is absurd
unless it holds all frontier sides of the disc. -/
private theorem IsLowerPart.false_of_component (hL : P.IsLowerPart s A x L)
    (h : P.IsBandDisc s A) (hbest : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p))
    {E : Point P.count → Prop} {e : Point P.count}
    (hEdef : ∀ p, E p ↔ Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p)
    (he : A e) (hLe : ¬ L e) {f : Point P.count} (hf : P.IsFrontier A f) (hfe : ¬ E f)
    (hone : Nat.card {p // E p ∧ C.kind p.1 = .lake ∧ P.IsRim A p ∧
      ∃ q, E q ∧ P.IsFrontier A q} ≤ 1) : False := by
  have hs := hbest.coorientation
  obtain rfl : E = fun p =>
      Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e p :=
    funext fun p => propext (hEdef p)
  clear hEdef
  let R : Point P.count → Point P.count → Prop := fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)
  let E : Point P.count → Prop := fun p => Relation.EqvGen R e p
  obtain ⟨p₀, hL₀, -⟩ := hL.exists_below x (Setoid.refl' _ x)
  have hp₀ := ((hL.mem_iff p₀).1 hL₀).1
  have hE : ∀ p, E p → A p ∧ ¬ L p := by
    have key : ∀ u v, Relation.EqvGen R u v → ((A u ∧ ¬ L u) ↔ (A v ∧ ¬ L v)) := by
      intro u v huv
      induction huv with
      | rel u v e => rw [e.2, iff_true_intro e.1.1, iff_true_intro e.1.2.1]
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun p hp => (key e p hp).1 ⟨he, hLe⟩
  have hnext : ∀ {u v}, E u → P.IsPieceStep A u v → ¬ L v → E v := fun hu hst hv =>
    .trans _ _ _ hu (.rel _ _ ⟨hst, iff_of_false (hE _ hu).2 hv⟩)
  have hEarc₁ : ∀ p, E p → E (P.arc p) := fun p hp =>
    hnext hp ⟨(hE p hp).1, (h.arc p).2 (hE p hp).1, .inl rfl⟩ (mt (hL.arc p).1 (hE p hp).2)
  have hEflip₁ : ∀ p, E p → E (P.flipPoint p) := fun p hp =>
    hnext hp ⟨(hE p hp).1, (h.flip p).2 (hE p hp).1, .inr (.inl rfl)⟩
      (mt (hL.flip p).1 (hE p hp).2)
  have hEarc : ∀ p, E (P.arc p) ↔ E p := fun p =>
    ⟨fun e => P.arc_arc p ▸ hEarc₁ _ e, hEarc₁ p⟩
  have hEflip : ∀ p, E (P.flipPoint p) ↔ E p := fun p =>
    ⟨fun e => P.flipPoint_flipPoint p ▸ hEflip₁ _ e, hEflip₁ p⟩
  have hbeside : ∀ p, E p → A (P.gluePoint p) → ¬ E (P.gluePoint p) → L (P.gluePoint p) :=
    fun p hp hA hn => by_contra fun hL => hn (hnext hp ⟨(hE p hp).1, hA, .inr (.inr rfl)⟩ hL)
  have hE₀ : ¬ E p₀ := fun e' => (hE p₀ e').2 hL₀
  have hjoin := hL.eqvGen_join h hp₀ hL₀ hE
  obtain ⟨hopen, hlake⟩ :=
    h.openEuler_part (fun p hp => (hE p hp).1) hEarc hEflip (.refl e) hf hfe hjoin
  have hK : Nat.card {p // E p ∧ C.kind p.1 = .lake ∧ P.IsRim A p ∧
      ∃ q, E q ∧ P.IsFrontier A q} ≤ 1 := hone
  have hends : P.lakeEnds E ≤ 2 := by
    obtain ⟨k, hk⟩ := even_lakeEnds (P := P) hEarc
    omega
  -- it is beside the part
  obtain ⟨p, hp, hpL⟩ := hL.exists_glue_mem h he hp₀ hL₀ hE
  have hkp : C.kind p.1 = .glued := by
    by_contra hk
    rw [P.gluePoint_eq_self hk] at hpL
    exact (hE p hp).2 hpL
  have hband : P.IsBandDisc s E := by
    refine ⟨hEarc, hEflip, ⟨p, hp, fun e' => (hE _ e').2 hpL⟩, fun u v hu hv => ?_, hopen,
      fun u hu => ?_, fun u v hu hv huv => ?_,
      (h.marks_part (fun q hq => (hE q hq).1) hends).2⟩
    · exact eqvGen_isPieceStep_class hu hv
    · by_cases hA : A (P.gluePoint u)
      · have hLu := hbeside u hu.1 hA hu.2
        have hk := hu.kind_eq
        have hk' : C.kind (P.upperGap s (P.gluePoint u)).1 = .glued := by
          rw [kind_upperGap, fst_gluePoint, C.kind_glue, hk]
        have := (hL.parallel _ ((hL.mem_iff _).1 hLu).2).isStrip.glueGap hk'
        rwa [← upperGap_gluePoint hs (by rw [fst_gluePoint, C.kind_glue, hk]),
          P.gluePoint_gluePoint] at this
      · exact h.strip u ⟨(hE u hu.1).1, hA⟩
    · obtain ⟨q, hq, hqE, hqI⟩ := (isCutRim_iff_isRim hEflip).2 hu
      have hqn : ¬ E (P.gluePoint q) := fun e' => hqI ⟨hqE, e'⟩
      by_cases hA : A (P.gluePoint q)
      · refine eq_of_upperGap_eq ?_ huv
        rw [isInwardGap_upperGap_congr hs
          (Setoid.trans' _ hq (circleSetoid_right P.flipPoint P.gluePoint q))]
        exact hL.not_inward _ ((hL.mem_iff _).1 (hbeside q hqE hA hqn)).2
      · exact h.apart u v ((isRim_congr hq).2 (IsFrontier.isRim ⟨(hE q hqE).1, hA⟩))
          (hE v hv).1 huv
  have hcurve : ∀ u, (∀ q, P.SameCurve u q → P.HasParallelAbove s q) →
      P.IsParallelGap (P.upperGap s u) := fun u => hbest.isNormal.isParallelGap_upperGap hs
  rcases hbest.hasParallelAbove_or_of_isBandDisc hG hband with hpa | hpa
  · -- then the class goes on into it
    have hpp := hcurve p fun q hq => hpa q ((hband.sameCurve_iff hq).1 hp)
    obtain ⟨-, hb⟩ := (hL.mem_iff _).1 hpL
    refine (hE p hp).2 ((hL.mem_iff _).2 ⟨(hE p hp).1,
      Setoid.trans' _ hb (.rel _ _ ⟨hL.parallel _ hb, hpp, .inr (.inr ⟨?_, ?_⟩)⟩)⟩)
    · rw [kind_upperGap, fst_gluePoint, C.kind_glue, hkp]
    · rw [← upperGap_gluePoint hs (by rw [fst_gluePoint, C.kind_glue, hkp]),
        P.gluePoint_gluePoint]
  · exact hrim f hf (hcurve f fun q hq =>
      (hpa q fun hqE => hfe ((hband.sameCurve_iff hq).2 hqE)).1)

/-- A component of the rest of the disc holds all its frontier sides. -/
private theorem IsLowerPart.eqvGen_frontier (hL : P.IsLowerPart s A x L) (h : P.IsBandDisc s A)
    (hbest : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p)) {e : Point P.count}
    (he : A e) (hLe : ¬ L e) {f : Point P.count} (hf : P.IsFrontier A f) :
    Relation.EqvGen (fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)) e f := by
  let R : Point P.count → Point P.count → Prop := fun u v => P.IsPieceStep A u v ∧ (L u ↔ L v)
  let K : Point P.count → Point P.count → Prop := fun e p => Relation.EqvGen R e p ∧
    C.kind p.1 = .lake ∧ P.IsRim A p ∧ ∃ q, Relation.EqvGen R e q ∧ P.IsFrontier A q
  by_contra hne
  by_cases hone : Nat.card {p // K e p} ≤ 1
  · exact hL.false_of_component h hbest hG hrim (fun _ => Iff.rfl) he hLe hf hne hone
  have hdisj : ∀ p, Relation.EqvGen R e p → ¬ Relation.EqvGen R f p := fun p h₁ h₂ =>
    hne (.trans _ _ _ h₁ (.symm _ _ h₂))
  obtain ⟨⟨p, -, -, -, q, hq, hqA⟩⟩ :=
    (Nat.card_pos_iff.1 (show 0 < Nat.card {p // K e p} by omega)).1
  refine hL.false_of_component h hbest hG hrim (E := Relation.EqvGen R f) (fun _ => Iff.rfl) hf.1
    (hL.not_frontier hf) hqA (hdisj q hq) ?_
  change Nat.card {p // K f p} ≤ 1
  have hsum : Nat.card ({p // K e p} ⊕ {p // K f p}) ≤ P.lakeEnds A := by
    have hA : ∀ a, A a → ∀ p, Relation.EqvGen R a p → A p := by
      have key : ∀ u v, Relation.EqvGen R u v → (A u ↔ A v) := by
        intro u v huv
        induction huv with
        | rel u v e => exact iff_of_true e.1.1 e.1.2.1
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact fun a ha p hp => (key a p hp).1 ha
    refine Nat.card_le_card_of_injective (Sum.elim
      (fun p => ⟨p.1, hA e he p.1 p.2.1, p.2.2.1, p.2.2.2.1⟩)
      fun p => ⟨p.1, hA f hf.1 p.1 p.2.1, p.2.2.1, p.2.2.2.1⟩) ?_
    rintro (u | u) (v | v) huv <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at huv
    · exact congrArg Sum.inl (Subtype.ext huv)
    · exact absurd (huv ▸ v.2.1) (hdisj _ u.2.1)
    · exact absurd (huv ▸ u.2.1) (hdisj _ v.2.1)
    · exact congrArg Sum.inr (Subtype.ext huv)
  rw [Nat.card_sum] at hsum
  have := h.crossings_le
  omega

/-- **The part is an open disc** with two lake ends at most. -/
private theorem IsLowerPart.openEuler_eq (hL : P.IsLowerPart s A x L) (h : P.IsBandDisc s A)
    (hbest : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p)) :
    P.openEuler L = 1 ∧ P.lakeEnds L ≤ 2 := by
  obtain ⟨p₀, hL₀, -⟩ := hL.exists_below x (Setoid.refl' _ x)
  obtain ⟨f, hf⟩ := h.exists_frontier
  obtain ⟨hopen, hlake⟩ := h.openEuler_part (fun p hp => ((hL.mem_iff p).1 hp).1) hL.arc hL.flip
    hL₀ hf (hL.not_frontier hf) fun p q hp hq hpq => by
      by_cases hLp : L p
      · exact hL.connected p q hLp (hpq.1 hLp)
      · exact .trans _ _ _ (hL.eqvGen_frontier h hbest hG hrim hp hLp hf)
          (.symm _ _ (hL.eqvGen_frontier h hbest hG hrim hq (mt hpq.2 hLp) hf))
  refine ⟨hopen, ?_⟩
  have : Nat.card {p // L p ∧ C.kind p.1 = .lake ∧ P.IsRim A p ∧
      ∃ q, L q ∧ P.IsFrontier A q} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun p => by
      obtain ⟨-, -, -, q, hq, hqA⟩ := p.2
      exact hL.not_frontier hqA hq⟩)
  omega

open scoped Classical in
/-- The base of the class is the part. -/
private theorem IsLowerPart.baseEuler_eq (hL : P.IsLowerPart s A x L)
    (hs : P.IsCoorientation s) :
    P.baseEuler (univ.filter fun z => P.bundleSetoid x z) = P.openEuler L := by
  set c : Finset (Place P.count) := univ.filter fun z => P.bundleSetoid x z with hcdef
  have hmemc : ∀ {z}, z ∈ c ↔ P.bundleSetoid x z := fun {z} => by simp [hcdef]
  have hpar : ∀ {z}, P.bundleSetoid x z → P.IsParallelGap z := fun hz => hL.parallel _ hz
  have hmem : ∀ {p}, L p → P.bundleSetoid x (P.upperGap s p) := fun hp => ((hL.mem_iff _).1 hp).2
  let eL : {p // L p} ≃ {z // z ∈ c} :=
    { toFun := fun p => ⟨P.upperGap s p.1, hmemc.2 (hmem p.2)⟩
      invFun := fun z => ⟨(hL.exists_below z.1 (hmemc.1 z.2)).choose,
        (hL.exists_below z.1 (hmemc.1 z.2)).choose_spec.1⟩
      left_inv := fun p => Subtype.ext
        (eq_of_upperGap_eq (hL.not_inward _ (hmem p.2))
          (hL.exists_below _ (hmemc.1 (hmemc.2 (hmem p.2)))).choose_spec.2.symm)
      right_inv := fun z => Subtype.ext (hL.exists_below z.1 (hmemc.1 z.2)).choose_spec.2 }
  let cross : {p // L p} → {p // L p} := fun p =>
    if hp : L (P.gluePoint p.1) then ⟨P.gluePoint p.1, hp⟩ else p
  have hcross : Function.Involutive cross := fun p => by
    by_cases hp : L (P.gluePoint p.1)
    · simp [cross, hp, P.gluePoint_gluePoint, p.2]
    · simp [cross, hp]
  let a : Perm {p // L p} := P.arc.subtypePerm (p := fun x => x ∈ {p | L p}) hL.arc
  let b : Perm {p // L p} := P.flipPoint.subtypePerm (p := fun x => x ∈ {p | L p}) hL.flip
  let g : Perm {p // L p} := hcross.toPerm cross
  have hgval : ∀ p, (g p).1 = if L (P.gluePoint p.1) then P.gluePoint p.1 else p.1 := fun p => by
    show (cross p).1 = _
    by_cases hp : L (P.gluePoint p.1) <;> simp [cross, hp]
  let F : Perm (Place P.count) := Function.Involutive.toPerm _ P.flipGap_flipGap
  let M : Perm (Place P.count) := Function.Involutive.toPerm _ P.mateIn_mateIn
  let G : Perm (Place P.count) := Function.Involutive.toPerm _ P.glueIn_glueIn
  have hinC : ∀ (r : Perm (Place P.count)), (∀ z, r (r z) = z) →
      (∀ z, P.bundleSetoid x z → P.bundleSetoid x (r z)) →
      ∀ z, r z ∈ {z | z ∈ c} ↔ z ∈ {z | z ∈ c} := fun r hr h' z => by
    show r z ∈ c ↔ z ∈ c
    rw [hmemc, hmemc]
    exact ⟨fun e => hr z ▸ h' _ e, h' z⟩
  have hFc := hinC F P.flipGap_flipGap fun z hz =>
    Setoid.trans' _ hz (.rel _ _ ⟨hpar hz, (hpar hz).flipGap, .inl rfl⟩)
  have hMc := hinC M P.mateIn_mateIn fun z hz => by
    show P.bundleSetoid x (P.mateIn z)
    rw [mateIn, if_pos (hpar hz)]
    exact Setoid.trans' _ hz (.rel _ _ ⟨hpar hz, (hpar hz).stripMate, .inr (.inl rfl)⟩)
  have hGc := hinC G P.glueIn_glueIn fun z hz => by
    show P.bundleSetoid x (P.glueIn z)
    rw [glueIn]
    split_ifs with hg
    · exact Setoid.trans' _ hz (.rel _ _ ⟨hg.1, hg.2.2, .inr (.inr ⟨hg.2.1, rfl⟩)⟩)
    · exact hz
  have hb : ∀ p, eL (b p) = F.subtypePerm hFc (eL p) := fun p =>
    Subtype.ext (upperGap_flipPoint hs p.1)
  have ha : ∀ p, eL (a p) = M.subtypePerm hMc (eL p) := fun p => Subtype.ext <| by
    show P.upperGap s (P.arc p.1) = P.mateIn (P.upperGap s p.1)
    rw [upperGap_arc hs (hpar (hmem p.2)).isStrip, mateIn, if_pos (hpar (hmem p.2))]
  have hg : ∀ p, eL (g p) = G.subtypePerm hGc (eL p) := fun p => Subtype.ext <| by
    show P.upperGap s (g p).1 = P.glueIn (P.upperGap s p.1)
    rw [hgval, glueIn]
    by_cases hk : C.kind p.1.1 = .glued
    swap
    · rw [show (if L (P.gluePoint p.1) then P.gluePoint p.1 else p.1) = p.1 by
          split_ifs <;> simp [P.gluePoint_eq_self hk], if_neg]
      exact fun hg => hk (by rw [← kind_upperGap (s := s) p.1]; exact hg.2.1)
    by_cases hLg : L (P.gluePoint p.1)
    · rw [if_pos hLg, if_pos ⟨hpar (hmem p.2), by rw [kind_upperGap, hk], by
        rw [← upperGap_gluePoint hs hk]; exact hpar (hmem hLg)⟩, upperGap_gluePoint hs hk]
    · rw [if_neg hLg, if_neg]
      rintro ⟨h₁, h₂, h₃⟩
      refine hLg ((hL.mem_iff _).2 ⟨hL.glue_mem _ p.2, ?_⟩)
      rw [upperGap_gluePoint hs hk]
      exact Setoid.trans' _ (hmem p.2) (.rel _ _ ⟨h₁, h₃, .inr (.inr ⟨h₂, rfl⟩)⟩)
  rw [openEuler_eq_eulerChar hL.arc hL.flip a b g (fun _ => rfl) (fun _ => rfl) hgval,
    NormalSurfaces.numCircles_congr eL hb hg, NormalSurfaces.numCircles_congr eL ha hg,
    NormalSurfaces.numCircles_congr eL ha hb, Contraction.numCircles_comm (M.subtypePerm hMc)
      (F.subtypePerm hFc)]
  simp only [numCircles, baseEuler]
  refine congrArg₂ (· + ·) (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) ?_ ?_) (congrArg Nat.cast ?_)
  exacts [congrArg (fun r => Nat.card (Quotient r))
      (FlagMove.circleSetoid_subtypePerm (K := {z | z ∈ c}) hFc hGc).symm,
    congrArg (fun r => Nat.card (Quotient r))
      (FlagMove.circleSetoid_subtypePerm (K := {z | z ∈ c}) hMc hGc).symm,
    congrArg (fun r => Nat.card (Quotient r))
      (FlagMove.circleSetoid_subtypePerm (K := {z | z ∈ c}) hFc hMc).symm]

open scoped Classical in
/-- The marks of the class are at the lake ends and the marks inside the part. -/
private theorem IsLowerPart.verticalMarks_le (hL : P.IsLowerPart s A x L)
    (hs : P.IsCoorientation s) (hG : C.IsGoodStage)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) :
    ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
        (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z)) ≤
      P.lakeEnds L + Nat.card {p // L p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧
        P.IsInner L p} + P.lakeEnds L := by
  set c : Finset (Place P.count) := univ.filter fun z => P.bundleSetoid x z with hcdef
  have hmemc : ∀ {z}, z ∈ c ↔ P.bundleSetoid x z := fun {z} => by simp [hcdef]
  have hpar : ∀ {z}, P.bundleSetoid x z → P.IsParallelGap z := fun hz => hL.parallel _ hz
  have hW := hV.isUngluable_frontier
  set W := (C.cut P).frontier (P.bundleVerticals P.parallelGaps) with hWdef
  let f' : Place P.count → Fin (C.cut P).size := fun z => cutEquiv P (.seg z)
  have hkind : ∀ z, (C.cut P).kind (f' z) = C.kind z.1 := fun z => by rw [cut_kind, cutKind]
  have hflip : ∀ z, (C.cut P).flip (f' z) = f' (P.flipGap z) := fun z => by rw [cut_flip_seg]
  have hflipc : ∀ {z}, z ∈ c → P.flipGap z ∈ c := fun {z} hz => hmemc.2
    (Setoid.trans' _ (hmemc.1 hz) (.rel _ _ ⟨hpar (hmemc.1 hz), (hpar (hmemc.1 hz)).flipGap,
      .inl rfl⟩))
  let lakes : Finset (Place P.count) := c.filter fun z =>
    C.kind z.1 = .lake ∧ (C.mark z.1 = true ∨ f' (P.flipGap z) ∈ W)
  let corners : Finset (Place P.count) := c.filter fun z =>
    f' z ∈ W ∧ C.kind (P.flipGap z).1 = .lake
  have hsub : (P.bundleVerticals c).filter (fun d =>
      ((C.cut P).unglue hW).kind d = .lake ∧ ((C.cut P).unglue hW).mark d = true) ⊆
      (lakes ∪ corners).image f' := by
    intro d hd
    obtain ⟨hd, -, hm⟩ := mem_filter.1 hd
    obtain ⟨z, hz, rfl⟩ := mem_bundleVerticals.1 hd
    change ((C.cut P).unglue hW).mark (f' z) = true at hm
    rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P), hflip, hkind, hkind] at hm
    refine mem_image.2 ⟨z, mem_union.2 ?_, rfl⟩
    rcases hm with hm | hm | hm
    · rw [show (C.cut P).mark (f' z) = C.mark z.1 by rw [cut_mark, cutMark]] at hm
      exact .inl (mem_filter.2 ⟨hz, (hG.marksOnSeams _ hm).1, .inl hm⟩)
    · exact .inr (mem_filter.2 ⟨hz, hm⟩)
    · exact .inl (mem_filter.2 ⟨hz, hm.2, .inr hm.1⟩)
  -- a lake point beside a frontier gap is on the rim of the part
  have hrimL : ∀ z ∈ c, f' z ∈ W → ∀ q, L q → P.upperGap s q = P.flipGap z → P.IsRim L q := by
    intro z hz hzW q hq hqz
    obtain ⟨hk, hne⟩ := mem_frontier.1 hzW
    rw [hkind] at hk
    refine (isRim_congr (circleSetoid_left P.flipPoint P.gluePoint q)).2
      (IsFrontier.isRim ⟨(hL.flip q).2 hq, fun hLg => hne (iff_of_true ?_ ?_)⟩)
    · exact mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 (hpar (hmemc.1 hz)), rfl⟩))
    · have he : P.upperGap s (P.flipPoint q) = z := by
        rw [upperGap_flipPoint hs, hqz, P.flipGap_flipGap]
      have hpar' := hpar ((hL.mem_iff _).1 hLg).2
      rw [upperGap_gluePoint hs (by rw [← kind_upperGap (s := s), he, hk]), he] at hpar'
      refine mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 hpar', ?_⟩))
      rw [cut_glue, cutGlue, if_pos hk]
      rfl
  have hpoint : ∀ z ∈ c, ∃ q, L q ∧ P.upperGap s q = z := fun z hz =>
    hL.exists_below z (hmemc.1 hz)
  choose low hlowL hlowgap using hpoint
  have hcorners : corners.card ≤ P.lakeEnds L := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun z =>
      have hz := mem_filter.1 z.2
      ⟨low _ (hflipc hz.1), hlowL _ _,
        by rw [← kind_upperGap (s := s), hlowgap]; exact hz.2.2,
        hrimL _ hz.1 hz.2.1 _ (hlowL _ _) (hlowgap _ _)⟩) fun z w e => ?_
    have e' := congrArg (fun u : {p // L p ∧ _} => P.upperGap s u.1) e
    simp only [hlowgap] at e'
    exact Subtype.ext (by simpa only [P.flipGap_flipGap] using congrArg P.flipGap e')
  have hlakes : lakes.card ≤ P.lakeEnds L + Nat.card {p // L p ∧ C.kind p.1 = .lake ∧
      C.mark p.1 = true ∧ P.IsInner L p} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, lakeEnds, ← Nat.card_sum]
    have hcase : ∀ z : lakes, let q := low z.1 (mem_filter.1 z.2).1
        C.kind q.1 = .lake ∧ (P.IsRim L q ∨ (C.mark q.1 = true ∧ P.IsInner L q)) := by
      rintro ⟨z, hz⟩
      obtain ⟨hz, hk, hm⟩ := mem_filter.1 hz
      have hfst : (low z hz).1 = z.1 := by rw [← fst_upperGap (s := s), hlowgap]
      refine ⟨by rw [hfst, hk], (isInner_or_isRim (hlowL z hz)).symm.imp_right fun hi => ?_⟩
      refine ⟨by_contra fun hm' => ?_, hi⟩
      refine hi.not_isRim (hrimL _ (hflipc hz) (hm.resolve_left fun e => hm' ?_) _ (hlowL z hz) ?_)
      · rw [hfst]
        exact e
      · rw [hlowgap, P.flipGap_flipGap]
    refine Nat.card_le_card_of_injective (fun z : lakes =>
      let q := low z.1 (mem_filter.1 z.2).1
      if hr : P.IsRim L q then Sum.inl ⟨q, hlowL _ _, (hcase z).1, hr⟩
      else Sum.inr ⟨q, hlowL _ _, (hcase z).1, (hcase z).2.resolve_left hr⟩) fun z w e => ?_
    have e' : low z.1 (mem_filter.1 z.2).1 = low w.1 (mem_filter.1 w.2).1 := by
      by_cases h₁ : P.IsRim L (low z.1 (mem_filter.1 z.2).1) <;>
        by_cases h₂ : P.IsRim L (low w.1 (mem_filter.1 w.2).1) <;>
        simp [h₁, h₂] at e
      · exact e
      · exact e
    exact Subtype.ext (by rw [← hlowgap z.1 (mem_filter.1 z.2).1, e', hlowgap])
  calc _ ≤ _ := card_le_card hsub
    _ ≤ lakes.card + corners.card := card_image_le.trans (card_union_le _ _)
    _ ≤ _ := by omega

open scoped Classical in
/-- **A class above the disc of a layer only is a leaf.** -/
theorem IsBandDisc.leafTest_of_upperGap_mem (h : P.IsBandDisc s A) (hbest : P.IsBestSurface s)
    (hG : C.IsGoodStage) (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p))
    {x : Place P.count} (hx : P.IsParallelGap x) (hinside : ∀ q, P.upperGap s q = x → A q)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) :
    P.baseEuler (univ.filter fun z => P.bundleSetoid x z) = 1 ∧
      ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
        (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z)) < 8 := by
  have hs := hbest.coorientation
  by_cases hin : P.IsInwardGap s x
  · exact hbest.leafTest_of_isInwardGap hG hs hx hin hV
  by_cases hin' : P.IsInwardGap (fun p => !s p) x
  · exact hbest.leafTest_of_isInwardGap hG hs.not hx hin' hV
  have hL := isLowerPart h hs hrim hx hin hin' hinside
  obtain ⟨hopen, hends⟩ := hL.openEuler_eq h hbest hG hrim
  refine ⟨(hL.baseEuler_eq hs).trans hopen, ?_⟩
  have hle := hL.verticalMarks_le hs hG hV
  have hmarks := (h.marks_part (fun p hp => ((hL.mem_iff p).1 hp).1) hends).1
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
