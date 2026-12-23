import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PushTaming
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Avoid
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Composite
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Halves

/-!
# Composition of string links respects A_k-equivalence

A clasper for a string link lies over a compact set of heights between the ends, so the link can
be made straight near its ends without changing what the clasper sees. Squeezed into a half of
the cylinder the clasper is one for the stack with a second link, and surgery on it changes that
half alone. So `A_k`-equivalent string links have `A_k`-equivalent compositions.

## Main results

* `Canon.SurfaceStringLink.isAkEquivalent_of_isComposite`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n k : ℕ}
  {x : Fin n → S} {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)}

/-- The points covered by a string link are those of its arcs. -/
lemma mem_image_iff {γ : SurfaceStringLink I x} {p : S × unitInterval} :
    p ∈ γ.toProperLink.image ↔ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, γ.arcs i t = p := by
  simp [ProperLink.image, arcs]

/-- An `A_k`-move between string links is surgery on links straight near their ends that are
isotopic to the two. -/
theorem exists_straight_move (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x)
    {a a' : SurfaceStringLink I x} (h : a.toProperLink.IsAkMove o k a'.toProperLink) :
    ∃ (G : GraphClasper o) (ψ : S × unitInterval → S × unitInterval)
      (g g' : SurfaceStringLink I x), G.IsAdmissible ∧ G.aDegree = k ∧ G.IsTamingMap ψ ∧
      G.IsFor g.toProperLink.image ∧ g.IsStraightNearEnds ∧ g'.IsStraightNearEnds ∧
      a.IsIsotopic g ∧ a'.IsIsotopic g' ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g'.arcs i t = ψ (g.arcs i t) := by
  obtain ⟨G, hadm, hdeg, hfor, ψ, hψ, L, -, hL, hLa⟩ := h
  obtain ⟨O, hmove, hO⟩ := hψ.exists_isMoveOn
  have hint : ∀ q ∈ G.region, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 := fun q hq =>
    height_mem_Ioo (G.isInteriorPoint_of_mem_region hq)
  obtain ⟨g, hg, Ψ, hΨ, hΨ01, hΨc⟩ := exists_straight_avoiding hx hxi a G.isCompact_region hint
  -- every stage meets the region as `a` does
  have hstage : ∀ (γ : SurfaceStringLink I x) (u : ℝ),
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.arcs i t = Ψ i (u, t)) → G.IsFor γ.toProperLink.image := by
    intro γ u e
    refine hfor.congr (Set.ext fun p => ⟨fun ⟨hm, hp⟩ => ⟨?_, hp⟩, fun ⟨hm, hp⟩ => ⟨?_, hp⟩⟩)
    all_goals
      obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 hm
      refine mem_image_iff.2 ⟨i, t, ht, ?_⟩
      rcases hΨc i u t ht with h | ⟨h, h'⟩
    · rw [e i t ht, h]
    · exact absurd hp h
    · rw [e i t ht, h]
    · exact absurd (e i t ht ▸ hp) h'
  have hforg : G.IsFor g.toProperLink.image := hstage g 1 fun i t ht => (hΨ01 i t ht).2.symm
  have hΨO : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (u, t) ∈ O := fun i u t ht =>
    hO _ (hstage ⟨⟨fun i => i.elim0, fun i t => Ψ i (u, t), hΨ.link u⟩, fun i => hΨ.start i u,
      fun i => hΨ.finish i u⟩ u fun _ _ _ => rfl) (mem_image_iff.2 ⟨i, t, ht, rfl⟩)
  have hfix : ∀ q : S × unitInterval, (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 → q ∈ O → ψ q = q ∧
      ψ =ᶠ[𝓝 q] id := fun q hq hqO => by
    have hb : (surfaceCylinderModel I).IsBoundaryPoint q :=
      ((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint q).2 fun hi =>
        hq.elim (fun h => (height_mem_Ioo hi).1.ne' h) fun h => (height_mem_Ioo hi).2.ne h
    exact ⟨(hmove.boundary q hqO hb).self_of_nhds, hmove.boundary q hqO hb⟩
  have hend : ∀ i u, ψ (Ψ i (u, 0)) = (x i, 0) ∧ ψ (Ψ i (u, 1)) = (x i, 1) := fun i u =>
    ⟨(hfix _ (.inl (by simp [hΨ.start])) (hΨO i u 0 (by simp))).1.trans (hΨ.start i u),
      (hfix _ (.inr (by simp [hΨ.finish])) (hΨO i u 1 (by simp))).1.trans (hΨ.finish i u)⟩
  have hψΨ : IsLinkFamily I x fun i q => ψ (Ψ i q) :=
    ⟨fun i => hmove.contMDiffOn.comp (hΨ.smooth i) fun q hq => hΨO i q.1 q.2 hq.2,
      fun u => by
        convert (hΨ.link u).map hmove (fun i => i.elim0) (fun i t ht => hΨO i u t ht) using 2,
      fun i u => (hend i u).1, fun i u => (hend i u).2⟩
  let g' : SurfaceStringLink I x := ⟨⟨fun i => i.elim0, fun i t => ψ (Ψ i (1, t)), hψΨ.link 1⟩,
    fun i => (hend i 1).1, fun i => (hend i 1).2⟩
  have hg' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g'.arcs i t = ψ (g.arcs i t) := fun i t ht =>
    congrArg ψ (hΨ01 i t ht).2
  refine ⟨G, ψ, g, g', hadm, hdeg, hψ, hforg, hg, fun i => ⟨?_, ?_⟩,
    isIsotopic_of_joined ⟨Ψ, hΨ, hΨ01⟩, ?_, hg'⟩
  · have hc : ContinuousWithinAt (g.arcs i) (Icc (0 : ℝ) 1) 0 :=
      (g.toProperLink.isProperLinkFamily.toIsProperImmersionFamily.2.2.2.2.1 i).continuousOn 0
        (by simp)
    have h0 := g.arc_zero i
    filter_upwards [(hg i).1, self_mem_nhdsWithin, hc.eventually
      (hfix (g.arcs i 0) (.inl (by simp [arcs, h0]))
        (hO _ hforg (mem_image_iff.2 ⟨i, 0, by simp, rfl⟩))).2] with t ht htI he
    exact (hg' i t htI).trans (he.trans ht)
  · have hc : ContinuousWithinAt (g.arcs i) (Icc (0 : ℝ) 1) 1 :=
      (g.toProperLink.isProperLinkFamily.toIsProperImmersionFamily.2.2.2.2.1 i).continuousOn 1
        (by simp)
    have h1 := g.arc_one i
    filter_upwards [(hg i).2, self_mem_nhdsWithin, hc.eventually
      (hfix (g.arcs i 1) (.inr (by simp [arcs, h1]))
        (hO _ hforg (mem_image_iff.2 ⟨i, 1, by simp, rfl⟩))).2] with t ht htI he
    exact (hg' i t htI).trans (he.trans ht)
  · let l : SurfaceStringLink I x := ⟨L,
      fun i => (hL i 0 (by simp)).trans (by
        rw [← (hend i 0).1, (hΨ01 i 0 (by simp)).1]; rfl),
      fun i => (hL i 1 (by simp)).trans (by
        rw [← (hend i 0).2, (hΨ01 i 1 (by simp)).1]; rfl)⟩
    refine Relation.EqvGen.trans _ l.toProperLink _ (Relation.EqvGen.symm _ _ hLa)
      (isIsotopic_of_joined (γ := l) ⟨_, hψΨ, fun i t ht => ⟨?_, rfl⟩⟩)
    exact (congrArg ψ (hΨ01 i t ht).1).trans (hL i t ht).symm

/-- Surgery on a clasper pushed by a map gives the result on a link that contains the pushed
part of the first link and is unchanged elsewhere. -/
theorem isAkMove_of_push {G : GraphClasper o} {ψ : S × unitInterval → S × unitInterval}
    {f : S × unitInterval → S × unitInterval}
    (hf : IsOpenPush o o ((surfaceCylinderModel I).interior (S × unitInterval)) f)
    (hinj : Function.Injective f) (hadm : G.IsAdmissible) (hdeg : G.aDegree = k)
    (hψ : G.IsTamingMap ψ) {g g' L L' : SurfaceStringLink I x} (hfor : G.IsFor g.toProperLink.image)
    (hg' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g'.arcs i t = ψ (g.arcs i t))
    (himage : f '' g.toProperLink.image ⊆ L.toProperLink.image)
    (hparts : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ s ∈ Icc (0 : ℝ) 1, L.arcs i t = f (g.arcs i s) ∧ L'.arcs i t = f (g'.arcs i s)) ∨
        L.arcs i t ∉ f '' G.region ∧ L'.arcs i t = L.arcs i t) :
    L.toProperLink.IsAkMove o k L'.toProperLink := by
  set U := (surfaceCylinderModel I).interior (S × unitInterval)
  have hGU : G.region ⊆ U := fun p hp => G.isInteriorPoint_of_mem_region hp
  obtain ⟨ψ', hψ', hψf, hout⟩ := hψ.exists_transport hf hGU
  -- away from the region both maps do nothing
  have hψo : ∀ q ∉ G.region, ψ q = q := by obtain ⟨τ, σ, -, -, h⟩ := hψ; exact h
  have hψ'f : ∀ q, ψ' (f q) = f (ψ q) := fun q => by
    by_cases hq : q ∈ U
    · exact hψf q hq
    · rw [hψo q fun h => hq (hGU h),
        hout (f q) fun h => hq (hGU (hinj.mem_set_image.1 h))]
  refine ⟨G.transport hf hGU, hadm, hdeg, ?_, ψ', hψ', L'.toProperLink, fun i => i.elim0,
    fun i t ht => ?_, Relation.EqvGen.refl _⟩
  · refine ((G.isFor_transport hf hGU (γ := g.toProperLink.image ∩ U) inter_subset_right).1
      (hfor.congr (Set.ext fun p => ⟨fun h => ⟨⟨h.1, hGU h.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩))).congr (Set.ext fun p => ?_)
    rw [G.transport_region hf hGU]
    refine ⟨fun ⟨h, hp⟩ => ⟨himage (image_mono inter_subset_left h), hp⟩, fun ⟨h, hp⟩ => ⟨?_, hp⟩⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 h
    rcases hparts i t ht with ⟨s, hs, e, -⟩ | ⟨hn, -⟩
    · rw [e] at hp ⊢
      exact mem_image_of_mem f ⟨mem_image_iff.2 ⟨i, s, hs, rfl⟩, hGU (hinj.mem_set_image.1 hp)⟩
    · exact absurd hp hn
  · show L'.arcs i t = ψ' (L.arcs i t)
    rcases hparts i t ht with ⟨s, hs, e, e'⟩ | ⟨hn, e'⟩
    · rw [e, e', hψ'f, hg' i s hs]
    · rw [e', hout _ hn]

omit [TopologicalSpace S] in
/-- A half is squeezed without collision. -/
lemma injective_halves : Function.Injective (lowerHalf (S := S)) ∧
    Function.Injective (upperHalf (S := S)) := by
  refine ⟨fun p q e => ?_, fun p q e => ?_⟩ <;>
    have h := congrArg (fun w => ((w.2 : unitInterval) : ℝ)) e <;>
    simp only [lowerHalf_height, upperHalf_height] at h <;>
    exact Prod.ext (congrArg Prod.fst e :) (Subtype.ext (by linarith))

/-- An `A_k`-move on a factor gives one on the composition, on either side. -/
theorem isAkEquivalent_of_isAkMove (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) {a a' b c c' : SurfaceStringLink I x}
    (h : a.toProperLink.IsAkMove o k a'.toProperLink) :
    (a.IsComposite b c → a'.IsComposite b c' →
        c.toProperLink.IsAkEquivalent o k c'.toProperLink) ∧
      (b.IsComposite a c → b.IsComposite a' c' →
        c.toProperLink.IsAkEquivalent o k c'.toProperLink) := by
  obtain ⟨G, ψ, g, g', hadm, hdeg, hψ, hfor, hgs, hgs', hag, hag', hg'⟩ :=
    exists_straight_move hx hxi h
  obtain ⟨d, hbd, hd⟩ := exists_isStraightNearEnds hx hxi b
  have hreg : ∀ q ∈ G.region, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 := fun q hq =>
    height_mem_Ioo (G.isInteriorPoint_of_mem_region hq)
  have htwo : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun ht h2 => ⟨by linarith [ht.1], by linarith⟩
  have htwo' : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ¬t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun ht h2 => ⟨by linarith [not_le.1 h2], by linarith [ht.2]⟩
  refine ⟨fun hc hc' => ?_, fun hc hc' => ?_⟩
  · obtain ⟨L, eL, iL⟩ := exists_stack hx g d hgs hd
    obtain ⟨L', eL', iL'⟩ := exists_stack hx g' d hgs' hd
    have hmove : L.toProperLink.IsAkMove o k L'.toProperLink := by
      refine isAkMove_of_push (isOpenPush_lowerHalf o) injective_halves.1 hadm hdeg hψ hfor hg'
        ?_ fun i t ht => ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 hp
        obtain ⟨s, hs, e⟩ := (iL i).symm.subset (Or.inl (mem_image_of_mem lowerHalf
          (mem_image_of_mem (g.toProperLink.arc i) ht)))
        exact mem_image_iff.2 ⟨i, s, hs, e⟩
      · rw [eL i ht, eL' i ht]
        simp only [stackArc]
        split_ifs with h2
        · exact .inl ⟨_, htwo ht h2, rfl, rfl⟩
        · refine .inr ⟨?_, rfl⟩
          rintro ⟨q, hq, e⟩
          have := congrArg (fun w => ((w.2 : unitInterval) : ℝ)) e
          simp only [lowerHalf_height, upperHalf_height] at this
          linarith [(hreg q hq).2, (d.arcs i (2 * t - 1)).2.2.1]
    have h₁ := IsComposite.isIsotopic hx hxi hc
      ⟨g, d, L, hag, hbd, Relation.EqvGen.refl _, hgs, hd, iL⟩
      (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
    exact ((Relation.EqvGen.rel _ _ (Or.inr h₁) :
      c.toProperLink.IsAkEquivalent o k L.toProperLink).trans _ _ _
      (.rel _ _ (Or.inl hmove))).trans _ _ _ (.rel _ _ (Or.inr
        (IsComposite.isIsotopic hx hxi
          ⟨g', d, L', hag', hbd, Relation.EqvGen.refl _, hgs', hd, iL'⟩ hc'
          (Relation.EqvGen.refl _) (Relation.EqvGen.refl _))))
  · obtain ⟨L, eL, iL⟩ := exists_stack hx d g hd hgs
    obtain ⟨L', eL', iL'⟩ := exists_stack hx d g' hd hgs'
    have hmove : L.toProperLink.IsAkMove o k L'.toProperLink := by
      refine isAkMove_of_push (isOpenPush_upperHalf o) injective_halves.2 hadm hdeg hψ hfor hg'
        ?_ fun i t ht => ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 hp
        obtain ⟨s, hs, e⟩ := (iL i).symm.subset (Or.inr (mem_image_of_mem upperHalf
          (mem_image_of_mem (g.toProperLink.arc i) ht)))
        exact mem_image_iff.2 ⟨i, s, hs, e⟩
      · rw [eL i ht, eL' i ht]
        simp only [stackArc]
        split_ifs with h2
        · refine .inr ⟨?_, rfl⟩
          rintro ⟨q, hq, e⟩
          have := congrArg (fun w => ((w.2 : unitInterval) : ℝ)) e
          simp only [lowerHalf_height, upperHalf_height] at this
          linarith [(hreg q hq).1, (d.arcs i (2 * t)).2.2.2]
        · exact .inl ⟨_, htwo' ht h2, rfl, rfl⟩
    have h₁ := IsComposite.isIsotopic hx hxi hc
      ⟨d, g, L, hbd, hag, Relation.EqvGen.refl _, hd, hgs, iL⟩
      (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
    exact ((Relation.EqvGen.rel _ _ (Or.inr h₁) :
      c.toProperLink.IsAkEquivalent o k L.toProperLink).trans _ _ _
      (.rel _ _ (Or.inl hmove))).trans _ _ _ (.rel _ _ (Or.inr
        (IsComposite.isIsotopic hx hxi
          ⟨d, g', L', hbd, hag', Relation.EqvGen.refl _, hd, hgs', iL'⟩ hc'
          (Relation.EqvGen.refl _) (Relation.EqvGen.refl _))))

/-- Equivalent links of the cylinder run between the same points, and compositions with
equivalent string links on one side are equivalent. -/
theorem ends_iff_and_isAkEquivalent (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x)
    {L L' : ProperLink (surfaceCylinderModel I) (S × unitInterval) 0 n}
    (h : L.IsAkEquivalent o k L') :
    ((∀ i, L.arc i 0 = (x i, 0) ∧ L.arc i 1 = (x i, 1)) ↔
      ∀ i, L'.arc i 0 = (x i, 0) ∧ L'.arc i 1 = (x i, 1)) ∧
    ∀ a a' : SurfaceStringLink I x, a.toProperLink = L → a'.toProperLink = L' →
      ∀ b c c', (a.IsComposite b c → a'.IsComposite b c' →
          c.toProperLink.IsAkEquivalent o k c'.toProperLink) ∧
        (b.IsComposite a c → b.IsComposite a' c' →
          c.toProperLink.IsAkEquivalent o k c'.toProperLink) := by
  have hiso : ∀ {A B : ProperLink (surfaceCylinderModel I) (S × unitInterval) 0 n},
      A.IsIsotopic B → ∀ i, A.arc i 0 = B.arc i 0 ∧ A.arc i 1 = B.arc i 1 := by
    intro A B hAB
    induction hAB with
    | rel A B hAB =>
      obtain ⟨_, Ψ, -, -, -, he, -, h01⟩ := hAB
      exact fun i => ⟨(he i 1).1.symm.trans (h01 i 0 (by simp)).2,
        (he i 1).2.symm.trans (h01 i 1 (by simp)).2⟩
    | refl A => exact fun i => ⟨rfl, rfl⟩
    | symm A B _ ih => exact fun i => ⟨(ih i).1.symm, (ih i).2.symm⟩
    | trans A B C _ _ ih ih' =>
      exact fun i => ⟨(ih i).1.trans (ih' i).1, (ih i).2.trans (ih' i).2⟩
  induction h with
  | rel A B hAB =>
    have hends : ∀ i, A.arc i 0 = B.arc i 0 ∧ A.arc i 1 = B.arc i 1 := by
      rcases hAB with ⟨G, -, -, -, ψ, ⟨τ, σ, -, -, hψ⟩, B', -, hB', hB⟩ | hi
      · have fix : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), B'.arc i t = A.arc i t := fun i t ht => by
          have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
          refine (hB' i t htI).trans (hψ _ fun hm => ?_)
          exact ((surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (G.isInteriorPoint_of_mem_region hm)
            ((A.isProperLinkFamily.toIsProperImmersionFamily.2.2.2.2.2.2.1 i t htI).2 ht)
        exact fun i => ⟨(fix i 0 (by simp)).symm.trans (hiso hB i).1,
          (fix i 1 (by simp)).symm.trans (hiso hB i).2⟩
      · exact hiso hi
    refine ⟨by simp only [hends], fun a a' ha ha' b c c' => ?_⟩
    subst ha ha'
    rcases hAB with hmove | hi
    · exact isAkEquivalent_of_isAkMove hx hxi hmove
    · exact ⟨fun hc hc' => .rel _ _ (Or.inr (hc.isIsotopic hx hxi hc' hi (.refl _))),
        fun hc hc' => .rel _ _ (Or.inr (hc.isIsotopic hx hxi hc' (.refl _) hi))⟩
  | refl A =>
    refine ⟨Iff.rfl, fun a a' ha ha' b c c' => ?_⟩
    have he : a.IsIsotopic a' := by
      show a.toProperLink.IsIsotopic a'.toProperLink
      rw [ha, ha']; exact .refl _
    exact ⟨fun hc hc' => .rel _ _ (Or.inr (hc.isIsotopic hx hxi hc' he (.refl _))),
      fun hc hc' => .rel _ _ (Or.inr (hc.isIsotopic hx hxi hc' (.refl _) he))⟩
  | symm A B _ ih =>
    exact ⟨ih.1.symm, fun a a' ha ha' b c c' =>
      ⟨fun hc hc' => ((ih.2 a' a ha' ha b c' c).1 hc' hc).symm _ _,
        fun hc hc' => ((ih.2 a' a ha' ha b c' c).2 hc' hc).symm _ _⟩⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun a a' ha ha' b c c' => ?_⟩
    have hB : ∀ i, B.arc i 0 = (x i, 0) ∧ B.arc i 1 = (x i, 1) :=
      ih.1.1 fun i => ha ▸ ⟨a.arc_zero i, a.arc_one i⟩
    let m : SurfaceStringLink I x := ⟨B, fun i => (hB i).1, fun i => (hB i).2⟩
    refine ⟨fun hc hc' => ?_, fun hc hc' => ?_⟩
    · obtain ⟨d, hd⟩ := exists_isComposite hx hxi m b
      exact ((ih.2 a m ha rfl b c d).1 hc hd).trans _ _ _ ((ih'.2 m a' rfl ha' b d c').1 hd hc')
    · obtain ⟨d, hd⟩ := exists_isComposite hx hxi b m
      exact ((ih.2 a m ha rfl b c d).2 hc hd).trans _ _ _ ((ih'.2 m a' rfl ha' b d c').2 hd hc')

/-- Compositions of `A_k`-equivalent string links are `A_k`-equivalent. -/
theorem isAkEquivalent_of_isComposite (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) (a a' b b' c c' : SurfaceStringLink I x)
    (hc : a.IsComposite b c) (hc' : a'.IsComposite b' c')
    (ha : a.toProperLink.IsAkEquivalent o k a'.toProperLink)
    (hb : b.toProperLink.IsAkEquivalent o k b'.toProperLink) :
    c.toProperLink.IsAkEquivalent o k c'.toProperLink := by
  obtain ⟨d, hd⟩ := exists_isComposite hx hxi a' b
  exact (((ends_iff_and_isAkEquivalent hx hxi ha).2 a a' rfl rfl b c d).1 hc hd).trans _ _ _
    (((ends_iff_and_isAkEquivalent hx hxi hb).2 b b' rfl rfl a' d c').2 hd hc')

end Canon.SurfaceStringLink
