import Canon.Other.Proofs.FiniteType.SurfaceStringLink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Ends

/-!
# Isotopies of string links as single families

An isotopy of string links is one smooth family, and one between links that are straight near
their ends can be taken through links that are straight there, uniformly in the time.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- The arcs of a string link. -/
def arcs (γ : SurfaceStringLink I x) : Fin n → ℝ → S × unitInterval := γ.toProperLink.arc

variable (I x) in
/-- Some family of string links leads from the arcs `γ` to the arcs `γ'`. -/
def Joined (γ γ' : Fin n → ℝ → S × unitInterval) : Prop :=
  ∃ Ψ : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x Ψ ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = γ i t ∧ Ψ i (1, t) = γ' i t

variable (I x) in
/-- Some family of string links that are straight near their ends, uniformly, leads from the arcs
`γ` to the arcs `γ'`. -/
def StraightJoined (γ γ' : Fin n → ℝ → S × unitInterval) : Prop :=
  ∃ (Ψ : Fin n → ℝ × ℝ → S × unitInterval) (η : ℝ), IsLinkFamily I x Ψ ∧ 0 < η ∧ η ≤ 1 / 2 ∧
    (∀ u, StraightBottom x (fun i t => Ψ i (u, t)) η ∧ StraightTop x (fun i t => Ψ i (u, t)) η) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = γ i t ∧ Ψ i (1, t) = γ' i t

/-- A family with another time. -/
lemma IsLinkFamily.reparam {Ψ : Fin n → ℝ × ℝ → S × unitInterval} (h : IsLinkFamily I x Ψ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : IsLinkFamily I x fun i q => Ψ i (w q.1, q.2) :=
  ⟨fun i => contMDiffOn_reparam (h.smooth i) ((hw.comp contDiff_fst).prodMk contDiff_snd)
      fun _ hq => ⟨mem_univ _, hq.2⟩,
    fun u => h.link (w u), fun i _ => h.start i _, fun i _ => h.finish i _⟩

/-- A single link as a constant family. -/
lemma isLinkFamily_const (γ : SurfaceStringLink I x) :
    IsLinkFamily I x fun i (q : ℝ × ℝ) => γ.arcs i q.2 :=
  ⟨fun i => contMDiffOn_reparam (γ.toProperLink.isProperLinkFamily.arc_smooth i) contDiff_snd
      fun q hq => hq.2,
    fun _ => by
      have h := γ.toProperLink.isProperLinkFamily
      rwa [show γ.toProperLink.circle = fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h,
    fun i _ => γ.arc_zero i, fun i _ => γ.arc_one i⟩

/-- The smooth time for the first of two families run one after the other. -/
def firstTime (u : ℝ) : ℝ := smoothTransition (3 * u)

/-- The smooth time for the second of two families run one after the other. -/
def secondTime (u : ℝ) : ℝ := smoothTransition (3 * u - 2)

/-- Two families run one after the other. -/
def thenFamily (Ψ Ψ' : Fin n → ℝ × ℝ → S × unitInterval) (i : Fin n) (q : ℝ × ℝ) :
    S × unitInterval :=
  if q.1 ≤ 1 / 2 then Ψ i (firstTime q.1, q.2) else Ψ' i (secondTime q.1, q.2)

/-- Two families with a common link run one after the other. -/
lemma IsLinkFamily.thenFamily {Ψ Ψ' : Fin n → ℝ × ℝ → S × unitInterval}
    (h : IsLinkFamily I x Ψ) (h' : IsLinkFamily I x Ψ')
    (hm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = Ψ' i (0, t)) :
    IsLinkFamily I x (SurfaceStringLink.thenFamily Ψ Ψ') := by
  have hf : ContDiff ℝ ∞ firstTime := smoothTransition.contDiff.comp (by fun_prop)
  have hs : ContDiff ℝ ∞ secondTime := smoothTransition.contDiff.comp (by fun_prop)
  have hmid : ∀ i, ∀ q : ℝ × ℝ, 1 / 3 ≤ q.1 → q.1 ≤ 2 / 3 → q.2 ∈ Icc (0 : ℝ) 1 →
      Ψ i (firstTime q.1, q.2) = Ψ' i (secondTime q.1, q.2) := fun i q h1 h2 hq => by
    rw [firstTime, secondTime, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    exact hm i q.2 hq
  refine ⟨fun i q hq => ?_, fun u => ?_, fun i u => ?_, fun i u => ?_⟩
  · rcases le_or_gt q.1 (1 / 2) with hu | hu
    · refine ((h.reparam hf).smooth i q hq).congr_of_eventuallyEq ?_ (if_pos hu)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_fst.tendsto q).eventually
        (gt_mem_nhds (show q.1 < 2 / 3 by linarith)))] with y hy hy'
      rcases le_or_gt y.1 (1 / 2) with hy2 | hy2
      · exact if_pos hy2
      · exact (if_neg (not_le.2 hy2)).trans (hmid i y (by linarith) hy'.le hy.2).symm
    · refine ((h'.reparam hs).smooth i q hq).congr_of_eventuallyEq ?_ (if_neg (not_le.2 hu))
      filter_upwards [nhdsWithin_le_nhds ((continuous_fst.tendsto q).eventually
        (lt_mem_nhds hu))] with y hy
      exact if_neg (not_le.2 hy)
  · by_cases hu : u ≤ 1 / 2
    · simp only [SurfaceStringLink.thenFamily, hu, if_true]; exact h.link _
    · simp only [SurfaceStringLink.thenFamily, hu, if_false]; exact h'.link _
  · simp only [SurfaceStringLink.thenFamily]
    split_ifs
    exacts [h.start i _, h'.start i _]
  · simp only [SurfaceStringLink.thenFamily]
    split_ifs
    exacts [h.finish i _, h'.finish i _]

omit [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [TopologicalSpace S] in
lemma thenFamily_zero (Ψ Ψ' : Fin n → ℝ × ℝ → S × unitInterval) (i : Fin n) (t : ℝ) :
    thenFamily Ψ Ψ' i (0, t) = Ψ i (0, t) := by
  simp [thenFamily, firstTime, smoothTransition.zero_of_nonpos]

omit [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [TopologicalSpace S] in
lemma thenFamily_one (Ψ Ψ' : Fin n → ℝ × ℝ → S × unitInterval) (i : Fin n) (t : ℝ) :
    thenFamily Ψ Ψ' i (1, t) = Ψ' i (1, t) := by
  simp only [thenFamily, secondTime]
  rw [if_neg (by norm_num), smoothTransition.one_of_one_le (by norm_num)]

/-- Being joined is transitive. -/
lemma Joined.trans {γ₁ γ₂ γ₃ : Fin n → ℝ → S × unitInterval}
    (h : Joined I x γ₁ γ₂) (h' : Joined I x γ₂ γ₃) : Joined I x γ₁ γ₃ := by
  obtain ⟨Ψ, hΨ, e⟩ := h
  obtain ⟨Ψ', hΨ', e'⟩ := h'
  exact ⟨_, hΨ.thenFamily hΨ' fun i t ht => (e i t ht).2.trans (e' i t ht).1.symm,
    fun i t ht => ⟨(thenFamily_zero ..).trans (e i t ht).1,
      (thenFamily_one ..).trans (e' i t ht).2⟩⟩

/-- Being joined is symmetric. -/
lemma Joined.symm {γ γ' : Fin n → ℝ → S × unitInterval} (h : Joined I x γ γ') :
    Joined I x γ' γ := by
  obtain ⟨Ψ, hΨ, e⟩ := h
  exact ⟨_, hΨ.reparam (w := fun u => 1 - u) (contDiff_const.sub contDiff_id),
    fun i t ht => ⟨by simpa using (e i t ht).2, by simpa using (e i t ht).1⟩⟩

/-- Being joined through straight links is transitive. -/
lemma StraightJoined.trans {γ₁ γ₂ γ₃ : Fin n → ℝ → S × unitInterval}
    (h : StraightJoined I x γ₁ γ₂) (h' : StraightJoined I x γ₂ γ₃) :
    StraightJoined I x γ₁ γ₃ := by
  obtain ⟨Ψ, η, hΨ, hη, hη2, hs, e⟩ := h
  obtain ⟨Ψ', η', hΨ', hη', -, hs', e'⟩ := h'
  refine ⟨thenFamily Ψ Ψ', min η η', hΨ.thenFamily hΨ' fun i t ht =>
    (e i t ht).2.trans (e' i t ht).1.symm, lt_min hη hη', (min_le_left _ _).trans hη2,
    fun u => ?_, fun i t ht => ⟨(thenFamily_zero ..).trans (e i t ht).1,
      (thenFamily_one ..).trans (e' i t ht).2⟩⟩
  by_cases hu : u ≤ 1 / 2
  · simp only [thenFamily, hu, if_true]
    exact ⟨(hs _).1.mono (min_le_left _ _), (hs _).2.mono (min_le_left _ _)⟩
  · simp only [thenFamily, hu, if_false]
    exact ⟨(hs' _).1.mono (min_le_right _ _), (hs' _).2.mono (min_le_right _ _)⟩

/-- Being joined through straight links is symmetric. -/
lemma StraightJoined.symm {γ γ' : Fin n → ℝ → S × unitInterval} (h : StraightJoined I x γ γ') :
    StraightJoined I x γ' γ := by
  obtain ⟨Ψ, η, hΨ, hη, hη2, hs, e⟩ := h
  exact ⟨_, η, hΨ.reparam (w := fun u => 1 - u) (contDiff_const.sub contDiff_id), hη, hη2,
    fun u => hs (1 - u), fun i t ht => ⟨by simpa using (e i t ht).2, by simpa using (e i t ht).1⟩⟩

/-- An isotopy is a single family. -/
theorem joined_of_isIsotopic {γ γ' : SurfaceStringLink I x} (h : γ.IsIsotopic γ') :
    Joined I x γ.arcs γ'.arcs := by
  have key : ∀ {L L' : ProperLink (surfaceCylinderModel I) (S × unitInterval) 0 n},
      L.IsIsotopic L' →
        ((∀ i, L.arc i 0 = (x i, 0) ∧ L.arc i 1 = (x i, 1)) ↔
          ∀ i, L'.arc i 0 = (x i, 0) ∧ L'.arc i 1 = (x i, 1)) ∧
        ((∀ i, L.arc i 0 = (x i, 0) ∧ L.arc i 1 = (x i, 1)) → Joined I x L.arc L'.arc) := by
    intro L L' h
    induction h with
    | rel A B hAB =>
      obtain ⟨_, Ψ, -, hΨs, hΨl, hΨe, -, hΨ01⟩ := hAB
      have hend : ∀ i, A.arc i 0 = B.arc i 0 ∧ A.arc i 1 = B.arc i 1 := fun i =>
        ⟨(hΨe i 1).1.symm.trans (hΨ01 i 0 (by simp)).2,
          (hΨe i 1).2.symm.trans (hΨ01 i 1 (by simp)).2⟩
      refine ⟨by simp only [hend], fun hx => ⟨Ψ, ⟨hΨs, fun u => ?_, fun i u =>
        (hΨe i u).1.trans (hx i).1, fun i u => (hΨe i u).2.trans (hx i).2⟩, hΨ01⟩⟩
      have := hΨl u
      convert this using 2
    | refl A =>
      refine ⟨Iff.rfl, fun hx => ?_⟩
      let g : SurfaceStringLink I x := ⟨A, fun i => (hx i).1, fun i => (hx i).2⟩
      exact ⟨_, isLinkFamily_const g, fun i t _ => ⟨rfl, rfl⟩⟩
    | symm A B _ ih => exact ⟨ih.1.symm, fun hx => (ih.2 (ih.1.2 hx)).symm⟩
    | trans A B C _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans (ih'.2 (ih.1.1 hx))⟩
  exact (key h).2 fun i => ⟨γ.arc_zero i, γ.arc_one i⟩

/-- A family of links makes its first and last link isotopic. -/
theorem isIsotopic_of_joined {γ γ' : SurfaceStringLink I x} (h : Joined I x γ.arcs γ'.arcs) :
    γ.IsIsotopic γ' := by
  obtain ⟨Ψ, hΨ, e⟩ := h
  refine .rel _ _ ⟨fun i => i.elim0, Ψ, fun i => i.elim0, hΨ.smooth, fun u => ?_,
    fun i u => ⟨(hΨ.start i u).trans (γ.arc_zero i).symm,
      (hΨ.finish i u).trans (γ.arc_one i).symm⟩, fun i => i.elim0, e⟩
  convert hΨ.link u using 2

/-- A family turned upside down twice is the family. -/
lemma StraightJoined.of_flip {Q : Fin n → ℝ × ℝ → S × unitInterval} {η : ℝ}
    (hQ : IsLinkFamily I x Q) (hx : ∀ i, I.IsInteriorPoint (x i)) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hs : ∀ u, StraightBottom x (fun i t => Q i (u, t)) η ∧
      StraightTop x (fun i t => Q i (u, t)) η) :
    StraightJoined I x (fun i t => flipPoint (Q i (0, 1 - t)))
      fun i t => flipPoint (Q i (1, 1 - t)) := by
  refine ⟨_, η, hQ.flip hx, hη, hη2, fun u => ⟨fun i s hs' => ?_, fun i s hs' => ?_⟩,
    fun i t _ => ⟨rfl, rfl⟩⟩
  · show flipPoint (Q i (u, 1 - s)) = _
    rw [show Q i (u, 1 - s) = cylinderPoint (x i) (1 - s) from (hs u).2 i (1 - s)
        ⟨by linarith [hs'.2], by linarith [hs'.1]⟩,
      flipPoint_cylinderPoint _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, sub_sub_cancel]
  · show flipPoint (Q i (u, 1 - s)) = _
    rw [show Q i (u, 1 - s) = cylinderPoint (x i) (1 - s) from (hs u).1 i (1 - s)
        ⟨by linarith [hs'.2], by linarith [hs'.1]⟩,
      flipPoint_cylinderPoint _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, sub_sub_cancel]

omit [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [TopologicalSpace S] in
/-- Being straight near the ends, with one amount for all arcs. -/
theorem exists_straight_of_isStraightNearEnds {γ : Fin n → ℝ → S × unitInterval}
    (h : ∀ i, (∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, γ i t = cylinderPoint (x i) t) ∧
      ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, γ i t = cylinderPoint (x i) t) :
    ∃ η > (0 : ℝ), η ≤ 1 / 2 ∧ StraightBottom x γ η ∧ StraightTop x γ η := by
  have h' := eventually_all.2 fun i => eventually_nhdsWithin_iff.1 (h i).1
  have h'' := eventually_all.2 fun i => eventually_nhdsWithin_iff.1 (h i).2
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 h'
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 h''
  refine ⟨min (min (a / 2) (b / 2)) (1 / 2), by positivity, min_le_right _ _,
    fun i s hs => ?_, fun i s hs => ?_⟩
  · have h1 := hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := hs.2.trans (min_le_right _ _)
    refine ha' ?_ i ⟨hs.1, by linarith⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith
  · have h1 : min (min (a / 2) (b / 2)) (1 / 2) ≤ b / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 := min_le_right (min (a / 2) (b / 2)) (1 / 2 : ℝ)
    refine hb' ?_ i ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]

/-- Isotopic links that are straight near their ends are isotopic through such links. -/
theorem straightJoined_of_joined (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) {γ γ' : Fin n → ℝ → S × unitInterval} (h : Joined I x γ γ')
    {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hb : StraightBottom x γ η) (ht : StraightTop x γ η)
    (hb' : StraightBottom x γ' η) (ht' : StraightTop x γ' η) : StraightJoined I x γ γ' := by
  obtain ⟨Ψ, hΨ, e⟩ := h
  obtain ⟨R, hR, δ, hδ, hδ2, hRs, hpaths⟩ := exists_straightEnds
    (hΨ.reparam smoothTransition.contDiff)
    (fun u => by
      obtain ⟨v, hv, he⟩ := exists_smoothTransition_eq u
      exact ⟨v, hv, fun i t => by simp only [he]⟩) hx hxi
  have key : ∀ u, smoothTransition u = u → ∀ γ₀ : Fin n → ℝ → S × unitInterval,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (u, t) = γ₀ i t) → StraightBottom x γ₀ η →
      StraightTop x γ₀ η → StraightJoined I x γ₀ fun i t => R i (u, t) := by
    intro u hu γ₀ he hb₀ ht₀
    have hcb : StraightBottom x (fun i t => Ψ i (smoothTransition u, t)) η := fun i s hs => by
      show Ψ i (smoothTransition u, s) = _
      rw [hu, he i s ⟨hs.1, hs.2.trans (by linarith)⟩, hb₀ i s hs]
    have hct : StraightTop x (fun i t => Ψ i (smoothTransition u, t)) η := fun i s hs => by
      show Ψ i (smoothTransition u, s) = _
      rw [hu, he i s ⟨by linarith [hs.1], hs.2⟩, ht₀ i s hs]
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, heQ, hQs⟩ := hpaths u hu
    obtain ⟨η', hη', hη'2, hs'⟩ := hQs η hη hη2 hcb hct
    obtain ⟨W, w, hW, hw, hw2, hWs, hWe⟩ :=
      StraightJoined.of_flip hQ₁ hx hη' hη'2 fun l => (hs' l).1
    have h₂ : StraightJoined I x (fun i t => flipPoint (Q₁ i (1, 1 - t)))
        fun i t => R i (u, t) :=
      ⟨Q₂, η', hQ₂, hη', hη'2, fun l => (hs' l).2,
        fun i t ht => ⟨(heQ i t ht).2.1, (heQ i t ht).2.2⟩⟩
    refine StraightJoined.trans ⟨W, w, hW, hw, hw2, hWs, fun i t ht => ⟨?_, (hWe i t ht).2⟩⟩ h₂
    rw [(hWe i t ht).1]
    show flipPoint (Q₁ i (0, 1 - t)) = _
    rw [(heQ i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1,
      flipPoint_flipPoint, sub_sub_cancel]
    show Ψ i (smoothTransition u, t) = _
    rw [hu, he i t ht]
  exact (key 0 (smoothTransition.zero_of_nonpos le_rfl) γ (fun i t ht => (e i t ht).1) hb ht).trans
    (StraightJoined.trans (⟨R, δ, hR, hδ, hδ2, hRs, fun i t _ => ⟨rfl, rfl⟩⟩ :
      StraightJoined I x (fun i t => R i (0, t)) fun i t => R i (1, t))
    (key 1 (smoothTransition.one_of_one_le le_rfl) γ' (fun i t ht => (e i t ht).2) hb' ht').symm)

/-- Every string link on distinct interior points is isotopic to one that is straight near its
ends. -/
theorem exists_isStraightNearEnds (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) (γ : SurfaceStringLink I x) :
    ∃ g : SurfaceStringLink I x, γ.IsIsotopic g ∧ g.IsStraightNearEnds := by
  obtain ⟨R, hR, δ, hδ, hδ2, hRs, hpaths⟩ := exists_straightEnds
    (isLinkFamily_const γ) (fun _ => ⟨0, by simp, fun _ _ => rfl⟩) hx hxi
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, heQ, -⟩ := hpaths 0 (smoothTransition.zero_of_nonpos le_rfl)
  let g : SurfaceStringLink I x :=
    ⟨⟨fun i => i.elim0, fun i t => R i (0, t), hR.link 0⟩, fun i => hR.start i 0,
      fun i => hR.finish i 0⟩
  refine ⟨g, isIsotopic_of_joined (Joined.trans (γ₂ := fun i t => flipPoint (Q₁ i (1, 1 - t)))
    ⟨_, hQ₁.flip hx, fun i t ht => ⟨?_, rfl⟩⟩ ⟨Q₂, hQ₂, fun i t ht => (heQ i t ht).2⟩),
    fun i => ⟨?_, ?_⟩⟩
  · show flipPoint (Q₁ i (0, 1 - t)) = _
    rw [(heQ i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, flipPoint_flipPoint,
      sub_sub_cancel]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with s hs hs'
    exact (hRs 0).1 i s ⟨hs.1, hs'.le⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds (show 1 - δ < 1 by linarith))] with s hs hs'
    exact (hRs 0).2 i s ⟨hs'.le, hs.2⟩

end Canon.SurfaceStringLink
