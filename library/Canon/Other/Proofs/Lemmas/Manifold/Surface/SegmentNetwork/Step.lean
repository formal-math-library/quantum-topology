import Canon.Other.Proofs.Lemmas.Analysis.FiniteLevelSets
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Strip

/-!
# One more square in a network

In coordinates along two generic slopes of a plane chart every segment of a network has finitely
many vertical and horizontal tangents. The verticals through these, through the vertices and
through the crossings with the horizontal sides cut a square of these coordinates, outside the
part already covered, into cells between graphs.

## Main results

* `Canon.exists_axes`: coordinates in which given segments are generic;
* `Canon.IsSegmentNetwork.exists_step`: a network grows over one more square.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The coordinates of a plane in which two slopes are the axes. -/
def slopeAxes (m₁ m₂ : ℝ) (h : m₁ ≠ m₂) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.2 - m₂ * p.1, p.2 - m₁ * p.1)
      invFun := fun q => ((q.1 - q.2) / (m₁ - m₂), q.2 + m₁ * ((q.1 - q.2) / (m₁ - m₂)))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      left_inv := fun p => by
        have hd : m₁ - m₂ ≠ 0 := sub_ne_zero.2 h
        ext <;> simp only <;> field_simp <;> ring
      right_inv := fun q => by
        have hd : m₁ - m₂ ≠ 0 := sub_ne_zero.2 h
        ext <;> simp only <;> field_simp <;> ring }

@[simp]
theorem slopeAxes_apply {m₁ m₂ : ℝ} (h : m₁ ≠ m₂) (p : ℝ × ℝ) :
    slopeAxes m₁ m₂ h p = (p.2 - m₂ * p.1, p.2 - m₁ * p.1) := rfl

/-- A coordinate of a segment read in a chart has only non-degenerate critical points. -/
def ChartSegment.IsGeneric (s : ChartSegment X) (w : ℝ × ℝ → X) (π : ℝ × ℝ → ℝ) : Prop :=
  ∀ t, s.point t ∈ range w → deriv (fun r => π (s.reading w r)) t = 0 →
    deriv (deriv fun r => π (s.reading w r)) t ≠ 0

/-- Any chart has a linear change of coordinates that makes both coordinates of finitely many
segments generic, and puts the unit ball inside a square round the origin. -/
theorem exists_axes {G : Set (ChartSegment X)} (hG : G.Finite) {φ : ℝ × ℝ → X}
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ) (hinj : Injective φ) :
    ∃ (w : ℝ × ℝ → X) (C : ℝ), 0 < C ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w ∧
      Injective w ∧ φ '' Metric.ball 0 1 ⊆ w '' (Icc (-C) C ×ˢ Icc (-C) C) ∧
      ∀ s ∈ G, s.IsGeneric w Prod.fst ∧ s.IsGeneric w Prod.snd := by
  classical
  have hae : ∀ᵐ m : ℝ, ∀ s ∈ G, ∀ t ∈ s.point ⁻¹' range φ,
      deriv (fun r => (s.reading φ r).2 - m * (s.reading φ r).1) t = 0 →
      deriv (deriv fun r => (s.reading φ r).2 - m * (s.reading φ r).1) t ≠ 0 := by
    refine (MeasureTheory.ae_ball_iff hG.countable).2 fun s _ => ?_
    have hc := (s.contDiffOn_reading hφ hinj).of_le (m := 2) (by decide)
    refine ae_slope_nondegenerate (s.isOpen_domain hφ) (contDiff_fst.comp_contDiffOn hc)
      (contDiff_snd.comp_contDiffOn hc) fun t ht => ?_
    by_contra hne
    rw [not_or, not_not, not_not] at hne
    refine s.deriv_reading_ne_zero hφ hinj ht ?_
    have hd : HasDerivAt (s.reading φ) (deriv (s.reading φ) t) t :=
      ((hc.contDiffAt ((s.isOpen_domain hφ).mem_nhds ht)).differentiableAt
        (by decide)).hasDerivAt
    have h1 := (hasFDerivAt_fst (p := s.reading φ t)).comp_hasDerivAt t hd
    have h2 := (hasFDerivAt_snd (p := s.reading φ t)).comp_hasDerivAt t hd
    exact Prod.ext (h1.deriv.symm.trans hne.1) (h2.deriv.symm.trans hne.2)
  obtain ⟨m₁, hm₁⟩ := hae.exists
  obtain ⟨m₂, hm₂, hne'⟩ := (hae.and (MeasureTheory.Measure.ae_ne MeasureTheory.volume m₁)).exists
  have hne : m₁ ≠ m₂ := hne'.symm
  set L := slopeAxes m₁ m₂ hne
  set w : ℝ × ℝ → X := φ ∘ L.symm
  have hw : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w := fun p =>
    (L.symm.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 2) (P := X) (hφ _)
  have hwinj : Injective w := hinj.comp L.symm.injective
  have hrange : range w = range φ := by
    rw [range_comp, L.symm.surjective.range_eq, image_univ]
  refine ⟨w, |m₁| + |m₂| + 1, by positivity, hw, hwinj, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨L p, ?_, by simp [w]⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    have key : ∀ m, |p.2 - m * p.1| ≤ |m| + 1 := fun m => by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg m, hp.1, hp.2]
    simp only [L, slopeAxes_apply, mem_prod, mem_Icc, ← abs_le]
    exact ⟨(key m₂).trans (by linarith [abs_nonneg m₁]),
      (key m₁).trans (by linarith [abs_nonneg m₂])⟩
  all_goals
    intro t ht
    rw [hrange] at ht
    have he : ∀ r ∈ s.point ⁻¹' range φ, s.reading w r = L (s.reading φ r) := fun r hr =>
      s.reading_eq_of_apply_eq hwinj (by simp [w, s.apply_reading (w := φ) hr])
    have hev := Filter.eventually_of_mem ((s.isOpen_domain hφ).mem_nhds ht) he
  · have he' : (fun r => (s.reading w r).1) =ᶠ[𝓝 t]
        fun r => (s.reading φ r).2 - m₂ * (s.reading φ r).1 :=
      hev.mono fun r hr => by simp [hr, L]
    rw [he'.deriv_eq, he'.deriv.deriv_eq]
    exact hm₂ s hs t ht
  · have he' : (fun r => (s.reading w r).2) =ᶠ[𝓝 t]
        fun r => (s.reading φ r).2 - m₁ * (s.reading φ r).1 :=
      hev.mono fun r hr => by simp [hr, L]
    rw [he'.deriv_eq, he'.deriv.deriv_eq]
    exact hm₁ s hs t ht

namespace IsSegmentNetwork

variable [T2Space X] {G : Set (ChartSegment X)} {P M : Set X}

/-- A network grows over one more square of a chart. -/
theorem exists_step (hN : IsSegmentNetwork G P M) (hP : P.Finite) {φ : ℝ × ℝ → X}
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ) (hinj : Injective φ) :
    ∃ (G' : Set (ChartSegment X)) (M' : Set X), IsSegmentNetwork G' P M' ∧ M ⊆ M' ∧
      φ '' Metric.ball 0 1 ⊆ M' := by
  obtain ⟨w, C, hC, hw, hwi, hball, hgen⟩ := exists_axes hN.finite hφ hinj
  set Q : Set (ℝ × ℝ) := Icc (-C) C ×ˢ Icc (-C) C
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hwc : Continuous w := hw.contMDiff.continuous
  have hwQ : IsCompact (w '' Q) := hQc.image hwc
  set K : ChartSegment X → Set ℝ := fun s => Icc 0 1 ∩ s.point ⁻¹' (w '' Q)
  have hKT : ∀ s, K s ⊆ s.point ⁻¹' range w := fun s t ht => image_subset_range _ _ ht.2
  have hK : ∀ s, IsCompact (K s) := fun s =>
    isCompact_Icc.inter_right (hwQ.isClosed.preimage s.contMDiff_point.continuous)
  have hread : ∀ (s : ChartSegment X) (t : ℝ) (q : ℝ × ℝ), w q = s.point t →
      s.reading w t = q := fun s t q h => s.reading_eq_of_apply_eq hwi h
  have hfin : ∀ s ∈ G, ∀ (π : ℝ × ℝ → ℝ), ContDiff ℝ ∞ π → s.IsGeneric w π →
      {t ∈ K s | deriv (fun r => π (s.reading w r)) t = 0}.Finite ∧
      ∀ a, {t ∈ K s | π (s.reading w t) = a}.Finite := fun s _ π hπ hg => by
    have hf : ContDiffOn ℝ 2 (fun r => π (s.reading w r)) (s.point ⁻¹' range w) :=
      (hπ.comp_contDiffOn (s.contDiffOn_reading hw hwi)).of_le (by decide)
    exact ⟨finite_setOf_deriv_eq_zero (s.isOpen_domain hw) hf (hK s) (hKT s) hg,
      finite_setOf_apply_eq (s.isOpen_domain hw) hf (hK s) (hKT s) hg⟩
  -- the special abscissae
  set Z : Set X := (⋃ s ∈ G, {s.point 0, s.point 1}) ∪
    (⋃ s ∈ G, ⋃ t ∈ G \ {s}, s.carrier ∩ t.carrier) ∪ P
  have hZ : Z.Finite :=
    ((hN.finite.biUnion fun s _ => by simp).union (hN.finite.biUnion fun s hs =>
      (hN.finite.subset sdiff_subset).biUnion fun t ht =>
        hN.finite_inter s hs t ht.1 (Ne.symm ht.2))).union hP
  set A₀ : Set ℝ := Icc (-C) C ∩ (({-C, C} : Set ℝ) ∪ Prod.fst '' (w ⁻¹' Z) ∪
    ⋃ s ∈ G, (fun t => (s.reading w t).1) ''
      ({t ∈ K s | deriv (fun r => (s.reading w r).1) t = 0} ∪
        {t ∈ K s | (s.reading w t).2 = -C} ∪ {t ∈ K s | (s.reading w t).2 = C}))
  have hA₀ : A₀.Finite := by
    refine Set.Finite.subset (((toFinite _).union ((hZ.preimage hwi.injOn).image _)).union
      (hN.finite.biUnion fun s hs => ?_)) inter_subset_right
    obtain ⟨h1, -⟩ := hfin s hs Prod.fst contDiff_fst (hgen s hs).1
    obtain ⟨-, h2⟩ := hfin s hs Prod.snd contDiff_snd (hgen s hs).2
    exact ((h1.union (h2 _)).union (h2 _)).image _
  have hCA : -C ∈ A₀ ∧ C ∈ A₀ :=
    ⟨⟨left_mem_Icc.2 (by linarith), .inl (.inl (.inl rfl))⟩,
      ⟨right_mem_Icc.2 (by linarith), .inl (.inl (.inr rfl))⟩⟩
  -- the lines
  set OnLine : ℝ × ℝ → Prop := fun q => q ∈ Q ∧ (q.1 ∈ A₀ ∨ q.2 ∈ ({-C, C} : Set ℝ))
  have h2C : (2 * C : ℝ) ≠ 0 := by positivity
  set vert : ℝ → ChartSegment X := fun a =>
    ⟨w, hw, hwi, (a, -C), (0, 2 * C), fun h => h2C (congrArg Prod.snd h)⟩
  set hor : ℝ → ChartSegment X := fun b =>
    ⟨w, hw, hwi, (-C, b), (2 * C, 0), fun h => h2C (congrArg Prod.fst h)⟩
  set L : Set (ChartSegment X) := vert '' A₀ ∪ hor '' {-C, C}
  have hLfin : L.Finite := (hA₀.image _).union ((toFinite _).image _)
  have hvert : ∀ a, (vert a).carrier = w '' ({a} ×ˢ Icc (-C) C) := fun a => by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(a + t • (0 : ℝ), -C + t • (2 * C)), by
        simp only [smul_eq_mul, mul_zero, add_zero, mem_singleton_iff, true_and,
          mem_prod, mem_Icc]
        constructor <;> nlinarith [ht.1, ht.2], rfl⟩
    · rintro ⟨⟨a', y⟩, ⟨rfl : a' = a, hy⟩, rfl⟩
      refine ⟨(y + C) / (2 * C), ⟨div_nonneg (by linarith [hy.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hy.2])⟩, congrArg w (Prod.ext ?_ ?_)⟩
      · simp [vert]
      · simp only [vert, Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ h2C]
        ring
  have hhor : ∀ b, (hor b).carrier = w '' (Icc (-C) C ×ˢ {b}) := fun b => by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(-C + t • (2 * C), b + t • (0 : ℝ)), by
        simp only [smul_eq_mul, mul_zero, add_zero, mem_singleton_iff, and_true,
          mem_prod, mem_Icc]
        constructor <;> nlinarith [ht.1, ht.2], rfl⟩
    · rintro ⟨⟨y, b'⟩, ⟨hy, rfl : b' = b⟩, rfl⟩
      refine ⟨(y + C) / (2 * C), ⟨div_nonneg (by linarith [hy.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hy.2])⟩, congrArg w (Prod.ext ?_ ?_)⟩
      · simp only [hor, Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ h2C]
        ring
      · simp [hor]
  have hLmem : ∀ x, x ∈ ChartSegment.carriers L ↔ ∃ q, OnLine q ∧ w q = x := fun x => by
    rw [ChartSegment.mem_carriers]
    constructor
    · rintro ⟨s, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), hx⟩
      · rw [hvert] at hx
        obtain ⟨⟨a', y⟩, ⟨rfl : a' = a, hy⟩, rfl⟩ := hx
        exact ⟨_, ⟨⟨ha.1, hy⟩, .inl ha⟩, rfl⟩
      · rw [hhor] at hx
        obtain ⟨⟨y, b'⟩, ⟨hy, rfl : b' = b⟩, rfl⟩ := hx
        refine ⟨_, ⟨⟨hy, ?_⟩, .inr hb⟩, rfl⟩
        rcases hb with rfl | rfl
        exacts [left_mem_Icc.2 (by linarith), right_mem_Icc.2 (by linarith)]
    · rintro ⟨q, ⟨hq, h | h⟩, rfl⟩
      · exact ⟨_, .inl ⟨q.1, h, rfl⟩, by rw [hvert]; exact ⟨q, ⟨rfl, hq.2⟩, rfl⟩⟩
      · exact ⟨_, .inr ⟨q.2, h, rfl⟩, by rw [hhor]; exact ⟨q, ⟨hq.1, rfl⟩, rfl⟩⟩
  -- the cuts
  set E : Set X := w '' (A₀ ×ˢ {-C, C}) ∪ ⋃ s ∈ G, s.point ''
    ({t ∈ K s | (s.reading w t).1 ∈ A₀} ∪ {t ∈ K s | (s.reading w t).2 ∈ ({-C, C} : Set ℝ)})
  have hE : E.Finite := by
    refine ((hA₀.prod (toFinite _)).image _).union (hN.finite.biUnion fun s hs => ?_)
    obtain ⟨-, h1⟩ := hfin s hs Prod.fst contDiff_fst (hgen s hs).1
    obtain ⟨-, h2⟩ := hfin s hs Prod.snd contDiff_snd (hgen s hs).2
    refine Set.Finite.image _ (Set.Finite.union ?_ ?_)
    · exact (hA₀.biUnion fun a _ => h1 a).subset fun t ht => mem_iUnion₂.2 ⟨_, ht.2, ht.1, rfl⟩
    · exact ((toFinite ({-C, C} : Set ℝ)).biUnion fun a _ => h2 a).subset fun t ht =>
        mem_iUnion₂.2 ⟨_, ht.2, ht.1, rfl⟩
  have hold : ∀ x ∈ ChartSegment.carriers L, x ∈ ChartSegment.carriers G → x ∈ E := by
    rintro x hxL hxG
    obtain ⟨q, ⟨hqQ, hq⟩, rfl⟩ := (hLmem x).1 hxL
    obtain ⟨s, hs, t, ht, hst⟩ := ChartSegment.mem_carriers.1 hxG
    have htK : t ∈ K s := ⟨ht, q, hqQ, hst.symm⟩
    refine .inr (mem_iUnion₂.2 ⟨s, hs, t, ?_, hst⟩)
    rcases hq with h | h
    · exact .inl ⟨htK, by rw [hread s t q hst.symm]; exact h⟩
    · exact .inr ⟨htK, by rw [hread s t q hst.symm]; exact h⟩
  have hend : ∀ s ∈ L, s.point 0 ∈ E ∧ s.point 1 ∈ E := by
    rintro s (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> constructor <;> left
    · exact ⟨(a, -C), ⟨ha, .inl rfl⟩, by simp [vert, ChartSegment.point]⟩
    · exact ⟨(a, C), ⟨ha, .inr rfl⟩, by
        simp [vert, ChartSegment.point]; exact congrArg w (Prod.ext rfl (by ring))⟩
    · exact ⟨(-C, b), ⟨hCA.1, hb⟩, by simp [hor, ChartSegment.point]⟩
    · exact ⟨(C, b), ⟨hCA.2, hb⟩, by
        simp [hor, ChartSegment.point]; exact congrArg w (Prod.ext (by ring) rfl)⟩
  have hmeet : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → s.carrier ∩ t.carrier ⊆ E := by
    rintro s (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) t (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩) hne <;>
      simp only [hvert, hhor] <;> rintro x ⟨⟨p, hp, rfl⟩, p', hp', he⟩ <;>
      obtain rfl := hwi he
    · exact absurd (by rw [show a = a' from hp.1.symm.trans hp'.1]) hne
    · exact .inl ⟨p', ⟨(hp.1 : p'.1 = a) ▸ ha, (hp'.2 : p'.2 = b') ▸ hb'⟩, rfl⟩
    · exact .inl ⟨p', ⟨(hp'.1 : p'.1 = a') ▸ ha', (hp.2 : p'.2 = b) ▸ hb⟩, rfl⟩
    · exact absurd (by rw [show b = b' from hp.2.symm.trans hp'.2]) hne
  have hfrO : frontier (interior M) ⊆ ChartSegment.carriers G :=
    frontier_interior_subset.trans hN.frontier_subset
  obtain ⟨N, hNfin, hNsub, hNout, hNmeet, hNcov, -⟩ := exists_segments_outside hLfin hE
    isOpen_interior hend hmeet fun s hs x hx =>
      hold x (ChartSegment.carrier_subset_carriers hs hx.1) (hfrO hx.2)
  have hcover : ∀ q, OnLine q → w q ∉ interior M → w q ∈ ChartSegment.carriers (G ∪ N) :=
    fun q hq hqM => (hNcov ⟨(hLmem _).2 ⟨q, hq, rfl⟩, hqM⟩).elim
      (fun h => ChartSegment.carriers_mono subset_union_right h)
      fun h => ChartSegment.carriers_mono subset_union_left (hfrO h)
  have hNL : ChartSegment.carriers N ⊆ ChartSegment.carriers L := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := ChartSegment.mem_carriers.1 hx
    obtain ⟨s, hs, hps⟩ := hNsub p hp
    exact ChartSegment.carrier_subset_carriers hs (hps hxp)
  refine ⟨G ∪ N, M ∪ w '' Q, ⟨hN.finite.union hNfin, ?_, hN.isCompact.union hwQ, ?_, ?_, ?_⟩,
    subset_union_left, hball.trans subset_union_right⟩
  · have hmix : ∀ s ∈ G, ∀ t ∈ N, (s.carrier ∩ t.carrier).Finite := fun s hs t ht =>
      hE.subset fun x hx => hold x (hNL (ChartSegment.carrier_subset_carriers ht hx.2))
        (ChartSegment.carrier_subset_carriers hs hx.1)
    rintro s (hs | hs) t (ht | ht) hne
    · exact hN.finite_inter s hs t ht hne
    · exact hmix s hs t ht
    · exact inter_comm t.carrier s.carrier ▸ hmix t ht s hs
    · exact hE.subset (hNmeet s hs t ht hne)
  · intro x hx
    rcases frontier_union_subset M (w '' Q) hx with ⟨h, -⟩ | ⟨h, hq⟩
    · exact ChartSegment.carriers_mono subset_union_left (hN.frontier_subset h)
    obtain ⟨q, hqQ, rfl⟩ := hwQ.isClosed.frontier_subset hq
    refine hcover q ⟨hqQ, ?_⟩ fun h' => ?_
    · by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      have hin : q ∈ Ioo (-C) C ×ˢ Ioo (-C) C :=
        ⟨⟨hqQ.1.1.lt_of_ne fun h => hn.1 (h ▸ hCA.1),
            hqQ.1.2.lt_of_ne fun h => hn.1 (h.symm ▸ hCA.2)⟩,
          ⟨hqQ.2.1.lt_of_ne (Ne.symm hn.2.1), hqQ.2.2.lt_of_ne hn.2.2⟩⟩
      exact hq.2 (interior_maximal
        (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        (hw.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)) (mem_image_of_mem w hin))
    · rw [closure_compl] at h
      exact h h'
  · rintro x ⟨hxP, hx⟩
    by_cases hxM : x ∈ M
    · exact ChartSegment.carriers_mono subset_union_left (hN.inter_subset ⟨hxP, hxM⟩)
    obtain ⟨q, hqQ, rfl⟩ := hx.resolve_left hxM
    exact hcover q ⟨hqQ, .inl ⟨hqQ.1, .inl (.inr ⟨q, .inr hxP, rfl⟩)⟩⟩
      fun h => hxM (interior_subset h)
  · rintro x ⟨hx, hxn⟩
    have hxG : x ∉ ChartSegment.carriers G := fun h =>
      hxn (ChartSegment.carriers_mono subset_union_left h)
    by_cases hxM : x ∈ M
    · obtain ⟨ψ, hψ, hψi, hxψ, hψM, hψG, hψcl⟩ := hN.exists_cell x ⟨hxM, hxG⟩
      refine ⟨ψ, hψ, hψi, hxψ, hψM.trans (interior_mono subset_union_left), ?_,
        hψcl.trans (ChartSegment.carriers_mono subset_union_left)⟩
      refine disjoint_left.2 fun y hy hyc => ?_
      obtain ⟨s, hs | hs, hys⟩ := ChartSegment.mem_carriers.1 hyc
      · exact disjoint_left.1 hψG hy (ChartSegment.carrier_subset_carriers hs hys)
      · exact disjoint_left.1 (hNout s hs) hys (hψM hy)
    obtain ⟨q, hqQ, rfl⟩ := hx.resolve_left hxM
    have hqn : ¬OnLine q := fun h => hxn (hcover q h fun h' => hxM (interior_subset h'))
    simp only [OnLine, hqQ, true_and, mem_insert_iff, mem_singleton_iff, not_or] at hqn
    classical
    -- the interval of the point
    set F := hA₀.toFinset
    have hmF : ∀ r, r ∈ F ↔ r ∈ A₀ := fun r => hA₀.mem_toFinset
    have hl : (F.filter (· < q.1)).Nonempty := ⟨-C, Finset.mem_filter.2 ⟨(hmF _).2 hCA.1,
      hqQ.1.1.lt_of_ne fun h => hqn.1 (h ▸ hCA.1)⟩⟩
    have hr : (F.filter (q.1 < ·)).Nonempty := ⟨C, Finset.mem_filter.2 ⟨(hmF _).2 hCA.2,
      hqQ.1.2.lt_of_ne fun h => hqn.1 (h.symm ▸ hCA.2)⟩⟩
    obtain ⟨ha, haq⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    obtain ⟨hb, hqb⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
    set a := (F.filter (· < q.1)).max' hl
    set b := (F.filter (q.1 < ·)).min' hr
    rw [hmF] at ha hb
    have hgap : ∀ r ∈ Ioo a b, r ∉ A₀ := fun r hr' hrA => by
      rcases lt_trichotomy r q.1 with h | h | h
      · exact not_le.2 hr'.1 (Finset.le_max' _ r (Finset.mem_filter.2 ⟨(hmF r).2 hrA, h⟩))
      · exact hqn.1 (h ▸ hrA)
      · exact not_le.2 hr'.2 (Finset.min'_le _ r (Finset.mem_filter.2 ⟨(hmF r).2 hrA, h⟩))
    have hab : a < b := haq.trans hqb
    have habC : Ioo a b ⊆ Icc (-C) C :=
      fun r hr' => ⟨ha.1.1.trans hr'.1.le, hr'.2.le.trans hb.1.2⟩
    set A : Set (ℝ × ℝ) := w ⁻¹' ChartSegment.carriers G ∪ (univ ×ˢ {-C, C})
    have hA : IsClosed A :=
      ((ChartSegment.isCompact_carriers hN.finite).isClosed.preimage hwc).union
        (isClosed_univ.prod (toFinite _).isClosed)
    have hloc : ∀ p ∈ A, p.1 ∈ Ioo a b → p.2 ∈ Icc (-C) C → ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g p.1 ∧
        g p.1 = p.2 ∧ ∀ᶠ r : ℝ × ℝ in 𝓝 p, r ∈ A ↔ r.2 = g r.1 := by
      intro p hpA hp1 hp2
      have hpQ : p ∈ Q := ⟨habC hp1, hp2⟩
      by_cases hside : p.2 ∈ ({-C, C} : Set ℝ)
      · refine ⟨fun _ => p.2, contDiffAt_const, rfl, ?_⟩
        have hfree : w p ∉ ChartSegment.carriers G := fun h => by
          obtain ⟨s, hs, t, ht, hst⟩ := ChartSegment.mem_carriers.1 h
          refine hgap p.1 hp1 ⟨habC hp1, .inr (mem_iUnion₂.2 ⟨s, hs, t, ?_, ?_⟩)⟩
          · have htK : t ∈ K s := ⟨ht, p, hpQ, hst.symm⟩
            rcases hside with h2 | h2
            · exact .inl (.inr ⟨htK, by rw [hread s t p hst.symm]; exact h2⟩)
            · exact .inr ⟨htK, by rw [hread s t p hst.symm]; exact h2⟩
          · exact congrArg Prod.fst (hread s t p hst.symm)
        filter_upwards [((ChartSegment.isCompact_carriers hN.finite).isClosed.preimage
          hwc).isOpen_compl.eventually_mem (x := p) hfree,
          continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
            (show p.2 ∈ Ioo (p.2 - C) (p.2 + C) from ⟨by linarith, by linarith⟩))] with r hr hr2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h hr
          · have h1 : r.2 = -C ∨ r.2 = C := h
            have h2 : p.2 = -C ∨ p.2 = C := hside
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [hr2.1, hr2.2]
        · intro h
          exact .inr ⟨mem_univ _, by rw [h]; exact hside⟩
      have hpG : w p ∈ ChartSegment.carriers G := hpA.resolve_right fun h => hside h.2
      obtain ⟨s, hs, t₀, ht₀, hst⟩ := ChartSegment.mem_carriers.1 hpG
      have hread₀ : s.reading w t₀ = p := hread s t₀ p hst.symm
      have hnZ : w p ∉ Z := fun h => hgap p.1 hp1 ⟨habC hp1, .inl (.inr ⟨p, h, rfl⟩)⟩
      have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨ht₀.1.lt_of_ne fun h => hnZ (.inl (.inl (mem_iUnion₂.2 ⟨s, hs, .inl (h ▸ hst.symm)⟩))),
          ht₀.2.lt_of_ne fun h => hnZ (.inl (.inl (mem_iUnion₂.2 ⟨s, hs, .inr (h ▸ hst.symm)⟩)))⟩
      have hdom : s.point t₀ ∈ range w := ⟨p, hst.symm⟩
      set f := fun r => (s.reading w r).1
      have hne : deriv f t₀ ≠ 0 := fun h => hgap p.1 hp1 ⟨habC hp1,
        .inr (mem_iUnion₂.2 ⟨s, hs, t₀, .inl (.inl ⟨⟨ht₀, p, hpQ, hst.symm⟩, h⟩),
          congrArg Prod.fst hread₀⟩)⟩
      have hrd := (s.contDiffOn_reading hw hwi).contDiffAt ((s.isOpen_domain hw).mem_nhds hdom)
      have hf : ContDiffAt ℝ ∞ f t₀ := contDiffAt_fst.comp t₀ hrd
      have hdf : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne) :
          ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ :=
        (hf.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hne
      set e := hf.toOpenPartialHomeomorph f hdf (by simp)
      have he0 : t₀ ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hdf (by simp)
      have hef : ∀ r, e r = f r := fun r =>
        congrFun (hf.toOpenPartialHomeomorph_coe hdf (by simp)) r
      set τ := hf.localInverse hdf (by simp)
      have hτ : ∀ r, τ r = e.symm r := fun r => rfl
      have hp1' : f t₀ = p.1 := congrArg Prod.fst hread₀
      have hτ0 : τ p.1 = t₀ := by rw [hτ, ← hp1', ← hef]; exact e.left_inv he0
      refine ⟨fun r => (s.reading w (τ r)).2, ?_,
        show (s.reading w (τ p.1)).2 = p.2 by rw [hτ0, hread₀], ?_⟩
      · have := hf.to_localInverse hdf (by simp)
        rw [hp1'] at this
        exact contDiffAt_snd.comp p.1 ((hτ0.symm ▸ hrd).comp p.1 this)
      -- near the point the other segments and parameters are absent
      set U := e.source ∩ Ioo 0 1 ∩ s.point ⁻¹' range w
      have hU : IsOpen U := (e.open_source.inter isOpen_Ioo).inter (s.isOpen_domain hw)
      have hfar : ∀ᶠ r in 𝓝 p, w r ∉ s.point '' (Icc 0 1 \ U) ∧
          (∀ s' ∈ G, s' ≠ s → w r ∉ s'.carrier) ∧ r.2 ∉ ({-C, C} : Set ℝ) ∧
            r.1 ∈ e.target ∧ τ r.1 ∈ U := by
        refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
        · have hc : IsClosed (s.point '' (Icc 0 1 \ U)) :=
            ((isCompact_Icc.diff hU).image s.contMDiff_point.continuous).isClosed
          refine (hc.preimage hwc).isOpen_compl.eventually_mem (x := p) ?_
          rintro ⟨t, ht, hte⟩
          obtain rfl := s.injective_point (hte.trans hst.symm)
          exact ht.2 ⟨⟨he0, ht₀'⟩, hdom⟩
        · refine (Filter.eventually_all_finite hN.finite).2 fun s' hs' => ?_
          by_cases hss : s' = s
          · exact Eventually.of_forall fun _ h => absurd hss h
          · refine ((s'.isClosed_carrier.preimage hwc).isOpen_compl.eventually_mem (x := p) ?_).mono
              fun r hr _ => hr
            exact fun h => hnZ (.inl (.inr (mem_iUnion₂.2 ⟨s', hs', mem_iUnion₂.2
              ⟨s, ⟨hs, Ne.symm hss⟩, h, t₀, ht₀, hst⟩⟩)))
        · exact continuous_snd.continuousAt.eventually_mem
            ((toFinite ({-C, C} : Set ℝ)).isClosed.isOpen_compl.mem_nhds hside)
        · have h1 : p.1 ∈ e.target := hp1' ▸ hef t₀ ▸ e.map_source he0
          have hcont : ContinuousAt τ p.1 := by
            rw [show τ = e.symm from funext hτ]
            exact e.continuousAt_symm h1
          have h2 : ∀ᶠ x in 𝓝 p.1, x ∈ e.target ∧ τ x ∈ U :=
            (e.open_target.eventually_mem h1).and
              (hcont.eventually_mem (hU.mem_nhds (hτ0.symm ▸ ⟨⟨he0, ht₀'⟩, hdom⟩)))
          exact (continuous_fst.tendsto p).eventually h2
      filter_upwards [hfar] with r ⟨hr1, hr2, hr3, hr4, hr5⟩
      have hfτ : f (τ r.1) = r.1 := by rw [hτ, ← hef]; exact e.right_inv hr4
      constructor
      · rintro (h | h)
        · obtain ⟨s', hs', hrs⟩ := ChartSegment.mem_carriers.1 h
          rw [show s' = s from by_contra fun hss => hr2 s' hs' hss hrs] at hrs
          obtain ⟨t, ht, hte⟩ := hrs
          have htU : t ∈ U := by_contra fun hn => hr1 ⟨t, ⟨ht, hn⟩, hte⟩
          have hrt : s.reading w t = r := hread s t r hte.symm
          have : τ r.1 = t := by
            rw [hτ, show r.1 = e t by rw [hef]; exact congrArg Prod.fst hrt.symm]
            exact e.left_inv htU.1.1
          rw [this, hrt]
        · exact absurd h.2 hr3
      · intro h
        refine .inl (ChartSegment.carrier_subset_carriers hs
          ⟨τ r.1, Ioo_subset_Icc_self hr5.1.2, ?_⟩)
        rw [← s.apply_reading hr5.2]
        exact congrArg w (Prod.ext hfτ h.symm)
    have hside : ∀ r ∈ Ioo a b, (r, -C) ∈ A ∧ (r, C) ∈ A := fun r _ =>
      ⟨.inr ⟨mem_univ _, .inl rfl⟩, .inr ⟨mem_univ _, .inr rfl⟩⟩
    have hqA : q ∉ A := fun h => h.elim hxG fun h' => by
      rcases h'.2 with h'' | h''
      exacts [hqn.2.1 h'', hqn.2.2 h'']
    obtain ⟨χ, hχ, hχi, hqχ, hχsub, hχcl⟩ := exists_strip_cell hA hab (by linarith) hside hloc
      (p₀ := q) ⟨haq, hqb⟩
      ⟨hqQ.2.1.lt_of_ne (Ne.symm hqn.2.1), hqQ.2.2.lt_of_ne hqn.2.2⟩ hqA
    have hχQ : range χ ⊆ Q := fun r hr =>
      ⟨habC (hχsub hr).1.1, Ioo_subset_Icc_self (hχsub hr).1.2⟩
    have hχG : Disjoint (range (w ∘ χ)) (ChartSegment.carriers G) := by
      refine disjoint_left.2 fun y hy hyG => ?_
      obtain ⟨r, rfl⟩ := hy
      exact (hχsub ⟨r, rfl⟩).2 (.inl hyG)
    have hχM : Disjoint (range (w ∘ χ)) M := by
      refine disjoint_left.2 fun y hy hyM => ?_
      have hc : IsPreconnected (range (w ∘ χ)) :=
        isPreconnected_range (hwc.comp hχ.contMDiff.continuous)
      have hcov : range (w ∘ χ) ⊆ interior M ∪ Mᶜ := fun z hz => by
        by_cases hzM : z ∈ M
        · exact .inl (by_contra fun hn => disjoint_left.1 hχG hz
            (hN.frontier_subset ⟨subset_closure hzM, hn⟩))
        · exact .inr hzM
      rcases hc.subset_or_subset isOpen_interior hN.isCompact.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hcov with h | h
      · obtain ⟨r, hr⟩ := hqχ
        exact hxM (interior_subset (h ⟨r, congrArg w hr⟩))
      · exact h hy hyM
    refine ⟨w ∘ χ, fun r => (hχ r).comp (K := 𝓡 2) (P := X) (hw _), hwi.comp hχi,
      ⟨hqχ.choose, congrArg w hqχ.choose_spec⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      refine interior_mono subset_union_right (interior_maximal
        (image_mono (Set.prod_mono (Ioo_subset_Icc_self.trans ?_) Ioo_subset_Icc_self))
        (hw.isOpenMap _ ((isOpen_Ioo (a := a) (b := b)).prod (isOpen_Ioo (a := -C) (b := C))))
        (mem_image_of_mem w (hχsub ⟨r, rfl⟩).1))
      exact Icc_subset_Icc ha.1.1 hb.1.2
    · refine disjoint_left.2 fun y hy hyc => ?_
      obtain ⟨s, hs | hs, hys⟩ := ChartSegment.mem_carriers.1 hyc
      · exact disjoint_left.1 hχG hy (ChartSegment.carrier_subset_carriers hs hys)
      · obtain ⟨r, rfl⟩ := hy
        obtain ⟨r', ⟨hr'Q, hr'⟩, he⟩ :=
          (hLmem _).1 (hNL (ChartSegment.carrier_subset_carriers hs hys))
        obtain rfl := hwi he
        rcases hr' with h | h
        · exact hgap _ (hχsub ⟨r, rfl⟩).1.1 h
        · rcases (hχsub ⟨r, rfl⟩).1.2 with ⟨h1, h2⟩
          rcases h with h | h
          · exact h1.ne' h
          · exact h2.ne h
    · rintro y ⟨hyc, hyn⟩
      have hcl : closure (range (w ∘ χ)) ⊆ w '' closure (range χ) := by
        rw [range_comp]
        exact closure_minimal (image_mono subset_closure)
          ((hQc.of_isClosed_subset isClosed_closure
            (closure_minimal hχQ hQc.isClosed)).image hwc).isClosed
      obtain ⟨r, hr, rfl⟩ := hcl hyc
      have hrQ : r ∈ Q := closure_minimal hχQ hQc.isClosed hr
      have hnM : w r ∉ interior M := fun h => by
        obtain ⟨z, hzM, hz⟩ := mem_closure_iff.1 hyc _ isOpen_interior h
        exact disjoint_left.1 hχM hz (interior_subset hzM)
      rcases hχcl ⟨hr, fun h => hyn (by rw [range_comp]; exact mem_image_of_mem w h)⟩ with
        (h | ⟨-, h⟩) | ⟨h1, -⟩
      · exact ChartSegment.carriers_mono subset_union_left h
      · exact hcover r ⟨hrQ, .inr h⟩ hnM
      · refine hcover r ⟨hrQ, .inl ?_⟩ hnM
        rcases h1 with h1 | h1
        · exact h1 ▸ ha
        · exact (mem_singleton_iff.1 h1) ▸ hb

end IsSegmentNetwork

end Canon
