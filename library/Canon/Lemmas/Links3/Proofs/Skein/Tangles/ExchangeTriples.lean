import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CrossingTriples
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SlantedRibbons
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.TurnMove

/-!
# Boundary triples thicken to exchanges of states

Three stated tangles which differ by two strands at the boundary, with their states, and by a
turnback in place of the strands are thickened to an exchange of states of tangles of bands.

## Main results

* `Published3.Links.Tangles.exists_isStateExchange`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein
open Skein (halfPlanePt standardHalfBall capProfile)

/-! ### The pictures -/

/-- The points under the strands. -/
theorem mem_shadow_strands {q : ℝ × ℝ} : q ∈ shadow (strandsModel ∩ halfBox) ↔
    0 ≤ q.1 ∧ q.1 < 1 ∧ (q.2 = 1 / 4 ∨ q.2 = -(1 / 4)) := by
  have h4 : ∀ b : ℝ, b ^ 2 = 1 / 16 ↔ b = 1 / 4 ∨ b = -(1 / 4) := fun b => by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    norm_num
  constructor
  · rintro ⟨p, ⟨⟨h1, -⟩, h0, hp⟩, rfl⟩
    exact ⟨h0, (abs_lt.1 (hp 0)).2, (h4 _).1 h1⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨!₂[q.1, q.2, -q.2], ⟨⟨(h4 _).2 h2, rfl⟩, h0, fun i => ?_⟩, rfl⟩
    have h3 : |q.2| < 1 := by rcases h2 with h | h <;> rw [h, abs_lt] <;> norm_num
    fin_cases i
    · exact abs_lt.2 ⟨show (-1 : ℝ) < q.1 by linarith, h1⟩
    · exact h3
    · exact (abs_neg q.2).trans_lt h3

/-- The width of the turnback in terms of the profile of the cap. -/
theorem four_mul_turnWidth (s : ℝ) : 4 * turnWidth (2 * s) = capProfile s := by
  have h := capProfile_neg_arg s
  rw [Skein.capProfile] at h
  rw [turnWidth, show (2 * s + 1) / 2 = 1 / 2 - -s by ring]
  linarith

/-- The width of the turnback is at most `1 / 4`. -/
theorem abs_turnWidth_le (v : ℝ) : |turnWidth v| ≤ 1 / 4 := by
  have h := four_mul_turnWidth (v / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  rw [abs_le]
  constructor <;> linarith [Skein.neg_one_le_capProfile (v / 2), Skein.capProfile_le_one (v / 2)]

/-- The points under the turnback. -/
theorem mem_shadow_turnback {q : ℝ × ℝ} : q ∈ shadow (turnbackModel ∩ halfBox) ↔
    q.1 < 1 ∧ ∃ θ : ℝ, q.1 = 1 - Real.cos θ / 2 ∧ q.2 = turnWidth (2 * Real.sin θ) := by
  constructor
  · rintro ⟨p, ⟨⟨θ, h0, h1, -⟩, -, hp⟩, rfl⟩
    exact ⟨(abs_lt.1 (hp 0)).2, θ, h0, h1⟩
  · rintro ⟨h, θ, h0, h1⟩
    have h2 : 0 ≤ q.1 := by linarith [Real.cos_le_one θ]
    have h3 : |q.2| < 1 := h1 ▸ (abs_turnWidth_le _).trans_lt (by norm_num)
    refine ⟨!₂[q.1, q.2, -q.2], ⟨⟨θ, h0, h1, rfl⟩, h2, fun i => ?_⟩, rfl⟩
    fin_cases i
    · exact abs_lt.2 ⟨show (-1 : ℝ) < q.1 by linarith, h⟩
    · exact h3
    · exact (abs_neg q.2).trans_lt h3

/-- The strands and the turnback agree in the deeper part of the column. -/
theorem shadow_deep : {q ∈ shadow (strandsModel ∩ halfBox) | 3 / 4 < q.1} =
    {q ∈ shadow (turnbackModel ∩ halfBox) | 3 / 4 < q.1} := by
  ext q
  refine and_congr_left fun hq => ?_
  rw [mem_shadow_strands, mem_shadow_turnback]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : Real.cos (Real.arccos (2 - 2 * q.1)) = 2 - 2 * q.1 :=
      Real.cos_arccos (by linarith) (by linarith)
    have h4 : 1 / 2 ≤ Real.sin (Real.arccos (2 - 2 * q.1)) := by
      rw [Real.sin_arccos]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    rcases h2 with h2 | h2
    · exact ⟨_, by rw [h3]; ring, by rw [turnWidth_of_ge (by linarith), h2]⟩
    · exact ⟨-_, by rw [Real.cos_neg, h3]; ring,
        by rw [Real.sin_neg, turnWidth_of_le (by linarith), h2]⟩
  · rintro ⟨h1, θ, h0, h2⟩
    refine ⟨by linarith, h1, ?_⟩
    have h3 := Real.sin_sq_add_cos_sq θ
    have h4 : 1 / 4 ≤ Real.sin θ ^ 2 := by nlinarith
    rcases le_or_gt 0 (Real.sin θ) with h | h
    · exact .inl (h2.trans (turnWidth_of_ge (by nlinarith)))
    · exact .inr (h2.trans (turnWidth_of_le (by nlinarith)))

/-- The standing ribbons over the strands are the standard strands. -/
theorem standing_strands : standing (shadow (strandsModel ∩ halfBox)) ∩ standardHalfBall =
    Skein.endStrands ∩ standardHalfBall := by
  ext p
  refine and_congr_left fun hp => ?_
  have h3 := (abs_le.1 (hp.1 0)).2
  have h0 := p.1.2
  have e : p ∈ standing (shadow (strandsModel ∩ halfBox)) ↔ (p.1.1 1 = 1 ∨ p.1.1 1 = -1) ∧
      |p.2 - Real.smoothTransition (1 - p.1.1 0) * (1 - p.1.1 1) / 2| ≤ 1 / 4 := by
    refine and_congr_left fun _ => mem_shadow_strands.trans ⟨fun h => ?_, fun h => ?_⟩
    · exact h.2.2.imp (fun h => by linarith) fun h => by linarith
    · exact ⟨div_nonneg h0 (by norm_num), by linarith,
        h.imp (fun h => by rw [h]) fun h => by rw [h]; norm_num⟩
  rw [e]
  constructor
  · rintro ⟨h | h, hs⟩
    · exact .inr ⟨h, by simpa [h] using hs⟩
    · refine .inl ⟨h, ?_⟩
      rw [h] at hs
      convert hs using 3
      ring
  · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
    · refine ⟨.inr h, ?_⟩
      rw [h]
      convert hs using 3
      ring
    · exact ⟨.inl h, by simpa [h] using hs⟩

/-- The standing ribbon over the turnback is flat. -/
theorem standing_turnback : standing (shadow (turnbackModel ∩ halfBox)) ∩ standardHalfBall =
    flatTurn ∩ standardHalfBall := by
  ext p
  refine and_congr_left fun hp => ?_
  have h3 := (abs_le.1 (hp.1 0)).2
  have e : (p.1.1 0 / 4, p.1.1 1 / 4) ∈ shadow (turnbackModel ∩ halfBox) ↔
      ∃ θ : ℝ, p.1.1 0 = 4 - 2 * Real.cos θ ∧ p.1.1 1 = capProfile (Real.sin θ) := by
    rw [mem_shadow_turnback]
    constructor
    · rintro ⟨-, θ, h0, h1⟩
      exact ⟨θ, by linarith, by rw [← four_mul_turnWidth, ← h1]; ring⟩
    · rintro ⟨θ, h0, h1⟩
      exact ⟨by linarith, θ, by rw [h0]; ring, by rw [h1, ← four_mul_turnWidth]; ring⟩
  rw [standing, flatTurn, mem_ofPred_eq, mem_ofPred_eq, e]
  refine and_congr_right fun ⟨θ, h0, h1⟩ => ?_
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [Real.cos_le_one θ]), zero_mul, zero_div,
    sub_zero]

/-! ### Thin ribbons along the fixed framed points -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {v : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}
  {ψ : EuclideanHalfSpace 2 → F} {c ρ r : ℝ} {K : Set (FramedPoint F)} {e : Set ((F × ℝ) × ℤˣ)}
  {α β : Canon.Skein.StatedTangle F} {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A framed point of a tangle over the boundary has a vertical vector. -/
theorem vector_fst_eq_zero {k : FramedPoint F} (hk : k ∈ α.support)
    (hb : (𝓡∂ 2).IsBoundaryPoint k.proj.1) : k.vector.1 = 0 := by
  have hα := α.isTangleBand
  have hne : ∀ {x : F}, (𝓡∂ 2).IsInteriorPoint x → ¬(𝓡∂ 2).IsBoundaryPoint x := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h
  rcases hk with hk | hk
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hk
    exact absurd hb (hne (hα.loop_interior i t))
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
    have h01 : t = 0 ∨ t = 1 := by
      by_contra! h
      exact hne (hα.arc_interior j t ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩) hb
    rcases h01 with rfl | rfl
    · obtain ⟨a, -, ha⟩ := hα.vertical j false
      exact congrArg Prod.fst ha
    · obtain ⟨a, -, ha⟩ := hα.vertical j true
      exact congrArg Prod.fst ha

/-- The boundary points of a ribbon along a tangle stand over its ends. -/
theorem IsFlowOut.exists_of_mem_boundary (hE : IsFlowOut v E) {A : Set (FramedPoint F)}
    (hA : A ⊆ α.support) {y : F × ℝ} (hy : y ∈ ribbon E r A) (hb : y.1 ∈ (𝓡∂ 2).boundary F) :
    ∃ k ∈ A, y ∈ ribbon E r {k} ∧ k.proj.1 = y.1 := by
  obtain ⟨k, hk, s, hs, rfl⟩ := hy
  have hkb : (𝓡∂ 2).IsBoundaryPoint k.proj.1 := by
    by_contra h
    rw [← (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint] at h
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hE.isInteriorPoint (scale (r * s) (surfacePart k)) h) hb
  have h0 : E (scale (r * s) (surfacePart k)) = k.proj.1 := hE.zero _
    ((congrArg ((r * s) • ·) (vector_fst_eq_zero (hA hk) hkb)).trans (smul_zero _))
  exact ⟨k, hk, ⟨k, rfl, s, hs, rfl⟩, h0.symm⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The open column over the half-disc. -/
theorem prod_subset_image_halfBox (hρ : 0 < ρ) :
    (ψ '' {x | x.1 0 < 1 ∧ |x.1 1| < 1}) ×ˢ Ioo (c - ρ) (c + ρ) ⊆
      column (ψ ∘ halfPlanePoint) c ρ '' halfBox := by
  rintro ⟨_, z⟩ ⟨⟨x, ⟨h0, h1⟩, rfl⟩, hz⟩
  have hx : 0 ≤ x.1 0 := x.2
  refine ⟨!₂[x.1 0, x.1 1, (z - c) / ρ], ⟨hx, fun i => ?_⟩, Prod.ext (congrArg ψ ?_) ?_⟩
  · fin_cases i
    · exact abs_lt.2 ⟨show (-1 : ℝ) < x.1 0 by linarith, h0⟩
    · exact h1
    · show |(z - c) / ρ| < 1
      rw [abs_lt, lt_div_iff₀ hρ, div_lt_iff₀ hρ]
      constructor <;> linarith [hz.1, hz.2]
  · exact Export.halfPlanePt_coords x
  · show c + ρ * ((z - c) / ρ) = z
    field_simp
    ring

variable [T2Space F]

/-- **Thin ribbons along the fixed framed points** stay far from the middle of the column. -/
theorem IsFlowOut.eventually_far (hE : IsFlowOut v E) (hv : ∀ p ∈ α.support, v p.proj.1 = 1)
    (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hK : IsColumn (ψ ∘ halfPlanePoint) halfBox c ρ K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c ρ K) (hKα : K ⊆ α.support) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ ribbon E r K,
      (∀ a b, 0 ≤ a → a ≤ 3 / 4 → |b| ≤ 3 / 4 → y.1 = ψ (halfPlanePt a b) →
        7 / 8 * ρ ≤ |y.2 - c|) ∧
      (y.1 ∈ (𝓡∂ 2).boundary F → connectedComponentIn ((𝓡∂ 2).boundary F) y.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) →
        7 / 8 * ρ ≤ |y.2 - c|) := by
  have hρ := hK.1
  have hI : Icc (c - 7 / 8 * ρ) (c + 7 / 8 * ρ) ⊆ Ioo (c - ρ) (c + ρ) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hout : ∀ {z : ℝ}, z ∉ Icc (c - 7 / 8 * ρ) (c + 7 / 8 * ρ) → 7 / 8 * ρ ≤ |z - c| := by
    intro z hz
    by_contra! h
    exact hz ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have hval : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hU : IsOpen ((ψ '' {x | x.1 0 < 1 ∧ |x.1 1| < 1}) ×ˢ Ioo (c - ρ) (c + ρ)) :=
    (hψ.1.isOpenMap _ ((isOpen_lt (hval 0) continuous_const).inter
      (isOpen_lt (hval 1).abs continuous_const))).prod isOpen_Ioo
  set D := (fun q : ℝ × ℝ => halfPlanePt q.1 q.2) '' (Icc 0 (3 / 4) ×ˢ Icc (-(3 / 4)) (3 / 4))
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).image Skein.continuous_halfPlanePt
  have hQ : IsClosed ((ψ '' D) ×ˢ Icc (c - 7 / 8 * ρ) (c + 7 / 8 * ρ)) :=
    (hD.image hψ.1.continuous).isClosed.prod isClosed_Icc
  have hDU : D ⊆ {x | x.1 0 < 1 ∧ |x.1 1| < 1} := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨?_, (abs_le.2 hb).trans_lt (by norm_num)⟩
    show max a 0 < 1
    rw [max_eq_left ha.1]
    linarith [ha.2]
  filter_upwards [hE.eventually_disjoint_ribbon α hv hU hQ (prod_mono (image_mono hDU) hI),
    hE.eventually_disjoint_ribbon α hv (isOpen_univ.prod isOpen_Ioo)
      (isClosed_univ.prod isClosed_Icc) (prod_mono_right hI)] with r h1 h2 y hy
  refine ⟨fun a b ha ha' hb e => hout fun hz => ?_, fun hyb hc => hout fun hz => ?_⟩
  · refine Set.disjoint_left.1 h1 (ribbon_mono E r (fun k hk => ?_) hy)
      ⟨⟨_, ⟨(a, b), ⟨⟨ha, ha'⟩, abs_le.1 hb⟩, rfl⟩, e.symm⟩, hz⟩
    exact ⟨hKα hk, fun hU => Set.disjoint_left.1 hK.2.2.2 (mem_image_of_mem _ hk)
      (prod_subset_image_halfBox hρ hU)⟩
  · obtain ⟨k, hk, hyk, e⟩ := hE.exists_of_mem_boundary hKα hy hyb
    refine Set.disjoint_left.1 h2 (ribbon_mono E r (singleton_subset_iff.2 ?_) hyk) ⟨mem_univ _, hz⟩
    refine ⟨hKα hk, fun hU => hgap k hk ?_ hU.2⟩
    show k.proj.1 ∈ connectedComponentIn _ (ψ (halfPlanePoint 0))
    have h0 : halfPlanePoint 0 = halfPlanePt 0 0 := Skein.halfPlane_ext rfl rfl
    rw [h0, ← hc, ← e]
    exact mem_connectedComponentIn (e ▸ hyb)

/-! ### The ends -/

variable {w : ℝ} {f : F × ℝ → ℝ}

omit [T2Space F] in
/-- **The shift keeps the order of the ends.** -/
theorem IsEndShift.lt_of_lt (hf : IsEndShift ψ c ρ w f) (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hw : 0 < w) (hwρ : 128 * w ≤ ρ) {B : Set (F × ℝ)} {D : Set (ℝ × ℝ)}
    (hB : ∀ y ∈ B, y.1 ∈ (𝓡∂ 2).boundary F → connectedComponentIn ((𝓡∂ 2).boundary F) y.1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) → 7 / 8 * ρ ≤ |y.2 - c|)
    (hD : ∀ q ∈ D, 0 ≤ q.1) (hD0 : ∀ q ∈ D, q.1 = 0 → q.2 = 1 / 4 ∨ q.2 = -(1 / 4))
    {p q : F × ℝ} (hp : p ∈ B ∪ slanted ψ c ρ w D) (hq : q ∈ B ∪ slanted ψ c ρ w D)
    (hpb : p.1 ∈ (𝓡∂ 2).boundary F) (hqb : q.1 ∈ (𝓡∂ 2).boundary F)
    (hc : connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) q.1) (hpq : p.2 < q.2) : f p < f q := by
  by_cases h : connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0))
  · have kind : ∀ y ∈ B ∪ slanted ψ c ρ w D, y.1 ∈ (𝓡∂ 2).boundary F →
        connectedComponentIn ((𝓡∂ 2).boundary F) y.1 =
          connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) →
        (7 / 8 * ρ ≤ |y.2 - c| ∧ f y = y.2) ∨ ∃ b s, (b = 1 / 4 ∨ b = -(1 / 4)) ∧ |s| ≤ 1 ∧
          y.2 = c - ρ * b + w * s ∧ f y = c - 8 * w * b + w * s := by
      rintro y (hy | ⟨⟨a, b⟩, hab, s, hs, rfl⟩) hyb hyc
      · have := hB y hy hyb hyc
        exact .inl ⟨this, hf.apply_far _ _ this⟩
      · have h0 : max a 0 = 0 := hψ.zero_of_isBoundaryPoint hyb
        obtain rfl : a = 0 := (max_eq_left (hD _ hab)).symm.trans h0
        have hb := hD0 _ hab rfl
        have hb' : |b| ≤ 1 / 4 := by
          rcases hb with h | h <;> simp only at h <;> rw [h, abs_le] <;> norm_num
        refine .inr ⟨b, s, hb, abs_le.2 hs, rfl, ?_⟩
        refine (hf.apply_chart 0 b s le_rfl (by norm_num) hb' (abs_le.2 hs)).trans ?_
        rw [Real.smoothTransition.one_of_one_le (by norm_num)]
        ring
    rcases kind p hp hpb h with ⟨p1, p2⟩ | ⟨b, s, p0, p1, p2, p3⟩ <;>
      rcases kind q hq hqb (hc.symm.trans h) with ⟨q1, q2⟩ | ⟨b', s', q0, q1, q2, q3⟩
    · rwa [p2, q2]
    · have q1' := abs_le.1 q1
      rw [p2, q3]
      rcases q0 with rfl | rfl <;> rcases le_abs.1 p1 with h1 | h1 <;> nlinarith
    · have p1' := abs_le.1 p1
      rw [q2, p3]
      rcases p0 with rfl | rfl <;> rcases le_abs.1 q1 with h1 | h1 <;> nlinarith
    · have p1' := abs_le.1 p1
      have q1' := abs_le.1 q1
      rw [p3, q3]
      rw [p2, q2] at hpq
      rcases p0 with rfl | rfl <;> rcases q0 with rfl | rfl <;> nlinarith
  · rw [show f p = p.2 from hf.apply_other _ hpb h _,
      show f q = q.2 from hf.apply_other _ hqb (hc ▸ h) _]
    exact hpq

omit [T2Space F] in
/-- The signed ends of a tangle lie on the tangle, over the boundary. -/
theorem exists_of_mem_statedEnds {x : F × ℝ} {l : ℤˣ} (h : (x, l) ∈ β.statedEnds) :
    x.1 ∈ (𝓡∂ 2).boundary F ∧ ∃ k ∈ β.support, k.proj = x := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨rfl, -⟩ := Prod.mk.inj hi
  exact ⟨β.isTangleBand.end_boundary i.1 i.2, _,
    .inr (mem_iUnion.2 ⟨i.1, _, by cases i.2 <;> simp [endTime], rfl⟩), rfl⟩

omit [T2Space F] in
/-- The ends of a tangle with a turnback are those of the fixed framed points. -/
theorem mem_of_turnback (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e turnbackModel ∅ β) {x : F × ℝ}
    {l : ℤˣ} (h : (x, l) ∈ e) : x.1 ∈ (𝓡∂ 2).boundary F ∧ ∃ k ∈ K, k.proj = x := by
  obtain ⟨hb, k, hk, rfl⟩ := exists_of_mem_statedEnds (hβ.2.superset (.inl h))
  refine ⟨hb, k, (hβ.1.subset hk).resolve_right ?_, rfl⟩
  rintro ⟨q, ⟨hq, -⟩, rfl⟩
  have h0 : max (q 0) 0 = 0 := hψ.zero_of_isBoundaryPoint hb
  linarith [le_max_left (q 0) 0, le_of_mem_turnbackModel hq]

omit [T2Space F] in
/-- The ends of the ribbons along a tangle with a turnback. -/
theorem ribbonEnds_turnback (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e turnbackModel ∅ β) (l : ℤˣ) :
    ribbonEnds E r β.support β.statedEnds l = ribbon E r {p ∈ K | (p.proj, l) ∈ e} := by
  have he : β.statedEnds = e := by simpa [columnEnds] using hβ.2
  rw [ribbonEnds, he]
  congr 1
  ext p
  refine ⟨fun ⟨hp, hl⟩ => ⟨?_, hl⟩, fun ⟨hp, hl⟩ => ⟨hβ.1.superset (.inl hp), hl⟩⟩
  obtain ⟨-, k, hk, e⟩ := mem_of_turnback hψ hβ hl
  exact eq_of_mem_support hp (hβ.1.superset (.inl hk)) e.symm ▸ hk

omit [T2Space F] in
/-- The ends of the ribbons along a tangle with two strands. -/
theorem ribbonEnds_strands (hE : IsFlowOut v E) (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    {ε ε' : ℤˣ}
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e strandsModel
      {(strandHighEnd, ε), (strandLowEnd, ε')} α)
    (hβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e turnbackModel ∅ β) (l : ℤˣ) :
    ribbonEnds E r α.support α.statedEnds l = ribbon E r {p ∈ K | (p.proj, l) ∈ e} ∪
      {y | y ∈ slanted ψ c ρ (r * ρ) {(0, -(1 / 4))} ∧ ε = l} ∪
      {y | y ∈ slanted ψ c ρ (r * ρ) {(0, 1 / 4)} ∧ ε' = l} := by
  have hmem : ∀ b : ℝ, b = 1 / 4 ∨ b = -(1 / 4) →
      (!₂[0, b, -b] : EuclideanSpace ℝ (Fin 3)) ∈ strandsModel ∩ halfBox := by
    intro b hb
    have hb' : |b| < 1 := by rcases hb with h | h <;> rw [h, abs_lt] <;> norm_num
    refine ⟨⟨?_, rfl⟩, le_rfl, fun i => ?_⟩
    · show b ^ 2 = 1 / 16
      rcases hb with h | h <;> rw [h] <;> norm_num
    · fin_cases i
      · exact abs_zero.trans_lt one_pos
      · exact hb'
      · exact (abs_neg b).trans_lt hb'
  have hhi : strandHighEnd = !₂[0, -(1 / 4), - -(1 / 4)] := by
    rw [strandHighEnd]
    norm_num
  have hlo : strandLowEnd = !₂[0, 1 / 4, -(1 / 4)] := by
    rw [strandLowEnd]
    norm_num
  -- the framed points over the ends of the strands
  have hend : ∀ b : ℝ, b = 1 / 4 ∨ b = -(1 / 4) → ∀ ε : ℤˣ, ribbon E r {p ∈ α.support |
      (p.proj, l) = (column (ψ ∘ halfPlanePoint) c ρ !₂[0, b, -b], ε)} =
        {y | y ∈ slanted ψ c ρ (r * ρ) {(0, b)} ∧ ε = l} := by
    intro b hb ε
    have h1 : (⟨column (ψ ∘ halfPlanePoint) c ρ !₂[0, b, -b],
        ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ : FramedPoint F) ∈ α.support :=
      hα.1.superset (.inr ⟨_, hmem b hb, rfl⟩)
    by_cases hl : ε = l
    · have h2 : {p ∈ α.support | (p.proj, l) = (column (ψ ∘ halfPlanePoint) c ρ !₂[0, b, -b], ε)} =
          columnPiece (ψ ∘ halfPlanePoint) c ρ {!₂[0, b, -b]} := by
        ext p
        constructor
        · rintro ⟨hp, e⟩
          exact ⟨_, rfl, (eq_of_mem_support hp h1 (Prod.mk.inj e).1).symm⟩
        · rintro ⟨_, rfl, rfl⟩
          exact ⟨h1, Prod.ext rfl hl.symm⟩
      rw [h2, hE.ribbon_slanted ψ c ρ r (by rintro _ rfl; rfl), shadow, image_singleton]
      simp [hl]
    · have h2 : {p ∈ α.support | (p.proj, l) =
          (column (ψ ∘ halfPlanePoint) c ρ !₂[0, b, -b], ε)} = ∅ :=
        eq_empty_of_forall_notMem fun p hp => hl (Prod.mk.inj hp.2).2.symm
      rw [h2]
      simp [ribbon, hl]
  have hset : {p ∈ α.support | (p.proj, l) ∈ α.statedEnds} = {p ∈ K | (p.proj, l) ∈ e} ∪
      {p ∈ α.support | (p.proj, l) =
        (column (ψ ∘ halfPlanePoint) c ρ !₂[0, -(1 / 4), - -(1 / 4)], ε)} ∪
      {p ∈ α.support | (p.proj, l) =
        (column (ψ ∘ halfPlanePoint) c ρ !₂[0, 1 / 4, -(1 / 4)], ε')} := by
    ext p
    constructor
    · rintro ⟨hp, hl⟩
      rcases hα.2.subset hl with h | ⟨_, rfl | rfl, h⟩
      · obtain ⟨-, k, hk, e⟩ := mem_of_turnback hψ hβ h
        exact .inl (.inl ⟨eq_of_mem_support hp (hα.1.superset (.inl hk)) e.symm ▸ hk, h⟩)
      · exact .inl (.inr ⟨hp, h.symm.trans (by rw [hhi])⟩)
      · exact .inr ⟨hp, h.symm.trans (by rw [hlo])⟩
    · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩)
      · exact ⟨hα.1.superset (.inl hp), hα.2.superset (.inl h)⟩
      · exact ⟨hp, hα.2.superset (.inr ⟨_, .inl rfl, by rw [h, hhi]⟩)⟩
      · exact ⟨hp, hα.2.superset (.inr ⟨_, .inr rfl, by rw [h, hlo]⟩)⟩
  rw [ribbonEnds, hset, ribbon_union, ribbon_union, hend _ (.inr rfl), hend _ (.inl rfl)]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The shifted ends of the strands. -/
theorem IsEndShift.image_end (hf : IsEndShift ψ c ρ w f) {φ : EuclideanHalfSpace 2 → F}
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4))) {b : ℝ}
    (hb : |b| ≤ 1 / 4) : (fun y => (y.1, f y)) '' slanted ψ c ρ w {(0, b)} =
      Prod.map φ (pictureHeight c w) ''
        {p | p.1.1 0 = 0 ∧ p.1.1 1 = 4 * b ∧ |p.2 - (1 - 4 * b) / 2| ≤ 1 / 4} := by
  have key : ∀ s ∈ Icc (-1 : ℝ) 1, f (ψ (halfPlanePt 0 b), c - ρ * b + w * s) =
      pictureHeight c w ((1 - 4 * b) / 2 + s / 4) := fun s hs => by
    rw [hf.apply_chart 0 b s le_rfl (by norm_num) hb (abs_le.2 hs),
      Real.smoothTransition.one_of_one_le (by norm_num), pictureHeight]
    ring
  have hφb : φ (halfPlanePt 0 (4 * b)) = ψ (halfPlanePt 0 b) := by
    rw [hφ _ _ le_rfl]
    congr 2 <;> ring
  ext y
  constructor
  · rintro ⟨_, ⟨_, rfl, s, hs, rfl⟩, rfl⟩
    refine ⟨(halfPlanePt 0 (4 * b), (1 - 4 * b) / 2 + s / 4), ⟨max_self 0, rfl, ?_⟩,
      Prod.ext hφb (key s hs).symm⟩
    show |(1 - 4 * b) / 2 + s / 4 - (1 - 4 * b) / 2| ≤ 1 / 4
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨⟨x, t⟩, ⟨h0, h1, ht⟩, rfl⟩
    have ht' := abs_le.1 ht
    have hs : 4 * (t - (1 - 4 * b) / 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, ⟨_, rfl, _, hs, rfl⟩, Prod.ext ?_ ((key _ hs).trans (congrArg _ (by ring)))⟩
    show ψ (halfPlanePt 0 b) = φ x
    rw [← hφb]
    exact congrArg φ (Skein.halfPlane_ext ((max_self 0).trans h0.symm) h1.symm)

/-- **A boundary triple of stated tangles thickens to an exchange of states.** -/
theorem exists_isStateExchange (o : Manifold.Orientation (𝓡∂ 2) F)
    {α α' β : Canon.Skein.StatedTangle F} (h : IsBoundaryTriple o.toOther α α' β) :
    ∃ T T' T₃ : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ,
      Represents α T ∧ Represents α' T' ∧ Represents β T₃ ∧ T.IsStateExchange o (-1) 1 T' T₃ := by
  obtain ⟨ψ, c, ρ, K, e, hψ, hK, hgap, hα, hα', hβ⟩ := h
  have hρ := hK.1
  obtain ⟨C₀, hC₀, s₀⟩ := exists_isCompact_support α
  obtain ⟨C₁, hC₁, s₁⟩ := exists_isCompact_support α'
  obtain ⟨C₂, hC₂, s₂⟩ := exists_isCompact_support β
  obtain ⟨v, E, hE, hv⟩ := exists_isFlowOut (hC₀.union (hC₁.union hC₂))
  have v₀ : ∀ p ∈ α.support, v p.proj.1 = 1 := fun p hp => hv _ (.inl (s₀ p hp))
  obtain ⟨r, ⟨T₀, hT₀, e₀⟩, ⟨T₁, hT₁, e₁⟩, ⟨T₂, hT₂, e₂⟩, hfar, hr⟩ :=
    ((hE.eventually_isThickening α v₀).and ((hE.eventually_isThickening α'
      fun p hp => hv _ (.inr (.inl (s₁ p hp)))).and ((hE.eventually_isThickening β
      fun p hp => hv _ (.inr (.inr (s₂ p hp)))).and ((hE.eventually_far v₀ hψ hK hgap
      fun k hk => hα.1.superset (.inl hk)).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 128 by norm_num)))))).exists
  have hw : 0 < r * ρ := mul_pos hr.1 hρ
  have hwρ : 128 * (r * ρ) ≤ ρ := by nlinarith [hr.2]
  obtain ⟨φ, hφ, hφψ⟩ := Export.exists_affineChart hψ 0 (ε := 1 / 4) (s := 1 / 4) (by norm_num)
    (by norm_num)
  have hφ4 : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4)) := by
    intro x y hx
    rw [hφψ x y hx]
    congr 2 <;> ring
  obtain ⟨f, hf⟩ := exists_isEndShift (c := c) hψ hρ hw (by linarith)
  have hd := Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hφ
  have hh := isHeightChange_pictureHeight c hw
  set box := Prod.map φ (pictureHeight c (r * ρ)) '' standardHalfBall with hbox
  set DS := shadow (strandsModel ∩ halfBox) with hDS
  set DT := shadow (turnbackModel ∩ halfBox) with hDT
  -- the shifted tangles
  have shift : ∀ {γ : Canon.Skein.StatedTangle F}
      {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ} {D : Set (ℝ × ℝ)},
      IsThickening γ T → T.1 = (ribbon E r γ.support, ribbonEnds E r γ.support γ.statedEnds) →
      ribbon E r γ.support = ribbon E r K ∪ slanted ψ c ρ (r * ρ) D → (∀ q ∈ D, 0 ≤ q.1) →
      (∀ q ∈ D, q.1 = 0 → q.2 = 1 / 4 ∨ q.2 = -(1 / 4)) →
      ∃ T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ, Represents γ T' ∧
        T'.1.1 = (fun y => (y.1, f y)) '' (ribbon E r K ∪ slanted ψ c ρ (r * ρ) D) ∧
        ∀ l, T'.1.2 l = (fun y => (y.1, f y)) '' ribbonEnds E r γ.support γ.statedEnds l := by
    intro γ T D hT eT hγ h1 h2
    obtain ⟨T', hiso, hset, hends⟩ := exists_isotopicB_heightImage hf.contMDiff hf.deriv_pos T
      fun p hp q hq hpb hqb hc hpq => by
        rw [eT, hγ] at hp hq
        exact hf.lt_of_lt hψ hw hwρ (fun y hy => (hfar y hy).2) h1 h2 hp hq hpb hqb hc hpq
    exact ⟨T', hT.represents.congr (Quot.sound hiso), by rw [hset, eT, hγ],
      fun l => by rw [hends, eT]⟩
  have hDS0 : ∀ q ∈ DS, 0 ≤ q.1 ∧ |q.2| ≤ 1 / 4 := fun q hq => by
    obtain ⟨h0, -, h1⟩ := mem_shadow_strands.1 hq
    refine ⟨h0, ?_⟩
    rcases h1 with h1 | h1 <;> rw [h1, abs_le] <;> norm_num
  have hDT0 : ∀ q ∈ DT, 1 / 2 ≤ q.1 ∧ |q.2| ≤ 1 / 4 := fun q hq => by
    obtain ⟨-, θ, h0, h1⟩ := mem_shadow_turnback.1 hq
    exact ⟨by linarith [Real.cos_le_one θ], h1 ▸ abs_turnWidth_le _⟩
  have hsα : ∀ {γ ends}, AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e strandsModel ends γ →
      ribbon E r γ.support = ribbon E r K ∪ slanted ψ c ρ (r * ρ) DS := fun hγ => by
    rw [hγ.1, ribbon_union, hE.ribbon_slanted ψ c ρ r fun p hp => hp.1.2]
  have hsβ : ribbon E r β.support = ribbon E r K ∪ slanted ψ c ρ (r * ρ) DT := by
    rw [hβ.1, ribbon_union, hE.ribbon_slanted ψ c ρ r fun p hp => hp.1.choose_spec.2.2]
  obtain ⟨T, hT, sT, nT⟩ := shift hT₀ e₀ (hsα hα) (fun q hq => (hDS0 q hq).1)
    fun q hq _ => (mem_shadow_strands.1 hq).2.2
  obtain ⟨T', hT', sT', nT'⟩ := shift hT₁ e₁ (hsα hα') (fun q hq => (hDS0 q hq).1)
    fun q hq _ => (mem_shadow_strands.1 hq).2.2
  obtain ⟨Tβ, hTβ, sTβ, nTβ⟩ := shift hT₂ e₂ hsβ (fun q hq => by linarith [(hDT0 q hq).1])
    fun q hq h0 => by linarith [(hDT0 q hq).1]
  -- the pictures
  have inT : T.1.1 ∩ box = Prod.map φ (pictureHeight c (r * ρ)) ''
      (Skein.endStrands ∩ standardHalfBall) := by
    rw [sT, hf.image_inter_box hψ.1.injective hφ4 hw hwρ (fun y hy => (hfar y hy).1) hDS0,
      standing_strands]
  have hDT1 : ∀ q ∈ DT, 0 ≤ q.1 ∧ |q.2| ≤ 1 / 4 := fun q hq =>
    ⟨by linarith [(hDT0 q hq).1], (hDT0 q hq).2⟩
  have inβ : Tβ.1.1 ∩ box = Prod.map φ (pictureHeight c (r * ρ)) ''
      (flatTurn ∩ standardHalfBall) := by
    rw [sTβ, hf.image_inter_box hψ.1.injective hφ4 hw hwρ (fun y hy => (hfar y hy).1) hDT1,
      standing_turnback]
  have out : T.1.1 \ box = Tβ.1.1 \ box := by
    rw [sT, sTβ, hf.image_sdiff_box hψ.1.injective hφ4 hw hwρ (fun y hy => (hfar y hy).1) hDS0,
      hf.image_sdiff_box hψ.1.injective hφ4 hw hwρ (fun y hy => (hfar y hy).1) hDT1, shadow_deep]
  obtain ⟨T₃, iso, s₃, n₃⟩ := exists_isotopicB_endCap hd hh inβ
  have hcap : Prod.map φ (pictureHeight c (r * ρ)) '' (Skein.endCap ∩ standardHalfBall) ⊆ box :=
    image_mono inter_subset_right
  -- the states
  have hstate : ∀ {γ : Canon.Skein.StatedTangle F}
      {X : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ} {ε ε' : ℤˣ},
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c ρ K e strandsModel
        {(strandHighEnd, ε), (strandLowEnd, ε')} γ →
      (∀ l, X.1.2 l = (fun y => (y.1, f y)) '' ribbonEnds E r γ.support γ.statedEnds l) →
      X.1.2 = Skein.addEnds T₃.1.2 (Prod.map φ (pictureHeight c (r * ρ)) '' Skein.upperEnd)
        (Prod.map φ (pictureHeight c (r * ρ)) '' Skein.lowerEnd) ε ε' := by
    intro γ X ε ε' hγ hX
    have key : ∀ (A : Set (F × ℝ)) (ε l : ℤˣ), (fun y => (y.1, f y)) '' {y | y ∈ A ∧ ε = l} =
        {p | p ∈ (fun y => (y.1, f y)) '' A ∧ ε = l} := fun A ε l => by
      ext p
      exact ⟨fun ⟨y, ⟨hy, hl⟩, e⟩ => ⟨⟨y, hy, e⟩, hl⟩, fun ⟨⟨y, hy, e⟩, hl⟩ => ⟨y, ⟨hy, hl⟩, e⟩⟩
    funext l
    rw [hX, ribbonEnds_strands hE hψ hγ hβ, image_union, image_union, key, key,
      hf.image_end hφ4 (by rw [abs_neg, abs_of_pos (by norm_num)]),
      hf.image_end hφ4 (abs_of_pos (by norm_num)).le, n₃, Skein.addEnds, nTβ,
      ribbonEnds_turnback hψ hβ]
    norm_num [Skein.upperEnd, Skein.lowerEnd]
  refine ⟨T, T', T₃, hT, hT', hTβ.congr (Quot.sound iso), φ, _, hd, hh, inT, ?_, ?_, ?_, ?_,
    hstate hα nT, hstate hα' nT'⟩
  · rw [s₃, union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 hcap]
  · rw [out, s₃, union_sdiff_distrib, sdiff_eq_empty.2 hcap, union_empty, sdiff_idem]
  · rw [sT', sT]
  · rintro p hp hpb hpc _ ⟨⟨x, t⟩, ⟨-, -, ht⟩, rfl⟩ _ ⟨⟨x', t'⟩, ⟨-, -, ht'⟩, rfl⟩ ⟨h1, h2⟩
    have ht1 : -(1 / 4) ≤ t ∧ t ≤ 1 / 4 := abs_le.1 ht
    have ht2 : -(1 / 4) ≤ t' - 1 ∧ t' - 1 ≤ 1 / 4 := abs_le.1 ht'
    simp only [Prod.map_snd, pictureHeight] at h1 h2
    rw [s₃] at hp
    rcases hp with ⟨hp, -⟩ | ⟨⟨z, u⟩, ⟨⟨hz, -⟩, -⟩, rfl⟩
    · rw [sTβ] at hp
      obtain ⟨y, hy | ⟨⟨a, b⟩, hab, s, -, rfl⟩, rfl⟩ := hp
      · have hfar' := (hfar y hy).2 hpb (by
          refine hpc.trans (congrArg _ ?_)
          rw [Skein.eq_halfPlanePt_zero (x := 0) (b := 0) rfl rfl, hφ4 _ _ le_rfl, zero_div])
        have e2 : ((fun y => (y.1, f y)) y).2 = y.2 := hf.apply_far _ _ hfar'
        rw [e2] at h1 h2
        rcases le_abs.1 hfar' with h3 | h3 <;> nlinarith
      · have h0 : max a 0 = 0 := hψ.zero_of_isBoundaryPoint hpb
        linarith [le_max_left a 0, (hDT0 _ hab).1]
    · have h0 : z.1 0 = 0 := (hd.2.2.2 z).1 hpb
      simp only at hz
      rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at hz
      nlinarith [mul_self_nonneg (z.1 1)]

end Published3.Links.Tangles
