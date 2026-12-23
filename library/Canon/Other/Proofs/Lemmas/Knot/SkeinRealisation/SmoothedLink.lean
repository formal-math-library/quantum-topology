import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Pieces

/-!
# The link of an oriented smoothing

The pieces of a link cut at a crossing, joined round corners, form a link in general position.
Its double points are those of the link away from the crossing, at the same points of space and
with the same tangent directions.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

namespace Link.CornerData

variable {L : Link} {p : Bool → Fin L.numComponents × ℝ} (K : CornerData L p)

/-- A point of a piece outside the square of the crossing. -/
def IsMiddle (β : L.Piece p) (a : ℝ) : Prop :=
  ∀ b, β = .inr b → K.radius < a ∧ a < pieceLength β - K.radius

/-- The shadow of a corner is a curve in the chart. -/
lemma corner_shadow (b : Bool) (x : ℝ) :
    (K.corner b x 0, K.corner b x 1) = L.crossingChart (p true) (p false) (K.coord b x) := by
  have h₁ := congrArg Prod.fst K.meet
  have h₂ := congrArg Prod.snd K.meet
  simp only [shadow] at h₁ h₂
  cases b <;> simp [corner, coord, crossingChart, shadow] <;>
    constructor <;> simp only [h₁, h₂] <;> ring

/-- The curves of the pieces are smooth. -/
lemma contDiff_pieceCurve (β : L.Piece p) : ContDiff ℝ ∞ (K.pieceCurve β) := by
  rcases β with k | b
  · exact L.smooth k.1
  refine contDiff_ite_lt K.radius_pos (K.contDiff_corner b)
    ((K.contDiff_corner _).comp (contDiff_id.sub contDiff_const)) fun x hx => ?_
  have := K.radius_lt b
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  rw [K.corner_right (by linarith), K.corner_left (by linarith), Bool.not_not]
  obtain ⟨e₁, k, hk⟩ := sameParam_piecePoint_end (L := L) (p := p) b
    (x - pieceLength (.inr b : L.Piece p))
  simp only [piecePoint, Sum.elim_inr, add_sub_cancel] at e₁ hk
  rw [hk, curve_add_int, e₁]

/-- Near its end a piece agrees with the start of the next one. -/
lemma pieceCurve_join (β : L.Piece p) {x : ℝ} (hx : |x| < K.radius) :
    K.pieceCurve β (x + pieceLength β) = K.pieceCurve (pieceNext β) x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  rcases β with k | b
  · simpa [pieceCurve, pieceNext, pieceLength] using L.periodic k.1 x
  · have := K.radius_lt b
    have := K.radius_lt (!L.endBranch p b)
    simp only [pieceCurve, pieceNext, Sum.map_inr, Sum.elim_inr]
    rw [if_neg (by linarith), if_pos (by linarith), add_sub_cancel_right]

/-- Outside the square a piece runs along the link. -/
lemma eventuallyEq_of_isMiddle {β : L.Piece p} {a : ℝ} (h : K.IsMiddle β a) :
    ∀ᶠ y in 𝓝 a, K.pieceCurve β y = L.curve (piecePoint β y).1 (piecePoint β y).2 := by
  rcases β with k | b
  · exact .of_forall fun y => rfl
  obtain ⟨h₁, h₂⟩ := h b rfl
  filter_upwards [eventually_gt_nhds h₁, eventually_lt_nhds h₂] with y hy₁ hy₂
  simp only [pieceCurve, piecePoint, Sum.elim_inr]
  split_ifs
  · exact K.corner_right hy₁.le
  · rw [K.corner_left (by linarith), Bool.not_not]
    obtain ⟨e₁, k, hk⟩ := sameParam_piecePoint_end (L := L) (p := p) b
      (y - pieceLength (.inr b : L.Piece p))
    simp only [piecePoint, Sum.elim_inr, add_sub_cancel] at e₁ hk
    rw [hk, curve_add_int, e₁]

/-- A point in the square of the crossing is the point `x` of a corner, which tells it apart
from all other such points. -/
lemma exists_corner {β : L.Piece p} {a : ℝ} (ha : a ∈ Ico 0 (pieceLength β))
    (h : ¬K.IsMiddle β a) :
    ∃ b x, |x| ≤ K.radius ∧ (∀ᶠ y in 𝓝 0, K.pieceCurve β (a + y) = K.corner b (x + y)) ∧
      (β, a) = if 0 ≤ x then (.inr b, x)
        else (pieceNext (.inr b), pieceLength (pieceNext (.inr b : L.Piece p)) + x) := by
  obtain ⟨b, rfl, hb⟩ : ∃ b, β = .inr b ∧
      (a ≤ K.radius ∨ pieceLength β - K.radius ≤ a) := by
    simp only [IsMiddle, not_forall, not_and_or, not_lt] at h
    obtain ⟨b, hb, h⟩ := h
    exact ⟨b, hb, h⟩
  have hr := K.radius_lt b
  have hr₀ := K.radius_pos
  rcases hb with hb | hb
  · refine ⟨b, a, abs_le.2 ⟨by linarith [ha.1], hb⟩, ?_, by simp [ha.1]⟩
    have : ∀ᶠ y in 𝓝 (0 : ℝ), a + y < pieceLength (.inr b : L.Piece p) / 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp; linarith)
    filter_upwards [this] with y hy using if_pos hy
  · refine ⟨!L.endBranch p b, a - pieceLength (.inr b : L.Piece p),
      abs_le.2 ⟨by linarith, by linarith [ha.2]⟩, ?_, ?_⟩
    · have : ∀ᶠ y in 𝓝 (0 : ℝ), pieceLength (.inr b : L.Piece p) / 2 < a + y :=
        ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp; linarith)
      filter_upwards [this] with y hy
      rw [show a - pieceLength (.inr b : L.Piece p) + y = a + y - pieceLength (.inr b : L.Piece p)
        by ring]
      exact if_neg hy.not_gt
    · rw [if_neg (by linarith [ha.2])]
      have : pieceNext (.inr (!L.endBranch p b) : L.Piece p) = .inr b :=
        pieceNext_involutive (.inr b)
      rw [this, add_sub_cancel]

/-- The link comes over the square of the chart only in the square of the crossing. -/
lemma not_isMiddle_of_chart {u : ℝ × ℝ}
    (hu : u ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius) {β : L.Piece p} {a : ℝ}
    (ha : a ∈ Ico 0 (pieceLength β))
    (h : L.shadow (piecePoint β a).1 (piecePoint β a).2 = L.crossingChart (p true) (p false) u) :
    ¬K.IsMiddle β a := by
  have hr₀ := K.radius_pos
  obtain ⟨c, y, hy₁, hy₂, hsame⟩ : ∃ (c : Bool) (y : ℝ), -K.radius ≤ y ∧ y ≤ K.radius ∧
      SameParam (piecePoint β a) (piecePoint (.inr c : L.Piece p) y) := by
    obtain ⟨⟨hu₁, hu₂⟩, hu₃, hu₄⟩ := hu
    rcases K.axes u ⟨⟨hu₁, hu₂⟩, hu₃, hu₄⟩ _ h with ⟨-, e⟩ | ⟨-, e⟩
    · exact ⟨true, _, hu₁, hu₂, e⟩
    · exact ⟨false, _, hu₃, hu₄, e⟩
  intro hm
  rcases le_or_gt 0 y with hy | hy
  · obtain ⟨rfl, rfl⟩ := piecePoint_injective K.not_sameParam ha
      ⟨hy, by linarith [K.radius_lt c]⟩ hsame
    linarith [(hm c rfl).1]
  · set c' := !L.endBranch p (!c) with hc'
    have hc : L.endBranch p c' = c := by rw [hc', endBranch_not_endBranch, Bool.not_not]
    have := hsame.trans (hc ▸ sameParam_piecePoint_end (L := L) (p := p) c' y)
    obtain ⟨rfl, rfl⟩ := piecePoint_injective K.not_sameParam ha
      ⟨by linarith [K.radius_lt c'], by linarith⟩ this
    linarith [(hm c' rfl).2]

/-- Corners meet one another nowhere, and do not cross themselves. -/
lemma corner_injective {b b' : Bool} {x x' : ℝ} (hx : |x| ≤ K.radius) (hx' : |x'| ≤ K.radius)
    (h : (K.corner b x 0, K.corner b x 1) = (K.corner b' x' 0, K.corner b' x' 1)) :
    b = b' ∧ x = x' := by
  rw [corner_shadow, corner_shadow] at h
  have := K.injOn (K.coord_mem hx) (K.coord_mem hx') h
  obtain ⟨hA₁, hA₂, -⟩ := K.profile_le x
  obtain ⟨hB₁, hB₂, -⟩ := K.profile_le x'
  have h0 := K.profile_zero
  cases b <;> cases b' <;> simp [coord] at this <;> obtain ⟨e₁, e₂⟩ := this
  · exact ⟨rfl, by linarith⟩
  · obtain rfl : x = 0 := by linarith
    linarith
  · obtain rfl : x = 0 := by linarith
    linarith
  · exact ⟨rfl, by linarith⟩

/-- Where the shadows of two pieces meet, they do so outside the square, unless the points are
one. -/
lemma eq_or_isMiddle {β β' : L.Piece p} {a a' : ℝ} (ha : a ∈ Ico 0 (pieceLength β))
    (ha' : a' ∈ Ico 0 (pieceLength β'))
    (h : (K.pieceCurve β a 0, K.pieceCurve β a 1) = (K.pieceCurve β' a' 0, K.pieceCurve β' a' 1)) :
    β = β' ∧ a = a' ∨ K.IsMiddle β a ∧ K.IsMiddle β' a' := by
  by_cases hm : K.IsMiddle β a <;> by_cases hm' : K.IsMiddle β' a'
  · exact Or.inr ⟨hm, hm'⟩
  · obtain ⟨b, x, hx, hgerm, -⟩ := K.exists_corner ha' hm'
    have e := hgerm.self_of_nhds
    simp only [add_zero] at e
    rw [(K.eventuallyEq_of_isMiddle hm).self_of_nhds, e] at h
    exact absurd hm (K.not_isMiddle_of_chart (K.coord_mem hx) ha (h.trans (K.corner_shadow b x)))
  · obtain ⟨b, x, hx, hgerm, -⟩ := K.exists_corner ha hm
    have e := hgerm.self_of_nhds
    simp only [add_zero] at e
    rw [(K.eventuallyEq_of_isMiddle hm').self_of_nhds, e] at h
    exact absurd hm' (K.not_isMiddle_of_chart (K.coord_mem hx) ha'
      (h.symm.trans (K.corner_shadow b x)))
  · obtain ⟨b, x, hx, hgerm, hb⟩ := K.exists_corner ha hm
    obtain ⟨b', x', hx', hgerm', hb'⟩ := K.exists_corner ha' hm'
    have e := hgerm.self_of_nhds
    have e' := hgerm'.self_of_nhds
    simp only [add_zero] at e e'
    rw [e, e'] at h
    obtain ⟨rfl, rfl⟩ := K.corner_injective hx hx' h
    exact Or.inl (Prod.ext_iff.1 (hb.trans hb'.symm))

/-- A point of a piece that is not outside the square is near one of the branches. -/
lemma exists_window_of_not_isMiddle {β : L.Piece p} {a : ℝ} (ha : a ∈ Ico 0 (pieceLength β))
    (hm : ¬K.IsMiddle β a) : ∃ (c : Bool) (y : ℝ), |y| ≤ K.radius ∧
      SameParam (piecePoint β a) (piecePoint (.inr c : L.Piece p) y) := by
  simp only [IsMiddle, not_forall, not_and_or, not_lt] at hm
  obtain ⟨b, rfl, hb | hb⟩ := hm
  · exact ⟨b, a, abs_le.2 ⟨by linarith [ha.1, K.radius_pos], hb⟩, rfl, 0, by simp⟩
  · refine ⟨L.endBranch p b, a - pieceLength (.inr b : L.Piece p),
      abs_le.2 ⟨by linarith, by linarith [ha.2, K.radius_pos]⟩, SameParam.symm ?_⟩
    have := sameParam_piecePoint_end (L := L) (p := p) b
      (a - pieceLength (.inr b : L.Piece p))
    rwa [add_sub_cancel] at this

/-- A double point of the link other than the crossing itself lies outside the square. -/
lemma isMiddle_of_meet {β : L.Piece p} {a : ℝ} (ha : a ∈ Ico 0 (pieceLength β))
    {r : Fin L.numComponents × ℝ} (hr : ¬SameParam r (piecePoint β a))
    (hmeet : L.shadow r.1 r.2 = L.shadow (piecePoint β a).1 (piecePoint β a).2)
    (hp : ∀ b, ¬SameParam (piecePoint β a) (p b)) : K.IsMiddle β a := by
  by_contra hm
  obtain ⟨c, y, hy, hsame⟩ := K.exists_window_of_not_isMiddle ha hm
  have hy0 : y ≠ 0 := fun e => hp c (by simpa [piecePoint, e] using hsame)
  have hbox : ∀ u : ℝ, |u| ≤ K.radius →
      ((u, 0) : ℝ × ℝ) ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius ∧
      ((0, u) : ℝ × ℝ) ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius := fun u hu => by
    simp [(abs_le.1 hu).1, (abs_le.1 hu).2, K.radius_pos.le]
  rw [← L.shadow_eq_of_sameParam hsame] at hmeet
  cases c
  · have := K.axes _ (hbox y hy).2 r (by rw [crossingChart_snd K.meet]; exact hmeet)
    simp [hy0] at this
    exact hr (this.trans hsame.symm)
  · have := K.axes _ (hbox y hy).1 r (by rw [crossingChart_fst]; exact hmeet)
    simp [hy0] at this
    exact hr (this.trans hsame.symm)

/-- The shadow of a piece after smoothing is immersed. -/
lemma deriv_pieceShadow_ne_zero (hL : L.IsGeneric) {β : L.Piece p} {a : ℝ}
    (ha : a ∈ Ico 0 (pieceLength β)) :
    deriv (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1)) a ≠ 0 := by
  by_cases hm : K.IsMiddle β a
  · have he : (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1)) =ᶠ[𝓝 a]
        fun y => L.shadow (piecePoint β y).1 (piecePoint β y).2 := by
      filter_upwards [K.eventuallyEq_of_isMiddle hm] with y hy
      simp [shadow, hy]
    rw [he.deriv_eq]
    rcases β with k | b
    · exact hL.immersed _ _
    · simp only [piecePoint, Sum.elim_inr, deriv_comp_const_add]
      exact hL.immersed _ _
  obtain ⟨b, x, hx, hgerm, -⟩ := K.exists_corner ha hm
  have he : (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1)) =ᶠ[𝓝 a]
      fun y => L.crossingChart (p true) (p false) (K.coord b (x + (y - a))) := by
    have : Tendsto (fun y => y - a) (𝓝 a) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 tendsto_id
    filter_upwards [this.eventually hgerm] with y hy
    rw [← corner_shadow, ← hy, add_sub_cancel]
  rw [he.deriv_eq]
  obtain ⟨A', hA⟩ : ∃ A', HasDerivAt K.profile A' x :=
    ⟨_, ((K.contDiff_profile.differentiable (by simp)) x).hasDerivAt⟩
  have hlin : HasDerivAt (fun y => x + (y - a)) 1 a := by
    simpa using (((hasDerivAt_id a).sub_const a).const_add x)
  have hA' : HasDerivAt (fun y => K.profile (x + (y - a))) A' a :=
    ((show HasDerivAt K.profile A' (x + (a - a)) by simpa using hA).comp a hlin).congr_deriv
      (mul_one A')
  have hB' : HasDerivAt (fun y => x + (y - a) - K.profile (x + (y - a))) (1 - A') a :=
    hlin.sub hA'
  obtain ⟨u₁, u₂, hu, hsum⟩ : ∃ u₁ u₂ : ℝ, HasDerivAt (fun y => K.coord b (x + (y - a)))
      (u₁, u₂) a ∧ u₁ + u₂ = 1 := by
    cases b
    · exact ⟨A', 1 - A', by simpa [coord] using hA'.prodMk hB', by ring⟩
    · exact ⟨1 - A', A', by simpa [coord] using hB'.prodMk hA', by ring⟩
  have hsh : ∀ (i : Fin L.numComponents) (t : ℝ),
      HasDerivAt (L.shadow i) (deriv (L.shadow i) t) t := fun i t =>
    ((L.contDiff_shadow i).differentiable (by simp) t).hasDerivAt
  have h₁ : HasDerivAt (fun y => (K.coord b (x + (y - a))).1) u₁ a :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt a hu
  have h₂ : HasDerivAt (fun y => (K.coord b (x + (y - a))).2) u₂ a :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt a hu
  have hd := (((hsh (p true).1 _).scomp a (h₁.const_add (p true).2)).add
    ((hsh (p false).1 _).scomp a (h₂.const_add (p false).2))).sub_const
      (L.shadow (p false).1 (p false).2)
  simp only [Function.comp_def, sub_self, add_zero] at hd
  have hd' : deriv (fun y => L.crossingChart (p true) (p false) (K.coord b (x + (y - a)))) a =
      u₁ • deriv (L.shadow (p true).1) ((p true).2 + (K.coord b x).1) +
        u₂ • deriv (L.shadow (p false).1) ((p false).2 + (K.coord b x).2) := hd.deriv
  rw [hd']
  intro h0
  have hdet := K.transverse _ (K.coord_mem (b := b) hx)
  set v := deriv (L.shadow (p true).1) ((p true).2 + (K.coord b x).1)
  set w := deriv (L.shadow (p false).1) ((p false).2 + (K.coord b x).2)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h0
  simp at e₁ e₂
  have k₁ : u₁ * planeCross v w = 0 := by
    simp only [planeCross]; linear_combination w.2 * e₁ - w.1 * e₂
  have k₂ : u₂ * planeCross v w = 0 := by
    simp only [planeCross]; linear_combination v.1 * e₂ - v.2 * e₁
  simp [hdet] at k₁ k₂
  linarith

end Link.CornerData

/-- Cutting a link in general position at a crossing and going on along the other branch gives a
link in general position, made of the pieces. -/
theorem Link.CornerData.exists_link {L : Link} {p : Bool → Fin L.numComponents × ℝ}
    (K : Link.CornerData L p) (hL : L.IsGeneric) :
    ∃ (L' : Link) (place : L.Piece p → ℝ → Fin L'.numComponents × ℝ), L'.IsGeneric ∧
      (∀ β, ∃ (i : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧ ∀ a, place β a = (i, o + μ * a)) ∧
      (∀ β, SameParam (place β (Link.pieceLength β)) (place (Link.pieceNext β) 0)) ∧
      (∀ q, ∃ β, ∃ a ∈ Ico 0 (Link.pieceLength β), SameParam (place β a) q) ∧
      (∀ β β' a a', a ∈ Ico 0 (Link.pieceLength β) → a' ∈ Ico 0 (Link.pieceLength β') →
        SameParam (place β a) (place β' a') → β = β' ∧ a = a') ∧
      (∀ β a, a ∈ Ico 0 (Link.pieceLength β) → K.IsMiddle β a →
        L'.curve (place β a).1 (place β a).2 =
            L.curve (Link.piecePoint β a).1 (Link.piecePoint β a).2 ∧
          ∃ r : ℝ, 0 < r ∧ deriv (L'.shadow (place β a).1) (place β a).2 =
            r • deriv (L.shadow (Link.piecePoint β a).1) (Link.piecePoint β a).2) ∧
      (∀ β β' a a', a ∈ Ico 0 (Link.pieceLength β) → a' ∈ Ico 0 (Link.pieceLength β') →
        L'.shadow (place β a).1 (place β a).2 = L'.shadow (place β' a').1 (place β' a').2 →
          β = β' ∧ a = a' ∨ K.IsMiddle β a ∧ K.IsMiddle β' a') ∧
      ∀ β a, a ∈ Ioo (-K.radius) (Link.pieceLength β) →
        L'.curve (place β a).1 (place β a).2 = K.pieceCurve β a := by
  have hrl : ∀ β : L.Piece p, K.radius ≤ Link.pieceLength β := by
    rintro (i | b)
    · have h₁ := Link.pieceLength_le_one (.inr true : L.Piece p)
      show K.radius ≤ 1
      linarith [K.radius_lt true, K.radius_pos]
    · linarith [K.radius_lt b, K.radius_pos]
  obtain ⟨m, f, k, o, μ, hf, hnext, hgerm, hcover, hinj⟩ := exists_loops
    (σ := L.Piece p) Link.pieceNext_involutive K.radius_pos hrl K.contDiff_pieceCurve
    (fun β x hx => K.pieceCurve_join β hx)
  set l : L.Piece p → ℝ := Link.pieceLength
  have hr₀ := K.radius_pos
  have hcur : ∀ β, ∀ a ∈ Ico 0 (l β), f (k β) (o β + μ β * a) = K.pieceCurve β a := fun β a ha =>
    hgerm β a ⟨by linarith [ha.1], ha.2⟩
  -- the derivatives of the shadows of the new curves
  have hderiv : ∀ β, ∀ a ∈ Ico 0 (l β),
      deriv (fun y => (f (k β) y 0, f (k β) y 1)) (o β + μ β * a) =
        (μ β)⁻¹ • deriv (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1)) a := by
    intro β a ha
    have hμ := (hnext β).1
    set s : ℝ → ℝ := fun y => (y - o β) / μ β
    have hs : s (o β + μ β * a) = a := by simp [s, hμ.ne']
    have he : (fun y => (f (k β) y 0, f (k β) y 1)) =ᶠ[𝓝 (o β + μ β * a)]
        fun y => (K.pieceCurve β (s y) 0, K.pieceCurve β (s y) 1) := by
      have hc : ContinuousAt s (o β + μ β * a) := by fun_prop
      filter_upwards [hc.eventually_mem (isOpen_Ioo.mem_nhds
        (show s (o β + μ β * a) ∈ Ioo (-K.radius) (l β) by
          rw [hs]; exact ⟨by linarith [ha.1], ha.2⟩))] with y hy
      rw [← hgerm β _ hy, show o β + μ β * s y = y by simp only [s]; field_simp; ring]
    rw [he.deriv_eq]
    have hd : DifferentiableAt ℝ (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1))
        (s (o β + μ β * a)) :=
      (((contDiff_euclidean.1 (K.contDiff_pieceCurve β) 0).differentiable (by simp)) _).prodMk
        (((contDiff_euclidean.1 (K.contDiff_pieceCurve β) 1).differentiable (by simp)) _)
    have hlin : HasDerivAt s (μ β)⁻¹ (o β + μ β * a) := by
      simpa using ((hasDerivAt_id (o β + μ β * a)).sub_const (o β)).div_const (μ β)
    have h := hd.hasDerivAt.scomp _ hlin
    rw [hs] at h
    exact h.deriv
  have himm : ∀ i y, deriv (fun y => (f i y 0, f i y 1)) y ≠ 0 := by
    intro i y
    obtain ⟨β, a, ha, rfl, n, rfl⟩ := hcover i y
    have hper : (fun y => (f (k β) y 0, f (k β) y 1)) ∘ (· + (n : ℝ)) =
        fun y => (f (k β) y 0, f (k β) y 1) := funext fun y => by
      simp [show f (k β) (y + (n : ℝ)) = f (k β) y by simpa using (hf _).2.int_mul n y]
    rw [← deriv_comp_add_const, show (fun y => (f (k β) (y + (n : ℝ)) 0, f (k β) (y + (n : ℝ)) 1))
      = fun y => (f (k β) y 0, f (k β) y 1) from hper, hderiv β a ha]
    exact smul_ne_zero (inv_ne_zero (hnext β).1.ne') (K.deriv_pieceShadow_ne_zero hL ha)
  have hcoord : ∀ β, ∀ a ∈ Ico 0 (l β), ∀ β', ∀ a' ∈ Ico 0 (l β'),
      (f (k β) (o β + μ β * a) 0, f (k β) (o β + μ β * a) 1) =
        (f (k β') (o β' + μ β' * a') 0, f (k β') (o β' + μ β' * a') 1) →
      β = β' ∧ a = a' ∨ K.IsMiddle β a ∧ K.IsMiddle β' a' := by
    intro β a ha β' a' ha' h
    rw [hcur β a ha, hcur β' a' ha'] at h
    exact K.eq_or_isMiddle ha ha' h
  let L' : Link :=
    { numComponents := m
      curve := f
      smooth := fun i => (hf i).1
      periodic := fun i => (hf i).2
      deriv_ne_zero := fun i t h => himm i t (by
        have hd := ((hf i).1.differentiable (by simp) t).hasDerivAt
        have h0 := fun j : Fin 3 =>
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
        have := ((h0 0).prodMk (h0 1)).deriv
        simpa [h, Function.comp_def, ← Prod.zero_eq_mk] using this)
      eq_imp := fun i j s t h => by
        obtain ⟨β, a, ha, rfl, n, rfl⟩ := hcover i s
        obtain ⟨β', a', ha', rfl, n', rfl⟩ := hcover j t
        rw [(by simpa using (hf (k β)).2.int_mul n _ :
            f (k β) (o β + μ β * a + n) = f (k β) (o β + μ β * a)),
          (by simpa using (hf (k β')).2.int_mul n' _ :
            f (k β') (o β' + μ β' * a' + n') = f (k β') (o β' + μ β' * a'))] at h
        obtain ⟨rfl, rfl⟩ : β = β' ∧ a = a' := by
          rcases hcoord β a ha β' a' ha' (by rw [h]) with e | ⟨hm, hm'⟩
          · exact e
          rw [hcur β a ha, hcur β' a' ha', (K.eventuallyEq_of_isMiddle hm).self_of_nhds,
            (K.eventuallyEq_of_isMiddle hm').self_of_nhds] at h
          obtain ⟨e, z, hz⟩ := L.eq_imp _ _ _ _ h
          exact Link.piecePoint_injective K.not_sameParam ha ha' ⟨e, z, hz⟩
        exact ⟨rfl, n' - n, by push_cast; ring⟩ }
  have hplace : ∀ q : Fin m × ℝ, ∃ β, ∃ a ∈ Ico 0 (l β),
      SameParam ((k β, o β + μ β * a) : Fin m × ℝ) q := fun q => by
    obtain ⟨β, a, ha, hk, n, hn⟩ := hcover q.1 q.2
    exact ⟨β, a, ha, hk, n, hn⟩
  have hmid : ∀ β, ∀ a ∈ Ico 0 (l β), K.IsMiddle β a →
      L'.curve (k β) (o β + μ β * a) = L.curve (Link.piecePoint β a).1 (Link.piecePoint β a).2 ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L'.shadow (k β)) (o β + μ β * a) =
        r • deriv (L.shadow (Link.piecePoint β a).1) (Link.piecePoint β a).2 := by
    intro β a ha hm
    refine ⟨(hcur β a ha).trans (K.eventuallyEq_of_isMiddle hm).self_of_nhds, (μ β)⁻¹,
      inv_pos.2 (hnext β).1, ?_⟩
    refine (hderiv β a ha).trans ?_
    have he : (fun y => (K.pieceCurve β y 0, K.pieceCurve β y 1)) =ᶠ[𝓝 a]
        fun y => L.shadow (Link.piecePoint β y).1 (Link.piecePoint β y).2 := by
      filter_upwards [K.eventuallyEq_of_isMiddle hm] with y hy
      simp [Link.shadow, hy]
    rw [he.deriv_eq]
    rcases β with i | b <;> simp [Link.piecePoint, deriv_comp_const_add]
  -- two points of the new shadow that meet come from a double point of the link
  have hold : ∀ q r : Fin m × ℝ, L'.shadow q.1 q.2 = L'.shadow r.1 r.2 → ¬SameParam q r →
      ∀ β a, a ∈ Ico 0 (l β) → SameParam ((k β, o β + μ β * a) : Fin m × ℝ) q →
      ∀ β' a', a' ∈ Ico 0 (l β') → SameParam ((k β', o β' + μ β' * a') : Fin m × ℝ) r →
        K.IsMiddle β a ∧ K.IsMiddle β' a' ∧
          ¬SameParam (Link.piecePoint β a) (Link.piecePoint β' a') ∧
          L.shadow (Link.piecePoint β a).1 (Link.piecePoint β a).2 =
            L.shadow (Link.piecePoint β' a').1 (Link.piecePoint β' a').2 := by
    intro q r h hne β a ha hq β' a' ha' hr
    rw [L'.shadow_eq_of_sameParam hq, L'.shadow_eq_of_sameParam hr] at h
    rcases hcoord β a ha β' a' ha' h with ⟨rfl, rfl⟩ | ⟨hm, hm'⟩
    · exact absurd (hq.symm.trans hr) hne
    refine ⟨hm, hm', fun e => hne ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Link.piecePoint_injective K.not_sameParam ha ha' e
      exact hq.symm.trans hr
    · have e₁ := (hmid β a ha hm).1
      have e₂ := (hmid β' a' ha' hm').1
      simp only [Link.shadow, Prod.mk.injEq] at h ⊢
      rwa [e₁, e₂] at h
  have hfr : ∀ q r : Fin m × ℝ, q.2 ∈ Ico (0 : ℝ) 1 → r.2 ∈ Ico (0 : ℝ) 1 → SameParam q r →
      q = r := fun q r => L'.eq_of_sameParam_of_mem
  refine ⟨L', fun β a => (k β, o β + μ β * a), ⟨himm, fun q r s hq hr hs h₁ h₂ => ?_,
    fun q r hq hr hne h => ?_⟩, fun β => ⟨_, _, _, (hnext β).1, fun _ => rfl⟩, fun β => ?_,
    hplace, fun β β' a a' ha ha' h => ?_, hmid, fun β β' a a' ha ha' h => hcoord β a ha β' a' ha' h,
    fun β a ha => hgerm β a ha⟩
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨β₁, a₁, ha₁, e₁⟩ := hplace q
    obtain ⟨β₂, a₂, ha₂, e₂⟩ := hplace r
    obtain ⟨β₃, a₃, ha₃, e₃⟩ := hplace s
    obtain ⟨-, -, n₁₂, s₁₂⟩ := hold q r h₁ (fun e => hcon.1 (hfr q r hq hr e)) β₁ a₁ ha₁ e₁
      β₂ a₂ ha₂ e₂
    obtain ⟨-, -, n₁₃, s₁₃⟩ := hold q s h₂ (fun e => hcon.2.1 (hfr q s hq hs e)) β₁ a₁ ha₁ e₁
      β₃ a₃ ha₃ e₃
    rcases hL.sameParam_or s₁₂ s₁₃ with e | e | e
    · exact n₁₂ e
    · exact n₁₃ e
    · obtain ⟨rfl, rfl⟩ := Link.piecePoint_injective K.not_sameParam ha₂ ha₃ e
      exact hcon.2.2 (hfr r s hr hs (e₂.symm.trans e₃))
  · obtain ⟨β, a, ha, e⟩ := hplace q
    obtain ⟨β', a', ha', e'⟩ := hplace r
    obtain ⟨hm, hm', hn, hs⟩ := hold q r h (fun x => hne (hfr q r hq hr x)) β a ha e β' a' ha' e'
    obtain ⟨-, c, hc, hd⟩ := hmid β a ha hm
    obtain ⟨-, c', hc', hd'⟩ := hmid β' a' ha' hm'
    rw [L'.deriv_shadow_eq_of_sameParam e, L'.deriv_shadow_eq_of_sameParam e', hd, hd']
    have := hL.planeCross_ne_zero hn hs
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    intro h0
    exact this ((mul_eq_zero.1 (show c * c' * _ = 0 by linear_combination h0)).resolve_left
      (mul_pos hc hc').ne')
  · obtain ⟨-, hk, n, hn⟩ := hnext β
    exact ⟨hk.symm, -n, by simp; linarith⟩
  · obtain ⟨e, z, hz⟩ := h
    exact hinj β β' a a' ha ha' e ⟨-z, by push_cast; linarith⟩

end Canon
