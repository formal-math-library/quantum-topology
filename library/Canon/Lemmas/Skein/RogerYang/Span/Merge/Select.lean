/-
Two ends of a link at one puncture can be brought into the standard position of two strands.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Pair
import Canon.Lemmas.Skein.RogerYang.Span.Turn

/-!
# Consecutive ends at a puncture

Among the ends of a link at a puncture two are next to each other in height.  After the ends are
straightened and these two turned into opposite directions they fill a puncture ball as the
standard strands.

## Main definitions and statements

* `Skein.RogerYang.Merge.HasEndData`: all ends are straight with given velocities and intervals.
* `Skein.RogerYang.Merge.exists_turn_end`: turning one of them keeps the others.
* `Skein.RogerYang.Merge.exists_strandPair_of_two_ends`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {χ : Sbar → OpenPartialHomeomorph Sbar ℂ} {ζ : Fin m × Bool → ℂ} {hgt wid : Fin m × Bool → ℝ}

/-- All ends of the arcs are straight, the end `q` with the velocity `ζ q` over the interval of
centre `hgt q` and half-width `wid q`. -/
def HasEndData (χ : Sbar → OpenPartialHomeomorph Sbar ℂ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (ζ : Fin m × Bool → ℂ) (hgt wid : Fin m × Bool → ℝ) : Prop :=
  ∀ q : Fin m × Bool, ∃ δ, IsStraightEnd (χ (endPoint (a q.1) q.2)) (a q.1 ∘ endFlip q.2) δ (ζ q)
    (hgt q) (wid q)

/-- An end as a point of the rectangle. -/
theorem endFlip_zero_mem (e : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    endFlip e (0, s) ∈ bandRect :=
  mapsTo_endFlip e ⟨⟨le_rfl, zero_le_one⟩, hs⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem HasEndData.apply_end (hD : HasEndData χ a ζ hgt wid) (q : Fin m × Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (a q.1 (endFlip q.2 (0, s))).2 = hgt q + wid q * s := by
  obtain ⟨δ, hδ, -, -, h⟩ := hD q
  exact congrArg Prod.snd (h (0, s) ⟨⟨le_rfl, hδ.1.le⟩, hs⟩).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem HasEndData.wid_pos (hD : HasEndData χ a ζ hgt wid) (q : Fin m × Bool) : 0 < wid q := by
  obtain ⟨δ, -, -, h, -⟩ := hD q
  exact h

/-- A point of an arc over a puncture lies on an end. -/
theorem exists_end_of_mem (hP : IsLinkParam V c a) {k : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hV : (a k p).1 ∈ V) : ∃ e, p = endFlip e (0, p.2) ∧ (a k p).1 = endPoint (a k) e := by
  obtain ⟨t, s⟩ := p
  rcases ((hP.isArcParam k).mem_iff _ hp).1 hV with h | h <;> simp only at h <;> subst h
  · exact ⟨false, rfl, (hP.isArcParam k).vertical 0 (Or.inl rfl) s hp.2⟩
  · refine ⟨true, by simp [endFlip], ?_⟩
    simpa [endPoint, endFlip] using (hP.isArcParam k).vertical 1 (Or.inr rfl) s hp.2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem endPoint_vertical {A : ℝ × ℝ → Sbar × ℝ}
    (hv : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (A (t, s)).1 = (A (t, 0)).1) (e : Bool)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (A (endFlip e (0, s))).1 = endPoint A e := by
  cases e
  · exact hv 0 (Or.inl rfl) s hs
  · simpa [endPoint, endFlip] using hv 1 (Or.inr rfl) s hs

/-- The intervals of two ends at one puncture are disjoint. -/
theorem HasEndData.end_inj (hP : IsLinkParam V c a) (hD : HasEndData χ a ζ hgt wid)
    {q q' : Fin m × Bool} (hv : endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2) {s s' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (he : hgt q + wid q * s = hgt q' + wid q' * s') : q = q' := by
  have h7 := hP.2.2.2.2.2.2.1
  have h := hP.2.2.2.2.1 q.1 q'.1 _ (endFlip_zero_mem q.2 hs) _ (endFlip_zero_mem q'.2 hs')
    (Prod.ext ((endPoint_vertical (h7 q.1) q.2 hs).trans
      (hv.trans (endPoint_vertical (h7 q'.1) q'.2 hs').symm))
      (by rw [hD.apply_end q hs, hD.apply_end q' hs', he]))
  refine Prod.ext h.1 ?_
  have h2 := congrArg Prod.fst h.2
  generalize q.2 = b, q'.2 = b' at h2 ⊢
  cases b <;> cases b' <;> simp [endFlip] at h2 ⊢

theorem HasEndData.disjoint_interval (hP : IsLinkParam V c a) (hD : HasEndData χ a ζ hgt wid)
    {q q' : Fin m × Bool} (hne : q ≠ q') (hv : endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2)
    (hle : hgt q ≤ hgt q') : hgt q + wid q < hgt q' - wid q' := by
  by_contra h
  rw [not_lt] at h
  have hw := hD.wid_pos q
  have hw' := hD.wid_pos q'
  set y := max (hgt q) (hgt q' - wid q') with hy
  refine hne (hD.end_inj hP hv (s := (y - hgt q) / wid q) (s' := (y - hgt q') / wid q') ?_ ?_ ?_)
  · rw [mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw]
    constructor <;> rcases max_choice (hgt q) (hgt q' - wid q') with e | e <;>
      rw [← hy] at e <;>
      linarith [le_max_left (hgt q) (hgt q' - wid q'), le_max_right (hgt q) (hgt q' - wid q')]
  · rw [mem_Icc, le_div_iff₀ hw', div_le_iff₀ hw']
    constructor <;> rcases max_choice (hgt q) (hgt q' - wid q') with e | e <;>
      rw [← hy] at e <;>
      linarith [le_max_left (hgt q) (hgt q' - wid q'), le_max_right (hgt q) (hgt q' - wid q')]
  · rw [mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw'.ne']
    ring

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **Turning one end** keeps the data of the other ends. -/
theorem exists_turn_end (hP : IsLinkParam V c a) (hχ : ∀ v ∈ V, IsEndChart V (χ v) v)
    (hD : HasEndData χ a ζ hgt wid) (q : Fin m × Bool) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (h' : IsLinkParam V c a'),
      LinkClass.mk (linkOf h') = LinkClass.mk (linkOf hP) ∧
      (∀ r : Fin m × Bool, endPoint (a' r.1) r.2 = endPoint (a r.1) r.2) ∧
      HasEndData χ a' (Function.update ζ q ξ) hgt wid := by
  classical
  obtain ⟨j, e⟩ := q
  obtain ⟨δ, hst⟩ := hD (j, e)
  have hζ : ζ (j, e) ≠ 0 := hst.2.1
  have hv : endPoint (a j) e ∈ V := ((hP.isArcParam j).mem_iff _
    (endFlip_zero_mem e (by norm_num))).2 (by cases e <;> simp [endFlip])
  have h7 := hP.2.2.2.2.2.2.1
  have hw := hD.wid_pos (j, e)
  obtain ⟨A, h', hmk, hfar, hpt, δ', -, -, hnew⟩ := exists_turn hP j e (hχ _ hv) hst
    (Complex.log (ξ / ζ (j, e))) (h₁ := hgt (j, e)) hw (fun y hy => by
      simp only [min_self, max_self] at hy
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, hgt (j, e) + wid (j, e) * s = y := by
        refine ⟨(y - hgt (j, e)) / wid (j, e), ?_, by rw [mul_div_cancel₀ _ hw.ne']; ring⟩
        rw [mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw]
        constructor <;> linarith [hy.1, hy.2]
      have he : (endPoint (a j) e, hgt (j, e) + wid (j, e) * s) = a j (endFlip e (0, s)) :=
        Prod.ext (endPoint_vertical (h7 j) e hs).symm (hD.apply_end (j, e) hs).symm
      rw [he]
      refine ⟨fun hr => disjoint_left.1 (hP.disjoint_image_restSet j)
        (mem_image_of_mem _ (endFlip_zero_mem e hs)) hr, fun s' hs' he' => ?_⟩
      have h2 := congrArg Prod.fst ((hP.2.2.2.2.1 j j _
        (mapsTo_endFlip e ⟨⟨zero_le_one, le_rfl⟩, hs'⟩) _ (endFlip_zero_mem e hs) he').2)
      cases e <;> simp [endFlip] at h2)
  have hend : ∀ r : Fin m × Bool,
      endPoint (Function.update a j A r.1) r.2 = endPoint (a r.1) r.2 := by
    rintro ⟨k, b⟩
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      by_cases hb : b = e
      · exact hb ▸ hpt
      · refine congrArg Prod.fst (hfar _ (endFlip_zero_mem b (by norm_num)) ?_)
        cases b <;> cases e <;> simp_all [endFlip] <;> norm_num
    · rw [Function.update_of_ne hk]
  refine ⟨_, h', hmk, hend, fun r => ?_⟩
  obtain ⟨k, b⟩ := r
  rw [hend (k, b)]
  rcases eq_or_ne k j with rfl | hk
  · rw [Function.update_self]
    by_cases hb : b = e
    · subst hb
      refine ⟨δ', ?_⟩
      rw [Function.update_self]
      convert hnew using 1
      rw [Complex.exp_log (div_ne_zero hξ hζ), mul_div_cancel₀ _ hζ]
    · obtain ⟨δb, hδb⟩ := hD (k, b)
      refine ⟨min δb (1 / 2), ?_⟩
      have hb' : ((k, b) : Fin m × Bool) ≠ (k, e) := fun h => hb (congrArg Prod.snd h)
      rw [Function.update_of_ne hb']
      refine ⟨(hδb.mono (lt_min hδb.1.1 (by norm_num)) (min_le_left _ _)).1, hδb.2.1, hδb.2.2.1,
        fun p hp => ?_⟩
      obtain ⟨g1, g2⟩ := hδb.2.2.2 p (endRect_mono (min_le_left _ _) hp)
      have hp1 : p.1 ≤ 1 / 2 := hp.1.2.trans (min_le_right _ _)
      refine ⟨g1, (hfar _ (mapsTo_endFlip b ⟨⟨hp.1.1, hp1.trans (by norm_num)⟩, hp.2⟩) ?_).trans g2⟩
      cases b <;> cases e <;> first | exact absurd rfl hb | (simp [endFlip]; linarith)
  · have hk' : ((k, b) : Fin m × Bool) ≠ (j, e) := fun h => hk (congrArg Prod.fst h)
    rw [Function.update_of_ne hk, Function.update_of_ne hk']
    exact hD (k, b)

/-- **Two ends at one puncture.**  A link with two ends at one puncture is isotopic to one with two
standard strands in a puncture ball. -/
theorem exists_strandPair_of_two_ends (o : Manifold.Orientation (𝓡 2) Sbar) (hV : V.Finite)
    (hP : IsLinkParam V c a) {q q' : Fin m × Bool} (hne : q ≠ q')
    (hqq : endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2) :
    ∃ (v : V) (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (a' : Fin m → ℝ × ℝ → Sbar × ℝ)
      (h' : IsLinkParam V c a') (j₁ j₂ : Fin m) (c₁ c₂ : ℝ),
      IsPunctureBall o V v φ ∧ IsStrandPair o V v φ c a' j₁ j₂ c₁ c₂ ∧
        LinkClass.mk (linkOf h') = LinkClass.mk (linkOf hP) := by
  classical
  have hch : ∀ x, ∃ χ : OpenPartialHomeomorph Sbar ℂ, x ∈ V → IsEndChart V χ x := fun x => by
    obtain ⟨χ, hχ⟩ := exists_isEndChart (V := V) x hV.sdiff.isClosed
    exact ⟨χ, fun _ => hχ⟩
  choose χ hχ using hch
  obtain ⟨a₁, h₁, hmk₁, hpt₁, hst⟩ := exists_forall_hasStraightEnd hP (χ := χ) hχ
  choose δ ζ hgt wid _ hdata using fun r : Fin m × Bool => hst r.1 r.2
  have hD : HasEndData χ a₁ ζ hgt wid := fun r => ⟨δ r, hdata r⟩
  set v := endPoint (a₁ q.1) q.2 with hv_def
  have hqv : endPoint (a₁ q'.1) q'.2 = v := by rw [hv_def, hpt₁, hpt₁, hqq]
  have hv : v ∈ V := ((h₁.isArcParam q.1).mem_iff _
    (endFlip_zero_mem q.2 (by norm_num))).2 (by cases q.2 <;> simp [endFlip])
  -- the two ends next to each other
  set S : Finset ((Fin m × Bool) × Fin m × Bool) := Finset.univ.filter fun P =>
    endPoint (a₁ P.1.1) P.1.2 = v ∧ endPoint (a₁ P.2.1) P.2.2 = v ∧ hgt P.2 < hgt P.1
  have hS : S.Nonempty := by
    rcases le_total (hgt q) (hgt q') with hle | hle
    · exact ⟨(q', q), Finset.mem_filter.2 ⟨Finset.mem_univ _, hqv, rfl, by
        linarith [hD.disjoint_interval h₁ hne hqv.symm hle, hD.wid_pos q, hD.wid_pos q']⟩⟩
    · exact ⟨(q, q'), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hqv, by
        linarith [hD.disjoint_interval h₁ hne.symm hqv hle, hD.wid_pos q, hD.wid_pos q']⟩⟩
  obtain ⟨⟨q₁, q₂⟩, hmem, hmin⟩ := S.exists_min_image (fun P => hgt P.1 - hgt P.2) hS
  obtain ⟨-, hv₁, hv₂, hlt⟩ := Finset.mem_filter.1 hmem
  simp only at hv₁ hv₂ hlt hmin
  have hne₁₂ : q₁ ≠ q₂ := fun h => by simp [h] at hlt
  have hmid := hD.disjoint_interval h₁ hne₁₂.symm (hv₂.trans hv₁.symm) hlt.le
  have hw₁ := hD.wid_pos q₁
  have hw₂ := hD.wid_pos q₂
  -- a margin around their interval
  set others : Set ℝ :=
    ⋃ r ∈ {r : Fin m × Bool | endPoint (a₁ r.1) r.2 = v ∧ r ≠ q₁ ∧ r ≠ q₂},
      Icc (hgt r - wid r) (hgt r + wid r)
  have hcl : IsClosed others := (Set.toFinite _).isClosed_biUnion fun r _ => isClosed_Icc
  have hsub : Icc (hgt q₂ - wid q₂) (hgt q₁ + wid q₁) ⊆ othersᶜ := by
    intro y hy hy'
    simp only [others, mem_iUnion] at hy'
    obtain ⟨r, ⟨hrv, hr₁, hr₂⟩, hry⟩ := hy'
    rcases le_or_gt (hgt r) (hgt q₂) with h | h
    · linarith [hD.disjoint_interval h₁ hr₂ (hrv.trans hv₂.symm) h, hy.1, hry.2]
    rcases le_or_gt (hgt q₁) (hgt r) with h' | h'
    · linarith [hD.disjoint_interval h₁ hr₁.symm (hv₁.trans hrv.symm) h', hy.2, hry.1]
    · linarith [hmin (r, q₂) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrv, hv₂, h⟩)]
  obtain ⟨ε, hε, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hcl.isOpen_compl hsub
  -- turn them
  obtain ⟨σ, hσ, hpair⟩ := exists_isStrandPair o (hχ v hv) hv
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  obtain ⟨a₂, h₂, hmk₂, hpt₂, hD₂⟩ := exists_turn_end h₁ hχ hD q₁
    (ξ := ((-(σ * 1) : ℝ) : ℂ)) (by simp [hσ0])
  obtain ⟨a₃, h₃, hmk₃, hpt₃, hD₃⟩ := exists_turn_end h₂ hχ hD₂ q₂
    (ξ := ((σ * 1 : ℝ) : ℂ)) (by simp [hσ0])
  have hpt : ∀ r : Fin m × Bool, endPoint (a₃ r.1) r.2 = endPoint (a₁ r.1) r.2 := fun r =>
    (hpt₃ r).trans (hpt₂ r)
  obtain ⟨d₁, hs₁⟩ := hD₃ q₁
  obtain ⟨d₂, hs₂⟩ := hD₃ q₂
  rw [hpt, hv₁, Function.update_of_ne hne₁₂, Function.update_self] at hs₁
  rw [hpt, hv₂, Function.update_self] at hs₂
  obtain ⟨φ, a', c₁, c₂, hball, hsp, hset, -⟩ := hpair h₃ (lo := hgt q₂ - wid q₂ - ε / 2)
    (hi := hgt q₁ + wid q₁ + ε / 2)
    (by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hne₁₂ (Prod.ext h.1 h.2))
    one_pos one_pos hs₁ hs₂ (by linarith) hmid (by linarith) (by
      intro k p hp hpv hpy
      obtain ⟨b, hpe, hpb⟩ := exists_end_of_mem h₃ hp (hpv ▸ hv)
      have hval : (a₃ k p).2 = hgt (k, b) + wid (k, b) * p.2 := by
        nth_rewrite 1 [hpe]
        exact hD₃.apply_end (k, b) hp.2
      have hkv : endPoint (a₁ k) b = v := by rw [← hpt (k, b), ← hpb, hpv]
      have hzero : (endFlip b p).1 = 0 := by rw [hpe, endFlip_endFlip]
      by_cases hk₁ : (k, b) = q₁
      · exact Or.inl ⟨congrArg Prod.fst hk₁, by rw [← hk₁]; exact hzero⟩
      by_cases hk₂ : (k, b) = q₂
      · exact Or.inr ⟨congrArg Prod.fst hk₂, by rw [← hk₂]; exact hzero⟩
      exfalso
      refine hthick (Metric.mem_thickening_iff.2 ?_)
        (mem_biUnion (x := (k, b)) ⟨hkv, hk₁, hk₂⟩
          (show (a₃ k p).2 ∈ Icc (hgt (k, b) - wid (k, b)) (hgt (k, b) + wid (k, b)) by
            rw [hval]
            constructor <;> nlinarith [hD₃.wid_pos (k, b), hp.2.1, hp.2.2]))
      rcases le_or_gt (a₃ k p).2 (hgt q₂ - wid q₂) with h | h
      · refine ⟨_, left_mem_Icc.2 (by linarith), ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h)]
        linarith [hpy.1]
      rcases le_or_gt (a₃ k p).2 (hgt q₁ + wid q₁) with h' | h'
      · exact ⟨_, ⟨h.le, h'⟩, by rwa [dist_self]⟩
      · refine ⟨_, right_mem_Icc.2 (by linarith), ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h'.le)]
        linarith [hpy.2])
  refine ⟨⟨v, hv⟩, φ, a', hsp.isLinkParam, q₁.1, q₂.1, c₁, c₂, hball, hsp, ?_⟩
  rw [show linkOf hsp.isLinkParam = linkOf h₃ from Subtype.ext hset, hmk₃, hmk₂, hmk₁]

end Skein.RogerYang.Merge
