/-
Gluing relative framed links along a boundary component.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Relative.CollaredEnds
import Canon.Lemmas.Skein.Relative.CollaredPieces

/-!
# Relative framed links along a gluing of bordisms

Let the bordism `X` be a gluing of `W₁` and `W₂` along `N`, and let `W₁`, `W₂` carry relative
framed links which are products near `N` and end there at the intervals `η i`, the link of `W₁`
along their directions and the link of `W₂` against them.  Then the union of the images is a
relative framed link of `X`, whose framed points are the other framed points of the two links.

Both links are parametrised as products near `N` (`Skein.IsRelLinkParam.exists_productEnds`); the
rectangles then meet along the seam of the bicollar (`Skein.IsSeamSystem.exists_relLinkParam`).

## Main results

* `BordismB.isCollarMap_inCollar`, `BordismB.isCollarMap_outCollar`: collars of bordisms.
* `Skein.IsRelLinkParam.exists_end_eq`: each end of a rectangle is a framed point.
* `BordismB.IsGluing.exists_relLinkParam_union`: the union of parametrised links.
* `BordismB.IsGluing.exists_relLink_union`: the union.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The incoming collar of a bordism is a collar. -/
theorem isCollarMap_inCollar : Skein.IsCollarMap (𝓡∂ (m + 1)) (𝓡 m) W.inCollar := by
  refine ⟨W.isLocalDiffeomorph_inCollar.contMDiff, W.injective_inCollar,
    W.isLocalDiffeomorph_inCollar.isOpenMap, fun q =>
      ((W.isLocalDiffeomorph_inCollar q).mfderivToContinuousLinearEquiv (by simp)).injective,
    fun q => ?_⟩
  rw [W.boundary_eq]
  constructor
  · rintro (⟨p, hp, he⟩ | ⟨p, -, he⟩)
    · rw [← W.injective_inCollar he]
      exact hp
    · exact absurd ⟨p, he⟩ (disjoint_left.1 W.disjoint_range (mem_range_self q))
  · exact fun hq => Or.inl ⟨q, hq, rfl⟩

/-- The outgoing collar of a bordism is a collar. -/
theorem isCollarMap_outCollar : Skein.IsCollarMap (𝓡∂ (m + 1)) (𝓡 m) W.outCollar := by
  refine ⟨W.isLocalDiffeomorph_outCollar.contMDiff, W.injective_outCollar,
    W.isLocalDiffeomorph_outCollar.isOpenMap, fun q =>
      ((W.isLocalDiffeomorph_outCollar q).mfderivToContinuousLinearEquiv (by simp)).injective,
    fun q => ?_⟩
  rw [W.boundary_eq]
  constructor
  · rintro (⟨p, -, he⟩ | ⟨p, hp, he⟩)
    · exact absurd (mem_range_self q) (disjoint_left.1 W.disjoint_range ⟨p, he⟩)
    · rw [← W.injective_outCollar he]
      exact hp
  · exact fun hq => Or.inr ⟨q, hq, rfl⟩

end BordismB

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- Each end of a rectangle, read inwards, begins on a framed point run through along its
direction. -/
theorem IsRelLinkParam.exists_end_eq (h : IsRelLinkParam I N ξ b a) (j : Fin m) (e : Bool) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t := by
  obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
  cases e
  · refine ⟨i, fun t ht => ?_⟩
    have := (hi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
    rwa [neg_neg] at this
  · refine ⟨i', fun t ht => ?_⟩
    simpa [endGerm] using (hi t ht).2

/-- The centre of every framed point is the middle of an end of a rectangle. -/
theorem IsRelLinkParam.exists_end_centre (h : IsRelLinkParam I N ξ b a) (i : Fin k) :
    ∃ (j : Fin m) (e : Bool), endGerm (a j) e (0, 0) = ξ i 0 := by
  obtain ⟨j, hj | hj⟩ := h.2.2.2.2.2.2.2.2 i
  · exact ⟨j, false, by simpa [endGerm] using hj⟩
  · exact ⟨j, true, by simpa [endGerm] using hj⟩

end Skein

namespace BordismB.IsGluing

open Skein

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {l k₁ k₂ : ℕ} {η : Fin l → ℝ → N.carrier}

/-- **The union of two parametrised links along a gluing.**  If parametrised relative framed
links of `W₁` and `W₂` end at the intervals `η i` of the seam in products of speed `κ`, the first
along their directions and the second against them, then a parametrised relative framed link of
the gluing sweeps out the union of their images and runs along their bands and along the strips
across the seam, and each of its ends runs through one of their rectangles at a constant speed
from a framed point off the seam. -/
theorem exists_relLinkParam_union (h : IsGluing W₁ W₂ X j₁ j₂)
    (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) ∞ (η i) (Icc (-1) 1))
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {F₁ : Fin k₁ → ℝ → W₁.carrier}
    (hF₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₁ i t ∉ W₁.outCollar '' {p | p.1.1 0 = 0})
    {F₂ : Fin k₂ → ℝ → W₂.carrier}
    (hF₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₂ i t ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}
    (hp₁ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (Fin.append F₁ fun i t => W₁.outCollar (halfLineMk 0, η i t)) b₁ a₁)
    {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier} {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier}
    (hp₂ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (Fin.append F₂ fun i t => W₂.inCollar (halfLineMk 0, η i (-t))) b₂ a₂)
    {κ : ℝ} (hκ : 0 < κ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁4 : δ₁ ≤ 1 / 4)
    (hprod₁ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (η i) κ (s, t))
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hprod₂ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t))) →
        ∀ s ∈ Icc (0 : ℝ) δ₂, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₂ j) e (s, t) = productEnd W₂.inCollar (fun t => η i (-t)) κ (s, t)) :
    ∃ (n mm : ℕ) (c : Fin n → ℝ × ℝ → X.carrier) (a : Fin mm → ℝ × ℝ → X.carrier),
      IsRelLinkParam (𝓡∂ (m + 1)) univ
        (Fin.append (fun i t => j₁ (F₁ i t)) fun i t => j₂ (F₂ i t)) c a ∧
      bandSet c ∪ arcSet a = j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ j₂ '' (bandSet b₂ ∪ arcSet a₂) ∧
      RunsAlong (KRel.coreDom (n := n) (m := mm)) (Sum.elim c a)
        (Sum.elim (Sum.elim (KRel.coreDom (n := n₁) (m := m₁)) (KRel.coreDom (n := n₂) (m := m₂)))
          fun _ => Ioo (-min δ₁ δ₂) (min δ₁ δ₂))
        (Sum.elim (Sum.elim (fun x q => j₁ (Sum.elim b₁ a₁ x q))
            fun x q => j₂ (Sum.elim b₂ a₂ x q))
          fun i => seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ) ∧
      ∀ j ζ, ∃ ν : ℝ, 0 < ν ∧
        ((∃ j' e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j') e (0, t) = F₁ i t) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            endGerm (a j) ζ (ν * s, t) = j₁ (endGerm (a₁ j') e (s, t))) ∨
        ∃ j' e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j') e (0, t) = F₂ i t) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            endGerm (a j) ζ (ν * s, t) = j₂ (endGerm (a₂ j') e (s, t))) := by
  classical
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hηi' : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i (-t) = η i' (-t') → i = i' ∧ t = t' := fun i i' t ht t' ht' he =>
    (hηi i i' _ (hneg t ht) _ (hneg t' ht') he).imp id fun e => neg_injective e
  -- the ends at the seam
  have hclass₁ : ∀ j e, (∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) = F₁ i t) ∨
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t) := by
    intro j e
    obtain ⟨i, hi⟩ := hp₁.exists_end_eq j e
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, fun t ht => by rw [hi t ht, Fin.append_left]⟩
    | right i => exact Or.inr ⟨i, fun t ht => by rw [hi t ht, Fin.append_right]⟩
  have hclass₂ : ∀ j e, (∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) = F₂ i t) ∨
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t)) := by
    intro j e
    obtain ⟨i, hi⟩ := hp₂.exists_end_eq j e
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, fun t ht => by rw [hi t ht, Fin.append_left]⟩
    | right i => exact Or.inr ⟨i, fun t ht => by rw [hi t ht, Fin.append_right]⟩
  have hz : ∀ y : N.carrier, ((halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier) ∈
      {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 = 0} := fun y => by
    simp [halfLineMk]
  have hseam₁ : ∀ i, ∃ j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t) := by
    intro i
    obtain ⟨j, e, hje⟩ := hp₁.exists_end_centre (Fin.natAdd k₁ i)
    rw [Fin.append_right] at hje
    rcases hclass₁ j e with ⟨i', hi'⟩ | ⟨i', hi'⟩
    · exact absurd ⟨_, hz _, ((hi' 0 h0I).symm.trans hje).symm⟩ (hF₁ i' 0 h0I)
    · obtain rfl := (hηi i' i 0 h0I 0 h0I (Prod.ext_iff.1
        (W₁.injective_outCollar ((hi' 0 h0I).symm.trans hje))).2).1
      exact ⟨j, e, hi'⟩
  have hseam₂ : ∀ i, ∃ j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t)) := by
    intro i
    obtain ⟨j, e, hje⟩ := hp₂.exists_end_centre (Fin.natAdd k₂ i)
    rw [Fin.append_right] at hje
    rcases hclass₂ j e with ⟨i', hi'⟩ | ⟨i', hi'⟩
    · exact absurd ⟨_, hz _, ((hi' 0 h0I).symm.trans hje).symm⟩ (hF₂ i' 0 h0I)
    · obtain rfl := (hηi' i' i 0 h0I 0 h0I (Prod.ext_iff.1
        (W₂.injective_inCollar ((hi' 0 h0I).symm.trans hje))).2).1
      exact ⟨j, e, hi'⟩
  choose J₁ D₁ hJ₁ using hseam₁
  choose J₂ D₂ hJ₂ using hseam₂
  -- the rectangles of both sides in the gluing
  obtain ⟨r, hr⟩ : ∃ r : Fin m₁ ⊕ Fin m₂ → ℝ × ℝ → X.carrier,
      r = Sum.elim (fun j q => j₁ (a₁ j q)) fun j q => j₂ (a₂ j q) := ⟨_, rfl⟩
  obtain ⟨End, hEnd⟩ : ∃ End : Fin l × Bool → (Fin m₁ ⊕ Fin m₂) × Bool, End =
      fun ib => if ib.2 then (Sum.inr (J₂ ib.1), D₂ ib.1) else (Sum.inl (J₁ ib.1), D₁ ib.1) :=
    ⟨_, rfl⟩
  have hEf : ∀ i, End (i, false) = (Sum.inl (J₁ i), D₁ i) := fun i => by simp [hEnd]
  have hEt : ∀ i, End (i, true) = (Sum.inr (J₂ i), D₂ i) := fun i => by simp [hEnd]
  -- an end at the seam is one of the chosen ends
  have hat₁ : ∀ j e t, t ∈ Icc (-1 : ℝ) 1 →
      endGerm (a₁ j) e (0, t) ∈ W₁.outCollar '' {p | p.1.1 0 = 0} →
      ∃ i, J₁ i = j ∧ D₁ i = e ∧
        endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t) := by
    intro j e t ht hmem
    rcases hclass₁ j e with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd (hi t ht ▸ hmem) (hF₁ i t ht)
    · refine ⟨i, ?_, ?_, hi t ht⟩
      all_goals
        have h1 : a₁ (J₁ i) (endFlip (D₁ i) (0, 0)) = a₁ j (endFlip e (0, 0)) :=
          (hJ₁ i 0 h0I).trans (hi 0 h0I).symm |> fun e' => by
            simpa only [endGerm_eq_comp_endFlip, comp_apply] using e'
        obtain ⟨hj, he⟩ := hp₁.2.2.2.2.1 _ _ _ (endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0I⟩) _
          (endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0I⟩) h1
      · exact hj
      · have h2 := congrArg Prod.fst he
        revert h2
        cases D₁ i <;> cases e <;> simp [endFlip]
  have hat₂ : ∀ j e t, t ∈ Icc (-1 : ℝ) 1 →
      endGerm (a₂ j) e (0, t) ∈ W₂.inCollar '' {p | p.1.1 0 = 0} →
      ∃ i, J₂ i = j ∧ D₂ i = e ∧
        endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t)) := by
    intro j e t ht hmem
    rcases hclass₂ j e with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd (hi t ht ▸ hmem) (hF₂ i t ht)
    · refine ⟨i, ?_, ?_, hi t ht⟩
      all_goals
        have h1 : a₂ (J₂ i) (endFlip (D₂ i) (0, 0)) = a₂ j (endFlip e (0, 0)) :=
          (hJ₂ i 0 h0I).trans (hi 0 h0I).symm |> fun e' => by
            simpa only [endGerm_eq_comp_endFlip, comp_apply] using e'
        obtain ⟨hj, he⟩ := hp₂.2.2.2.2.1 _ _ _ (endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0I⟩) _
          (endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0I⟩) h1
      · exact hj
      · have h2 := congrArg Prod.fst he
        revert h2
        cases D₂ i <;> cases e <;> simp [endFlip]
  -- a boundary point of a rectangle is read from its end
  have hend : ∀ {V : Type} (c : ℝ × ℝ → V) (β : Bool) (q : ℝ × ℝ),
      q.1 = (if β then 1 else 0) →
        c q = endGerm c β (0, seamSide β * q.2) := by
    intro V c β q hq
    cases β <;> simp only [endGerm, seamSide, Bool.false_eq_true, if_false, if_true] at hq ⊢ <;>
      congr 1 <;> exact Prod.ext (by simp [hq]) (by simp)
  have hsigned : ∀ (β : Bool) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      seamSide β * t ∈ Icc (-1 : ℝ) 1 := fun β t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_seamSide, one_mul]
    exact abs_le.2 ht
  have hb01 : ∀ {q : ℝ × ℝ}, (q.1 = 0 ∨ q.1 = 1) → ∃ β : Bool, q.1 = if β then 1 else 0 :=
    fun hq => hq.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  have hbd₁ : ∀ j, ∀ q ∈ bandRect, a₁ j q ∈ W₁.outCollar '' {p | p.1.1 0 = 0} →
      ∃ i β, J₁ i = j ∧ D₁ i = β ∧ q.1 = (if β then 1 else 0) ∧
        a₁ j q = W₁.outCollar (halfLineMk 0, η i (seamSide β * q.2)) := by
    intro j q hq hmem
    have hb : a₁ j q ∈ (𝓡∂ (m + 1)).boundary W₁.carrier := by
      rw [W₁.boundary_eq]
      exact Or.inr hmem
    rw [← regionBoundary_univ_eq_boundary] at hb
    obtain ⟨β, hβ⟩ := hb01 ((hp₁.2.2.2.2.2.2.1 j q hq).2.1 hb)
    rw [hend (a₁ j) β q hβ] at hmem ⊢
    obtain ⟨i, hi1, hi2, hi3⟩ := hat₁ j β _ (hsigned β _ hq.2) hmem
    exact ⟨i, β, hi1, hi2, hβ, hi3⟩
  have hbd₂ : ∀ j, ∀ q ∈ bandRect, a₂ j q ∈ W₂.inCollar '' {p | p.1.1 0 = 0} →
      ∃ i β, J₂ i = j ∧ D₂ i = β ∧ q.1 = (if β then 1 else 0) ∧
        a₂ j q = W₂.inCollar (halfLineMk 0, η i (-(seamSide β * q.2))) := by
    intro j q hq hmem
    have hb : a₂ j q ∈ (𝓡∂ (m + 1)).boundary W₂.carrier := by
      rw [W₂.boundary_eq]
      exact Or.inl hmem
    rw [← regionBoundary_univ_eq_boundary] at hb
    obtain ⟨β, hβ⟩ := hb01 ((hp₂.2.2.2.2.2.2.1 j q hq).2.1 hb)
    rw [hend (a₂ j) β q hβ] at hmem ⊢
    obtain ⟨i, hi1, hi2, hi3⟩ := hat₂ j β _ (hsigned β _ hq.2) hmem
    exact ⟨i, β, hi1, hi2, hβ, hi3⟩
  have hcross : ∀ j j', ∀ q ∈ bandRect, ∀ q' ∈ bandRect, j₁ (a₁ j q) = j₂ (a₂ j' q') →
      ∃ i β β', End (i, false) = (Sum.inl j, β) ∧ End (i, true) = (Sum.inr j', β') ∧
        q.1 = (if β then 1 else 0) ∧ q'.1 = (if β' then 1 else 0) := by
    intro j j' q hq q' hq' he
    obtain ⟨y, hy₁, hy₂⟩ := (h.eq_iff _ _).1 he
    obtain ⟨i, β, hi, hiβ, hqβ, hv⟩ := hbd₁ j q hq ⟨_, hz y, hy₁.symm⟩
    obtain ⟨i', β', hi', hiβ', hqβ', hv'⟩ := hbd₂ j' q' hq' ⟨_, hz y, hy₂.symm⟩
    have e₁ := (Prod.ext_iff.1 (W₁.injective_outCollar (hy₁.symm.trans hv))).2
    have e₂ := (Prod.ext_iff.1 (W₂.injective_inCollar (hy₂.symm.trans hv'))).2
    obtain rfl := (hηi i i' _ (hsigned β _ hq.2) _ (hneg _ (hsigned β' _ hq'.2))
      (e₁.symm.trans e₂)).1
    exact ⟨i, β, β', by rw [hEf, hi, hiβ], by rw [hEt, hi', hiβ'], hqβ, hqβ'⟩
  have hbdry₁ : ∀ j, ∀ q ∈ bandRect, (j₁ (a₁ j q) ∈ (𝓡∂ (m + 1)).boundary X.carrier ↔
      ∃ β : Bool, q.1 = (if β then 1 else 0) ∧ (Sum.inl j, β) ∉ range End) := by
    intro j q hq
    have hiff := (hp₁.2.2.2.2.2.2.1 j q hq).2
    rw [regionBoundary_univ_eq_boundary] at hiff
    rw [h.left_mem_boundary_iff, hiff]
    constructor
    · rintro ⟨hq01, hns⟩
      obtain ⟨β, hβ⟩ := hb01 hq01
      refine ⟨β, hβ, fun ⟨⟨i, x⟩, hx⟩ => hns ?_⟩
      cases x
      · rw [hEf, Prod.ext_iff] at hx
        obtain ⟨hx1, rfl⟩ := hx
        obtain rfl := Sum.inl_injective hx1
        rw [hend (a₁ _) (D₁ i) q hβ, hJ₁ i _ (hsigned _ _ hq.2)]
        exact ⟨_, hz _, rfl⟩
      · rw [hEt, Prod.ext_iff] at hx
        exact absurd hx.1 Sum.inr_ne_inl
    · rintro ⟨β, hβ, hn⟩
      refine ⟨by cases β <;> simp [hβ], fun hmem => hn ?_⟩
      obtain ⟨i, β', hi, hiβ, hβ', -⟩ := hbd₁ j q hq hmem
      obtain rfl : β' = β := by
        cases β <;> cases β' <;> first | rfl | (rw [hβ] at hβ'; norm_num at hβ')
      exact ⟨(i, false), by rw [hEf, hi, hiβ]⟩
  have hbdry₂ : ∀ j, ∀ q ∈ bandRect, (j₂ (a₂ j q) ∈ (𝓡∂ (m + 1)).boundary X.carrier ↔
      ∃ β : Bool, q.1 = (if β then 1 else 0) ∧ (Sum.inr j, β) ∉ range End) := by
    intro j q hq
    have hiff := (hp₂.2.2.2.2.2.2.1 j q hq).2
    rw [regionBoundary_univ_eq_boundary] at hiff
    rw [h.right_mem_boundary_iff, hiff]
    constructor
    · rintro ⟨hq01, hns⟩
      obtain ⟨β, hβ⟩ := hb01 hq01
      refine ⟨β, hβ, fun ⟨⟨i, x⟩, hx⟩ => hns ?_⟩
      cases x
      · rw [hEf, Prod.ext_iff] at hx
        exact absurd hx.1 Sum.inl_ne_inr
      · rw [hEt, Prod.ext_iff] at hx
        obtain ⟨hx1, rfl⟩ := hx
        obtain rfl := Sum.inr_injective hx1
        rw [hend (a₂ _) (D₂ i) q hβ, hJ₂ i _ (hsigned _ _ hq.2)]
        exact ⟨_, hz _, rfl⟩
    · rintro ⟨β, hβ, hn⟩
      refine ⟨by cases β <;> simp [hβ], fun hmem => hn ?_⟩
      obtain ⟨i, β', hi, hiβ, hβ', -⟩ := hbd₂ j q hq hmem
      obtain rfl : β' = β := by
        cases β <;> cases β' <;> first | rfl | (rw [hβ] at hβ'; norm_num at hβ')
      exact ⟨(i, true), by rw [hEt, hi, hiβ]⟩
  have hρ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hsys : IsSeamSystem (𝓡∂ (m + 1)) (𝓡 m) (bicollar W₁ W₂ j₁ j₂) η κ (min δ₁ δ₂) r End := by
    refine ⟨h.contMDiff_bicollar, hη, fun y y' hyy => ?_,
      fun i t ht t' ht' e => (hηi i i t ht t' ht' e).2, hρ,
      by linarith [min_le_left δ₁ δ₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bicollar_of_nonpos le_rfl, bicollar_of_nonpos le_rfl, neg_zero] at hyy
      exact (Prod.ext_iff.1 (W₁.injective_outCollar (h.injective_left hyy))).2
    · rintro ⟨i, x⟩ ⟨i', x'⟩ he
      cases x <;> cases x' <;>
        simp only [hEf, hEt, Prod.mk.injEq, reduceCtorEq, false_and, Sum.inl.injEq,
          Sum.inr.injEq] at he
      · obtain ⟨e1, e2⟩ := he
        have e3 := hJ₁ i 0 h0I
        rw [e1, e2, hJ₁ i' 0 h0I] at e3
        rw [(hηi i i' 0 h0I 0 h0I (Prod.ext_iff.1 (W₁.injective_outCollar e3.symm)).2).1]
      · obtain ⟨e1, e2⟩ := he
        have e3 := hJ₂ i 0 h0I
        rw [e1, e2, hJ₂ i' 0 h0I] at e3
        rw [(hηi' i i' 0 h0I 0 h0I (Prod.ext_iff.1 (W₂.injective_inCollar e3.symm)).2).1]
    · rintro (j | j) <;> rw [hr]
      · exact h.contMDiff_left.comp_contMDiffOn (hp₁.2.2.1 j)
      · exact h.contMDiff_right.comp_contMDiffOn (hp₂.2.2.1 j)
    · intro p q hq
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect q :=
        (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt
      rcases p with j | j <;> rw [hr]
      · change Injective (mfderivWithin _ _ (j₁ ∘ a₁ j) bandRect q)
        rw [mfderiv_comp_mfderivWithin (s := bandRect) q
          (h.contMDiff_left.mdifferentiableAt (by simp))
          ((hp₁.2.2.1 j q hq).mdifferentiableWithinAt (by simp)) hu]
        exact (h.injective_mfderiv_left _).comp (hp₁.2.2.2.1 j q hq)
      · change Injective (mfderivWithin _ _ (j₂ ∘ a₂ j) bandRect q)
        rw [mfderiv_comp_mfderivWithin (s := bandRect) q
          (h.contMDiff_right.mdifferentiableAt (by simp))
          ((hp₂.2.2.1 j q hq).mdifferentiableWithinAt (by simp)) hu]
        exact (h.injective_mfderiv_right _).comp (hp₂.2.2.2.1 j q hq)
    · rintro ⟨i, x⟩ s hs t ht
      have hκs : 0 ≤ κ * s := mul_nonneg hκ.le hs.1
      cases x
      · simp only [hEf, seamSide, Bool.false_eq_true, if_false, neg_neg, one_mul,
          neg_mul]
        rw [bicollar_of_nonpos (neg_nonpos.2 hκs), neg_neg]
        have e := hprod₁ (J₁ i) (D₁ i) i (hJ₁ i) s
          ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
        rw [productEnd] at e
        rw [← e, hr]
        cases D₁ i <;> rfl
      · simp only [hEt, seamSide, if_true, one_mul, neg_mul]
        rw [h.bicollar_of_nonneg hκs]
        have e := hprod₂ (J₂ i) (D₂ i) i (hJ₂ i) s
          ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ht
        rw [productEnd] at e
        rw [← e, hr]
        cases D₂ i <;> rfl
    · rintro (j | j) (j' | j') q hq q' hq' he <;>
        simp only [hr, Sum.elim_inl, Sum.elim_inr] at he
      · obtain ⟨rfl, rfl⟩ := hp₁.2.2.2.2.1 j j' q hq q' hq' (h.injective_left he)
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨i, β, β', e1, e2, e3, e4⟩ := hcross j j' q hq q' hq' he
        exact Or.inr ⟨i, false, β, β', e1, e2, e3, e4⟩
      · obtain ⟨i, β, β', e1, e2, e3, e4⟩ := hcross j' j q' hq' q hq he.symm
        exact Or.inr ⟨i, true, β', β, e2, e1, e4, e3⟩
      · obtain ⟨rfl, rfl⟩ := hp₂.2.2.2.2.1 j j' q hq q' hq' (h.injective_right he)
        exact Or.inl ⟨rfl, rfl⟩
    · rintro (j | j) q hq <;> rw [hr]
      · exact hbdry₁ j q hq
      · exact hbdry₂ j q hq
  -- the other ends
  have hgerm₁ : ∀ j e t, endGerm (r (Sum.inl j)) e (0, t) = j₁ (endGerm (a₁ j) e (0, t)) := by
    intro j e t
    cases e <;> simp [endGerm, hr]
  have hgerm₂ : ∀ j e t, endGerm (r (Sum.inr j)) e (0, t) = j₂ (endGerm (a₂ j) e (0, t)) := by
    intro j e t
    cases e <;> simp [endGerm, hr]
  obtain ⟨n, mm, c, a, hp, hset, hrun, hends⟩ := hsys.exists_relLinkParam
    (ξ := Fin.append (fun i t => j₁ (F₁ i t)) fun i t => j₂ (F₂ i t))
    (fun e he => by
      rcases e with ⟨j | j, β⟩
      · rcases hclass₁ j β with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨Fin.castAdd k₂ i, fun t ht => by rw [hgerm₁, hi t ht, Fin.append_left]⟩
        · obtain ⟨i', h1, h2, -⟩ := hat₁ j β 0 h0I (by rw [hi 0 h0I]; exact ⟨_, hz _, rfl⟩)
          exact absurd ⟨(i', false), by rw [hEf, h1, h2]⟩ he
      · rcases hclass₂ j β with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨Fin.natAdd k₁ i, fun t ht => by rw [hgerm₂, hi t ht, Fin.append_right]⟩
        · obtain ⟨i', h1, h2, -⟩ := hat₂ j β 0 h0I (by rw [hi 0 h0I]; exact ⟨_, hz _, rfl⟩)
          exact absurd ⟨(i', true), by rw [hEt, h1, h2]⟩ he)
    (fun i => by
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨j, e, hje⟩ := hp₁.exists_end_centre (Fin.castAdd l i)
        rw [Fin.append_left] at hje
        refine ⟨(Sum.inl j, e), fun ⟨⟨i', x⟩, hx⟩ => hF₁ i 0 h0I ?_,
          by rw [hgerm₁, hje, Fin.append_left]⟩
        cases x
        · rw [hEf, Prod.mk.injEq, Sum.inl.injEq] at hx
          rw [← hje, ← hx.1, ← hx.2, hJ₁ i' 0 h0I]
          exact ⟨_, hz _, rfl⟩
        · rw [hEt, Prod.mk.injEq] at hx
          exact absurd hx.1 Sum.inr_ne_inl
      | right i =>
        obtain ⟨j, e, hje⟩ := hp₂.exists_end_centre (Fin.castAdd l i)
        rw [Fin.append_left] at hje
        refine ⟨(Sum.inr j, e), fun ⟨⟨i', x⟩, hx⟩ => hF₂ i 0 h0I ?_,
          by rw [hgerm₂, hje, Fin.append_right]⟩
        cases x
        · rw [hEf, Prod.mk.injEq] at hx
          exact absurd hx.1 Sum.inl_ne_inr
        · rw [hEt, Prod.mk.injEq, Sum.inr.injEq] at hx
          rw [← hje, ← hx.1, ← hx.2, hJ₂ i' 0 h0I]
          exact ⟨_, hz _, rfl⟩)
  -- the closed bands
  have hint₁ : ∀ i s t, |t| ≤ 1 → b₁ i (s, t) ∉ (𝓡∂ (m + 1)).boundary W₁.carrier :=
    fun i s t ht => ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hp₁.1.2.2.2.2 i s t ht)
  have hint₂ : ∀ i s t, |t| ≤ 1 → b₂ i (s, t) ∉ (𝓡∂ (m + 1)).boundary W₂.carrier :=
    fun i s t ht => ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hp₂.1.2.2.2.2 i s t ht)
  have hb₁ : IsBandFamily (𝓡∂ (m + 1)) fun i q => j₁ (b₁ i q) :=
    hp₁.1.comp_of_injOn h.contMDiff_left h.injective_left.injOn
      (fun x _ => h.injective_mfderiv_left x) fun x ⟨i, s, t, ht, hx⟩ => by
        rw [(𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        exact hint₁ i s t ht (hx ▸ ((h.left_mem_boundary_iff x).1 hb).1)
  have hb₂ : IsBandFamily (𝓡∂ (m + 1)) fun i q => j₂ (b₂ i q) :=
    hp₂.1.comp_of_injOn h.contMDiff_right h.injective_right.injOn
      (fun x _ => h.injective_mfderiv_right x) fun x ⟨i, s, t, ht, hx⟩ => by
        rw [(𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        exact hint₂ i s t ht (hx ▸ ((h.right_mem_boundary_iff x).1 hb).1)
  have hmeet₁ : ∀ i s t w, |t| ≤ 1 → j₁ (b₁ i (s, t)) ≠ j₂ w := by
    intro i s t w ht he
    obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 he
    exact hint₁ i s t ht (W₁.boundary_eq ▸ Or.inr ⟨_, hz y, hy.symm⟩)
  have hmeet₂ : ∀ i s t w, |t| ≤ 1 → j₁ w ≠ j₂ (b₂ i (s, t)) := by
    intro i s t w ht he
    obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 he
    exact hint₂ i s t ht (W₂.boundary_eq ▸ Or.inl ⟨_, hz y, hy.symm⟩)
  have hd₁₂ : Disjoint (bandSet fun i q => j₁ (b₁ i q)) (bandSet fun i q => j₂ (b₂ i q)) :=
    disjoint_left.2 fun x ⟨i, s, t, ht, hx⟩ ⟨i', s', t', _, hx'⟩ =>
      hmeet₁ i s t (b₂ i' (s', t')) ht (hx.trans hx'.symm)
  have hrest : Disjoint (bandSet (Fin.append (fun i q => j₁ (b₁ i q)) fun i q => j₂ (b₂ i q)))
      (bandSet c ∪ arcSet a) := by
    rw [bandSet_append, hset, disjoint_left]
    rintro x (⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, ht, rfl⟩) hx <;>
      obtain ⟨p, q, hq, he⟩ := mem_iUnion.1 hx <;> rcases p with j | j <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] at he
    · exact hp₁.2.2.2.2.2.1 i j s t ht q hq (h.injective_left he).symm
    · exact hmeet₁ i s t _ ht he.symm
    · exact hmeet₂ i s t _ ht he
    · exact hp₂.2.2.2.2.2.1 i j s t ht q hq (h.injective_right he).symm
  have hbs := hp.isBandSystem
  have hfam := (hb₁.append hb₂ hd₁₂).append hbs.1 (hrest.mono_right subset_union_left)
  refine ⟨_, mm, _, a, IsBandSystem.isRelLinkParam_univ
    (b := Fin.append (Fin.append (fun i q => j₁ (b₁ i q)) fun i q => j₂ (b₂ i q)) c)
    ⟨hfam, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1, hbs.2.2.2.2.1, ?_⟩ hp.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2, ?_, ⟨fun x s hs => ?_, ?_⟩, fun j ζ => ?_⟩
  · rw [bandSet_append]
    refine Disjoint.union_left ?_ hbs.2.2.2.2.2
    rw [arcBandSet_eq_arcSet]
    exact hrest.mono_right subset_union_right
  · rw [bandSet_append, bandSet_append, union_assoc, hset, bandSet_comp,
      bandSet_comp, image_union, image_union, ← arcBandSet_eq_arcSet, ← arcBandSet_eq_arcSet, hr]
    simp only [arcBandSet, image_iUnion, iUnion_sum, Sum.elim_inl, Sum.elim_inr, image_image]
    ac_rfl
  · -- the closed bands run along themselves, the others along the rectangles and strips
    rcases x with i | j
    · induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          exact ⟨Sum.inl (Sum.inl (Sum.inl i)), s, 1, 1, one_ne_zero, abs_one,
            .of_forall fun q _ => ⟨mem_univ _, by simp⟩⟩
        | right i =>
          exact ⟨Sum.inl (Sum.inr (Sum.inl i)), s, 1, 1, one_ne_zero, abs_one,
            .of_forall fun q _ => ⟨mem_univ _, by simp⟩⟩
      | right i =>
        obtain ⟨y, σ, v, g, hv, hg, hev⟩ := hrun.1 (Sum.inl i) s hs
        refine ⟨Sum.map (Sum.elim (fun j => Sum.inl (Sum.inr j)) fun j => Sum.inr (Sum.inr j)) id y,
          σ, v, g, hv, hg, hev.mono fun q hq hdom => ?_⟩
        obtain ⟨h1, h2⟩ := hq hdom
        rcases y with (j | j) | j <;>
          exact ⟨h1, by simpa [hr, seamStrip] using h2⟩
    · obtain ⟨y, σ, v, g, hv, hg, hev⟩ := hrun.1 (Sum.inr j) s hs
      refine ⟨Sum.map (Sum.elim (fun j => Sum.inl (Sum.inr j)) fun j => Sum.inr (Sum.inr j)) id y,
        σ, v, g, hv, hg, hev.mono fun q hq hdom => ?_⟩
      obtain ⟨h1, h2⟩ := hq hdom
      rcases y with (j' | j') | j' <;>
        exact ⟨h1, by simpa [hr, seamStrip] using h2⟩
  · have hlift : ∀ y σ, σ ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1)
        (fun _ => Ioo (-min δ₁ δ₂) (min δ₁ δ₂)) y → ∃ x, ∃ s ∈ KRel.coreDom x,
          Sum.elim (Fin.append (Fin.append (fun i q => j₁ (b₁ i q)) fun i q => j₂ (b₂ i q)) c) a x
            (s, 0) = Sum.elim r (fun i => seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ) y (σ, 0) :=
      fun y σ hσ => by
        obtain ⟨x, s, hs, he⟩ := hrun.2 y σ hσ
        rcases x with i | j
        · exact ⟨Sum.inl (Fin.natAdd _ i), s, mem_univ _, by simpa using he⟩
        · exact ⟨Sum.inr j, s, hs, he⟩
    rintro (((i | j) | (i | j)) | i) σ hσ
    · exact ⟨Sum.inl (Fin.castAdd _ (Fin.castAdd _ i)), σ, mem_univ _, by simp⟩
    · simpa [hr] using hlift (Sum.inl (Sum.inl j)) σ hσ
    · exact ⟨Sum.inl (Fin.castAdd _ (Fin.natAdd _ i)), σ, mem_univ _, by simp⟩
    · simpa [hr] using hlift (Sum.inl (Sum.inr j)) σ hσ
    · exact hlift (Sum.inr i) σ hσ
  · -- an end runs through the rectangle of its free end
    obtain ⟨⟨p, e⟩, ν, he, hν, heq⟩ := hends j ζ
    refine ⟨ν, hν, ?_⟩
    rcases p with j' | j'
    · rcases hclass₁ j' e with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine Or.inl ⟨j', e, i, hi, fun s hs t ht => (heq s hs t ht).trans ?_⟩
        cases e <;> simp [endGerm, hr]
      · obtain ⟨i', h1, h2, -⟩ := hat₁ j' e 0 h0I (by rw [hi 0 h0I]; exact ⟨_, hz _, rfl⟩)
        exact absurd ⟨(i', false), by rw [hEf, h1, h2]⟩ he
    · rcases hclass₂ j' e with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine Or.inr ⟨j', e, i, hi, fun s hs t ht => (heq s hs t ht).trans ?_⟩
        cases e <;> simp [endGerm, hr]
      · obtain ⟨i', h1, h2, -⟩ := hat₂ j' e 0 h0I (by rw [hi 0 h0I]; exact ⟨_, hz _, rfl⟩)
        exact absurd ⟨(i', true), by rw [hEt, h1, h2]⟩ he


/-- **The union of two relative framed links along a gluing.**  If the links `L₁` of `W₁` and
`L₂` of `W₂` are products near the seam and end there at the intervals `η i`, the first along
their directions and the second against them, the union of their images in the gluing is a
relative framed link with the images of the other framed points. -/
theorem exists_relLink_union (h : IsGluing W₁ W₂ X j₁ j₂)
    (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 m) (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {F₁ : Fin k₁ → ℝ → W₁.carrier}
    (hF₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₁ i t ∉ W₁.outCollar '' {p | p.1.1 0 = 0})
    {L₁ : Set W₁.carrier}
    (h₁ : Directed.IsRelLink (𝓡∂ (m + 1)) univ
      (Fin.append F₁ fun i t => W₁.outCollar (halfLineMk 0, η i t)) L₁)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hL₁ : IsProductBelow W₁.outCollar η L₁ ε₁)
    {F₂ : Fin k₂ → ℝ → W₂.carrier}
    (hF₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₂ i t ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    {L₂ : Set W₂.carrier}
    (h₂ : Directed.IsRelLink (𝓡∂ (m + 1)) univ
      (Fin.append F₂ fun i t => W₂.inCollar (halfLineMk 0, η i (-t))) L₂)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hL₂ : IsProductBelow W₂.inCollar η L₂ ε₂) :
    Directed.IsRelLink (𝓡∂ (m + 1)) univ
      (Fin.append (fun i t => j₁ (F₁ i t)) fun i t => j₂ (F₂ i t)) (j₁ '' L₁ ∪ j₂ '' L₂) := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨n₁, m₁, b₁, a₀₁, hp₀₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, b₂, a₀₂, hp₀₂, rfl⟩ := h₂
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, 0 < κ := ⟨1, one_pos⟩
  -- products near the seam
  obtain ⟨a₁, δ₁, hδ₁, hδ₁4, hp₁, hs₁, hend₁, hprod₁⟩ :=
    hp₀₁.exists_productEnds W₁.isCollarMap_outCollar hη hηd hηi hε₁ hL₁ hκ
  have hη' : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) ∞ (fun t => η i (-t)) (Icc (-1) 1) := fun i =>
    (hη i).comp contDiff_neg.contMDiff.contMDiffOn fun t ht => hneg t ht
  have hηd' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 m) (fun t => η i (-t)) (Icc (-1) 1) t ≠ 0 := by
    intro i t ht hz
    have hn : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (Icc (-1) 1) t
        (-ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hasFDerivAt_id t).neg.hasFDerivWithinAt
    have hc := (((hη i (-t) (hneg t ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp t hn fun s hs => hneg s hs).mfderivWithin
      ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m),
        L = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 m) (η i) (Icc (-1) 1) (-t) := ⟨_, rfl⟩
    have h1 : L (-(1 : ℝ)) = 0 := by
      subst hL
      have e := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) => A 1) (hc.symm.trans hz)
      exact e
    refine hηd i (-t) (hneg t ht) ?_
    rw [map_neg, neg_eq_zero] at h1
    subst hL
    exact ContinuousLinearMap.ext_ring h1
  have hηi' : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i (-t) = η i' (-t') → i = i' ∧ t = t' := fun i i' t ht t' ht' he =>
    (hηi i i' _ (hneg t ht) _ (hneg t' ht') he).imp id fun e => neg_injective e
  have hL₂' : IsProductBelow W₂.inCollar (fun i t => η i (-t)) (bandSet b₂ ∪ arcSet a₀₂) ε₂ :=
    fun q hq => (hL₂ q hq).trans ⟨fun ⟨i, t, ht, he⟩ => ⟨i, -t, hneg t ht, by simpa using he⟩,
      fun ⟨i, t, ht, he⟩ => ⟨i, -t, hneg t ht, he⟩⟩
  obtain ⟨a₂, δ₂, hδ₂, hδ₂4, hp₂, hs₂, hend₂, hprod₂⟩ :=
    hp₀₂.exists_productEnds W₂.isCollarMap_inCollar hη' hηd' hηi' hε₂ hL₂' hκ
  have hprod₁' := fun j e i (he : ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t)) =>
    hprod₁ j e i fun t ht => (hend₁ j e t ht).symm.trans (he t ht)
  have hprod₂' := fun j e i (he : ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t))) =>
    hprod₂ j e i fun t ht => (hend₂ j e t ht).symm.trans (he t ht)
  obtain ⟨n, mm, c, a, hp, hset, -, -⟩ := h.exists_relLinkParam_union hη hηi hF₁ hF₂ hp₁ hp₂ hκ hδ₁
    hδ₁4 hprod₁' hδ₂ hprod₂'
  exact ⟨n, mm, c, a, hp, by rw [hset, hs₁, hs₂]⟩

end BordismB.IsGluing
