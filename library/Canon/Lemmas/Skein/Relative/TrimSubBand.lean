/-
Trimming a framed point of a relative skein module, in the language of sub-bands: the link with
a shoulder cut off is a sub-band of the link.
-/
import Canon.Lemmas.Skein.Relative.SubBandParam
import Canon.Lemmas.Skein.Relative.Trim

/-!
# Trimming a framed point, in sub-band form

`Skein.exists_linearEquiv_trim` identifies the relative skein module of framed points `ξ` with
that of the framed points with `ξ i` trimmed to its part below a parameter `t₃`, by cutting a
shoulder off the end of the band which ends on `ξ i`.  The band with its shoulder cut off is a
*sub-band* of the band, for the reparametrisation `Skein.cutSubBand` of the rectangles, and all
sub-bands of the links of a family are isotopic
(`Skein.IsSubBandParam.relBandIsotopic_of_isRelFamily`).  So the identification takes the class
of every parametrised link to the class of each of its sub-bands: this is
`Skein.subBandEquivalent_trim`.

## Main definitions

* `Skein.cutReparam t₃ ε e`: the reparametrisation of a rectangle, in its own coordinates, which
  cuts the shoulder of depth `ε` off its end `e`.
* `Skein.cutSubBand m j e t₃ ε`: this reparametrisation on the rectangle `j` and the identity on
  the others.

## Main results

* `Skein.IsRelLinkParam.isSubBandParam_cutSubBand`: cutting a shoulder is a sub-band
  reparametrisation onto the trimmed framed points.
* `Skein.subBandEquivalent_trim`: with end normal forms for both systems of framed points, the
  relative skein modules of `ξ` and of the trimmed points are sub-band equivalent.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-! ### The sub-band of a cut shoulder -/

/-- The reparametrisation of a rectangle, in its own coordinates, which cuts the shoulder of
depth `ε` above the parameter `t₃` off its end `e`. -/
def cutReparam (t₃ ε : ℝ) (e : Bool) (q : ℝ × ℝ) : ℝ :=
  if e then edgeMap (cutEdge t₃ ε (1 - q.1)) q.2 else -edgeMap (cutEdge t₃ ε q.1) (-q.2)

/-- The reparametrisation which cuts a shoulder is smooth. -/
theorem contDiff_cutReparam (t₃ ε : ℝ) (e : Bool) : ContDiff ℝ ∞ (cutReparam t₃ ε e) := by
  have hc := contDiff_cutEdge t₃ ε
  cases e
  · have h : cutReparam t₃ ε false =
        fun q : ℝ × ℝ => -(((cutEdge t₃ ε q.1 + 1) * -q.2 + (cutEdge t₃ ε q.1 - 1)) / 2) := by
      funext q
      rfl
    rw [h]
    fun_prop
  · have h : cutReparam t₃ ε true = fun q : ℝ × ℝ =>
        ((cutEdge t₃ ε (1 - q.1) + 1) * q.2 + (cutEdge t₃ ε (1 - q.1) - 1)) / 2 := by
      funext q
      rfl
    rw [h]
    fun_prop

/-- The reparametrisation which cuts a shoulder increases in the second variable. -/
theorem fderivWithin_cutReparam_pos {t₃ : ℝ} (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) (ε : ℝ) (e : Bool)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < fderivWithin ℝ (cutReparam t₃ ε e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1) := by
  obtain ⟨s, t⟩ := q
  have hd : DifferentiableWithinAt ℝ (cutReparam t₃ ε e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (s, t) :=
    ((contDiff_cutReparam t₃ ε e).differentiable (by simp)).differentiableAt.differentiableWithinAt
  have h1 := KRel.hasDerivWithinAt_snd_of_rect hq.1 hd
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t hq.2
  cases e
  · have h2 : HasDerivAt (fun t => cutReparam t₃ ε false (s, t)) ((cutEdge t₃ ε s + 1) / 2) t := by
      have h3 : (fun t => cutReparam t₃ ε false (s, t)) =
          fun t => ((cutEdge t₃ ε s + 1) * t - (cutEdge t₃ ε s - 1)) / 2 := by
        funext t
        change -edgeMap (cutEdge t₃ ε s) (-t) = _
        simp only [edgeMap]
        ring
      rw [h3]
      have h4 := ((((hasDerivAt_id t).const_mul (cutEdge t₃ ε s + 1)).sub_const
        (cutEdge t₃ ε s - 1)).div_const 2)
      simpa using h4
    rw [hu.eq_deriv _ h1 h2.hasDerivWithinAt]
    linarith [(cutEdge_mem ht₃1 ε s).1]
  · have h2 : HasDerivAt (fun t => cutReparam t₃ ε true (s, t))
        ((cutEdge t₃ ε (1 - s) + 1) / 2) t := by
      have h3 : (fun t => cutReparam t₃ ε true (s, t)) =
          fun t => ((cutEdge t₃ ε (1 - s) + 1) * t + (cutEdge t₃ ε (1 - s) - 1)) / 2 := by
        funext t
        change edgeMap (cutEdge t₃ ε (1 - s)) t = _
        simp only [edgeMap]
      rw [h3]
      have h4 := ((((hasDerivAt_id t).const_mul (cutEdge t₃ ε (1 - s) + 1)).add_const
        (cutEdge t₃ ε (1 - s) - 1)).div_const 2)
      simpa using h4
    rw [hu.eq_deriv _ h1 h2.hasDerivWithinAt]
    linarith [(cutEdge_mem ht₃1 ε (1 - s)).1]

/-- The reparametrisation which cuts a shoulder has its values in `[-1, 1]`. -/
theorem cutReparam_mem {t₃ : ℝ} (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) (ε : ℝ) (e : Bool) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : cutReparam t₃ ε e q ∈ Icc (-1 : ℝ) 1 := by
  have hh : ∀ s, -1 < cutEdge t₃ ε s := fun s => ht₃.trans_le (cutEdge_mem ht₃1 ε s).1
  have hh1 : ∀ s, cutEdge t₃ ε s ≤ 1 := fun s => (cutEdge_mem ht₃1 ε s).2
  cases e
  · have := edgeMap_mem_Icc (hh q.1) (t := -q.2) ⟨by linarith [hq.2], by linarith [hq.1]⟩
    change -edgeMap (cutEdge t₃ ε q.1) (-q.2) ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith [this.2, hh1 q.1], by linarith [this.1]⟩
  · have := edgeMap_mem_Icc (hh (1 - q.1)) hq
    change edgeMap (cutEdge t₃ ε (1 - q.1)) q.2 ∈ Icc (-1 : ℝ) 1
    exact ⟨this.1, this.2.trans (hh1 _)⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- A rectangle with its shoulder cut off is a sub-band of the rectangle. -/
theorem replaceEnd_cutEdge_apply (a : ℝ × ℝ → W) (e : Bool) {t₃ ε : ℝ} (hε : 0 < ε)
    (p : ℝ × ℝ) :
    replaceEnd a e ε (fun q => endGerm a e (q.1, edgeMap (cutEdge t₃ ε q.1) q.2)) p =
      a (p.1, cutReparam t₃ ε e p) := by
  cases e
  · by_cases h : p.1 ≤ ε
    · have h1 : replaceEnd a false ε
          (fun q => endGerm a false (q.1, edgeMap (cutEdge t₃ ε q.1) q.2)) p =
          endGerm a false (p.1, edgeMap (cutEdge t₃ ε p.1) (-p.2)) := if_pos h
      rw [h1, endGerm_false]
      rfl
    · have h1 : replaceEnd a false ε
          (fun q => endGerm a false (q.1, edgeMap (cutEdge t₃ ε q.1) q.2)) p = a p := if_neg h
      have h2 : cutReparam t₃ ε false p = p.2 := by
        change -edgeMap (cutEdge t₃ ε p.1) (-p.2) = p.2
        rw [cutEdge_of_ge hε (by linarith), edgeMap_one, neg_neg]
      rw [h1, h2]
  · by_cases h : 1 - p.1 ≤ ε
    · have h1 : replaceEnd a true ε
          (fun q => endGerm a true (q.1, edgeMap (cutEdge t₃ ε q.1) q.2)) p =
          endGerm a true (1 - p.1, edgeMap (cutEdge t₃ ε (1 - p.1)) p.2) := if_pos h
      rw [h1, endGerm_true, sub_sub_cancel]
      rfl
    · have h1 : replaceEnd a true ε
          (fun q => endGerm a true (q.1, edgeMap (cutEdge t₃ ε q.1) q.2)) p = a p := if_neg h
      have h2 : cutReparam t₃ ε true p = p.2 := by
        change edgeMap (cutEdge t₃ ε (1 - p.1)) p.2 = p.2
        rw [cutEdge_of_ge hε (by linarith), edgeMap_one]
      rw [h1, h2]

/-- The sub-band reparametrisation which cuts the shoulder off the end `e` of the rectangle
`j` and leaves the other rectangles as they are. -/
def cutSubBand (m : ℕ) (j : Fin m) (e : Bool) (t₃ ε : ℝ) : Fin m → ℝ × ℝ → ℝ :=
  Function.update (fun _ q => q.2) j (cutReparam t₃ ε e)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The rectangles with a shoulder cut off are the sub-bands of the rectangles. -/
theorem subRect_cutSubBand (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) {t₃ ε : ℝ}
    (hε : 0 < ε) : subRect a (cutSubBand m j e t₃ ε) = cutParam a j e ε (cutEdge t₃ ε) := by
  funext j' p
  by_cases hj : j' = j
  · subst hj
    simp only [subRect, cutSubBand, cutParam, Function.update_self]
    exact (replaceEnd_cutEdge_apply (a j') e hε p).symm
  · simp only [subRect, cutSubBand, cutParam, Function.update_of_ne hj]

/-- The framed point on which a given end of a rectangle lies is the end of no other rectangle
and is not the other end of this rectangle. -/
theorem IsRelLinkParam.eq_of_end_eq {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a) {i : Fin k} {j : Fin m}
    {e : Bool} (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) {j' : Fin m}
    {i₀ i₁ : Fin k} (hends : ∀ t ∈ Icc (-1 : ℝ) 1, a j' (0, t) = ξ i₀ (-t) ∧ a j' (1, t) = ξ i₁ t) :
    (i₀ = i → j' = j ∧ e = false) ∧ (i₁ = i → j' = j ∧ e = true) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have ho : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  constructor
  · rintro rfl
    have h1 : endGerm (a j) e (0, 0) = a j' (0, 0) := by
      rw [hje 0 h0, (hends 0 h0).1, neg_zero]
    obtain ⟨hj, hq⟩ := hp.eq_of_endGerm_eq hz hz h1
    refine ⟨hj.symm, ?_⟩
    cases e
    · rfl
    · have : (1 : ℝ) - 0 = 0 := congrArg Prod.fst hq
      norm_num at this
  · rintro rfl
    have h1 : endGerm (a j) e (0, 0) = a j' (1, 0) := by
      rw [hje 0 h0, (hends 0 h0).2]
    obtain ⟨hj, hq⟩ := hp.eq_of_endGerm_eq hz ho h1
    refine ⟨hj.symm, ?_⟩
    cases e
    · have : (0 : ℝ) = 1 := congrArg Prod.fst hq
      norm_num at this
    · rfl

/-- Cutting the shoulder off the end on the framed point `ξ i` is a sub-band reparametrisation
onto the framed points with `ξ i` trimmed to its part below `t₃`. -/
theorem IsRelLinkParam.isSubBandParam_cutSubBand {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a) (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) {t₃ ε : ℝ} (ht₃ : -1 < t₃)
    (ht₃1 : t₃ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsSubBandParam ξ (trimPoints ξ i t₃) a (cutSubBand m j e t₃ ε) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc0 : cutEdge t₃ ε 0 = t₃ := cutEdge_of_le hε (by positivity)
  have hc1 : cutEdge t₃ ε 1 = 1 := cutEdge_of_ge hε (by linarith)
  refine ⟨fun j' => ?_, fun j' q hq => ?_, fun j' q hq => ?_, fun j' i₀ i₁ hends t ht => ?_⟩
  · by_cases hj : j' = j
    · subst hj
      rw [cutSubBand, Function.update_self]
      exact (contDiff_cutReparam t₃ ε e).contDiffOn
    · rw [cutSubBand, Function.update_of_ne hj]
      exact contDiff_snd.contDiffOn
  · by_cases hj : j' = j
    · subst hj
      rw [cutSubBand, Function.update_self]
      exact fderivWithin_cutReparam_pos ht₃ ht₃1 ε e hq
    · rw [cutSubBand, Function.update_of_ne hj]
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq
      have h1 : fderivWithin ℝ (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q =
          ContinuousLinearMap.snd ℝ ℝ ℝ := fderivWithin_snd hu
      rw [h1]
      simp
  · by_cases hj : j' = j
    · subst hj
      rw [cutSubBand, Function.update_self]
      exact cutReparam_mem ht₃ ht₃1 ε e hq.2
    · rw [cutSubBand, Function.update_of_ne hj]
      exact hq.2
  · obtain ⟨hi₀, hi₁⟩ := hp.eq_of_end_eq hje hends
    by_cases hj : j' = j
    · subst hj
      rw [cutSubBand, Function.update_self]
      cases e
      · have hi : i₀ = i := by
          have h1 := hje 0 h0
          rw [endGerm_false, neg_zero, (hends 0 h0).1, neg_zero] at h1
          exact (hξ.2.2.1 i₀ i 0 h0 0 h0 h1).1
        have hi' : i₁ ≠ i := fun h => by simpa using (hi₁ h).2
        subst hi
        constructor
        · change trimPoints ξ i₀ t₃ i₀ (-t) = ξ i₀ (-(-edgeMap (cutEdge t₃ ε 0) (-t)))
          rw [hc0, neg_neg, trimPoints_self]
        · change trimPoints ξ i₀ t₃ i₁ t = ξ i₁ (-edgeMap (cutEdge t₃ ε 1) (-t))
          rw [hc1, edgeMap_one, neg_neg, trimPoints_of_ne ξ hi']
      · have hi : i₁ = i := by
          have h1 := hje 0 h0
          rw [endGerm_true, sub_zero, (hends 0 h0).2] at h1
          exact (hξ.2.2.1 i₁ i 0 h0 0 h0 h1).1
        have hi' : i₀ ≠ i := fun h => by simpa using (hi₀ h).2
        subst hi
        constructor
        · change trimPoints ξ i₁ t₃ i₀ (-t) = ξ i₀ (-edgeMap (cutEdge t₃ ε (1 - 0)) t)
          rw [sub_zero, hc1, edgeMap_one, trimPoints_of_ne ξ hi']
        · change trimPoints ξ i₁ t₃ i₁ t = ξ i₁ (edgeMap (cutEdge t₃ ε (1 - 1)) t)
          rw [sub_self, hc0, trimPoints_self]
    · rw [cutSubBand, Function.update_of_ne hj]
      have hi : i₀ ≠ i := fun h => hj (hi₀ h).1
      have hi' : i₁ ≠ i := fun h => hj (hi₁ h).1
      exact ⟨by rw [trimPoints_of_ne ξ hi], by rw [trimPoints_of_ne ξ hi']⟩

/-- **Trimming a framed point, in sub-band form**: with the end normal forms of
`exists_linearEquiv_trim`, the relative skein modules of the framed points `ξ` and of the framed
points with `ξ i` trimmed to its part below `t₃` are identified by a linear equivalence which
takes the class of every parametrised link to the class of each of its sub-bands. -/
theorem subBandEquivalent_trim (o : Manifold.Orientation I W) {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) (i : Fin k) {c c₁ t₃ : ℝ} (hc : -1 ≤ c) (hcc : c < c₁)
    (hct : c₁ < t₃) (ht₃ : t₃ < 1) {κ : ℝ × ℝ → W}
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (R : Type*) [CommRing R] (A : Rˣ)
    (hEN : HasEndNormalForm o ξ i κ c₁ R A
      (Directed.RelSkeinModule o univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) R A))
    (hEN' : HasEndNormalForm o (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) i
      (fun q => κ (q.1, edgeMap t₃ q.2)) ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) R A
      (Directed.RelSkeinModule o univ ξ R A)) :
    SubBandEquivalent I o ξ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) R A := by
  obtain ⟨f, hf⟩ :=
    exists_linearEquiv_trim o hξ i hc hcc hct ht₃ hκs hκi hκinj hκb hκ0 R A hEN hEN'
  have ht₃' : -1 < t₃ := by linarith
  have hc₁' : -1 < c₁ := by linarith
  refine ⟨f, fun n m b a ν hp hν => ?_⟩
  obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
  obtain ⟨ε, a', hε, hfam, h0, hends, hcol⟩ := hEN.exists_family hp hje
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp1 : IsRelLinkParam I univ ξ b (a' 1) := hfam.2.2 1 h1
  have hε' : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hε'1 : min ε (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hje1 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' 1 j) e (0, t) = ξ i t := fun t ht => by
    have he := hends 1 h1 j
    have hje' := hje t ht
    cases e
    · rw [endGerm_false] at hje' ⊢
      rw [(he (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, hje']
    · rw [endGerm_true, sub_zero] at hje' ⊢
      rw [(he t ht).2, hje']
  have hcol1 : IsCollaredAt ξ i κ c₁ (min ε (1 / 2)) (a' 1) j e :=
    ⟨hje1, hcol.mono le_rfl le_rfl (min_le_left _ _)⟩
  have hmk : Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) =
      Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet (a' 1)) := by
    have h : Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet (a' 0))
        (bandSet b ∪ arcSet (a' 1)) :=
      hfam.relBandIsotopic
    rw [arcSet_congr h0] at h
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A h
  have hcut : cutSet κ t₃ (min ε (1 / 2)) (bandSet b ∪ arcSet (a' 1)) =
      bandSet b ∪ arcSet (subRect (a' 1) (cutSubBand m j e t₃ (min ε (1 / 2)))) := by
    rw [subRect_cutSubBand _ _ _ hε', hcol1.bandSet_union_arcSet_cutParam_cutEdge hp1 hε' hε'1
      le_rfl hc₁' hct.le ht₃.le hε' le_rfl]
  rw [hmk, hf _ hε' hε'1 _ ⟨n, m, b, a' 1, j, e, hp1, rfl, hcol1⟩, hcut]
  have hν0 : IsSubBandParam ξ (trimPoints ξ i t₃) (a' 0) ν :=
    ⟨hν.contDiffOn, hν.deriv_pos, hν.mem, fun j' i₀ i₁ hj' => hν.ends j' i₀ i₁ fun t ht => by
      rw [← h0 j' (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩, ← h0 j' (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩]
      exact hj' t ht⟩
  have hν1 := hp1.isSubBandParam_cutSubBand hξ hje1 (t₃ := t₃) ht₃' ht₃.le hε' hε'1.le
  have key := IsSubBandParam.relBandIsotopic_of_isRelFamily hfam hξ hν0 hν1
  have h0' : arcSet (subRect (a' 0) ν) = arcSet (subRect a ν) :=
    arcSet_congr fun j' q hq => h0 j' (q.1, ν j' q) ⟨hq.1, hν.mem j' q hq⟩
  rw [h0'] at key
  exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A key).symm

end Skein
