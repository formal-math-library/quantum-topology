/-
Trimming a framed point of a relative skein module: cutting a shoulder off the end of a band and
adding a wing to it.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.EndNormalForm
import Canon.Lemmas.Skein.Relative.Reedge
import Canon.Lemmas.Skein.Relative.Rails.SubArc
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.Skein.SqrtSign

/-!
# Trimming a framed point

Let `ξ` be a system of framed points on the boundary of a manifold with corners `W`, and let the
framed point `ξ i` be trimmed to its part below a parameter `t₃ < 1`
(`Skein.trimPoints ξ i t₃`).  A relative framed link for `ξ` whose band ends on `ξ i` gives a
relative framed link for the trimmed points when a *shoulder* is cut off the end of the band,
and a link for the trimmed points gives one for `ξ` when a *wing* is added to the end of its
band.  Both operations are defined for links which are *collared* near the piece `[c₁, 1]` of
the framed point: there the band is a fixed collar `κ` of the framed point, the shoulder and the
wing are pieces of this collar, and both operations are changes of the edge of one embedded
surface (`Skein.IsEndExtension`).

The main result, `Skein.exists_linearEquiv_trim`, is that the two operations induce mutually
inverse linear maps between the relative skein modules of `ξ` and of the trimmed points, as soon
as the links for both systems have an end normal form (`Skein.HasEndNormalForm`) for the collar.

## Main definitions

* `Skein.cutEdge t₃ ε`, `Skein.wingEdge t₃ ε`: the edges of a shoulder and of a wing of depth `ε`.
* `Skein.cutSet κ t₃ ε L`, `Skein.wingSet κ t₃ ε L`: the link `L` with a shoulder cut off, with
  a wing added.
* `Skein.cutClass`, `Skein.wingClass`: their classes in the relative skein modules, as functions
  of the set `L`.
* `Skein.IsWingedAt`, `Skein.IsWingedLink`: a parametrised link for the trimmed points whose
  end, continued by the collar, is an extension of the end.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Edges -/

/-- A smooth cut-off in the depth: `1` up to the depth `ε / 4`, `0` from the depth `ε / 2` on. -/
def trimCutoff (ε s : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * s / ε)

/-- The cut-off is smooth. -/
theorem contDiff_trimCutoff (ε : ℝ) : ContDiff ℝ ∞ (trimCutoff ε) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

/-- The cut-off is nonnegative. -/
theorem trimCutoff_nonneg (ε s : ℝ) : 0 ≤ trimCutoff ε s :=
  Real.smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem trimCutoff_le_one (ε s : ℝ) : trimCutoff ε s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off is `1` up to the depth `ε / 4`. -/
theorem trimCutoff_of_le {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 4) : trimCutoff ε s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 4 * s / ε ≤ 1 := by
    rw [div_le_one hε]
    linarith
  linarith

/-- The cut-off vanishes from the depth `ε / 2` on. -/
theorem trimCutoff_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 ≤ s) : trimCutoff ε s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 4 * s / ε := by
    rw [le_div_iff₀ hε]
    linarith
  linarith

/-- The edge of a cut shoulder: `t₃` up to the depth `ε / 4`, `1` from the depth `ε / 2` on. -/
def cutEdge (t₃ ε s : ℝ) : ℝ :=
  1 - (1 - t₃) * trimCutoff ε s

/-- The edge of a wing: `1` up to the depth `ε / 4`, `t₃` from the depth `ε / 2` on. -/
def wingEdge (t₃ ε s : ℝ) : ℝ :=
  t₃ + (1 - t₃) * trimCutoff ε s

/-- The edge of a shoulder is smooth. -/
theorem contDiff_cutEdge (t₃ ε : ℝ) : ContDiff ℝ ∞ (cutEdge t₃ ε) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_trimCutoff ε))

/-- The edge of a wing is smooth. -/
theorem contDiff_wingEdge (t₃ ε : ℝ) : ContDiff ℝ ∞ (wingEdge t₃ ε) :=
  contDiff_const.add (contDiff_const.mul (contDiff_trimCutoff ε))

/-- The edge of a shoulder lies between `t₃` and `1`. -/
theorem cutEdge_mem {t₃ : ℝ} (ht₃ : t₃ ≤ 1) (ε s : ℝ) : cutEdge t₃ ε s ∈ Icc t₃ 1 := by
  have h0 := trimCutoff_nonneg ε s
  have h1 := trimCutoff_le_one ε s
  have h2 : 0 ≤ 1 - t₃ := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left h1 h2
    simp only [cutEdge]
    linarith
  · have := mul_nonneg h2 h0
    simp only [cutEdge]
    linarith

/-- The edge of a wing lies between `t₃` and `1`. -/
theorem wingEdge_mem {t₃ : ℝ} (ht₃ : t₃ ≤ 1) (ε s : ℝ) : wingEdge t₃ ε s ∈ Icc t₃ 1 := by
  have h0 := trimCutoff_nonneg ε s
  have h1 := trimCutoff_le_one ε s
  have h2 : 0 ≤ 1 - t₃ := by linarith
  constructor
  · have := mul_nonneg h2 h0
    simp only [wingEdge]
    linarith
  · have := mul_le_mul_of_nonneg_left h1 h2
    simp only [wingEdge]
    linarith

/-- The edge of a shoulder is `t₃` up to the depth `ε / 4`. -/
theorem cutEdge_of_le {t₃ ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 4) : cutEdge t₃ ε s = t₃ := by
  simp only [cutEdge, trimCutoff_of_le hε hs]
  ring

/-- The edge of a shoulder is `1` from the depth `ε / 2` on. -/
theorem cutEdge_of_ge {t₃ ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 ≤ s) : cutEdge t₃ ε s = 1 := by
  simp only [cutEdge, trimCutoff_of_ge hε hs]
  ring

/-- The edge of a wing is `1` up to the depth `ε / 4`. -/
theorem wingEdge_of_le {t₃ ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 4) : wingEdge t₃ ε s = 1 := by
  simp only [wingEdge, trimCutoff_of_le hε hs]
  ring

/-- The edge of a wing is `t₃` from the depth `ε / 2` on. -/
theorem wingEdge_of_ge {t₃ ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 ≤ s) : wingEdge t₃ ε s = t₃ := by
  simp only [wingEdge, trimCutoff_of_ge hε hs]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-! ### Two edges with the same framed point -/

/-- **Two edges on one extension.**  Two edges which agree with the edge of the extension from
some depth on and have the same value at depth `0` give relative framed links, for the same
framed points, which are joined by an isotopy of bands: the edges are joined by their convex
combinations. -/
theorem IsEndExtension.relBandIsotopic_of_edge_eq {ξ ξ' : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {ε : ℝ}
    {α : ℝ × ℝ → W} {h₀ : ℝ → ℝ} (hα : IsEndExtension I b a j e ε α h₀)
    (hξ : IsFramedPoints I univ ξ) (hp : IsRelLinkParam I univ ξ b a) {i : Fin k}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {h h' : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h')
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1)
    (hhm' : ∀ s ∈ Icc (0 : ℝ) ε, h' s ∈ Ioc (-1 : ℝ) 1)
    {η : ℝ} (hη : η < ε) (hhη : ∀ s ∈ Icc η ε, h s = h₀ s) (hhη' : ∀ s ∈ Icc η ε, h' s = h₀ s)
    (h0 : h 0 = h' 0) (hξi : ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = α (0, edgeMap (h 0) t))
    (hξ' : ∀ i', i' ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i' t = ξ i' t) :
    Directed.RelBandIsotopic I univ ξ'
      (bandSet b ∪ arcSet (Function.update a j
        (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2))))
      (bandSet b ∪ arcSet (Function.update a j
        (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h' q.1) q.2)))) := by
  have hαs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => α q.2)
      (Icc 0 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)) :=
    hα.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have hcomb : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * h q.2 + q.1 * h' q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hh.comp contDiff_snd)).add
      (contDiff_fst.mul (hh'.comp contDiff_snd))
  have key := IsEndExtension.relBandIsotopic_replaceEnd (ξ' := ξ') hξ hp.isRelFamily_const
    (j := j) (e := e) (i := i) (fun _ _ => hje) (α := fun _ => α) hαs (fun _ _ => hα)
    (h := fun u s => (1 - u) * h s + u * h' s) hcomb
    (fun u hu s hs => by
      have h1 := hhm s hs
      have h2 := hhm' s hs
      have e1 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith [h1.1] : (0 : ℝ) ≤ h s + 1)
      have e2 := mul_nonneg hu.1 (by linarith [h2.1] : (0 : ℝ) ≤ h' s + 1)
      have e3 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith [h1.2] : (0 : ℝ) ≤ 1 - h s)
      have e4 := mul_nonneg hu.1 (by linarith [h2.2] : (0 : ℝ) ≤ 1 - h' s)
      refine ⟨?_, by nlinarith⟩
      rcases hu.1.eq_or_lt with hu0 | hu0
      · rw [← hu0]
        linarith [h1.1]
      · have := mul_pos hu0 (by linarith [h2.1] : (0 : ℝ) < h' s + 1)
        nlinarith)
    hη (fun u _ s hs => by rw [hhη s hs, hhη' s hs]; ring)
    (fun u _ t ht => by
      have : (1 - u) * h 0 + u * h' 0 = h 0 := by rw [← h0]; ring
      rw [this]
      exact hξi t ht)
    hξ'
  simpa using key

/-! ### The edge map -/

/-- The edge map with an edge above `-1` is increasing. -/
theorem edgeMap_le_edgeMap {h : ℝ} (hh : -1 < h) {t t' : ℝ} :
    edgeMap h t ≤ edgeMap h t' ↔ t ≤ t' := by
  simp only [edgeMap]
  constructor
  · intro H
    have : (h + 1) * t ≤ (h + 1) * t' := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  · intro H
    have := mul_le_mul_of_nonneg_left H (by linarith : (0 : ℝ) ≤ h + 1)
    linarith

/-! ### Reading a replaced end -/

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Beyond the depth `ε` a rectangle with a replaced end is the old rectangle. -/
theorem replaceEnd_of_lt (a g : ℝ × ℝ → W) (e : Bool) {ε : ℝ} {p : ℝ × ℝ}
    (hp : ε < (endFlip e p).1) : replaceEnd a e ε g p = a p := by
  rw [replaceEnd, if_neg (not_le.2 hp)]

/-- The framed points `ξ` with the arc `ξ i` trimmed to its part below the parameter `t₃`. -/
abbrev trimPoints (ξ : Fin k → ℝ → W) (i : Fin k) (t₃ : ℝ) : Fin k → ℝ → W :=
  Function.update ξ i fun t => ξ i (edgeMap t₃ t)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The trimmed framed point. -/
theorem trimPoints_self (ξ : Fin k → ℝ → W) (i : Fin k) (t₃ t : ℝ) :
    trimPoints ξ i t₃ i t = ξ i (edgeMap t₃ t) :=
  congrFun (Function.update_self i _ ξ) t

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The other framed points are not changed by trimming. -/
theorem trimPoints_of_ne (ξ : Fin k → ℝ → W) {i i' : Fin k} (h : i' ≠ i) (t₃ t : ℝ) :
    trimPoints ξ i t₃ i' t = ξ i' t :=
  congrFun (Function.update_of_ne h _ ξ) t

/-! ### Balls and collars -/

omit [IsManifold I ∞ W] in
/-- A compact set of interior points of the manifold misses the collar to a small depth. -/
theorem exists_disjoint_collar_image {κ : ℝ × ℝ → W} {c : ℝ}
    (hκ : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (hκb : ∀ t ∈ Icc c 1, κ (0, t) ∈ I.boundary W) {K : Set W} (hK : IsCompact K)
    (hKb : Disjoint K (I.boundary W)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Disjoint (κ '' (Icc (0 : ℝ) ε ×ˢ Icc c 1)) K := by
  have hAc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∩ κ ⁻¹' K) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hκ.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hK.isClosed)
      inter_subset_left
  rcases ((Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∩ κ ⁻¹' K).eq_empty_or_nonempty with hA | hA
  · refine ⟨1, one_pos, le_rfl, disjoint_left.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩ hqK
    exact (hA ▸ (⟨hq, hqK⟩ : q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∩ κ ⁻¹' K) : q ∈ (∅ : Set (ℝ × ℝ)))
  · obtain ⟨q₀, hq₀, hmin⟩ := hAc.exists_isMinOn hA continuous_fst.continuousOn
    have hpos : 0 < q₀.1 := by
      refine lt_of_le_of_ne hq₀.1.1.1 fun h0 => ?_
      have : κ q₀ ∈ I.boundary W := by
        have := hκb q₀.2 hq₀.1.2
        rwa [h0, Prod.mk.eta] at this
      exact disjoint_left.1 hKb hq₀.2 this
    refine ⟨min (q₀.1 / 2) 1, lt_min (half_pos hpos) one_pos, min_le_right _ _,
      disjoint_left.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩ hqK
    have hqA : q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∩ κ ⁻¹' K :=
      ⟨⟨⟨hq.1.1, hq.1.2.trans (min_le_right _ _)⟩, hq.2⟩, hqK⟩
    have h1 : q₀.1 ≤ q.1 := hmin hqA
    have h2 : q.1 ≤ q₀.1 / 2 := hq.1.2.trans (min_le_left _ _)
    linarith

omit [T2Space W] in
/-- The image of the standard ball under an oriented coordinate ball misses the boundary. -/
theorem IsOrientedBall.disjoint_image_boundary {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ) :
    Disjoint (φ '' standardBall) (I.boundary W) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hb
  refine hφ.notMem_regionBoundary (N := univ) (by simp) hp ?_
  simp [regionBoundary, hb]

/-- A piece of the standard crossing which is cut across a band of a parametrised relative
framed link keeps a positive depth from the ends of the rectangles. -/
theorem exists_depth_of_crossStrip {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a) {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ q ∈ standardBall)
    (hs : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ a' : Fin m → ℝ × ℝ → W,
      (∀ j s, δ₀ ≤ s → s ≤ 1 - δ₀ → ∀ t, a' j (s, t) = a j (s, t)) →
      IsCrossStrip b φ σ ∨ IsArcCrossStrip a' φ σ := by
  rcases hs with hs | hs
  · exact ⟨1, one_pos, fun _ _ => Or.inl hs⟩
  · obtain ⟨δ₀, hδ₀, H⟩ := hs.exists_depth hp fun t ht =>
      hφ.notMem_regionBoundary (N := univ) (by simp)
        (hσ _ ⟨ht, ⟨neg_one_lt_zero.le, zero_le_one⟩⟩)
    exact ⟨δ₀, hδ₀, fun a' ha' => Or.inr (H δ₀ le_rfl a' ha')⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Replacing an end to a depth below `δ` does not change the rectangles between the depths
`δ` and `1 - δ`. -/
theorem update_replaceEnd_apply (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool)
    (g : ℝ × ℝ → W) {ε δ : ℝ} (hεδ : ε < δ) (j' : Fin m) {s : ℝ} (hs : δ ≤ s)
    (hs' : s ≤ 1 - δ) (t : ℝ) :
    Function.update a j (replaceEnd (a j) e ε g) j' (s, t) = a j' (s, t) := by
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self]
    refine replaceEnd_of_lt _ _ _ ?_
    cases e
    · exact hεδ.trans_le hs
    · change ε < 1 - s
      linarith
  · rw [Function.update_of_ne hj]

/-! ### Cutting a shoulder -/

section Cut

variable {ξ : Fin k → ℝ → W} {i : Fin k} {κ : ℝ × ℝ → W} {c₁ t₃ ε₀ ε : ℝ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {h : ℝ → ℝ}

/-- The rectangles of a collared parametrisation with the end on `ξ i` cut back to the edge
`h`. -/
def cutParam (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) (ε : ℝ) (h : ℝ → ℝ) :
    Fin m → ℝ × ℝ → W :=
  Function.update a j (replaceEnd (a j) e ε fun q => endGerm (a j) e (q.1, edgeMap (h q.1) q.2))

/-- Cutting a shoulder gives a parametrised relative framed link for the trimmed framed
points. -/
theorem IsCollaredAt.isRelLinkParam_cutParam (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e)
    (hξ : IsFramedPoints I univ ξ) (hp : IsRelLinkParam I univ ξ b a) (ht₃ : -1 < t₃)
    (hε : 0 < ε) (hε1 : ε < 1) (hh : ContDiff ℝ ∞ h)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Icc t₃ 1) {η : ℝ} (hη : η < ε)
    (hhη : ∀ s ∈ Icc η ε, h s = 1) (hh0 : h 0 = t₃) :
    IsRelLinkParam I univ (trimPoints ξ i t₃) b (cutParam a j e ε h) := by
  have hα := hp.isEndExtension_endGerm j e hε hε1
  refine hα.isRelLinkParam_replaceEnd hξ hp hc.1 hh
    (fun s hs => ⟨ht₃.trans_le (hhm s hs).1, (hhm s hs).2⟩) hη hhη (fun t ht => ?_)
    fun i' hi' t _ => ?_
  · rw [hh0, hc.1 _ ⟨(edgeMap_mem_Icc ht₃ ht).1, (edgeMap_mem_Icc ht₃ ht).2.trans (hh0 ▸ (hhm 0
      ⟨le_rfl, hε.le⟩).2)⟩]
    exact congrFun (Function.update_self i _ ξ) t
  · exact congrFun (Function.update_of_ne hi' _ ξ) t

/-- The set swept out after cutting a shoulder: the link without the part of the collar above
the edge. -/
theorem IsCollaredAt.bandSet_union_arcSet_cutParam (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e)
    (hp : IsRelLinkParam I univ ξ b a) (hε : 0 < ε) (hε1 : ε < 1) (hεε₀ : ε ≤ ε₀)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Icc c₁ 1) (hc₁ : -1 < c₁) :
    bandSet b ∪ arcSet (cutParam a j e ε h) =
      (bandSet b ∪ arcSet a) \ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ h q.1 < q.2} := by
  have hα := hp.isEndExtension_endGerm j e hε hε1
  have key := hα.bandSet_union_arcSet_replaceEnd hp (h := h)
    (fun s hs => ⟨hc₁.trans_le (hhm s hs).1, (hhm s hs).2⟩)
  have himg : endGerm (a j) e '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ h q.1 < q.2} =
      κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ h q.1 < q.2} := by
    refine image_congr fun q hq => ?_
    exact hc.2 q.1 ⟨hq.1.1.1, hq.1.1.2.trans hεε₀⟩ q.2
      ⟨(hhm q.1 hq.1.1).1.trans hq.2.le, hq.1.2.2⟩
  rw [cutParam, key, himg, union_eq_left]
  rintro _ ⟨q, hq, rfl⟩
  have hqr : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hq.1.1.1, hq.1.1.2.trans hε1.le⟩, hq.1.2⟩
  refine ⟨Or.inr ?_, ?_⟩
  · have hf := endFlip_mem (e := e) hqr
    rw [endGerm_eq_comp_endFlip]
    exact ⟨j, (endFlip e q).1, (endFlip e q).2, hf.1.1, hf.1.2, abs_le.2 hf.2, rfl⟩
  · rw [← himg]
    rintro ⟨q', hq', heq⟩
    have := hα.injOn hq'.1 hq.1 heq
    rw [this] at hq'
    exact absurd hq'.2 (not_lt.2 hq.2)

omit [TopologicalSpace W] [T2Space W] in
/-- After cutting a shoulder with an edge which is `t₃` up to the depth `ε₂`, the rectangle is
collared for the trimmed framed point, to the depth `ε₂`. -/
theorem IsCollaredAt.isCollaredAt_cutParam (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e) (ht₃ : -1 < t₃)
    (ht₃1 : t₃ ≤ 1) (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) {ε₂ : ℝ} (hε₂ : ε₂ ≤ ε)
    (hh : ∀ s ∈ Icc (0 : ℝ) ε₂, h s = t₃) (hh0 : h 0 = t₃) :
    IsCollaredAt (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₂ (cutParam a j e ε h) j e := by
  have hj : cutParam a j e ε h j =
      replaceEnd (a j) e ε fun q => endGerm (a j) e (q.1, edgeMap (h q.1) q.2) :=
    Function.update_self j _ a
  refine ⟨fun t ht => ?_, fun s hs t ht => ?_⟩
  · rw [hj, endGerm_replaceEnd_of_le (a j) e _ (q := (0, t)) hε.le]
    change endGerm (a j) e (0, edgeMap (h 0) t) = _
    rw [hh0, hc.1 _ ⟨(edgeMap_mem_Icc ht₃ ht).1, (edgeMap_mem_Icc ht₃ ht).2.trans ht₃1⟩]
    exact (congrFun (Function.update_self i (fun t => ξ i (edgeMap t₃ t)) ξ) t).symm
  · rw [hj, endGerm_replaceEnd_of_le (a j) e _ (q := (s, t)) (hs.2.trans hε₂)]
    change endGerm (a j) e (s, edgeMap (h s) t) = κ (s, edgeMap t₃ t)
    rw [hh s hs]
    refine hc.2 s ⟨hs.1, hs.2.trans (hε₂.trans hεε₀)⟩ _ ⟨?_, ?_⟩
    · have := (edgeMap_le_edgeMap ht₃).2 ht.1
      rwa [edgeMap_div ht₃] at this
    · have := (edgeMap_le_edgeMap ht₃).2 ht.2
      rw [edgeMap_apply_one] at this
      exact this.trans ht₃1

/-- The link `L` without the shoulder of depth `ε` of the collar `κ` above the parameter
`t₃`. -/
def cutSet (κ : ℝ × ℝ → W) (t₃ ε : ℝ) (L : Set W) : Set W :=
  L \ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε q.1 < q.2}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The part of a rectangle above the edge of a shoulder of a smaller depth lies within that
depth. -/
theorem setOf_cutEdge_lt {ε ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε) (t₃ : ℝ) :
    {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε' q.1 < q.2} =
      {q | q ∈ Icc (0 : ℝ) ε' ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε' q.1 < q.2} := by
  ext q
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
    by_contra hcon
    rw [cutEdge_of_ge hε' (by linarith : ε' / 2 ≤ q.1)] at h4
    exact absurd h3.2 (not_le.2 h4)
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h2.trans hεε'⟩, h3⟩, h4⟩

/-- The set swept out by the rectangles cut back to the edge of depth `ε'`, in an extension of
depth `ε ≥ ε'`. -/
theorem IsCollaredAt.bandSet_union_arcSet_cutParam_cutEdge (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e)
    (hp : IsRelLinkParam I univ ξ b a) (hε : 0 < ε) (hε1 : ε < 1) (hεε₀ : ε ≤ ε₀)
    (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) {ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε) :
    bandSet b ∪ arcSet (cutParam a j e ε (cutEdge t₃ ε')) =
      cutSet κ t₃ ε' (bandSet b ∪ arcSet a) := by
  rw [hc.bandSet_union_arcSet_cutParam hp hε hε1 hεε₀
    (fun s _ => ⟨hct.trans (cutEdge_mem ht₃1 ε' s).1, (cutEdge_mem ht₃1 ε' s).2⟩) hc₁,
    setOf_cutEdge_lt hε' hεε', cutSet]

/-- Shoulders of two depths give isotopic links. -/
theorem IsCollaredAt.relBandIsotopic_cutSet (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e)
    (hξ : IsFramedPoints I univ ξ) (hp : IsRelLinkParam I univ ξ b a) (hε : 0 < ε)
    (hε1 : ε < 1) (hεε₀ : ε ≤ ε₀) (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1)
    {ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε) :
    Directed.RelBandIsotopic I univ (trimPoints ξ i t₃) (cutSet κ t₃ ε (bandSet b ∪ arcSet a))
      (cutSet κ t₃ ε' (bandSet b ∪ arcSet a)) := by
  have ht₃ : -1 < t₃ := hc₁.trans_le hct
  have hα := hp.isEndExtension_endGerm j e hε hε1
  have hmem : ∀ ε'' : ℝ, ∀ s ∈ Icc (0 : ℝ) ε, cutEdge t₃ ε'' s ∈ Ioc (-1 : ℝ) 1 :=
    fun ε'' s _ => ⟨ht₃.trans_le (cutEdge_mem ht₃1 ε'' s).1, (cutEdge_mem ht₃1 ε'' s).2⟩
  have h0 : ∀ {ε'' : ℝ}, 0 < ε'' → cutEdge t₃ ε'' 0 = t₃ :=
    fun hε'' => cutEdge_of_le hε'' (by positivity)
  have key := hα.relBandIsotopic_of_edge_eq (ξ' := trimPoints ξ i t₃) hξ hp hc.1
    (contDiff_cutEdge t₃ ε) (contDiff_cutEdge t₃ ε') (hmem ε) (hmem ε') (half_lt_self hε)
    (fun s hs => cutEdge_of_ge hε hs.1) (fun s hs => cutEdge_of_ge hε' (by linarith [hs.1]))
    ((h0 hε).trans (h0 hε').symm)
    (fun t ht => by
      rw [h0 hε, hc.1 _ ⟨(edgeMap_mem_Icc ht₃ ht).1, (edgeMap_mem_Icc ht₃ ht).2.trans ht₃1⟩]
      exact congrFun (Function.update_self i _ ξ) t)
    fun i' hi' t _ => congrFun (Function.update_of_ne hi' _ ξ) t
  have e1 := hc.bandSet_union_arcSet_cutParam_cutEdge hp hε hε1 hεε₀ hc₁ hct ht₃1 hε le_rfl
  have e2 := hc.bandSet_union_arcSet_cutParam_cutEdge hp hε hε1 hεε₀ hc₁ hct ht₃1 hε' hεε'
  rw [cutParam] at e1 e2
  rwa [e1, e2] at key

variable (I) in
open Classical in
/-- The class, in the relative skein module of the trimmed framed points, of a collared link
with its shoulder cut off; `0` for subsets which are not collared links. -/
def cutClass (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W)
    (c₁ t₃ : ℝ) (R : Type*) [CommRing R] (A : Rˣ) (L : Set W) :
    Directed.RelSkeinModule o univ (trimPoints ξ i t₃) R A :=
  if h : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsCollaredLink I ξ i κ c₁ ε L then
    Directed.RelSkeinModule.mk o univ (trimPoints ξ i t₃) R A (cutSet κ t₃ h.choose L)
  else 0

/-- The class of the cut link does not depend on the depth of the shoulder. -/
theorem cutClass_eq (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) (R : Type*) [CommRing R] (A : Rˣ)
    {L : Set W} (hε : 0 < ε) (hε1 : ε < 1) (hL : IsCollaredLink I ξ i κ c₁ ε L) :
    cutClass I o ξ i κ c₁ t₃ R A L =
      Directed.RelSkeinModule.mk o univ (trimPoints ξ i t₃) R A (cutSet κ t₃ ε L) := by
  have hex : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsCollaredLink I ξ i κ c₁ ε L := ⟨ε, hε, hε1, hL⟩
  rw [cutClass, dif_pos hex]
  obtain ⟨hε', hε1', hL'⟩ := hex.choose_spec
  have hm : 0 < min ε hex.choose := lt_min hε hε'
  have key : ∀ {ε'' : ℝ}, 0 < ε'' → ε'' < 1 → IsCollaredLink I ξ i κ c₁ ε'' L →
      min ε hex.choose ≤ ε'' →
      Directed.RelSkeinModule.mk o univ (trimPoints ξ i t₃) R A (cutSet κ t₃ ε'' L) =
        Directed.RelSkeinModule.mk o univ (trimPoints ξ i t₃) R A
          (cutSet κ t₃ (min ε hex.choose) L) := by
    rintro ε'' h1 h2 ⟨n, m, b, a, j, e, hp, rfl, hc⟩ h3
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A
      (hc.relBandIsotopic_cutSet hξ hp h1 h2 le_rfl hc₁ hct ht₃1 hm h3)
  rw [key hε' hε1' hL' (min_le_right _ _), key hε hε1 hL (min_le_left _ _)]

/-- The class of the cut link is constant along families of collared links. -/
theorem cutClass_eq_of_isRelFamily (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) (R : Type*) [CommRing R] (A : Rˣ)
    (hε₀ : 0 < ε₀) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollaredAt ξ i κ c₁ ε₀ (a u) j e) :
    cutClass I o ξ i κ c₁ t₃ R A (bandSet (b 0) ∪ arcSet (a 0)) =
      cutClass I o ξ i κ c₁ t₃ R A (bandSet (b 1) ∪ arcSet (a 1)) := by
  have ht₃ : -1 < t₃ := hc₁.trans_le hct
  have hε : 0 < min ε₀ (1 / 2) := lt_min hε₀ one_half_pos
  have hε1 : min ε₀ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεε₀ : min ε₀ (1 / 2) ≤ ε₀ := min_le_left _ _
  set ε := min ε₀ (1 / 2) with hεdef
  have h0 : cutEdge t₃ ε 0 = t₃ := cutEdge_of_le hε (by positivity)
  have h01 : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by
    rintro u (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hαs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => endGerm (a q.1 j) e q.2)
      (Icc 0 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun q : ℝ × ℝ × ℝ => ((q.1, endFlip e q.2) : ℝ × ℝ × ℝ) :=
      (contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)).contMDiff
    have h2 := (hba.2.1 j).comp h1.contMDiffOn
      (s := Icc 0 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)) fun q hq =>
        ⟨mem_univ _, endFlip_mem ⟨⟨hq.2.1.1, hq.2.1.2.trans hε1.le⟩, hq.2.2⟩⟩
    refine h2.congr fun q _ => ?_
    rw [endGerm_eq_comp_endFlip]
    rfl
  have key := IsEndExtension.relBandIsotopic_replaceEnd (ξ' := trimPoints ξ i t₃) hξ hba
    (j := j) (e := e) (i := i) (fun u hu => (hcol u hu).1) (α := fun u => endGerm (a u j) e) hαs
    (h₀ := fun _ => 1) (fun u hu => (hba.2.2 u hu).isEndExtension_endGerm j e hε hε1)
    (h := fun _ => cutEdge t₃ ε) ((contDiff_cutEdge t₃ ε).comp contDiff_snd)
    (fun u _ s _ => ⟨ht₃.trans_le (cutEdge_mem ht₃1 ε s).1, (cutEdge_mem ht₃1 ε s).2⟩)
    (half_lt_self hε) (fun u _ s hs => cutEdge_of_ge hε hs.1)
    (fun u hu t ht => by
      rw [h0, (hcol u hu).1 _ ⟨(edgeMap_mem_Icc ht₃ ht).1, (edgeMap_mem_Icc ht₃ ht).2.trans ht₃1⟩]
      exact congrFun (Function.update_self i _ ξ) t)
    fun i' hi' t _ => congrFun (Function.update_of_ne hi' _ ξ) t
  have hset : ∀ u : ℝ, u = 0 ∨ u = 1 →
      bandSet (b u) ∪ arcSet (Function.update (a u) j (replaceEnd (a u j) e ε
        fun q => endGerm (a u j) e (q.1, edgeMap (cutEdge t₃ ε q.1) q.2))) =
      cutSet κ t₃ ε (bandSet (b u) ∪ arcSet (a u)) := fun u hu =>
    (hcol u (h01 u hu)).bandSet_union_arcSet_cutParam_cutEdge (hba.2.2 u (h01 u hu)) hε hε1
      hεε₀ hc₁ hct ht₃1 hε le_rfl
  rw [hset 0 (Or.inl rfl), hset 1 (Or.inr rfl)] at key
  have hcl : ∀ u : ℝ, u = 0 ∨ u = 1 →
      IsCollaredLink I ξ i κ c₁ ε (bandSet (b u) ∪ arcSet (a u)) := fun u hu =>
    ⟨n, m, b u, a u, j, e, hba.2.2 u (h01 u hu), rfl, (hcol u (h01 u hu)).mono hεε₀⟩
  rw [cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (hcl 0 (Or.inl rfl)),
    cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (hcl 1 (Or.inr rfl))]
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A key

/-- A collared link with its shoulder cut off is a relative framed link for the trimmed framed
points. -/
theorem IsCollaredLink.isRelLink_cutSet {L : Set W} (hL : IsCollaredLink I ξ i κ c₁ ε L)
    (hξ : IsFramedPoints I univ ξ) (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) (hε : 0 < ε)
    (hε1 : ε < 1) : Directed.IsRelLink I univ (trimPoints ξ i t₃) (cutSet κ t₃ ε L) := by
  obtain ⟨n, m, b, a, j, e, hp, rfl, hc⟩ := hL
  have ht₃ : -1 < t₃ := hc₁.trans_le hct
  refine ⟨n, m, b, cutParam a j e ε (cutEdge t₃ ε), hc.isRelLinkParam_cutParam hξ hp ht₃ hε hε1
    (contDiff_cutEdge t₃ ε) (fun s _ => cutEdge_mem ht₃1 ε s) (half_lt_self hε)
    (fun s hs => cutEdge_of_ge hε hs.1) (cutEdge_of_le hε (by positivity)), ?_⟩
  exact (hc.bandSet_union_arcSet_cutParam_cutEdge hp hε hε1 le_rfl hc₁ hct ht₃1 hε le_rfl).symm

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The shoulder lies in the collar over the piece `[c₁, 1]`. -/
theorem image_cutEdge_subset (κ : ℝ × ℝ → W) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) {ε' : ℝ}
    (hεε' : ε ≤ ε') :
    κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε q.1 < q.2} ⊆
      κ '' (Icc (0 : ℝ) ε' ×ˢ Icc c₁ 1) :=
  image_mono fun q hq => ⟨⟨hq.1.1.1, hq.1.1.2.trans hεε'⟩,
    (hct.trans (cutEdge_mem ht₃1 ε q.1).1).trans hq.2.le, hq.1.2.2⟩

/-- The classes of the cut links satisfy the Kauffman bracket skein relation. -/
theorem cutClass_triple (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1)
    (hκ : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c₁ 1))
    (hκb : ∀ t ∈ Icc c₁ 1, κ (0, t) ∈ I.boundary W) (R : Type*) [CommRing R] (A : Rˣ)
    (hε₀ : 0 < ε₀) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hp : IsRelLinkParam I univ ξ b a) (hc : IsCollaredAt ξ i κ c₁ ε₀ a j e)
    (hs1 : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hs2 : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) {L0 Li : Set W}
    (h0 : IsCollaredLink I ξ i κ c₁ ε₀ L0) (hi : IsCollaredLink I ξ i κ c₁ ε₀ Li)
    (e1 : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (e2 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (e3 : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (e4 : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (e5 : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    cutClass I o ξ i κ c₁ t₃ R A (bandSet b ∪ arcSet a) =
      (A : R) • cutClass I o ξ i κ c₁ t₃ R A L0 +
        ((A⁻¹ : Rˣ) : R) • cutClass I o ξ i κ c₁ t₃ R A Li := by
  have ht₃ : -1 < t₃ := hc₁.trans_le hct
  obtain ⟨εb, hεb, -, hdisj⟩ := exists_disjoint_collar_image hκ hκb
    (isCompact_standardBall.image hφ.1.continuous) hφ.disjoint_image_boundary
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_depth_of_crossStrip hp hφ
    (fun q hq => overStrip_mem_standardBall hq) hs1
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_depth_of_crossStrip hp hφ
    (fun q hq => underStrip_mem_standardBall hq) hs2
  set ε := min (min ε₀ (1 / 2)) (min εb (min δ₁ δ₂ / 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ one_half_pos) (lt_min hεb (half_pos (lt_min hδ₁ hδ₂)))
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hεb' : ε ≤ εb := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε < min δ₁ δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hδ₁ hδ₂))
  have hX : Disjoint (κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε q.1 < q.2})
      (φ '' standardBall) := hdisj.mono_left (image_cutEdge_subset κ hct ht₃1 hεb')
  have hcap : ∀ L : Set W, cutSet κ t₃ ε L ∩ φ '' standardBall = L ∩ φ '' standardBall := by
    intro L
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, fun hxX => disjoint_left.1 hX hxX hx.2⟩,
      hx.2⟩⟩
  have hdiff : ∀ L L' : Set W, L \ φ '' standardBall = L' \ φ '' standardBall →
      cutSet κ t₃ ε L \ φ '' standardBall = cutSet κ t₃ ε L' \ φ '' standardBall := by
    intro L L' h
    rw [cutSet, cutSet, sdiff_sdiff_comm, h, sdiff_sdiff_comm]
  have hset := hc.bandSet_union_arcSet_cutParam_cutEdge hp hε hε1 hεε₀ hc₁ hct ht₃1 hε le_rfl
  have hpar := hc.isRelLinkParam_cutParam hξ hp ht₃ hε hε1 (contDiff_cutEdge t₃ ε)
    (fun s _ => cutEdge_mem ht₃1 ε s) (half_lt_self hε) (fun s hs => cutEdge_of_ge hε hs.1)
    (cutEdge_of_le hε (by positivity))
  have hagree : ∀ δ : ℝ, ε < δ → ∀ j' s, δ ≤ s → s ≤ 1 - δ → ∀ t,
      cutParam a j e ε (cutEdge t₃ ε) j' (s, t) = a j' (s, t) :=
    fun δ hδ j' s hs hs' t => update_replaceEnd_apply a j e _ hδ j' hs hs' t
  have htri : Directed.IsRelSkeinTriple o univ (trimPoints ξ i t₃)
      (cutSet κ t₃ ε (bandSet b ∪ arcSet a)) (cutSet κ t₃ ε L0) (cutSet κ t₃ ε Li) :=
    ⟨(h0.mono hεε₀).isRelLink_cutSet hξ hc₁ hct ht₃1 hε hε1,
      (hi.mono hεε₀).isRelLink_cutSet hξ hc₁ hct ht₃1 hε hε1, φ, hφ, by simp,
      ⟨n, m, b, cutParam a j e ε (cutEdge t₃ ε), hpar, hset.symm,
        H₁ _ (hagree δ₁ (hεδ.trans_le (min_le_left _ _))),
        H₂ _ (hagree δ₂ (hεδ.trans_le (min_le_right _ _)))⟩,
      (hcap _).trans e1, (hcap _).trans e2, (hcap _).trans e3, hdiff _ _ e4, hdiff _ _ e5⟩
  rw [cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1
      ⟨n, m, b, a, j, e, hp, rfl, hc.mono hεε₀⟩,
    cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (h0.mono hεε₀),
    cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (hi.mono hεε₀)]
  exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ _ R A htri

/-- The classes of the cut links satisfy the relation removing a trivial component. -/
theorem cutClass_union (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc₁ : -1 < c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1)
    (hκ : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c₁ 1))
    (hκb : ∀ t ∈ Icc c₁ 1, κ (0, t) ∈ I.boundary W) (R : Type*) [CommRing R] (A : Rˣ)
    (hε₀ : 0 < ε₀) {L L' : Set W} (hu : Directed.IsRelTrivialUnion o univ ξ L L')
    (hL : IsCollaredLink I ξ i κ c₁ ε₀ L) (hL' : IsCollaredLink I ξ i κ c₁ ε₀ L') :
    cutClass I o ξ i κ c₁ t₃ R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        cutClass I o ξ i κ c₁ t₃ R A L) := by
  obtain ⟨-, -, φ, hφ, -, hdL, rfl⟩ := hu
  obtain ⟨εb, hεb, -, hdisj⟩ := exists_disjoint_collar_image hκ hκb
    (isCompact_standardBall.image hφ.1.continuous) hφ.disjoint_image_boundary
  set ε := min (min ε₀ (1 / 2)) εb with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ one_half_pos) hεb
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hX : Disjoint (κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε q.1 < q.2})
      (φ '' standardBall) := hdisj.mono_left (image_cutEdge_subset κ hct ht₃1 (min_le_right _ _))
  have hunion : cutSet κ t₃ ε (L ∪ φ '' standardAnnulus) =
      cutSet κ t₃ ε L ∪ φ '' standardAnnulus := by
    rw [cutSet, cutSet, union_sdiff_distrib,
      (hX.symm.mono_left (image_mono standardAnnulus_subset_standardBall)).sdiff_eq_left]
  have htu : Directed.IsRelTrivialUnion o univ (trimPoints ξ i t₃) (cutSet κ t₃ ε L)
      (cutSet κ t₃ ε (L ∪ φ '' standardAnnulus)) :=
    ⟨(hL.mono hεε₀).isRelLink_cutSet hξ hc₁ hct ht₃1 hε hε1,
      (hL'.mono hεε₀).isRelLink_cutSet hξ hc₁ hct ht₃1 hε hε1, φ, hφ, by simp,
      hdL.mono_right sdiff_subset, hunion⟩
  rw [cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (hL.mono hεε₀),
    cutClass_eq o hξ hc₁ hct ht₃1 R A hε hε1 (hL'.mono hεε₀)]
  exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o univ _ R A htu

end Cut

/-! ### Adding a wing -/

/-- Trimming a framed point gives framed points. -/
theorem IsFramedPoints.trimPoints {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k)
    {t₃ : ℝ} (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) : IsFramedPoints I univ (trimPoints ξ i t₃) := by
  have hφ : IsSubArcParam (edgeMap t₃) :=
    (IsSubArcParam.affine (c := (t₃ + 1) / 2) (d := (t₃ - 1) / 2) (by linarith) (by linarith)
      (by linarith)).congr fun t _ => by
        simp only [edgeMap]
        ring
  exact hξ.update_comp_univ i hφ

section Wing

variable {ξ : Fin k → ℝ → W} {i : Fin k} {κ : ℝ × ℝ → W} {c c₁ c' t₃ ε₀ ε : ℝ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {h : ℝ → ℝ}

variable (I) in
/-- The parametrised relative framed link `(b, a)` for the trimmed framed points is *winged* at
the end `(j, e)` to the depth `ε`: the end `e` of the rectangle `a j` is the trimmed framed
point, the rectangle is the collar `κ` to the depth `ε` where the parameter of `ξ i` is at least
`c₁`, and its continuation by the collar beyond the edge `t₃` is an extension of the end. -/
structure IsWingedAt (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W) (c₁ c' t₃ ε : ℝ)
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) : Prop where
  /-- The maps parametrise a relative framed link for the trimmed framed points. -/
  param : IsRelLinkParam I univ (trimPoints ξ i t₃) b a
  /-- The end of the rectangle is the trimmed framed point. -/
  end_eq : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i (edgeMap t₃ t)
  /-- The rectangle is the collar where the parameter of the framed point is at least `c₁`. -/
  collar : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1, c₁ ≤ edgeMap t₃ t →
    endGerm (a j) e (s, t) = κ (s, edgeMap t₃ t)
  /-- The continuation of the end by the collar is an extension of the end. -/
  extension : IsEndExtension I b a j e ε (wingEnd (a j) e κ t₃ c') fun _ => t₃

/-- A parametrisation which is winged to some depth is winged to every smaller depth. -/
theorem IsWingedAt.mono (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e) {ε' : ℝ} (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) : IsWingedAt I ξ i κ c₁ c' t₃ ε' b a j e :=
  ⟨hw.param, hw.end_eq, fun s hs => hw.collar s ⟨hs.1, hs.2.trans hεε'⟩,
    hw.extension.mono hε' hεε'⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Beyond the parameter `c'` the wing end is the collar. -/
theorem wingEnd_of_le (a : ℝ × ℝ → W) (e : Bool) (κ : ℝ × ℝ → W) (t₃ : ℝ) {c' : ℝ} {q : ℝ × ℝ}
    (hq : c' ≤ q.2) : wingEnd a e κ t₃ c' q = κ q := by
  rw [wingEnd, if_neg (not_lt.2 hq)]

/-- The wing end starts on the framed point `ξ i`. -/
theorem IsWingedAt.wingEnd_zero (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃)
    {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) : wingEnd (a j) e κ t₃ c' (0, τ) = ξ i τ := by
  rcases lt_or_ge τ c' with hlt | hge
  · have h1 : wingEnd (a j) e κ t₃ c' (0, τ) =
        endGerm (a j) e (0, (2 * τ - (t₃ - 1)) / (t₃ + 1)) := by
      rw [wingEnd, if_pos hlt]
    rw [h1, hw.end_eq _ (div_mem_Icc_of_mem_Icc ht₃ ⟨hτ.1, hlt.le.trans hct⟩), edgeMap_div ht₃]
  · rw [wingEnd_of_le _ _ _ _ hge]
    exact hκ0 τ ⟨hcc'.trans hge, hτ.2⟩

/-- The rectangles of a winged parametrisation with the wing added below the edge `h`. -/
def wingParam (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) (κ : ℝ × ℝ → W) (t₃ c' ε : ℝ)
    (h : ℝ → ℝ) : Fin m → ℝ × ℝ → W :=
  Function.update a j
    (replaceEnd (a j) e ε fun q => wingEnd (a j) e κ t₃ c' (q.1, edgeMap (h q.1) q.2))

/-- Adding a wing gives a parametrised relative framed link for the framed points `ξ`. -/
theorem IsWingedAt.isRelLinkParam_wingParam (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e)
    (hξt : IsFramedPoints I univ (trimPoints ξ i t₃)) (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃) (hh : ContDiff ℝ ∞ h)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Icc t₃ 1) {η : ℝ} (hη : η < ε)
    (hhη : ∀ s ∈ Icc η ε, h s = t₃) (hh0 : h 0 = 1) :
    IsRelLinkParam I univ ξ b (wingParam a j e κ t₃ c' ε h) := by
  refine hw.extension.isRelLinkParam_replaceEnd hξt hw.param
    (fun t ht => (hw.end_eq t ht).trans (trimPoints_self ξ i t₃ t).symm) hh
    (fun s hs => ⟨ht₃.trans_le (hhm s hs).1, (hhm s hs).2⟩) hη hhη (fun t ht => ?_)
    fun i' hi' t _ => (trimPoints_of_ne ξ hi' t₃ t).symm
  rw [hh0, edgeMap_one, hw.wingEnd_zero hκ0 hcc' hct ht₃ ht]

/-- The set swept out after adding a wing: the link together with the part of the collar
between the parameter `t₃` and the edge. -/
theorem IsWingedAt.bandSet_union_arcSet_wingParam (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e)
    (hct : c' ≤ t₃) (ht₃ : -1 < t₃) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Icc t₃ 1) :
    bandSet b ∪ arcSet (wingParam a j e κ t₃ c' ε h) =
      (bandSet b ∪ arcSet a) ∪
        κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ h q.1} := by
  have key := hw.extension.bandSet_union_arcSet_replaceEnd hw.param (h := h)
    (fun s hs => ⟨ht₃.trans_le (hhm s hs).1, (hhm s hs).2⟩)
  have hε1 := hw.extension.lt_one
  rw [wingParam, key]
  ext x
  constructor
  · rintro (⟨hx, -⟩ | ⟨⟨s, τ⟩, ⟨hq, hqh⟩, rfl⟩)
    · exact Or.inl hx
    · rcases le_or_gt τ t₃ with hq3 | hq3
      · have hd := div_mem_Icc_of_mem_Icc ht₃ ⟨hq.2.1, hq3⟩
        have hg := hw.extension.germ s hq.1 _ hd
        rw [edgeMap_div ht₃] at hg
        rw [hg]
        exact Or.inl (Or.inr (endGerm_mem_arcSet a j e ⟨⟨hq.1.1, hq.1.2.trans hε1.le⟩, hd⟩))
      · exact Or.inr ⟨(s, τ), ⟨hq, hq3, hqh⟩, (wingEnd_of_le _ _ _ _ (hct.trans hq3.le)).symm⟩
  · rintro (hx | ⟨⟨s, τ⟩, ⟨hq, hq3, hqh⟩, rfl⟩)
    · refine Or.inl ⟨hx, ?_⟩
      rintro ⟨⟨s, τ⟩, ⟨hq, hqh⟩, rfl⟩
      exact hw.extension.free s hq.1 τ ⟨(hhm s hq.1).1.trans_lt hqh, hq.2.2⟩ hx
    · exact Or.inr ⟨(s, τ), ⟨hq, hqh⟩, wingEnd_of_le _ _ _ _ (hct.trans hq3.le)⟩

/-- After adding a wing with an edge which is `1` up to the depth `ε₂`, the rectangle is
collared for the framed point `ξ i`, to the depth `ε₂`. -/
theorem IsWingedAt.isCollaredAt_wingParam (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃)
    (hc₁ : -1 ≤ c₁) {ε₂ : ℝ} (hε₂ : ε₂ ≤ ε) (hh : ∀ s ∈ Icc (0 : ℝ) ε₂, h s = 1)
    (hh0 : h 0 = 1) : IsCollaredAt ξ i κ c₁ ε₂ (wingParam a j e κ t₃ c' ε h) j e := by
  have hε := hw.extension.pos
  have hj : wingParam a j e κ t₃ c' ε h j =
      replaceEnd (a j) e ε fun q => wingEnd (a j) e κ t₃ c' (q.1, edgeMap (h q.1) q.2) :=
    Function.update_self j _ a
  refine ⟨fun t ht => ?_, fun s hs t ht => ?_⟩
  · rw [hj, endGerm_replaceEnd_of_le (a j) e _ (q := (0, t)) hε.le]
    change wingEnd (a j) e κ t₃ c' (0, edgeMap (h 0) t) = _
    rw [hh0, edgeMap_one, hw.wingEnd_zero hκ0 hcc' hct ht₃ ht]
  · rw [hj, endGerm_replaceEnd_of_le (a j) e _ (q := (s, t)) (hs.2.trans hε₂)]
    change wingEnd (a j) e κ t₃ c' (s, edgeMap (h s) t) = κ (s, t)
    rw [hh s hs, edgeMap_one]
    exact wingEnd_eq_collar hc₁ hct hw.collar ⟨hs.1, hs.2.trans hε₂⟩ ht.1

/-- The link `L` for the trimmed framed points with the wing of depth `ε` of the collar `κ`
added above the parameter `t₃`. -/
def wingSet (κ : ℝ × ℝ → W) (t₃ ε : ℝ) (L : Set W) : Set W :=
  L ∪ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε q.1}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The part of a rectangle between `t₃` and the edge of a wing of a smaller depth lies within
that depth. -/
theorem setOf_le_wingEdge {ε ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε) (t₃ : ℝ) :
    {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε' q.1} =
      {q | q ∈ Icc (0 : ℝ) ε' ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε' q.1} := by
  ext q
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4, h5⟩
    by_contra hcon
    rw [wingEdge_of_ge hε' (by linarith : ε' / 2 ≤ q.1)] at h5
    exact absurd h5 (not_le.2 h4)
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨⟨h1, h2.trans hεε'⟩, h3⟩, h4, h5⟩

/-- The set swept out by the rectangles with the wing of depth `ε'` added, in an extension of
depth `ε ≥ ε'`. -/
theorem IsWingedAt.bandSet_union_arcSet_wingParam_wingEdge
    (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e) (hct : c' ≤ t₃) (ht₃ : -1 < t₃)
    (ht₃1 : t₃ ≤ 1) {ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε) :
    bandSet b ∪ arcSet (wingParam a j e κ t₃ c' ε (wingEdge t₃ ε')) =
      wingSet κ t₃ ε' (bandSet b ∪ arcSet a) := by
  rw [hw.bandSet_union_arcSet_wingParam hct ht₃ (fun s _ => wingEdge_mem ht₃1 ε' s),
    setOf_le_wingEdge hε' hεε', wingSet]

/-- Wings of two depths give isotopic links. -/
theorem IsWingedAt.relBandIsotopic_wingSet (hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e)
    (hξt : IsFramedPoints I univ (trimPoints ξ i t₃)) (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) {ε' : ℝ} (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) :
    Directed.RelBandIsotopic I univ ξ (wingSet κ t₃ ε (bandSet b ∪ arcSet a))
      (wingSet κ t₃ ε' (bandSet b ∪ arcSet a)) := by
  have hε := hw.extension.pos
  have hmem : ∀ ε'' : ℝ, ∀ s ∈ Icc (0 : ℝ) ε, wingEdge t₃ ε'' s ∈ Ioc (-1 : ℝ) 1 :=
    fun ε'' s _ => ⟨ht₃.trans_le (wingEdge_mem ht₃1 ε'' s).1, (wingEdge_mem ht₃1 ε'' s).2⟩
  have h0 : ∀ {ε'' : ℝ}, 0 < ε'' → wingEdge t₃ ε'' 0 = 1 :=
    fun hε'' => wingEdge_of_le hε'' (by positivity)
  have key := hw.extension.relBandIsotopic_of_edge_eq (ξ' := ξ) hξt hw.param
    (fun t ht => (hw.end_eq t ht).trans (trimPoints_self ξ i t₃ t).symm)
    (contDiff_wingEdge t₃ ε) (contDiff_wingEdge t₃ ε') (hmem ε) (hmem ε') (half_lt_self hε)
    (fun s hs => wingEdge_of_ge hε hs.1) (fun s hs => wingEdge_of_ge hε' (by linarith [hs.1]))
    ((h0 hε).trans (h0 hε').symm)
    (fun t ht => by rw [h0 hε, edgeMap_one, hw.wingEnd_zero hκ0 hcc' hct ht₃ ht])
    fun i' hi' t _ => (trimPoints_of_ne ξ hi' t₃ t).symm
  have e1 := hw.bandSet_union_arcSet_wingParam_wingEdge hct ht₃ ht₃1 hε le_rfl
  have e2 := hw.bandSet_union_arcSet_wingParam_wingEdge hct ht₃ ht₃1 hε' hεε'
  rw [wingParam] at e1 e2
  rwa [e1, e2] at key

variable (I) in
/-- The set `L` is a relative framed link for the trimmed framed points with a parametrisation
which is winged to the depth `ε`. -/
def IsWingedLink (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W) (c₁ c' t₃ ε : ℝ)
    (L : Set W) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool),
    L = bandSet b ∪ arcSet a ∧ IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e

/-- A link which is winged to some depth is winged to every smaller depth. -/
theorem IsWingedLink.mono {L : Set W} (hL : IsWingedLink I ξ i κ c₁ c' t₃ ε L) {ε' : ℝ}
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) : IsWingedLink I ξ i κ c₁ c' t₃ ε' L := by
  obtain ⟨n, m, b, a, j, e, hL, hw⟩ := hL
  exact ⟨n, m, b, a, j, e, hL, hw.mono hε' hεε'⟩

/-- A winged link with its wing added is a relative framed link for the framed points `ξ`. -/
theorem IsWingedLink.isRelLink_wingSet {L : Set W} (hL : IsWingedLink I ξ i κ c₁ c' t₃ ε L)
    (hξt : IsFramedPoints I univ (trimPoints ξ i t₃)) (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) :
    Directed.IsRelLink I univ ξ (wingSet κ t₃ ε L) := by
  obtain ⟨n, m, b, a, j, e, rfl, hw⟩ := hL
  have hε := hw.extension.pos
  exact ⟨n, m, b, wingParam a j e κ t₃ c' ε (wingEdge t₃ ε),
    hw.isRelLinkParam_wingParam hξt hκ0 hcc' hct ht₃ (contDiff_wingEdge t₃ ε)
      (fun s _ => wingEdge_mem ht₃1 ε s) (half_lt_self hε) (fun s hs => wingEdge_of_ge hε hs.1)
      (wingEdge_of_le hε (by positivity)),
    (hw.bandSet_union_arcSet_wingParam_wingEdge hct ht₃ ht₃1 hε le_rfl).symm⟩

variable (I) in
open Classical in
/-- The class, in the relative skein module of the framed points `ξ`, of a winged link for the
trimmed framed points with its wing added; `0` for subsets which are not winged links. -/
def wingClass (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W)
    (c₁ c' t₃ : ℝ) (R : Type*) [CommRing R] (A : Rˣ) (L : Set W) :
    Directed.RelSkeinModule o univ ξ R A :=
  if h : ∃ ε : ℝ, IsWingedLink I ξ i κ c₁ c' t₃ ε L then
    Directed.RelSkeinModule.mk o univ ξ R A (wingSet κ t₃ h.choose L)
  else 0

/-- The class of the link with a wing does not depend on the depth of the wing. -/
theorem wingClass_eq (o : Manifold.Orientation I W)
    (hξt : IsFramedPoints I univ (trimPoints ξ i t₃)) (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    (hcc' : c ≤ c') (hct : c' ≤ t₃) (ht₃ : -1 < t₃) (ht₃1 : t₃ ≤ 1) (R : Type*) [CommRing R]
    (A : Rˣ) {L : Set W} (hL : IsWingedLink I ξ i κ c₁ c' t₃ ε L) :
    wingClass I o ξ i κ c₁ c' t₃ R A L =
      Directed.RelSkeinModule.mk o univ ξ R A (wingSet κ t₃ ε L) := by
  have hex : ∃ ε : ℝ, IsWingedLink I ξ i κ c₁ c' t₃ ε L := ⟨ε, hL⟩
  rw [wingClass, dif_pos hex]
  have hL' := hex.choose_spec
  have key : ∀ {ε'' : ℝ}, IsWingedLink I ξ i κ c₁ c' t₃ ε'' L → ∀ {ε₂ : ℝ}, 0 < ε₂ → ε₂ ≤ ε'' →
      Directed.RelSkeinModule.mk o univ ξ R A (wingSet κ t₃ ε'' L) =
        Directed.RelSkeinModule.mk o univ ξ R A (wingSet κ t₃ ε₂ L) := by
    rintro ε'' ⟨n, m, b, a, j, e, rfl, hw⟩ ε₂ h1 h2
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A
      (hw.relBandIsotopic_wingSet hξt hκ0 hcc' hct ht₃ ht₃1 h1 h2)
  have hpos : ∀ {ε'' : ℝ}, IsWingedLink I ξ i κ c₁ c' t₃ ε'' L → 0 < ε'' := by
    rintro ε'' ⟨n, m, b, a, j, e, -, hw⟩
    exact hw.extension.pos
  have hm : 0 < min ε hex.choose := lt_min (hpos hL) (hpos hL')
  rw [key hL' hm (min_le_right _ _), key hL hm (min_le_left _ _)]

/-- A family of links for the trimmed framed points which are collared, to one depth, by the
collar of the trimmed point, is winged to one depth, and its wing ends form a smooth family. -/
theorem exists_isWingedAt_of_isRelFamily (hξ : IsFramedPoints I univ ξ) (hc : -1 ≤ c)
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    (ht₃ : t₃ < 1) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ (trimPoints ξ i t₃) b a) (hε₀ : 0 < ε₀)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollaredAt (trimPoints ξ i t₃) i
      (fun q => κ (q.1, edgeMap t₃ q.2)) ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ (a u) j e) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => wingEnd (a q.1 j) e κ t₃ c' q.2)
        (Icc (0 : ℝ) 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsWingedAt I ξ i κ c₁ c' t₃ ε (b u) (a u) j e := by
  have ht₃' : -1 < t₃ := by linarith
  have hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a u j) e (0, t) = ξ i (edgeMap t₃ t) :=
    fun u hu t ht => ((hcol u hu).1 t ht).trans (trimPoints_self ξ i t₃ t)
  have hcol' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε₀, ∀ t ∈ Icc (-1 : ℝ) 1,
      c₁ ≤ edgeMap t₃ t → endGerm (a u j) e (s, t) = κ (s, edgeMap t₃ t) := by
    intro u hu s hs t ht hct'
    refine (hcol u hu).2 s hs t ⟨?_, ht.2⟩
    rw [← edgeMap_le_edgeMap ht₃', edgeMap_div ht₃']
    exact hct'
  obtain ⟨ε, hε, hεε₀, hsm, hext⟩ := exists_isEndExtension_wingEnd hξ hc hκs hκi hκinj hκb hκ0
    hcc hc₁ hct ht₃ hba hje hε₀ hcol'
  exact ⟨ε, hε, hεε₀, hsm, fun u hu => ⟨hba.2.2 u hu, hje u hu,
    fun s hs => hcol' u hu s ⟨hs.1, hs.2.trans hεε₀⟩, hext u hu⟩⟩

/-- A link for the trimmed framed points which is collared by the collar of the trimmed point
is winged. -/
theorem IsCollaredLink.exists_isWingedLink (hξ : IsFramedPoints I univ ξ) (hc : -1 ≤ c)
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    (ht₃ : t₃ < 1) (hε₀ : 0 < ε₀) {L : Set W}
    (hL : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ IsWingedLink I ξ i κ c₁ c' t₃ ε L := by
  obtain ⟨n, m, b, a, j, e, hp, rfl, hcA⟩ := hL
  obtain ⟨ε, hε, hεε₀, -, hw⟩ := exists_isWingedAt_of_isRelFamily hξ hc hκs hκi hκinj hκb hκ0
    hcc hc₁ hct ht₃ hp.isRelFamily_const hε₀ (fun _ _ => hcA)
  exact ⟨ε, hε, hεε₀, n, m, b, a, j, e, rfl, hw 0 ⟨le_rfl, zero_le_one⟩⟩

/-- The class of the link with a wing is constant along families of collared links. -/
theorem wingClass_eq_of_isRelFamily (o : Manifold.Orientation I W)
    (hξ : IsFramedPoints I univ ξ) (hc : -1 ≤ c)
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    (ht₃ : t₃ < 1) (R : Type*) [CommRing R] (A : Rˣ) (hε₀ : 0 < ε₀)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ (trimPoints ξ i t₃) b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollaredAt (trimPoints ξ i t₃) i
      (fun q => κ (q.1, edgeMap t₃ q.2)) ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ (a u) j e) :
    wingClass I o ξ i κ c₁ c' t₃ R A (bandSet (b 0) ∪ arcSet (a 0)) =
      wingClass I o ξ i κ c₁ c' t₃ R A (bandSet (b 1) ∪ arcSet (a 1)) := by
  have ht₃' : -1 < t₃ := by linarith
  have hcc' : c ≤ c' := hcc.le.trans hc₁.le
  have hξt : IsFramedPoints I univ (trimPoints ξ i t₃) := hξ.trimPoints i ht₃' ht₃.le
  obtain ⟨ε, hε, hεε₀, hsm, hw⟩ := exists_isWingedAt_of_isRelFamily hξ hc hκs hκi hκinj hκb hκ0
    hcc hc₁ hct ht₃ hba hε₀ hcol
  have h0 : wingEdge t₃ ε 0 = 1 := wingEdge_of_le hε (by positivity)
  have h01 : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by
    rintro u (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have key := IsEndExtension.relBandIsotopic_replaceEnd (ξ' := ξ) hξt hba (j := j) (e := e)
    (i := i) (fun u hu t ht => ((hw u hu).end_eq t ht).trans (trimPoints_self ξ i t₃ t).symm)
    (α := fun u => wingEnd (a u j) e κ t₃ c') hsm (h₀ := fun _ => t₃)
    (fun u hu => (hw u hu).extension) (h := fun _ => wingEdge t₃ ε)
    ((contDiff_wingEdge t₃ ε).comp contDiff_snd)
    (fun u _ s _ => ⟨ht₃'.trans_le (wingEdge_mem ht₃.le ε s).1, (wingEdge_mem ht₃.le ε s).2⟩)
    (half_lt_self hε) (fun u _ s hs => wingEdge_of_ge hε hs.1)
    (fun u hu t ht => by
      rw [h0, edgeMap_one, (hw u hu).wingEnd_zero hκ0 hcc' hct.le ht₃' ht])
    fun i' hi' t _ => (trimPoints_of_ne ξ hi' t₃ t).symm
  have hset : ∀ u : ℝ, u = 0 ∨ u = 1 →
      bandSet (b u) ∪ arcSet (Function.update (a u) j (replaceEnd (a u j) e ε
        fun q => wingEnd (a u j) e κ t₃ c' (q.1, edgeMap (wingEdge t₃ ε q.1) q.2))) =
      wingSet κ t₃ ε (bandSet (b u) ∪ arcSet (a u)) := fun u hu =>
    (hw u (h01 u hu)).bandSet_union_arcSet_wingParam_wingEdge hct.le ht₃' ht₃.le hε le_rfl
  rw [hset 0 (Or.inl rfl), hset 1 (Or.inr rfl)] at key
  rw [wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A
      ⟨n, m, b 0, a 0, j, e, rfl, hw 0 (h01 0 (Or.inl rfl))⟩,
    wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A
      ⟨n, m, b 1, a 1, j, e, rfl, hw 1 (h01 1 (Or.inr rfl))⟩]
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A key

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The wing lies in the collar over the piece `[c, 1]`. -/
theorem image_wingEdge_subset (κ : ℝ × ℝ → W) (hct : c ≤ t₃) {ε' : ℝ} (hεε' : ε ≤ ε') :
    κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε q.1} ⊆
      κ '' (Icc (0 : ℝ) ε' ×ˢ Icc c 1) :=
  image_mono fun _ hq => ⟨⟨hq.1.1.1, hq.1.1.2.trans hεε'⟩, hct.trans hq.2.1.le, hq.1.2.2⟩

/-- The classes of the links with a wing satisfy the Kauffman bracket skein relation. -/
theorem wingClass_triple (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc : -1 ≤ c) (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    (ht₃ : t₃ < 1) (R : Type*) [CommRing R] (A : Rˣ) (hε₀ : 0 < ε₀)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hp : IsRelLinkParam I univ (trimPoints ξ i t₃) b a)
    (hcA : IsCollaredAt (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ a j e)
    (hs1 : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hs2 : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) {L0 Li : Set W}
    (h0 : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ L0)
    (hi : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ Li)
    (e1 : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (e2 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (e3 : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (e4 : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (e5 : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    wingClass I o ξ i κ c₁ c' t₃ R A (bandSet b ∪ arcSet a) =
      (A : R) • wingClass I o ξ i κ c₁ c' t₃ R A L0 +
        ((A⁻¹ : Rˣ) : R) • wingClass I o ξ i κ c₁ c' t₃ R A Li := by
  have ht₃' : -1 < t₃ := by linarith
  have hcc' : c ≤ c' := hcc.le.trans hc₁.le
  have hct₃ : c ≤ t₃ := hcc'.trans hct.le
  have hξt : IsFramedPoints I univ (trimPoints ξ i t₃) := hξ.trimPoints i ht₃' ht₃.le
  obtain ⟨εb, hεb, -, hdisj⟩ := exists_disjoint_collar_image hκs.continuousOn
    (fun t ht => (hκb (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2 rfl)
    (isCompact_standardBall.image hφ.1.continuous) hφ.disjoint_image_boundary
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_depth_of_crossStrip hp hφ
    (fun q hq => overStrip_mem_standardBall hq) hs1
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_depth_of_crossStrip hp hφ
    (fun q hq => underStrip_mem_standardBall hq) hs2
  obtain ⟨εp, hεp, -, -, hwp⟩ := exists_isWingedAt_of_isRelFamily hξ hc hκs hκi hκinj hκb hκ0
    hcc hc₁ hct ht₃ hp.isRelFamily_const hε₀ (fun _ _ => hcA)
  obtain ⟨ε0, hε0, -, hw0⟩ := h0.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁ hct
    ht₃ hε₀
  obtain ⟨εi, hεi, -, hwi⟩ := hi.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁ hct
    ht₃ hε₀
  set ε := min (min εp (min ε0 εi)) (min εb (min δ₁ δ₂ / 2)) with hεdef
  have hε : 0 < ε :=
    lt_min (lt_min hεp (lt_min hε0 hεi)) (lt_min hεb (half_pos (lt_min hδ₁ hδ₂)))
  have hεb' : ε ≤ εb := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε < min δ₁ δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hδ₁ hδ₂))
  have hw : IsWingedAt I ξ i κ c₁ c' t₃ ε b a j e :=
    (hwp 0 ⟨le_rfl, zero_le_one⟩).mono hε ((min_le_left _ _).trans (min_le_left _ _))
  have hw0' : IsWingedLink I ξ i κ c₁ c' t₃ ε L0 :=
    hw0.mono hε ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwi' : IsWingedLink I ξ i κ c₁ c' t₃ ε Li :=
    hwi.mono hε ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hX : Disjoint
      (κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε q.1})
      (φ '' standardBall) := hdisj.mono_left (image_wingEdge_subset κ hct₃ hεb')
  have hcap : ∀ L : Set W, wingSet κ t₃ ε L ∩ φ '' standardBall = L ∩ φ '' standardBall := by
    intro L
    rw [wingSet, union_inter_distrib_right, hX.inter_eq, union_empty]
  have hdiff : ∀ L L' : Set W, L \ φ '' standardBall = L' \ φ '' standardBall →
      wingSet κ t₃ ε L \ φ '' standardBall = wingSet κ t₃ ε L' \ φ '' standardBall := by
    intro L L' h
    rw [wingSet, wingSet, union_sdiff_distrib, union_sdiff_distrib, h]
  have hset := hw.bandSet_union_arcSet_wingParam_wingEdge hct.le ht₃' ht₃.le hε le_rfl
  have hpar := hw.isRelLinkParam_wingParam hξt hκ0 hcc' hct.le ht₃' (contDiff_wingEdge t₃ ε)
    (fun s _ => wingEdge_mem ht₃.le ε s) (half_lt_self hε) (fun s hs => wingEdge_of_ge hε hs.1)
    (wingEdge_of_le hε (by positivity))
  have hagree : ∀ δ : ℝ, ε < δ → ∀ j' s, δ ≤ s → s ≤ 1 - δ → ∀ t,
      wingParam a j e κ t₃ c' ε (wingEdge t₃ ε) j' (s, t) = a j' (s, t) :=
    fun δ hδ j' s hs hs' t => update_replaceEnd_apply a j e _ hδ j' hs hs' t
  have htri : Directed.IsRelSkeinTriple o univ ξ (wingSet κ t₃ ε (bandSet b ∪ arcSet a))
      (wingSet κ t₃ ε L0) (wingSet κ t₃ ε Li) :=
    ⟨hw0'.isRelLink_wingSet hξt hκ0 hcc' hct.le ht₃' ht₃.le,
      hwi'.isRelLink_wingSet hξt hκ0 hcc' hct.le ht₃' ht₃.le, φ, hφ, by simp,
      ⟨n, m, b, wingParam a j e κ t₃ c' ε (wingEdge t₃ ε), hpar, hset.symm,
        H₁ _ (hagree δ₁ (hεδ.trans_le (min_le_left _ _))),
        H₂ _ (hagree δ₂ (hεδ.trans_le (min_le_right _ _)))⟩,
      (hcap _).trans e1, (hcap _).trans e2, (hcap _).trans e3, hdiff _ _ e4, hdiff _ _ e5⟩
  rw [wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A ⟨n, m, b, a, j, e, rfl, hw⟩,
    wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A hw0',
    wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A hwi']
  exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ _ R A htri

/-- The classes of the links with a wing satisfy the relation removing a trivial component. -/
theorem wingClass_union (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (hc : -1 ≤ c) (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    (ht₃ : t₃ < 1) (R : Type*) [CommRing R] (A : Rˣ) (hε₀ : 0 < ε₀) {L L' : Set W}
    (hu : Directed.IsRelTrivialUnion o univ (trimPoints ξ i t₃) L L')
    (hL : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ L)
    (hL' : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
      ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) ε₀ L') :
    wingClass I o ξ i κ c₁ c' t₃ R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        wingClass I o ξ i κ c₁ c' t₃ R A L) := by
  have ht₃' : -1 < t₃ := by linarith
  have hcc' : c ≤ c' := hcc.le.trans hc₁.le
  have hct₃ : c ≤ t₃ := hcc'.trans hct.le
  have hξt : IsFramedPoints I univ (trimPoints ξ i t₃) := hξ.trimPoints i ht₃' ht₃.le
  obtain ⟨-, -, φ, hφ, -, hdL, rfl⟩ := hu
  obtain ⟨εb, hεb, -, hdisj⟩ := exists_disjoint_collar_image hκs.continuousOn
    (fun t ht => (hκb (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2 rfl)
    (isCompact_standardBall.image hφ.1.continuous) hφ.disjoint_image_boundary
  obtain ⟨ε1, hε1, -, hw1⟩ := hL.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁ hct
    ht₃ hε₀
  obtain ⟨ε2, hε2, -, hw2⟩ := hL'.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁ hct
    ht₃ hε₀
  set ε := min (min ε1 ε2) εb with hεdef
  have hε : 0 < ε := lt_min (lt_min hε1 hε2) hεb
  have hw1' : IsWingedLink I ξ i κ c₁ c' t₃ ε L :=
    hw1.mono hε ((min_le_left _ _).trans (min_le_left _ _))
  have hw2' : IsWingedLink I ξ i κ c₁ c' t₃ ε (L ∪ φ '' standardAnnulus) :=
    hw2.mono hε ((min_le_left _ _).trans (min_le_right _ _))
  have hX : Disjoint
      (κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ wingEdge t₃ ε q.1})
      (φ '' standardBall) := hdisj.mono_left (image_wingEdge_subset κ hct₃ (min_le_right _ _))
  have hunion : wingSet κ t₃ ε (L ∪ φ '' standardAnnulus) =
      wingSet κ t₃ ε L ∪ φ '' standardAnnulus := by
    rw [wingSet, wingSet, union_right_comm]
  have htu : Directed.IsRelTrivialUnion o univ ξ (wingSet κ t₃ ε L)
      (wingSet κ t₃ ε (L ∪ φ '' standardAnnulus)) :=
    ⟨hw1'.isRelLink_wingSet hξt hκ0 hcc' hct.le ht₃' ht₃.le,
      hw2'.isRelLink_wingSet hξt hκ0 hcc' hct.le ht₃' ht₃.le, φ, hφ, by simp,
      disjoint_union_right.2 ⟨hdL, hX.symm⟩, hunion⟩
  rw [wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A hw1',
    wingClass_eq o hξt hκ0 hcc' hct.le ht₃' ht₃.le R A hw2']
  exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o univ _ R A htu

end Wing

/-! ### Cutting and adding are inverse to each other -/

/-- With an end normal form, every relative framed link is joined by an isotopy of bands to a
collared one. -/
theorem HasEndNormalForm.exists_isCollaredLink {o : Manifold.Orientation I W}
    {ξ : Fin k → ℝ → W} {i : Fin k} {κ : ℝ × ℝ → W} {c : ℝ} {R : Type*} [CommRing R] {A : Rˣ}
    {M : Type*} [AddCommGroup M] [Module R M] (hEN : HasEndNormalForm o ξ i κ c R A M)
    (hξ : IsFramedPoints I univ ξ) {L : Set W} (hL : Directed.IsRelLink I univ ξ L) :
    ∃ (ε : ℝ) (L₁ : Set W), 0 < ε ∧ ε < 1 ∧ IsCollaredLink I ξ i κ c ε L₁ ∧
      Directed.RelBandIsotopic I univ ξ L L₁ := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
  obtain ⟨ε, a', hε, hfam, h0, hends, hcol⟩ := hEN.exists_family hp hje
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨min ε (1 / 2), bandSet b ∪ arcSet (a' 1), lt_min hε one_half_pos,
    (min_le_right _ _).trans_lt (by norm_num), ⟨n, m, b, a' 1, j, e, hfam.2.2 1 h1, rfl,
      ⟨fun t ht => ?_, hcol.mono le_rfl le_rfl (min_le_left _ _)⟩⟩, ?_⟩
  · have he := hends 1 h1 j
    have hje' := hje t ht
    cases e
    · rw [endGerm_false] at hje' ⊢
      rw [(he (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, hje']
    · rw [endGerm_true, sub_zero] at hje' ⊢
      rw [(he t ht).2, hje']
  · have h : Directed.RelBandIsotopic I univ ξ (bandSet b ∪ arcSet (a' 0))
        (bandSet b ∪ arcSet (a' 1)) := hfam.relBandIsotopic
    rwa [arcSet_congr h0] at h

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Cutting a shoulder and then adding a wing of a smaller depth removes the part of the collar
above one edge. -/
theorem wingSet_cutSet {κ : ℝ × ℝ → W} {c c₁ t₃ ε εw : ℝ} {L : Set W}
    (hκinj : InjOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1)) (hcol : κ '' (Icc (0 : ℝ) ε ×ˢ Icc c₁ 1) ⊆ L)
    (hcc : c ≤ c₁) (hct : c₁ ≤ t₃) (ht₃1 : t₃ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεw : 0 < εw)
    (hεwε : εw ≤ ε / 4) :
    wingSet κ t₃ εw (cutSet κ t₃ ε L) =
      L \ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧
        wingEdge t₃ εw q.1 + cutEdge t₃ ε q.1 - t₃ < q.2} := by
  ext x
  constructor
  · rintro (⟨hxL, hxc⟩ | ⟨q, ⟨hq, hq3, hqw⟩, rfl⟩)
    · refine ⟨hxL, ?_⟩
      rintro ⟨q, ⟨hq, hq2⟩, rfl⟩
      refine hxc ⟨q, ⟨hq, ?_⟩, rfl⟩
      have := (wingEdge_mem ht₃1 εw q.1).1
      linarith
    · refine ⟨hcol ⟨q, ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, (hct.trans hq3.le), hq.2.2⟩, rfl⟩, ?_⟩
      rintro ⟨q', ⟨hq', hq2'⟩, heq⟩
      have hw' := (wingEdge_mem ht₃1 εw q'.1).1
      have hc' := (cutEdge_mem ht₃1 ε q'.1).1
      have hqq : q' = q := hκinj
        ⟨⟨hq'.1.1, hq'.1.2.trans hε1⟩, by linarith, hq'.2.2⟩
        ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, by linarith, hq.2.2⟩ heq
      subst hqq
      linarith
  · rintro ⟨hxL, hx2⟩
    by_cases hxc : x ∈ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ cutEdge t₃ ε q.1 < q.2}
    · obtain ⟨q, ⟨hq, hqc⟩, rfl⟩ := hxc
      have hq2 : q.2 ≤ wingEdge t₃ εw q.1 + cutEdge t₃ ε q.1 - t₃ :=
        not_lt.1 fun hlt => hx2 ⟨q, ⟨hq, hlt⟩, rfl⟩
      have hc' := (cutEdge_mem ht₃1 ε q.1).1
      rcases le_or_gt q.1 (ε / 4) with hs | hs
      · rw [cutEdge_of_le hε hs] at hq2 hqc
        have hsw : q.1 ≤ εw := by
          by_contra hcon
          rw [wingEdge_of_ge hεw (by linarith : εw / 2 ≤ q.1)] at hq2
          linarith
        exact Or.inr ⟨q, ⟨⟨⟨hq.1.1, hsw⟩, hq.2⟩, hqc, by linarith⟩, rfl⟩
      · rw [wingEdge_of_ge hεw (by linarith : εw / 2 ≤ q.1)] at hq2
        linarith
    · exact Or.inl ⟨hxL, hxc⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Adding a wing and then cutting a shoulder of a smaller depth adds the part of the collar
between the parameter `t₃` and one edge. -/
theorem cutSet_wingSet {κ : ℝ × ℝ → W} {c t₃ ε : ℝ} {L : Set W}
    (hκinj : InjOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (hfree : ∀ s ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Ioc t₃ 1, κ (s, τ) ∉ L) (hct : c ≤ t₃) (ht₃1 : t₃ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    cutSet κ t₃ (ε / 4) (wingSet κ t₃ ε L) =
      L ∪ κ '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧
        q.2 ≤ cutEdge t₃ (ε / 4) q.1 + wingEdge t₃ ε q.1 - 1} := by
  have hε4 : 0 < ε / 4 := by positivity
  ext x
  constructor
  · rintro ⟨hxL | ⟨q, ⟨hq, hq3, hqw⟩, rfl⟩, hxc⟩
    · exact Or.inl hxL
    · refine Or.inr ⟨q, ⟨hq, hq3, ?_⟩, rfl⟩
      rcases le_or_gt q.1 (ε / 4) with hs | hs
      · rw [wingEdge_of_le hε hs]
        have : q.2 ≤ cutEdge t₃ (ε / 4) q.1 :=
          not_lt.1 fun hlt => hxc ⟨q, ⟨⟨⟨hq.1.1, hs⟩, hq.2⟩, hlt⟩, rfl⟩
        linarith
      · rw [cutEdge_of_ge hε4 (by linarith : ε / 4 / 2 ≤ q.1)]
        linarith
  · rintro (hxL | ⟨q, ⟨hq, hq3, hq2⟩, rfl⟩)
    · refine ⟨Or.inl hxL, ?_⟩
      rintro ⟨q, ⟨hq, hqc⟩, rfl⟩
      have hc' := (cutEdge_mem ht₃1 (ε / 4) q.1).1
      exact hfree q.1 ⟨hq.1.1, by linarith [hq.1.2]⟩ q.2 ⟨by linarith, hq.2.2⟩ hxL
    · have hw' := (wingEdge_mem ht₃1 ε q.1).2
      have hc' := (cutEdge_mem ht₃1 (ε / 4) q.1).2
      refine ⟨Or.inr ⟨q, ⟨hq, hq3, by linarith⟩, rfl⟩, ?_⟩
      rintro ⟨q', ⟨hq', hqc'⟩, heq⟩
      have hc'' := (cutEdge_mem ht₃1 (ε / 4) q'.1).1
      have hqq : q' = q := hκinj
        ⟨⟨hq'.1.1, by linarith [hq'.1.2]⟩, by linarith, hq'.2.2⟩
        ⟨⟨hq.1.1, hq.1.2.trans hε1⟩, by linarith, hq.2.2⟩ heq
      subst hqq
      linarith

/-- **Adding a wing and cutting it off.**  A winged link with its wing added is collared, and when
its shoulder is cut off again, it is isotopic to the given link. -/
theorem IsWingedLink.relBandIsotopic_cutSet_wingSet {ξ : Fin k → ℝ → W} {i : Fin k}
    {κ : ℝ × ℝ → W} {c c₁ c' t₃ ε : ℝ} {L : Set W} (hwl : IsWingedLink I ξ i κ c₁ c' t₃ ε L)
    (hξt : IsFramedPoints I univ (trimPoints ξ i t₃)) (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t) (hcc' : c ≤ c') (hc₁c' : c₁ ≤ c') (hc't : c' < t₃)
    (hc₁' : -1 < c₁) (ht₃ : t₃ < 1) :
    (0 < ε / 4 ∧ ε / 4 < 1) ∧ IsCollaredLink I ξ i κ c₁ (ε / 4) (wingSet κ t₃ ε L) ∧
      Directed.RelBandIsotopic I univ (trimPoints ξ i t₃)
        (cutSet κ t₃ (ε / 4) (wingSet κ t₃ ε L)) L := by
  have ht₃' : -1 < t₃ := by linarith
  obtain ⟨n, m, b, a, j, e, rfl, hw⟩ := hwl
  have hε := hw.extension.pos
  have hε1 := hw.extension.lt_one
  have hε4 : 0 < ε / 4 := by positivity
  have hcl : IsCollaredLink I ξ i κ c₁ (ε / 4) (wingSet κ t₃ ε (bandSet b ∪ arcSet a)) :=
    ⟨n, m, b, wingParam a j e κ t₃ c' ε (wingEdge t₃ ε), j, e,
      hw.isRelLinkParam_wingParam hξt hκ0 hcc' hc't.le ht₃' (contDiff_wingEdge t₃ ε)
        (fun s _ => wingEdge_mem ht₃.le ε s) (half_lt_self hε)
        (fun s hs => wingEdge_of_ge hε hs.1) (wingEdge_of_le hε (by positivity)),
      (hw.bandSet_union_arcSet_wingParam_wingEdge hc't.le ht₃' ht₃.le hε le_rfl).symm,
      hw.isCollaredAt_wingParam hκ0 hcc' hc't.le ht₃' hc₁'.le (by linarith)
        (fun s hs => wingEdge_of_le hε hs.2) (wingEdge_of_le hε (by positivity))⟩
  have hfree : ∀ s ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Ioc t₃ 1, κ (s, τ) ∉ bandSet b ∪ arcSet a := by
    intro s hs τ hτ
    have := hw.extension.free s hs τ hτ
    rwa [wingEnd_of_le _ _ _ _ (hc't.le.trans hτ.1.le)] at this
  refine ⟨⟨hε4, by linarith⟩, hcl, ?_⟩
  rw [cutSet_wingSet hκinj hfree (hcc'.trans hc't.le) ht₃.le hε hε1.le]
  have hh₃ : ContDiff ℝ ∞ fun s => cutEdge t₃ (ε / 4) s + wingEdge t₃ ε s - 1 :=
    ((contDiff_cutEdge t₃ (ε / 4)).add (contDiff_wingEdge t₃ ε)).sub contDiff_const
  have hh₃m : ∀ s : ℝ, cutEdge t₃ (ε / 4) s + wingEdge t₃ ε s - 1 ∈ Icc t₃ 1 := by
    intro s
    have h1 := wingEdge_mem ht₃.le ε s
    have h2 := cutEdge_mem ht₃.le (ε / 4) s
    refine ⟨?_, by linarith [h1.2, h2.2]⟩
    rcases le_or_gt s (ε / 4) with hs | hs
    · rw [wingEdge_of_le hε hs]
      linarith [h2.1]
    · rw [cutEdge_of_ge hε4 (by linarith : ε / 4 / 2 ≤ s)]
      linarith [h1.1]
  have h30 : cutEdge t₃ (ε / 4) 0 + wingEdge t₃ ε 0 - 1 = t₃ := by
    rw [wingEdge_of_le hε (by positivity), cutEdge_of_le hε4 (by positivity)]
    ring
  have key := hw.extension.relBandIsotopic_of_edge_eq (ξ' := trimPoints ξ i t₃) hξt hw.param
    (fun t ht => (hw.end_eq t ht).trans (trimPoints_self ξ i t₃ t).symm)
    (h := fun s => cutEdge t₃ (ε / 4) s + wingEdge t₃ ε s - 1) (h' := fun _ => t₃) hh₃
    contDiff_const (fun s _ => ⟨ht₃'.trans_le (hh₃m s).1, (hh₃m s).2⟩)
    (fun s _ => ⟨ht₃', ht₃.le⟩) (half_lt_self hε)
    (fun s hs => by
      rw [wingEdge_of_ge hε hs.1, cutEdge_of_ge hε4 (by linarith [hs.1] : ε / 4 / 2 ≤ s)]
      ring)
    (fun s _ => rfl) h30
    (fun t ht => by
      rw [h30, hw.wingEnd_zero hκ0 hcc' hc't.le ht₃'
        ⟨(edgeMap_mem_Icc ht₃' ht).1, (edgeMap_mem_Icc ht₃' ht).2.trans ht₃.le⟩]
      exact trimPoints_self ξ i t₃ t)
    fun i' _ t _ => rfl
  have e1 := hw.bandSet_union_arcSet_wingParam hc't.le ht₃'
    (h := fun s => cutEdge t₃ (ε / 4) s + wingEdge t₃ ε s - 1) (fun s _ => hh₃m s)
  have e2 := hw.bandSet_union_arcSet_wingParam hc't.le ht₃' (h := fun _ => t₃)
    (fun s _ => ⟨le_rfl, ht₃.le⟩)
  rw [wingParam] at e1 e2
  rw [e1, e2] at key
  have hempty : {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ t₃ < q.2 ∧ q.2 ≤ t₃} = ∅ := by
    ext q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun _ hq => hq
  rw [hempty, image_empty, union_empty] at key
  exact key

/-- **Trimming a framed point.**  Let `κ` be a collar of the piece `[c, 1]` of the framed point
`ξ i`, and let `c < c₁ < t₃ < 1`.  If the links for the framed points `ξ` have an end normal form
for the collar `κ` over `[c₁, 1]`, and the links for the framed points with `ξ i` trimmed to its
part below `t₃` have one for the collar of the trimmed point, then the two relative skein
modules are linearly equivalent, by an equivalence which takes the class of a collared link to
the class of the link with its shoulder cut off. -/
theorem exists_linearEquiv_trim (o : Manifold.Orientation I W) {ξ : Fin k → ℝ → W}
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
    ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) R A,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L, IsCollaredLink I ξ i κ c₁ ε L →
        e (Directed.RelSkeinModule.mk o univ ξ R A L) =
          Directed.RelSkeinModule.mk o univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) R A
            (cutSet κ t₃ ε L) := by
  have ht₃' : -1 < t₃ := by linarith
  have hc₁' : -1 < c₁ := by linarith
  have hc₁c' : c₁ < (c₁ + t₃) / 2 := by linarith
  have hc't : (c₁ + t₃) / 2 < t₃ := by linarith
  have hcc' : c ≤ (c₁ + t₃) / 2 := by linarith
  have hξt : IsFramedPoints I univ (trimPoints ξ i t₃) := hξ.trimPoints i ht₃' ht₃.le
  have hκc : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c₁ 1) :=
    hκs.continuousOn.mono (prod_mono Subset.rfl (Icc_subset_Icc_left hcc.le))
  have hκb0 : ∀ t ∈ Icc c₁ 1, κ (0, t) ∈ I.boundary W := fun t ht =>
    (hκb (0, t) ⟨⟨le_rfl, zero_le_one⟩, hcc.le.trans ht.1, ht.2⟩).2 rfl
  obtain ⟨F, hF⟩ := hEN.exists_lift (cutClass I o ξ i κ c₁ t₃ R A)
    (fun ε hε n m b a j e hba hcol =>
      cutClass_eq_of_isRelFamily o hξ hc₁' hct.le ht₃.le R A hε hba hcol)
    (fun ε hε φ hφ n m b a j e hp hcA hs1 hs2 L0 Li h0 hi e1 e2 e3 e4 e5 =>
      cutClass_triple o hξ hc₁' hct.le ht₃.le hκc hκb0 R A hε hφ hp hcA hs1 hs2 h0 hi e1 e2 e3
        e4 e5)
    (fun ε hε L L' hu hL hL' => cutClass_union o hξ hc₁' hct.le ht₃.le hκc hκb0 R A hε hu hL hL')
  obtain ⟨G, hG⟩ := hEN'.exists_lift (wingClass I o ξ i κ c₁ ((c₁ + t₃) / 2) t₃ R A)
    (fun ε hε n m b a j e hba hcol =>
      wingClass_eq_of_isRelFamily o hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁c' hc't ht₃ R A hε hba
        hcol)
    (fun ε hε φ hφ n m b a j e hp hcA hs1 hs2 L0 Li h0 hi e1 e2 e3 e4 e5 =>
      wingClass_triple o hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁c' hc't ht₃ R A hε hφ hp hcA hs1 hs2
        h0 hi e1 e2 e3 e4 e5)
    (fun ε hε L L' hu hL hL' =>
      wingClass_union o hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁c' hc't ht₃ R A hε hu hL hL')
  have hFc : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L, IsCollaredLink I ξ i κ c₁ ε L →
      F (Directed.RelSkeinModule.mk o univ ξ R A L) =
        Directed.RelSkeinModule.mk o univ (trimPoints ξ i t₃) R A (cutSet κ t₃ ε L) :=
    fun ε hε hε1 L hL => (hF ε hε L hL).trans (cutClass_eq o hξ hc₁' hct.le ht₃.le R A hε hε1 hL)
  -- adding the wing after cutting the shoulder
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    obtain ⟨ε, L₁, hε, hε1, hL₁, hiso⟩ := hEN.exists_isCollaredLink hξ hL
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hiso, hFc ε hε hε1 L₁ hL₁]
    obtain ⟨n, m, b, a, j, e, hp, rfl, hcA⟩ := hL₁
    have hε4 : 0 < ε / 4 := by positivity
    have hcl : IsCollaredLink I (trimPoints ξ i t₃) i (fun q => κ (q.1, edgeMap t₃ q.2))
        ((2 * c₁ - (t₃ - 1)) / (t₃ + 1)) (ε / 4) (cutSet κ t₃ ε (bandSet b ∪ arcSet a)) :=
      ⟨n, m, b, cutParam a j e ε (cutEdge t₃ ε),
        j, e, hcA.isRelLinkParam_cutParam hξ hp ht₃' hε hε1 (contDiff_cutEdge t₃ ε)
          (fun s _ => cutEdge_mem ht₃.le ε s) (half_lt_self hε)
          (fun s hs => cutEdge_of_ge hε hs.1) (cutEdge_of_le hε (by positivity)),
        (hcA.bandSet_union_arcSet_cutParam_cutEdge hp hε hε1 le_rfl hc₁' hct.le ht₃.le hε
          le_rfl).symm,
        hcA.isCollaredAt_cutParam ht₃' ht₃.le hε le_rfl (by linarith)
          (fun s hs => cutEdge_of_le hε hs.2) (cutEdge_of_le hε (by positivity))⟩
    obtain ⟨εw, hεw, hεwε, hwl⟩ := hcl.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁c'
      hc't ht₃ hε4
    have hcolL : κ '' (Icc (0 : ℝ) ε ×ˢ Icc c₁ 1) ⊆ bandSet b ∪ arcSet a := by
      rintro _ ⟨q, hq, rfl⟩
      rw [← hcA.2 q.1 hq.1 q.2 hq.2]
      exact Or.inr (endGerm_mem_arcSet a j e
        ⟨⟨hq.1.1, hq.1.2.trans hε1.le⟩, hc₁'.le.trans hq.2.1, hq.2.2⟩)
    rw [hG (ε / 4) hε4 _ hcl, wingClass_eq o hξt hκ0 hcc' hc't.le ht₃' ht₃.le R A hwl,
      wingSet_cutSet hκinj hcolL hcc.le hct.le ht₃.le hε hε1.le hεw hεwε]
    refine (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A ?_).symm
    have hα := hp.isEndExtension_endGerm j e hε hε1
    have hh₂ : ContDiff ℝ ∞ fun s => wingEdge t₃ εw s + cutEdge t₃ ε s - t₃ :=
      ((contDiff_wingEdge t₃ εw).add (contDiff_cutEdge t₃ ε)).sub contDiff_const
    have hh₂m : ∀ s : ℝ, wingEdge t₃ εw s + cutEdge t₃ ε s - t₃ ∈ Icc t₃ 1 := by
      intro s
      have h1 := wingEdge_mem ht₃.le εw s
      have h2 := cutEdge_mem ht₃.le ε s
      refine ⟨by linarith [h1.1, h2.1], ?_⟩
      rcases le_or_gt s (ε / 4) with hs | hs
      · rw [cutEdge_of_le hε hs]
        linarith [h1.2]
      · rw [wingEdge_of_ge hεw (by linarith : εw / 2 ≤ s)]
        linarith [h2.2]
    have h20 : wingEdge t₃ εw 0 + cutEdge t₃ ε 0 - t₃ = 1 := by
      rw [wingEdge_of_le hεw (by positivity), cutEdge_of_le hε (by positivity)]
      ring
    have key := hα.relBandIsotopic_of_edge_eq (ξ' := ξ) hξ hp hcA.1 (h := fun _ => 1)
      (h' := fun s => wingEdge t₃ εw s + cutEdge t₃ ε s - t₃) contDiff_const hh₂
      (fun s _ => ⟨by norm_num, le_rfl⟩)
      (fun s _ => ⟨ht₃'.trans_le (hh₂m s).1, (hh₂m s).2⟩) (half_lt_self hε) (fun s _ => rfl)
      (fun s hs => by
        rw [wingEdge_of_ge hεw (by linarith [hs.1] : εw / 2 ≤ s), cutEdge_of_ge hε hs.1]
        ring)
      h20.symm
      (fun t ht => by
        rw [edgeMap_one, hcA.1 t ht])
      fun i' _ t _ => rfl
    have e1 := hcA.bandSet_union_arcSet_cutParam hp hε hε1 le_rfl (h := fun _ => 1)
      (fun s _ => ⟨hct.le.trans ht₃.le, le_rfl⟩) hc₁'
    have e2 := hcA.bandSet_union_arcSet_cutParam hp hε hε1 le_rfl
      (h := fun s => wingEdge t₃ εw s + cutEdge t₃ ε s - t₃)
      (fun s _ => ⟨hct.le.trans (hh₂m s).1, (hh₂m s).2⟩) hc₁'
    rw [cutParam] at e1 e2
    rw [e1, e2] at key
    have hempty : {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) < q.2} = ∅ := by
      ext q
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun hq => hq.2.2
    rw [hempty, image_empty, sdiff_empty] at key
    exact key
  -- cutting the shoulder after adding the wing
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    obtain ⟨ε₀, L₁, hε₀, -, hL₁, hiso⟩ := hEN'.exists_isCollaredLink hξt hL
    obtain ⟨ε, hε, -, hwl⟩ := hL₁.exists_isWingedLink hξ hc hκs hκi hκinj hκb hκ0 hcc hc₁c' hc't
      ht₃ hε₀
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hiso, hG ε₀ hε₀ L₁ hL₁,
      wingClass_eq o hξt hκ0 hcc' hc't.le ht₃' ht₃.le R A hwl]
    obtain ⟨hε4, hcl, hcut⟩ := hwl.relBandIsotopic_cutSet_wingSet hξt hκinj hκ0 hcc' hc₁c'.le hc't
      hc₁' ht₃
    rw [hFc (ε / 4) hε4.1 hε4.2 _ hcl]
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hcut
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, hFc⟩

end Skein
