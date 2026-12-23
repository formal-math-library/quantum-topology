/-
The two smoothings of a crossing of a generalized framed link exist.
-/
import Canon.Lemmas.Skein.RibbonSurgery.SkeinTriple
import Canon.Lemmas.Skein.RogerYang.Classical.PuncturesLift
import Canon.Skein.RogerYang

/-!
# The smoothings of a crossing are links

When two lengthwise pieces of the bands of a generalized framed link make the standard crossing in
an oriented ball which misses the lines over the punctures, the two smoothings are links.  They
are the surgeries of the boundary tangle into which a depth lifts the link.

## Main statement

* `Skein.RogerYang.Quantum.exists_isCrossingTriple`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

open RibbonSurgery KRel

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar] {V : Set Sbar} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- **The smoothings of a crossing.**  A link with two lengthwise pieces which make the standard
crossing in an oriented ball off the punctures is the first member of a crossing triple. -/
theorem exists_isCrossingTriple (hV : V.Finite) (h : IsLinkParam V c a) {L : Link V}
    (hL : L.1 = bandSystemSet c a) (hψ : IsOrientedBall (thickenedOrientation o) ψ)
    (hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ V) {ko ku : Fin n ⊕ Fin m} {so co su cu e : ℝ}
    (hco : co ≠ 0) (hcu : cu ≠ 0) (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, e * s) = ψ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, e * s) = ψ (underRibbon (y, s)))
    (hball : L.1 ∩ ψ '' standardBall = ψ '' (ribbonCrossing ∩ standardBall)) :
    ∃ LA LB : Link V,
      LA.1 = L.1 \ ψ '' standardBall ∪ ψ '' (ribbonASmoothing ∩ standardBall) ∧
      LB.1 = L.1 \ ψ '' standardBall ∪ ψ '' (ribbonBSmoothing ∩ standardBall) ∧
      IsCrossingTriple o L LA LB := by
  -- the depth and the lifted chart
  have hsb : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨g, hg, hg1⟩ := exists_isPunctureDepth hV
    ((hsb.image hψ.1.continuous).image continuous_fst)
    (disjoint_left.2 (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hV'; exact hoff p hp hV'))
  obtain ⟨hsm, himm, hinj, hbd⟩ := punctureBall_isBall hψ.1
    (fun q => (StripSurgery.bijective_mfderiv_of_isOrientedBall hψ q).1) hψ.2.2
  set φ := punctureBall ψ
  have heq : EqOn φ (punctureLift g ∘ ψ) standardBall := punctureBall_eqOn fun q hq =>
    hg1 _ (mem_image_of_mem _ (mem_image_of_mem ψ hq))
  have himg : ∀ A ⊆ standardBall, φ '' A = punctureLift g '' (ψ '' A) := fun A hA => by
    rw [image_image]
    exact image_congr fun q hq => heq (hA hq)
  have hlinj : Injective (punctureLift g) := fun p q e' => by
    rw [← punctureProj_punctureLift g p, e', punctureProj_punctureLift]
  have hp := h.isTangleParam_punctureLift hg hV
  have : T2Space (EuclideanHalfSpace 1) := inferInstanceAs (T2Space (Subtype _))
  have hset : bandSystemSet (fun i => punctureLift g ∘ c i) (fun j => punctureLift g ∘ a j) =
      punctureLift g '' L.1 := by rw [hL, TangleStack.bandSystemSet_comp]
  have hover_mem : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      overRibbon (x, s) ∈ standardBall := fun x hx s hs k => by
    have h0 := Real.smoothTransition.nonneg (1 - x * x)
    have h1 := Real.smoothTransition.le_one (1 - x * x)
    fin_cases k <;> simp [overRibbon, hill, abs_le] <;> constructor <;>
      linarith [hx.1, hx.2, hs.1, hs.2]
  have hunder_mem : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      underRibbon (y, s) ∈ standardBall := fun y hy s hs k => by
    have h0 := Real.smoothTransition.nonneg (1 - y * y)
    have h1 := Real.smoothTransition.le_one (1 - y * y)
    fin_cases k <;> simp [underRibbon, hill, abs_le] <;> constructor <;>
      linarith [hy.1, hy.2, hs.1, hs.2]
  have hlift : ∀ k q, Sum.elim (fun i => punctureLift g ∘ c i) (fun j => punctureLift g ∘ a j)
      k q = punctureLift g (Sum.elim c a k q) := fun k q => by
    cases k <;> rfl
  have hball' : punctureLift g '' L.1 ∩ φ '' standardBall =
      φ '' (ribbonCrossing ∩ standardBall) := by
    rw [himg _ subset_rfl, himg _ inter_subset_right, ← image_inter hlinj, hball]
  obtain ⟨k, τ, ε, lam, l, π, hcut, -, -⟩ := exists_isRibbonCut hp hinj
    (hbd.mono_left (image_subset_range _ _)) hco hcu he he
    (fun x hx s hs => ⟨(hover x hx s hs).1, by
      rw [hlift, (hover x hx s hs).2, heq (hover_mem x hx s hs)]
      rfl⟩)
    (fun y hy s hs => ⟨(hunder y hy s hs).1, by
      rw [hlift, (hunder y hy s hs).2, heq (hunder_mem y hy s hs)]
      rfl⟩) (by rw [hset]; exact hball')
  have hcut' : IsRibbonCut (fun i => punctureLift g ∘ c i) (fun j => punctureLift g ∘ a j) φ
      (fun _ => e) k τ ε lam l π := by
    have hfun : (![e, e, e, e] : Fin 4 → ℝ) = fun _ => e := by
      funext d
      fin_cases d <;> rfl
    rwa [hfun] at hcut
  -- each smoothing is a link
  have key : ∀ (d : Fin 4) (P : Set (EuclideanSpace ℝ (Fin 3))),
      P ∩ standardBall = turnRibbon d (d + 3) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        turnRibbon (d + 1) (d + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) →
      ∃ L' : Link V, L'.1 = L.1 \ ψ '' standardBall ∪ ψ '' (P ∩ standardBall) := by
    intro d P hP
    obtain ⟨n', m', c', a', -, hp', hset', -, -, -, -, -⟩ :=
      hcut'.exists_param_smoothing hp ⟨hsm, himm, hinj, hbd⟩ d (fun _ _ => ())
    rw [hset, himg _ subset_rfl, ← image_sdiff hlinj, ← hP, himg _ inter_subset_right,
      ← image_union] at hset'
    obtain ⟨hparam, hps⟩ := isLinkParam_punctureProj hp' hg (hset' ▸ image_subset_range _ _)
    refine ⟨⟨_, n', m', _, _, hparam, ?_⟩, rfl⟩
    rw [hps, hset', image_image]
    simp
  obtain ⟨LA, hA⟩ := key 2 ribbonASmoothing ribbonASmoothing_inter_standardBall
  obtain ⟨LB, hB⟩ := key 3 ribbonBSmoothing ribbonBSmoothing_inter_standardBall
  have hpart : ∀ {X B Y : Set (Sbar × ℝ)}, Y ⊆ B →
      ((X \ B) ∪ Y) ∩ B = Y ∧ ((X \ B) ∪ Y) \ B = X \ B := fun {X B Y} h =>
    ⟨by rw [union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 h],
      by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 h, union_empty]⟩
  refine ⟨LA, LB, hA, hB, ψ, hψ, hoff, ⟨n, m, c, a, h, hL, isCrossStrip_or_of_strip hco he hover,
    isCrossStrip_or_of_strip hcu he hunder⟩, hball, ?_, ?_, ?_, ?_⟩
  · rw [hA, (hpart (image_mono inter_subset_right)).1]
  · rw [hB, (hpart (image_mono inter_subset_right)).1]
  · rw [hA, (hpart (image_mono inter_subset_right)).2]
  · rw [hB, (hpart (image_mono inter_subset_right)).2]

end Skein.RogerYang.Quantum
