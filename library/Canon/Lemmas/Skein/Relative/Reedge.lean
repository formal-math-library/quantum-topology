/-
Replacing the end of a rectangle of a relative framed link by a band in an extension of the end.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Germ
import Canon.Lemmas.Skein.Relative.WingEnd

/-!
# A new edge for the end of a rectangle

Let `α` be an extension of the end `e` of the rectangle `a j` of a parametrised relative framed
link, with the edge `h₀` (`Skein.IsEndExtension`).  For a new smooth edge `h` with values in
`(-1, 1]`, which is the old one beyond some depth `η < ε`, the rectangle `a j` with its end
replaced by the part of `α` below `h` is again a rectangle of a parametrised relative framed
link; the framed point at that end becomes the arc `t ↦ α (0, edgeMap (h 0) t)`.

## Main results

* `Skein.IsRelLinkParam.isEndExtension_endGerm`: the end of a rectangle is an extension of
  itself, with the edge `1`.
* `Skein.IsEndExtension.mono`: an extension to a smaller depth.
* `Skein.IsRelLinkParam.update_endGerm_of_ends`: replacing one rectangle of a parametrised
  relative framed link, with new framed points.
* `Skein.IsEndExtension.isRelLinkParam_replaceEnd`: the rectangle with a new edge at its end
  parametrises a relative framed link.
* `Skein.IsEndExtension.bandSet_union_arcSet_replaceEnd`: the set which the new link sweeps out.
* `Skein.IsEndExtension.relBandIsotopic_replaceEnd`: a smooth family of extensions and of new
  edges gives an isotopy of bands.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The edge map with an edge above `-1` sends `[-1, 1]` onto `[-1, h]`. -/
theorem exists_edgeMap_eq {h : ℝ} (hh : -1 < h) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) h) :
    ∃ t ∈ Icc (-1 : ℝ) 1, edgeMap h t = τ :=
  ⟨_, div_mem_Icc_of_mem_Icc hh hτ, edgeMap_div hh τ⟩

/-- The change of the second variable which runs through the part of a rectangle below an edge
is smooth when the edge is. -/
theorem contDiff_edgeMap_comp {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => edgeMap (h q.1) q.2 := by
  simp only [edgeMap]
  fun_prop

/-- The derivative in the second variable of the change of variable below an edge. -/
theorem fderiv_edgeMap_comp_apply {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => edgeMap (h q.1) q.2) q (0, 1) = (h q.1 + 1) / 2 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => edgeMap (h q.1) q.2) q :=
    ((contDiff_edgeMap_comp hh).differentiable (by simp)) q
  have h1 : HasDerivAt (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hd' : HasFDerivAt (fun q : ℝ × ℝ => edgeMap (h q.1) q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => edgeMap (h q.1) q.2) q) ((q.1, q.2) : ℝ × ℝ) :=
    hd.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => edgeMap (h q.1) t)
      (fderiv ℝ (fun q : ℝ × ℝ => edgeMap (h q.1) q.2) q (0, 1)) q.2 :=
    hd'.comp_hasDerivAt q.2 h1
  have h3 : HasDerivAt (fun t : ℝ => edgeMap (h q.1) t) ((h q.1 + 1) / 2) q.2 := by
    simp only [edgeMap]
    have := ((hasDerivAt_id q.2).const_mul (h q.1 + 1)).add_const (h q.1 - 1) |>.div_const 2
    simpa using this
  exact h2.unique h3

/-- The change of variables `(s, t) ↦ (s, edgeMap (h s) t)` is an immersion within every set
with unique differentials, at the points where the edge is above `-1`. -/
theorem injective_fderivWithin_edgeMap {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {S : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hS : UniqueDiffWithinAt ℝ S q) (hq : -1 < h q.1) :
    Function.Injective
      (fderivWithin ℝ (fun q : ℝ × ℝ => ((q.1, edgeMap (h q.1) q.2) : ℝ × ℝ)) S q) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => edgeMap (h q.1) q.2) q :=
    ((contDiff_edgeMap_comp hh).differentiable (by simp)) q
  refine KRel.injective_fderivWithin_subband hS hd.differentiableWithinAt ?_
  rw [hd.fderivWithin hS, fderiv_edgeMap_comp_apply hh]
  linarith

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A map which agrees with a smooth map on each of two relatively open parts of a set that
cover it is smooth on the set. -/
theorem KRel.contMDiffOn_of_eqOn_cover {F f g : X → W} {S U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hcov : S ⊆ U ∪ V) (hf : ContMDiffOn 𝓘(ℝ, X) I ∞ f (S ∩ U))
    (hg : ContMDiffOn 𝓘(ℝ, X) I ∞ g (S ∩ V)) (hFf : ∀ x ∈ S ∩ U, F x = f x)
    (hFg : ∀ x ∈ S ∩ V, F x = g x) : ContMDiffOn 𝓘(ℝ, X) I ∞ F S := by
  intro x hx
  rcases hcov hx with hxU | hxV
  · rw [← contMDiffWithinAt_inter (hU.mem_nhds hxU)]
    exact (hf x ⟨hx, hxU⟩).congr hFf (hFf x ⟨hx, hxU⟩)
  · rw [← contMDiffWithinAt_inter (hV.mem_nhds hxV)]
    exact (hg x ⟨hx, hxV⟩).congr hFg (hFg x ⟨hx, hxV⟩)

/-- The differential within a set of a map which agrees with another map on the part of the
set in a neighbourhood of the point is the differential of the other map. -/
theorem KRel.mfderivWithin_eq_of_eqOn_nhds {F f : X → W} {S U : Set X} {x : X} (hU : U ∈ 𝓝 x)
    (hx : x ∈ S) (hFf : ∀ y ∈ S ∩ U, F y = f y) :
    mfderivWithin 𝓘(ℝ, X) I F S x = mfderivWithin 𝓘(ℝ, X) I f S x := by
  refine Filter.EventuallyEq.mfderivWithin_eq_of_mem ?_ hx
  filter_upwards [inter_mem_nhdsWithin S hU] with y hy using hFf y hy

/-- The differential of a smooth map within a subset with unique differentials is injective
where the differential within the set is. -/
theorem KRel.injective_mfderivWithin_of_subset {f : X → W} {S T : Set X} {x : X} (hST : S ⊆ T)
    (hS : UniqueDiffWithinAt ℝ S x) (hf : ContMDiffOn 𝓘(ℝ, X) I ∞ f T) (hx : x ∈ T)
    (h : Function.Injective (mfderivWithin 𝓘(ℝ, X) I f T x)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, X) I f S x) := by
  rw [mfderivWithin_subset hST hS.uniqueMDiffWithinAt
    ((hf x hx).mdifferentiableWithinAt (by simp))]
  exact h

end Glue

/-- A point of a rectangle lies in the set swept out by the rectangles. -/
theorem mem_arcSet_of_mem_rect {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) (j : Fin m)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : a j p ∈ arcSet a :=
  ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩

/-- A point of the set swept out by the rectangles is a point of one of them. -/
theorem exists_of_mem_arcSet {W : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → W} {x : W}
    (hx : x ∈ arcSet a) : ∃ j, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = x := by
  obtain ⟨j, s, t, h0, h1, ht, he⟩ := hx
  exact ⟨j, (s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, he⟩

/-- A rectangle read from one of its ends lies in the set swept out by the rectangles. -/
theorem endGerm_mem_arcSet {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : endGerm (a j) e q ∈ arcSet a := by
  rw [endGerm_eq_comp_endFlip]
  exact mem_arcSet_of_mem_rect a j (endFlip_mem hq)

/-- The rectangle with a replaced end, read from that end, is the replacement to the depth
`ε`. -/
theorem endGerm_replaceEnd_of_le {W : Type*} (a : ℝ × ℝ → W) (e : Bool) {ε : ℝ}
    (g : ℝ × ℝ → W) {q : ℝ × ℝ} (hq : q.1 ≤ ε) : endGerm (replaceEnd a e ε g) e q = g q := by
  rw [endGerm_eq_comp_endFlip, Function.comp_apply, replaceEnd, endFlip_endFlip, if_pos hq]

/-- The rectangle with a replaced end, read from that end, is the old rectangle beyond the
depth `ε`. -/
theorem endGerm_replaceEnd_of_lt {W : Type*} (a : ℝ × ℝ → W) (e : Bool) {ε : ℝ}
    (g : ℝ × ℝ → W) {q : ℝ × ℝ} (hq : ε < q.1) :
    endGerm (replaceEnd a e ε g) e q = endGerm a e q := by
  rw [endGerm_eq_comp_endFlip, Function.comp_apply, replaceEnd, endFlip_endFlip,
    if_neg (not_le.2 hq), endGerm_eq_comp_endFlip, Function.comp_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-- The rectangle of a smaller depth lies in the rectangle of a larger depth. -/
theorem rect_subset_of_le {ε ε' : ℝ} (h : ε' ≤ ε) :
    Icc (0 : ℝ) ε' ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 :=
  prod_mono (Icc_subset_Icc_right h) Subset.rfl

/-- Two rectangles of a parametrised relative framed link, read from ends, meet only when they
are the same rectangle, and then at the same point. -/
theorem IsRelLinkParam.eq_of_endGerm_eq {N : Set W} {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a)
    {j j' : Fin m} {e : Bool} {q p : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : endGerm (a j) e q = a j' p) :
    j = j' ∧ endFlip e q = p := by
  rw [endGerm_eq_comp_endFlip, Function.comp_apply] at h
  exact hp.2.2.2.2.1 j j' _ (endFlip_mem hq) _ hp' h

/-- **The end of a rectangle is an extension of itself.**  A rectangle of a parametrised
relative framed link, read from one of its ends to a depth `ε` with `0 < ε < 1`, is an extension
of that end with the constant edge `1`: no part of it lies above the edge. -/
theorem IsRelLinkParam.isEndExtension_endGerm {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    (j : Fin m) (e : Bool) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsEndExtension I b a j e ε (endGerm (a j) e) fun _ => 1 := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc hε).prod (uniqueDiffOn_Icc (by norm_num))
  have hsub := rect_subset_of_le hε1.le
  refine ⟨hε, hε1, (hp.contMDiffOn_endGerm j e).mono hsub, fun q hq => ?_,
    fun q hq q' hq' heq => ?_, fun q hq => ?_, contDiff_const,
    fun s _ => ⟨by norm_num, le_rfl⟩, fun s _ t _ => by rw [edgeMap_one],
    fun s _ τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩
  · exact KRel.injective_mfderivWithin_of_subset hsub (hD q hq) (hp.contMDiffOn_endGerm j e)
      (hsub hq) (hp.injective_mfderivWithin_endGerm j e (hsub hq))
  · have heq' : endGerm (a j) e q = a j (endFlip e q') :=
      heq.trans (congrFun (endGerm_eq_comp_endFlip (a j) e) q')
    have h10 := congrArg (endFlip e)
      (hp.eq_of_endGerm_eq (hsub hq) (endFlip_mem (hsub hq')) heq').2
    rwa [endFlip_endFlip, endFlip_endFlip] at h10
  · rw [endGerm_eq_comp_endFlip, Function.comp_apply]
    have h10 := (hp.2.2.2.2.2.2.1 j (endFlip e q) (endFlip_mem (hsub hq))).2
    simp only [regionBoundary, frontier_univ, univ_inter, empty_union] at h10
    rw [h10, endFlip_fst_eq_iff]
    exact ⟨fun h => h.resolve_right fun h1 => by linarith [hq.1.2], Or.inl⟩

/-- An extension of an end to the depth `ε` is an extension of the end to every smaller
positive depth, with the same edge. -/
theorem IsEndExtension.mono {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m}
    {e : Bool} {ε ε' : ℝ} {α : ℝ × ℝ → W} {h₀ : ℝ → ℝ} (hα : IsEndExtension I b a j e ε α h₀)
    (hε' : 0 < ε') (h : ε' ≤ ε) : IsEndExtension I b a j e ε' α h₀ := by
  have hsub := rect_subset_of_le h
  have hI : Icc (0 : ℝ) ε' ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc_right h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) ε' ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc hε').prod (uniqueDiffOn_Icc (by norm_num))
  exact ⟨hε', h.trans_lt hα.lt_one, hα.contMDiffOn.mono hsub,
    fun q hq => KRel.injective_mfderivWithin_of_subset hsub (hD q hq) hα.contMDiffOn (hsub hq)
      (hα.immersion q (hsub hq)),
    hα.injOn.mono hsub, fun q hq => hα.boundary q (hsub hq), hα.edge_contDiff,
    fun s hs => hα.edge_mem s (hI hs), fun s hs => hα.germ s (hI hs),
    fun s hs => hα.free s (hI hs)⟩

/-- The change of variables below an edge with values in `(-1, 1]` maps the rectangle of depth
`ε` into itself. -/
theorem mapsTo_edgeMap_rect {ε : ℝ} {h : ℝ → ℝ}
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) :
    MapsTo (fun q : ℝ × ℝ => ((q.1, edgeMap (h q.1) q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :=
  fun q hq => ⟨hq.1, Icc_subset_Icc_right (hhm q.1 hq.1).2 (edgeMap_mem_Icc (hhm q.1 hq.1).1 hq.2)⟩

section Extension

variable {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {ε : ℝ}
  {α : ℝ × ℝ → W} {h₀ h : ℝ → ℝ} {η : ℝ} {ξ : Fin k → ℝ → W}

/-- A point of an extension of an end is a point of the end, when it lies below the edge, or
misses the link. -/
theorem IsEndExtension.exists_eq_endGerm_or_notMem (hα : IsEndExtension I b a j e ε α h₀)
    {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) ε) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (∃ t ∈ Icc (-1 : ℝ) 1, α (s, τ) = endGerm (a j) e (s, t)) ∨
      α (s, τ) ∉ bandSet b ∪ arcSet a := by
  rcases le_or_gt τ (h₀ s) with h1 | h1
  · obtain ⟨t, ht, hte⟩ := exists_edgeMap_eq (hα.edge_mem s hs).1 ⟨hτ.1, h1⟩
    exact Or.inl ⟨t, ht, by rw [← hte]; exact hα.germ s hs t ht⟩
  · exact Or.inr (hα.free s hs τ ⟨h1, hτ.2⟩)

/-- Where the new edge is the old one, the part of an extension below the new edge is the old
end. -/
theorem IsEndExtension.reedge_eq_endGerm (hα : IsEndExtension I b a j e ε α h₀)
    (hhη : ∀ s ∈ Icc η ε, h s = h₀ s) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) (hqη : η ≤ q.1) :
    α (q.1, edgeMap (h q.1) q.2) = endGerm (a j) e q := by
  rw [hhη q.1 ⟨hqη, hq.1.2⟩]
  exact hα.germ q.1 hq.1 q.2 hq.2

/-- The part of an extension below a smooth edge is smooth. -/
theorem IsEndExtension.contMDiffOn_reedge (hα : IsEndExtension I b a j e ε α h₀)
    (hh : ContDiff ℝ ∞ h) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => α (q.1, edgeMap (h q.1) q.2))
      (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :=
  hα.contMDiffOn.comp (contDiff_fst.prodMk (contDiff_edgeMap_comp hh)).contMDiff.contMDiffOn
    (mapsTo_edgeMap_rect hhm)

/-- The part of an extension below a smooth edge is immersed. -/
theorem IsEndExtension.injective_mfderivWithin_reedge (hα : IsEndExtension I b a j e ε α h₀)
    (hh : ContDiff ℝ ∞ h) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
      (fun q : ℝ × ℝ => α (q.1, edgeMap (h q.1) q.2)) (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) q) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc hα.pos).prod (uniqueDiffOn_Icc (by norm_num))
  exact KRel.injective_mfderivWithin_comp_of_within hα.contMDiffOn hD (mapsTo_edgeMap_rect hhm)
    hq (((contDiff_fst.prodMk (contDiff_edgeMap_comp hh)).differentiable (by simp))
      q).differentiableWithinAt
    (injective_fderivWithin_edgeMap hh (hD q hq) (hhm q.1 hq.1).1)
    (hα.immersion _ (mapsTo_edgeMap_rect hhm hq))

/-- The part of an extension below an edge is injective. -/
theorem IsEndExtension.injOn_reedge (hα : IsEndExtension I b a j e ε α h₀)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) :
    InjOn (fun q : ℝ × ℝ => α (q.1, edgeMap (h q.1) q.2)) (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) := by
  intro q hq q' hq' heq
  have h1 := hα.injOn (mapsTo_edgeMap_rect hhm hq) (mapsTo_edgeMap_rect hhm hq') heq
  have h2 : q.1 = q'.1 := (Prod.ext_iff.1 h1).1
  have h3 : edgeMap (h q.1) q.2 = edgeMap (h q'.1) q'.2 := (Prod.ext_iff.1 h1).2
  rw [← h2] at h3
  refine Prod.ext h2 ?_
  rw [← div_edgeMap (hhm q.1 hq.1).1 q.2, h3, div_edgeMap (hhm q.1 hq.1).1 q'.2]

/-- Beyond the depth where the new edge is the old one, the rectangle with the replaced end is
the old rectangle. -/
theorem IsEndExtension.endGerm_replaceEnd_eq (hα : IsEndExtension I b a j e ε α h₀)
    (hhη : ∀ s ∈ Icc η ε, h s = h₀ s) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hqη : η ≤ q.1) :
    endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q =
      endGerm (a j) e q := by
  rcases le_or_gt q.1 ε with h1 | h1
  · rw [endGerm_replaceEnd_of_le _ _ _ h1]
    exact hα.reedge_eq_endGerm hhη ⟨⟨hq.1.1, h1⟩, hq.2⟩ hqη
  · exact endGerm_replaceEnd_of_lt _ _ _ h1

/-- The rectangle with the replaced end, read from that end, is smooth. -/
theorem IsEndExtension.contMDiffOn_endGerm_replaceEnd (hα : IsEndExtension I b a j e ε α h₀)
    (hp : IsRelLinkParam I univ ξ b a) (hh : ContDiff ℝ ∞ h)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) (hη : η < ε)
    (hhη : ∀ s ∈ Icc η ε, h s = h₀ s) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine KRel.contMDiffOn_of_eqOn_cover (U := {q : ℝ × ℝ | q.1 < ε}) (V := {q : ℝ × ℝ | η < q.1})
    (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
    (fun q _ => ?_) ((hα.contMDiffOn_reedge hh hhm).mono ?_)
    ((hp.contMDiffOn_endGerm j e).mono inter_subset_left)
    (fun q hq => endGerm_replaceEnd_of_le _ _ _ (le_of_lt hq.2))
    (fun q hq => hα.endGerm_replaceEnd_eq hhη hq.1 (le_of_lt hq.2))
  · rcases lt_or_ge q.1 ε with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (hη.trans_le h1)
  · exact fun q hq => ⟨⟨hq.1.1.1, le_of_lt hq.2⟩, hq.1.2⟩

/-- The rectangle with the replaced end, read from that end, is immersed. -/
theorem IsEndExtension.injective_mfderivWithin_endGerm_replaceEnd
    (hα : IsEndExtension I b a j e ε α h₀) (hp : IsRelLinkParam I univ ξ b a)
    (hh : ContDiff ℝ ∞ h) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) (hη : η < ε)
    (hhη : ∀ s ∈ Icc η ε, h s = h₀ s) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
      (endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q) := by
  rcases lt_or_ge q.1 ε with h1 | h1
  · have hU : {p : ℝ × ℝ | p.1 < ε} ∈ 𝓝 q :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds h1
    rw [KRel.mfderivWithin_eq_of_eqOn_nhds hU hq
      (fun y hy => endGerm_replaceEnd_of_le _ _ _ (le_of_lt hy.2))]
    have hset : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 < ε} =
        (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 < ε} := by
      ext p
      constructor
      · rintro ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
        exact ⟨⟨⟨h0, le_of_lt h3⟩, h2⟩, h3⟩
      · rintro ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
        exact ⟨⟨⟨h0, (le_of_lt h3).trans hα.lt_one.le⟩, h2⟩, h3⟩
    rw [← mfderivWithin_inter hU, hset, mfderivWithin_inter hU]
    exact hα.injective_mfderivWithin_reedge hh hhm ⟨⟨hq.1.1, h1.le⟩, hq.2⟩
  · have hV : {p : ℝ × ℝ | η < p.1} ∈ 𝓝 q :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (hη.trans_le h1)
    rw [KRel.mfderivWithin_eq_of_eqOn_nhds hV hq
      (fun y hy => hα.endGerm_replaceEnd_eq hhη hy.1 (le_of_lt hy.2))]
    exact hp.injective_mfderivWithin_endGerm j e hq

/-- A point of the rectangle with the replaced end is a point of the old rectangle or misses
the link. -/
theorem IsEndExtension.endGerm_replaceEnd_eq_or_notMem (hα : IsEndExtension I b a j e ε α h₀)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q = a j p) ∨
      endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q ∉
        bandSet b ∪ arcSet a := by
  rcases le_or_gt q.1 ε with h1 | h1
  · rw [endGerm_replaceEnd_of_le _ _ _ h1]
    have hs : q.1 ∈ Icc (0 : ℝ) ε := ⟨hq.1.1, h1⟩
    have hτ := Icc_subset_Icc_right (hhm q.1 hs).2 (edgeMap_mem_Icc (hhm q.1 hs).1 hq.2)
    rcases hα.exists_eq_endGerm_or_notMem hs hτ with ⟨t, ht, h3⟩ | h3
    · refine Or.inl ⟨endFlip e (q.1, t), endFlip_mem ⟨⟨hs.1, hs.2.trans hα.lt_one.le⟩, ht⟩, ?_⟩
      exact h3.trans (congrFun (endGerm_eq_comp_endFlip (a j) e) _)
    · exact Or.inr h3
  · refine Or.inl ⟨endFlip e q, endFlip_mem hq, ?_⟩
    rw [endGerm_replaceEnd_of_lt _ _ _ h1]
    exact congrFun (endGerm_eq_comp_endFlip (a j) e) _

/-- The rectangle with the replaced end, read from that end, is injective. -/
theorem IsEndExtension.injOn_endGerm_replaceEnd (hα : IsEndExtension I b a j e ε α h₀)
    (hp : IsRelLinkParam I univ ξ b a) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) :
    InjOn (endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      q.1 ≤ ε → ε < q'.1 →
      endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q ≠
        endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q' := by
    intro q hq q' hq' h1 h2 heq
    rw [endGerm_replaceEnd_of_le _ _ _ h1, endGerm_replaceEnd_of_lt _ _ _ h2] at heq
    have hs : q.1 ∈ Icc (0 : ℝ) ε := ⟨hq.1.1, h1⟩
    have hτ := Icc_subset_Icc_right (hhm q.1 hs).2 (edgeMap_mem_Icc (hhm q.1 hs).1 hq.2)
    rcases hα.exists_eq_endGerm_or_notMem hs hτ with ⟨t, ht, h3⟩ | h3
    · have hqt : ((q.1, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hs.1, hs.2.trans hα.lt_one.le⟩, ht⟩
      have h4 := hp.injOn_endGerm j e hq' hqt (heq.symm.trans h3)
      rw [h4] at h2
      exact absurd h2 (not_lt.2 h1)
    · exact h3 (Or.inr (heq ▸ endGerm_mem_arcSet a j e hq'))
  intro q hq q' hq' heq
  rcases le_or_gt q.1 ε with h1 | h1 <;> rcases le_or_gt q'.1 ε with h2 | h2
  · rw [endGerm_replaceEnd_of_le _ _ _ h1, endGerm_replaceEnd_of_le _ _ _ h2] at heq
    exact hα.injOn_reedge hhm ⟨⟨hq.1.1, h1⟩, hq.2⟩ ⟨⟨hq'.1.1, h2⟩, hq'.2⟩ heq
  · exact absurd heq (key q hq q' hq' h1 h2)
  · exact absurd heq.symm (key q' hq' q hq h2 h1)
  · rw [endGerm_replaceEnd_of_lt _ _ _ h1, endGerm_replaceEnd_of_lt _ _ _ h2] at heq
    exact hp.injOn_endGerm j e hq hq' heq

/-- The rectangle with the replaced end, read from that end, meets the boundary of the manifold
exactly in its two end lines. -/
theorem IsEndExtension.endGerm_replaceEnd_mem_boundary_iff
    (hα : IsEndExtension I b a j e ε α h₀) (hp : IsRelLinkParam I univ ξ b a)
    (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e q ∈ I.boundary W ↔
      q.1 = 0 ∨ q.1 = 1 := by
  rcases le_or_gt q.1 ε with h1 | h1
  · rw [endGerm_replaceEnd_of_le _ _ _ h1,
      hα.boundary _ (mapsTo_edgeMap_rect hhm ⟨⟨hq.1.1, h1⟩, hq.2⟩)]
    exact ⟨Or.inl, fun h2 => h2.resolve_right fun h3 => by linarith [hα.lt_one]⟩
  · rw [endGerm_replaceEnd_of_lt _ _ _ h1, endGerm_eq_comp_endFlip, Function.comp_apply]
    have h10 := (hp.2.2.2.2.2.2.1 j (endFlip e q) (endFlip_mem hq)).2
    simp only [regionBoundary, frontier_univ, univ_inter, empty_union] at h10
    rw [h10, endFlip_fst_eq_iff]

end Extension

/-- **Replacing one rectangle, with new framed points.**  Let `b`, `a` parametrise a relative
framed link, and let `B` be a map of the rectangle `[0, 1] × [-1, 1]` which is smooth, immersed
and injective there, lies in the region and meets its boundary exactly in its two end lines,
and misses the closed bands and the other rectangles.  Then the closed bands `b` and the
rectangles `a`, with the rectangle `a j` replaced by `B` read from the end `e`, parametrise a
relative framed link with the framed points `ξ'`, as soon as the ends of the new rectangles
are the framed points `ξ'` and every framed point `ξ' i` is such an end. -/
theorem IsRelLinkParam.update_endGerm_of_ends {N : Set W} {ξ ξ' : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (j : Fin m)
    (e : Bool) {B : ℝ × ℝ → W}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    (hinj : InjOn B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      B p ∈ N ∧ (B p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1))
    (hb : ∀ i s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b i (s, t) ≠ B p)
    (ha : ∀ j', j' ≠ j → ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j' p' ≠ B p)
    (hends : ∀ j', ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.update a j (endGerm B e) j' (0, t) = ξ' i (-t) ∧
        Function.update a j (endGerm B e) j' (1, t) = ξ' i' t)
    (hall : ∀ i, ∃ j', Function.update a j (endGerm B e) j' (0, 0) = ξ' i 0 ∨
      Function.update a j (endGerm B e) j' (1, 0) = ξ' i 0) :
    IsRelLinkParam I N ξ' b (Function.update a j (endGerm B e)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : MapsTo (endFlip e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq => endFlip_mem hq
  have hupd : Function.update a j (endGerm B e) j = B ∘ endFlip e := by
    rw [Function.update_self, endGerm_eq_comp_endFlip]
  have hne : ∀ j', j' ≠ j → Function.update a j (endGerm B e) j' = a j' :=
    fun j' hj' => Function.update_of_ne hj' _ _
  refine ⟨h1, h2, fun j' => ?_, fun j' p hp => ?_, fun j₁ j₂ p hp p' hp' heq => ?_,
    fun i j' s t ht p hp => ?_, fun j' p hp => ?_, hends, hall⟩
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd]
      exact hsm.comp (contDiff_endFlip e).contMDiff.contMDiffOn hmaps
    · rw [hne j' hj']
      exact h3 j'
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd]
      exact KRel.injective_mfderivWithin_comp_of_within hsm hD hmaps hp
        (((contDiff_endFlip e).differentiable (by simp)) p).differentiableWithinAt
        (injective_fderivWithin_endFlip e (hD p hp)) (himm _ (hmaps hp))
    · rw [hne j' hj']
      exact h4 j' p hp
  · by_cases hj₁ : j₁ = j <;> by_cases hj₂ : j₂ = j
    · subst hj₁
      subst hj₂
      rw [hupd, Function.comp_apply, Function.comp_apply] at heq
      have h10 := congrArg (endFlip e) (hinj (hmaps hp) (hmaps hp') heq)
      rw [endFlip_endFlip, endFlip_endFlip] at h10
      exact ⟨rfl, h10⟩
    · subst hj₁
      rw [hupd, hne j₂ hj₂, Function.comp_apply] at heq
      exact absurd heq.symm (ha j₂ hj₂ p' hp' _ (hmaps hp))
    · subst hj₂
      rw [hupd, hne j₁ hj₁, Function.comp_apply] at heq
      exact absurd heq (ha j₁ hj₁ p hp _ (hmaps hp'))
    · rw [hne j₁ hj₁, hne j₂ hj₂] at heq
      exact h5 j₁ j₂ p hp p' hp' heq
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd, Function.comp_apply]
      exact hb i s t ht _ (hmaps hp)
    · rw [hne j' hj']
      exact h6 i j' s t ht p hp
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd, Function.comp_apply]
      obtain ⟨h10, h11⟩ := hbd _ (hmaps hp)
      exact ⟨h10, h11.trans (endFlip_fst_eq_iff e p)⟩
    · rw [hne j' hj']
      exact h7 j' p hp

/-- **A new edge gives a parametrised relative framed link.**  Let `α` be an extension of the
end `e` of the rectangle `a j`, with the edge `h₀`, and let this end be the framed point `ξ i`.
Let `h` be a smooth edge with values in `(-1, 1]` on `[0, ε]` which is the old edge `h₀` on
`[η, ε]`, for some `η < ε`.  Then the closed bands `b` and the rectangles `a`, with the end `e`
of `a j` replaced to the depth `ε` by the part of `α` below the edge `h`, parametrise a relative
framed link with the framed points `ξ'`, where `ξ' i` is the arc `t ↦ α (0, edgeMap (h 0) t)`
and the other framed points are those of `ξ`. -/
theorem IsEndExtension.isRelLinkParam_replaceEnd {ξ ξ' : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {ε : ℝ}
    {α : ℝ × ℝ → W} {h₀ : ℝ → ℝ} (hα : IsEndExtension I b a j e ε α h₀)
    (hξ : IsFramedPoints I univ ξ) (hp : IsRelLinkParam I univ ξ b a) {i : Fin k}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1)
    {η : ℝ} (hη : η < ε) (hhη : ∀ s ∈ Icc η ε, h s = h₀ s)
    (hξi : ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = α (0, edgeMap (h 0) t))
    (hξ' : ∀ i', i' ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i' t = ξ i' t) :
    IsRelLinkParam I univ ξ' b
      (Function.update a j (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2))) := by
  classical
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  obtain ⟨-, -, -, -, h5, h6, -, h8, h9⟩ := id hp
  -- a rectangle through a point of the framed point `ξ i` is the rectangle `a j`
  have hkey : ∀ j' p, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → ∀ t ∈ Icc (-1 : ℝ) 1,
      a j' p = ξ i t → j' = j ∧ p = endFlip e (0, t) := by
    intro j' p hp' t ht h1
    rw [← hje t ht] at h1
    obtain ⟨h2, h3⟩ := hp.eq_of_endGerm_eq (m0 t ht) hp' h1.symm
    exact ⟨h2.symm, h3.symm⟩
  -- the ends of the new rectangle
  have hnew : ∀ i₀ i₁, (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i₀ (-t) ∧ a j (1, t) = ξ i₁ t) →
      ∀ t ∈ Icc (-1 : ℝ) 1,
        replaceEnd (a j) e ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (0, t) = ξ' i₀ (-t) ∧
        replaceEnd (a j) e ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (1, t) = ξ' i₁ t := by
    intro i₀ i₁ hii t ht
    cases e
    · have hi₀ : i₀ = i := by
        have h1 := (hii 0 h00).1
        have h2 := hje 0 h00
        rw [endGerm_false] at h2
        exact (hξ.2.2.1 i₀ i (-0) (hneg 0 h00) 0 h00 (by rw [← h1, ← h2, neg_zero])).1
      have hi₁ : i₁ ≠ i := by
        intro h1
        have h2 := (hkey j (1, t) (m1 t ht) t ht (by rw [(hii t ht).2, h1])).2
        have h3 : (1 : ℝ) = 0 := (Prod.ext_iff.1 h2).1
        exact one_ne_zero h3
      constructor
      · have h1 : replaceEnd (a j) false ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (0, t) =
            α (0, edgeMap (h 0) (-t)) := if_pos hα.pos.le
        rw [h1, hi₀, hξi (-t) (hneg t ht)]
      · have h1 : replaceEnd (a j) false ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (1, t) =
            a j (1, t) := if_neg (not_le.2 hα.lt_one)
        rw [h1, (hii t ht).2, hξ' i₁ hi₁ t ht]
    · have hi₁ : i₁ = i := by
        have h1 := (hii 0 h00).2
        have h2 := hje 0 h00
        rw [endGerm_true, sub_zero] at h2
        exact (hξ.2.2.1 i₁ i 0 h00 0 h00 (by rw [← h1, ← h2])).1
      have hi₀ : i₀ ≠ i := by
        intro h1
        have h2 := (hkey j (0, t) (m0 t ht) (-t) (hneg t ht) (by rw [(hii t ht).1, h1])).2
        have h3 : (0 : ℝ) = 1 - 0 := (Prod.ext_iff.1 h2).1
        norm_num at h3
      constructor
      · have h1 : replaceEnd (a j) true ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (0, t) =
            a j (0, t) := if_neg (by
              change ¬ ((1 : ℝ) - 0 ≤ ε)
              rw [sub_zero]
              exact not_le.2 hα.lt_one)
        rw [h1, (hii t ht).1, hξ' i₀ hi₀ (-t) (hneg t ht)]
      · have h1 : replaceEnd (a j) true ε (fun q => α (q.1, edgeMap (h q.1) q.2)) (1, t) =
            α ((1 : ℝ) - 1, edgeMap (h ((1 : ℝ) - 1)) t) := if_pos (by
              change (1 : ℝ) - 1 ≤ ε
              rw [sub_self]
              exact hα.pos.le)
        rw [h1, sub_self, hi₁, hξi t ht]
  have ha' : replaceEnd (a j) e ε (fun q => α (q.1, edgeMap (h q.1) q.2)) =
      endGerm (endGerm (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)) e) e :=
    (endGerm_endGerm _ e).symm
  rw [ha']
  refine hp.update_endGerm_of_ends j e (hα.contMDiffOn_endGerm_replaceEnd hp hh hhm hη hhη)
    (fun p hp' => hα.injective_mfderivWithin_endGerm_replaceEnd hp hh hhm hη hhη hp')
    (hα.injOn_endGerm_replaceEnd hp hhm) (fun p hp' => ⟨mem_univ _, ?_⟩)
    (fun i' s t ht p hp' => ?_) (fun j' hj' p' hp'' p hp' => ?_) (fun j' => ?_) (fun i' => ?_)
  · simp only [regionBoundary, frontier_univ, univ_inter, empty_union]
    exact hα.endGerm_replaceEnd_mem_boundary_iff hp hhm hp'
  · rcases hα.endGerm_replaceEnd_eq_or_notMem hhm hp' with ⟨p₀, hp₀, h1⟩ | h1
    · rw [h1]
      exact h6 i' j s t ht p₀ hp₀
    · exact fun h2 => h1 (Or.inl ⟨i', s, t, ht, h2⟩)
  · rcases hα.endGerm_replaceEnd_eq_or_notMem hhm hp' with ⟨p₀, hp₀, h1⟩ | h1
    · rw [h1]
      exact fun h2 => hj' (h5 j' j p' hp'' p₀ hp₀ h2).1
    · exact fun h2 => h1 (Or.inr (h2 ▸ mem_arcSet_of_mem_rect a j' hp''))
  · rw [← ha']
    by_cases hj' : j' = j
    · subst hj'
      obtain ⟨i₀, i₁, hii⟩ := h8 j'
      exact ⟨i₀, i₁, fun t ht => by rw [Function.update_self]; exact hnew i₀ i₁ hii t ht⟩
    · obtain ⟨i₀, i₁, hii⟩ := h8 j'
      refine ⟨i₀, i₁, fun t ht => ?_⟩
      rw [Function.update_of_ne hj']
      have hi₀ : i₀ ≠ i := fun h1 =>
        hj' (hkey j' (0, t) (m0 t ht) (-t) (hneg t ht) (by rw [(hii t ht).1, h1])).1
      have hi₁ : i₁ ≠ i := fun h1 =>
        hj' (hkey j' (1, t) (m1 t ht) t ht (by rw [(hii t ht).2, h1])).1
      rw [hξ' i₀ hi₀ (-t) (hneg t ht), hξ' i₁ hi₁ t ht]
      exact hii t ht
  · rw [← ha']
    obtain ⟨j', hj'⟩ := h9 i'
    refine ⟨j', ?_⟩
    by_cases hjj : j' = j
    · subst hjj
      obtain ⟨i₀, i₁, hii⟩ := h8 j'
      rw [Function.update_self]
      have hn := hnew i₀ i₁ hii 0 h00
      rw [neg_zero] at hn
      refine hj'.imp (fun h1 => ?_) fun h1 => ?_
      · have h2 : i₀ = i' :=
          (hξ.2.2.1 i₀ i' (-0) (hneg 0 h00) 0 h00 (by rw [← h1, (hii 0 h00).1])).1
        rw [← h2]
        exact hn.1
      · have h2 : i₁ = i' := (hξ.2.2.1 i₁ i' 0 h00 0 h00 (by rw [← h1, (hii 0 h00).2])).1
        rw [← h2]
        exact hn.2
    · rw [Function.update_of_ne hjj]
      have hi' : i' ≠ i := by
        rintro rfl
        rcases hj' with h1 | h1
        · exact hjj (hkey j' (0, 0) (m0 0 h00) 0 h00 h1).1
        · exact hjj (hkey j' (1, 0) (m1 0 h00) 0 h00 h1).1
      rw [hξ' i' hi' 0 h00]
      exact hj'

/-- **The set swept out after a change of edge.**  Let `α` be an extension of the end `e` of
the rectangle `a j`, and let `h` be an edge with values in `(-1, 1]` on `[0, ε]`.  The closed
bands `b` and the rectangles `a`, with the end `e` of `a j` replaced to the depth `ε` by the
part of `α` below `h`, sweep out the old link without the part of `α` above the edge `h`,
together with the part of `α` below the edge `h`. -/
theorem IsEndExtension.bandSet_union_arcSet_replaceEnd {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {ε : ℝ}
    {α : ℝ × ℝ → W} {h₀ : ℝ → ℝ} (hα : IsEndExtension I b a j e ε α h₀)
    (hp : IsRelLinkParam I univ ξ b a)
    {h : ℝ → ℝ} (hhm : ∀ s ∈ Icc (0 : ℝ) ε, h s ∈ Ioc (-1 : ℝ) 1) :
    bandSet b ∪
        arcSet (Function.update a j (replaceEnd (a j) e ε fun q => α (q.1, edgeMap (h q.1) q.2)))
      = ((bandSet b ∪ arcSet a) \ α '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ h q.1 < q.2}) ∪
        α '' {q | q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∧ q.2 ≤ h q.1} := by
  classical
  have hR : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) ε → t ∈ Icc (-1 : ℝ) 1 →
      ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun hs ht => ⟨⟨hs.1, hs.2.trans hα.lt_one.le⟩, ht⟩
  -- a point of the extension above the new edge is not on a closed band, and it is on a
  -- rectangle only as a point of the old end
  have habove : ∀ q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1, α q ∉ bandSet b ∧
      ∀ j' p, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → a j' p = α q →
        j' = j ∧ (endFlip e p).1 ≤ ε := by
    intro q hq
    rcases hα.exists_eq_endGerm_or_notMem hq.1 hq.2 with ⟨t, ht, h3⟩ | h3
    · have h3' : α q = a j (endFlip e (q.1, t)) :=
        h3.trans (congrFun (endGerm_eq_comp_endFlip (a j) e) _)
      refine ⟨?_, fun j' p hp' h4 => ?_⟩
      · rintro ⟨i', s, t', ht', h5⟩
        exact hp.2.2.2.2.2.1 i' j s t' ht' _ (endFlip_mem (hR hq.1 ht)) (h5.trans h3')
      · obtain ⟨h5, h6⟩ := hp.2.2.2.2.1 j' j p hp' _ (endFlip_mem (hR hq.1 ht)) (h4.trans h3')
        refine ⟨h5, ?_⟩
        rw [h6, endFlip_endFlip]
        exact hq.1.2
    · exact ⟨fun h4 => h3 (Or.inl h4),
        fun j' p hp' h4 => absurd (Or.inr (h4 ▸ mem_arcSet_of_mem_rect a j' hp')) h3⟩
  ext x
  constructor
  · rintro (hx | hx)
    · refine Or.inl ⟨Or.inl hx, ?_⟩
      rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact (habove q hq).1 hx
    · obtain ⟨j', p, hp', rfl⟩ := exists_of_mem_arcSet hx
      by_cases hj' : j' = j
      · subst hj'
        rw [Function.update_self]
        by_cases hd : (endFlip e p).1 ≤ ε
        · right
          rw [replaceEnd, if_pos hd]
          have hq : endFlip e p ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 :=
            ⟨⟨(endFlip_mem hp').1.1, hd⟩, (endFlip_mem hp').2⟩
          exact ⟨_, ⟨mapsTo_edgeMap_rect hhm hq, (edgeMap_mem_Icc (hhm _ hq.1).1 hq.2).2⟩, rfl⟩
        · left
          rw [replaceEnd, if_neg hd]
          refine ⟨Or.inr (mem_arcSet_of_mem_rect a j' hp'), ?_⟩
          rintro ⟨q, ⟨hq, -⟩, h1⟩
          exact hd ((habove q hq).2 j' p hp' h1.symm).2
      · rw [Function.update_of_ne hj']
        refine Or.inl ⟨Or.inr (mem_arcSet_of_mem_rect a j' hp'), ?_⟩
        rintro ⟨q, ⟨hq, -⟩, h1⟩
        exact hj' ((habove q hq).2 j' p hp' h1.symm).1
  · rintro (⟨hx, hnx⟩ | ⟨q, ⟨hq, hle⟩, rfl⟩)
    · rcases hx with hx | hx
      · exact Or.inl hx
      · obtain ⟨j', p, hp', rfl⟩ := exists_of_mem_arcSet hx
        right
        by_cases hj' : j' = j
        · subst hj'
          by_cases hd : (endFlip e p).1 ≤ ε
          · have hq : endFlip e p ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 :=
              ⟨⟨(endFlip_mem hp').1.1, hd⟩, (endFlip_mem hp').2⟩
            have h1 : a j' p =
                α ((endFlip e p).1, edgeMap (h₀ (endFlip e p).1) (endFlip e p).2) := by
              rw [hα.germ _ hq.1 _ hq.2, endGerm_eq_comp_endFlip, Function.comp_apply,
                endFlip_endFlip]
            have hτ := mapsTo_edgeMap_rect hα.edge_mem hq
            have h2 : edgeMap (h₀ (endFlip e p).1) (endFlip e p).2 ≤ h (endFlip e p).1 := by
              by_contra hlt
              exact hnx ⟨_, ⟨hτ, not_le.1 hlt⟩, h1.symm⟩
            obtain ⟨t', ht', h3⟩ := exists_edgeMap_eq (hhm _ hq.1).1 ⟨hτ.2.1, h2⟩
            have h4 : Function.update a j' (replaceEnd (a j') e ε
                fun q => α (q.1, edgeMap (h q.1) q.2)) j' (endFlip e ((endFlip e p).1, t')) =
                a j' p := by
              rw [Function.update_self, replaceEnd, endFlip_endFlip, if_pos hq.1.2, h1]
              exact congrArg (fun τ => α ((endFlip e p).1, τ)) h3
            rw [← h4]
            exact mem_arcSet_of_mem_rect _ j' (endFlip_mem (hR hq.1 ht'))
          · have h4 : Function.update a j' (replaceEnd (a j') e ε
                fun q => α (q.1, edgeMap (h q.1) q.2)) j' p = a j' p := by
              rw [Function.update_self, replaceEnd, if_neg hd]
            rw [← h4]
            exact mem_arcSet_of_mem_rect _ j' hp'
        · have h4 : Function.update a j (replaceEnd (a j) e ε
              fun q => α (q.1, edgeMap (h q.1) q.2)) j' p = a j' p := by
            rw [Function.update_of_ne hj']
          rw [← h4]
          exact mem_arcSet_of_mem_rect _ j' hp'
    · right
      obtain ⟨t', ht', h3⟩ := exists_edgeMap_eq (hhm q.1 hq.1).1 ⟨hq.2.1, hle⟩
      have h4 : Function.update a j (replaceEnd (a j) e ε
          fun q => α (q.1, edgeMap (h q.1) q.2)) j (endFlip e (q.1, t')) = α q := by
        rw [Function.update_self, replaceEnd, endFlip_endFlip, if_pos hq.1.2]
        exact congrArg (fun τ => α (q.1, τ)) h3
      rw [← h4]
      exact mem_arcSet_of_mem_rect _ j (endFlip_mem (hR hq.1 ht'))

/-- **A family of new edges is an isotopy of bands.**  Let `b u`, `a u` be a smooth family of
parametrised relative framed links with the framed points `ξ`, whose rectangles `a u j` have the
framed point `ξ i` as their end `e`.  Let `α u` be extensions of these ends, with one edge `h₀`,
smooth in `u` jointly with the point of the rectangle `[0, ε] × [-1, 1]`, and let `h u` be
edges, smooth in `u` jointly with the depth, with values in `(-1, 1]` on `[0, ε]` and equal to
`h₀` on `[η, ε]`, for some `η < ε`.  If the arcs `t ↦ α u (0, edgeMap (h u 0) t)` are one arc
`ξ' i`, and the other arcs of `ξ'` are those of `ξ`, then the links with the new ends at `u = 0`
and at `u = 1` are joined by an isotopy of bands with the framed points `ξ'`.  The hypotheses are
asked for `u` in `[0, 1]` only. -/
theorem IsEndExtension.relBandIsotopic_replaceEnd {ξ ξ' : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) {j : Fin m} {e : Bool} {i : Fin k}
    (hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a u j) e (0, t) = ξ i t)
    {ε : ℝ} {α : ℝ → ℝ × ℝ → W}
    (hαs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => α q.1 q.2)
      (Icc 0 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)))
    {h₀ : ℝ → ℝ} (hα : ∀ u ∈ Icc (0 : ℝ) 1, IsEndExtension I (b u) (a u) j e ε (α u) h₀)
    {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hhm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε, h u s ∈ Ioc (-1 : ℝ) 1)
    {η : ℝ} (hη : η < ε) (hhη : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc η ε, h u s = h₀ s)
    (hξi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = α u (0, edgeMap (h u 0) t))
    (hξ' : ∀ i', i' ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i' t = ξ i' t) :
    Directed.RelBandIsotopic I univ ξ'
      (bandSet (b 0) ∪ arcSet (Function.update (a 0) j
        (replaceEnd (a 0 j) e ε fun q => α 0 (q.1, edgeMap (h 0 q.1) q.2))))
      (bandSet (b 1) ∪ arcSet (Function.update (a 1) j
        (replaceEnd (a 1 j) e ε fun q => α 1 (q.1, edgeMap (h 1 q.1) q.2)))) := by
  classical
  obtain ⟨hb1, ha1, hp1⟩ := hba
  -- the time, clamped to `[0, 1]`
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφm : ∀ u, φ u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hφ0 : φ 0 = 0 := Real.smoothTransition.zero
  have hφ1 : φ 1 = 1 := Real.smoothTransition.one
  have hslice : ∀ u, ContDiff ℝ ∞ (h u) :=
    fun u => hh.comp (contDiff_const.prodMk contDiff_id)
  -- the family of the new rectangles, read from the end, is smooth
  have hfam : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun x : ℝ × ℝ × ℝ =>
      endGerm (replaceEnd (a x.1 j) e ε fun q => α x.1 (q.1, edgeMap (h x.1 q.1) q.2)) e x.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    have hH : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => h x.1 x.2.1 :=
      hh.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => edgeMap (h x.1 x.2.1) x.2.2 := by
      simp only [edgeMap]
      exact (((hH.add contDiff_const).mul (contDiff_snd.comp contDiff_snd)).add
        (hH.sub contDiff_const)).div_const 2
    have hρ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
        ((x.1, x.2.1, edgeMap (h x.1 x.2.1) x.2.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hE)
    have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((x.1, endFlip e x.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)
    refine KRel.contMDiffOn_of_eqOn_cover (U := {x : ℝ × ℝ × ℝ | x.2.1 < ε})
      (V := {x : ℝ × ℝ × ℝ | η < x.2.1})
      (f := fun x : ℝ × ℝ × ℝ => α x.1 (x.2.1, edgeMap (h x.1 x.2.1) x.2.2))
      (g := fun x : ℝ × ℝ × ℝ => a x.1 j (endFlip e x.2))
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) (fun x _ => ?_)
      (hαs.comp hρ.contMDiff.contMDiffOn fun x hx => ?_)
      (((ha1 j).comp hσ.contMDiff.contMDiffOn fun x hx => ?_).mono inter_subset_left)
      (fun x hx => endGerm_replaceEnd_of_le _ _ _ (le_of_lt hx.2)) (fun x hx => ?_)
    · rcases lt_or_ge x.2.1 ε with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hη.trans_le h1)
    · have hs : x.2.1 ∈ Icc (0 : ℝ) ε := ⟨hx.1.2.1.1, le_of_lt hx.2⟩
      exact ⟨hx.1.1, hs, Icc_subset_Icc_right (hhm x.1 hx.1.1 x.2.1 hs).2
        (edgeMap_mem_Icc (hhm x.1 hx.1.1 x.2.1 hs).1 hx.1.2.2)⟩
    · exact ⟨mem_univ _, endFlip_mem hx.2⟩
    · rw [(hα x.1 hx.1.1).endGerm_replaceEnd_eq (hhη x.1 hx.1.1) hx.1.2 (le_of_lt hx.2),
        endGerm_eq_comp_endFlip, Function.comp_apply]
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((φ x.1, x.2) : ℝ × ℝ × ℝ) :=
    (hφsm.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨n, m, fun u => b (φ u), fun u => Function.update (a (φ u)) j
    (replaceEnd (a (φ u) j) e ε fun q => α (φ u) (q.1, edgeMap (h (φ u) q.1) q.2)),
    fun i' => (hb1 i').comp hc.contMDiff, fun j' => ?_, fun u _ => ?_, ?_, ?_⟩
  · by_cases hj' : j' = j
    · subst hj'
      have hc' : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((φ x.1, endFlip e x.2) : ℝ × ℝ × ℝ) :=
        (hφsm.comp contDiff_fst).prodMk ((contDiff_endFlip e).comp contDiff_snd)
      have h1 := hfam.comp hc'.contMDiff.contMDiffOn
        (s := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) fun x hx => ⟨hφm x.1, endFlip_mem hx.2⟩
      refine h1.congr fun x _ => ?_
      simp only [Function.update_self, Function.comp_apply, endGerm_eq_comp_endFlip,
        endFlip_endFlip]
    · refine ((ha1 j').comp hc.contMDiff.contMDiffOn fun x hx => ⟨mem_univ _, hx.2⟩).congr
        fun x _ => ?_
      simp only [Function.comp_apply, Function.update_of_ne hj']
  · exact (hα (φ u) (hφm u)).isRelLinkParam_replaceEnd hξ (hp1 (φ u) (hφm u))
      (hje (φ u) (hφm u)) (hslice (φ u)) (hhm (φ u) (hφm u)) hη (hhη (φ u) (hφm u))
      (hξi (φ u) (hφm u)) hξ'
  · simp only [hφ0]
  · simp only [hφ1]

end Skein
