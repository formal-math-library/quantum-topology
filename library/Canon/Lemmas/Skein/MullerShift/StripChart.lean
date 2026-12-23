/-
Coordinates on the thickening of a strip along the boundary.
-/
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps supported over a strip at the boundary

Smooth coordinates `(x, θ)`, `0 ≤ x < 1`, of an open piece of a surface along the boundary give
coordinates `(x, θ + h i) ∈ ℝ × ℂ` of the piece of the thickened surface over it, `h` the height.
A map of these coordinates which moves only a compact set extends by the identity.

## Main definitions and statements

* `Skein.IsStripChart`: such coordinates, with `Skein.stripExtend`, the extension of a map.
* `Skein.IsInteriorDiffeotopy.conj`: an interior diffeotopy conjugated by a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates of the thickened strip. -/
def stripBox : Set (ℝ × ℂ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1}

/-- `k` and `e` are inverse smooth coordinates of the open set `O` of the surface, with values in
the strip `0 ≤ x < 1`, in which the boundary is `x = 0`. -/
structure IsStripChart (O : Set S) (k : S → ℝ × ℝ) (e : ℝ × ℝ → S) : Prop where
  isOpen : IsOpen O
  contMDiffOn_toCoord : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ k O
  contMDiffOn_ofCoord : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ e (Ico 0 1 ×ˢ univ)
  ofCoord_mem : ∀ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ), e q ∈ O ∧ k (e q) = q
  toCoord_mem : ∀ x ∈ O, k x ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ e (k x) = x
  boundary_iff : ∀ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ), e q ∈ (𝓡∂ 2).boundary S ↔ q.1 = 0

/-- The coordinates of a point of the thickened surface. -/
def toStripBox (k : S → ℝ × ℝ) (y : S × ℝ) : ℝ × ℂ :=
  ((k y.1).1, ((k y.1).2 : ℂ) + (y.2 : ℂ) * Complex.I)

/-- The point of the thickened surface with given coordinates. -/
def ofStripBox (e : ℝ × ℝ → S) (p : ℝ × ℂ) : S × ℝ :=
  (e (p.1, p.2.re), p.2.im)

open scoped Classical in
/-- The extension by the identity of a map of the coordinates of the thickened strip. -/
def stripExtend (O : Set S) (k : S → ℝ × ℝ) (e : ℝ × ℝ → S) (F : ℝ × ℂ → ℝ × ℂ) (y : S × ℝ) :
    S × ℝ :=
  if y.1 ∈ O then ofStripBox e (F (toStripBox k y)) else y

namespace IsStripChart

variable {O : Set S} {k : S → ℝ × ℝ} {e : ℝ × ℝ → S} {F G : ℝ × ℂ → ℝ × ℂ} {K : Set (ℝ × ℂ)}
  {p : ℝ × ℂ} {y : S × ℝ}

theorem toStripBox_mem (h : IsStripChart O k e) (hy : y.1 ∈ O) :
    toStripBox k y ∈ stripBox ∧ ofStripBox e (toStripBox k y) = y := by
  obtain ⟨hk, he⟩ := h.toCoord_mem _ hy
  refine ⟨hk.1, Prod.ext ?_ (by simp [ofStripBox, toStripBox])⟩
  simp [ofStripBox, toStripBox, he]

theorem ofStripBox_mem (h : IsStripChart O k e) (hp : p ∈ stripBox) :
    (ofStripBox e p).1 ∈ O ∧ toStripBox k (ofStripBox e p) = p := by
  obtain ⟨ho, hk⟩ := h.ofCoord_mem (p.1, p.2.re) ⟨hp, mem_univ _⟩
  refine ⟨ho, ?_⟩
  simp [ofStripBox, toStripBox, hk]

theorem contMDiffOn_toStripBox (h : IsStripChart O k e) :
    ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ (toStripBox k) (Prod.fst ⁻¹' O) := by
  have h1 : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : S × ℝ => k y.1)
      (Prod.fst ⁻¹' O) :=
    h.contMDiffOn_toCoord.comp contMDiffOn_fst fun y hy => hy
  have hL : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.1.2 : ℂ) + (q.2 : ℂ) * Complex.I) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  exact hL.contMDiff.comp_contMDiffOn (h1.prodMk_space contMDiffOn_snd)

theorem contMDiffOn_ofStripBox (h : IsStripChart O k e) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (ofStripBox e) stripBox :=
  (h.contMDiffOn_ofCoord.comp (contDiff_fst.prodMk
    (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
    fun _ hp => ⟨hp, mem_univ _⟩).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd).contMDiff.contMDiffOn

theorem ofStripBox_mem_boundary_iff (h : IsStripChart O k e) (hp : p ∈ stripBox) :
    ofStripBox e p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 := by
  rw [TangleStack.mem_boundary_prod_real_iff]
  exact h.boundary_iff (p.1, p.2.re) ⟨hp, mem_univ _⟩

/-- A point of the strip whose coordinates the map does not move is not moved by the extension. -/
theorem stripExtend_eq_self (h : IsStripChart O k e)
    (hy : y.1 ∈ O → F (toStripBox k y) = toStripBox k y) : stripExtend O k e F y = y := by
  unfold stripExtend
  split_ifs with hO
  · rw [hy hO, (h.toStripBox_mem hO).2]
  · rfl

theorem stripExtend_ofStripBox (h : IsStripChart O k e) (hp : p ∈ stripBox) :
    stripExtend O k e F (ofStripBox e p) = ofStripBox e (F p) := by
  obtain ⟨ho, hk⟩ := h.ofStripBox_mem hp
  simp only [stripExtend, if_pos ho, hk]

theorem stripExtend_stripExtend (h : IsStripChart O k e) (hF : MapsTo F stripBox stripBox)
    (hFG : ∀ p ∈ stripBox, G (F p) = p) (y : S × ℝ) :
    stripExtend O k e G (stripExtend O k e F y) = y := by
  by_cases hy : y.1 ∈ O
  · obtain ⟨hk, he⟩ := h.toStripBox_mem hy
    conv_lhs => rw [← he, h.stripExtend_ofStripBox hk, h.stripExtend_ofStripBox (hF hk), hFG _ hk]
    exact he
  · simp [stripExtend, hy]

theorem injective_stripExtend (h : IsStripChart O k e) (hF : MapsTo F stripBox stripBox)
    (hinj : InjOn F stripBox) : Injective (stripExtend O k e F) := by
  intro y y' he
  by_cases hy : y.1 ∈ O <;> by_cases hy' : y'.1 ∈ O
  · obtain ⟨hk, hky⟩ := h.toStripBox_mem hy
    obtain ⟨hk', hky'⟩ := h.toStripBox_mem hy'
    rw [← hky, ← hky', h.stripExtend_ofStripBox hk, h.stripExtend_ofStripBox hk'] at he
    have := congrArg (toStripBox k) he
    rw [(h.ofStripBox_mem (hF hk)).2, (h.ofStripBox_mem (hF hk')).2] at this
    rw [← hky, ← hky', hinj hk hk' this]
  · have h1 : stripExtend O k e F y' = y' := if_neg hy'
    rw [h1, stripExtend, if_pos hy] at he
    exact absurd (he ▸ (h.ofStripBox_mem (hF (h.toStripBox_mem hy).1)).1) hy'
  · have h1 : stripExtend O k e F y = y := if_neg hy
    rw [h1, stripExtend, if_pos hy'] at he
    exact absurd (he.symm ▸ (h.ofStripBox_mem (hF (h.toStripBox_mem hy').1)).1) hy
  · simpa [stripExtend, hy, hy'] using he

variable [T2Space S]

/-- Near a point off the image of the moved set the extension is the identity. -/
theorem stripExtend_eventuallyEq (h : IsStripChart O k e) (hK : IsCompact K)
    (hKB : K ⊆ stripBox) (hid : ∀ p ∈ stripBox, p ∉ K → F p = p) (hy : y.1 ∉ O) :
    stripExtend O k e F =ᶠ[𝓝 y] id := by
  have hKc : IsClosed (ofStripBox e '' K) :=
    (hK.image_of_continuousOn (h.contMDiffOn_ofStripBox.continuousOn.mono hKB)).isClosed
  have hmem : y ∉ ofStripBox e '' K := by
    rintro ⟨p, hp, rfl⟩
    exact hy (h.ofStripBox_mem (hKB hp)).1
  filter_upwards [hKc.isOpen_compl.mem_nhds hmem] with y' hy'
  refine h.stripExtend_eq_self fun hO => hid _ (h.toStripBox_mem hO).1 fun hk => hy' ?_
  exact ⟨_, hk, (h.toStripBox_mem hO).2⟩

/-- The extension of a continuous map with compact support is continuous. -/
theorem continuous_stripExtend (h : IsStripChart O k e) (hK : IsCompact K)
    (hKB : K ⊆ stripBox) (hid : ∀ p ∈ stripBox, p ∉ K → F p = p) (hc : ContinuousOn F stripBox)
    (hF : MapsTo F stripBox stripBox) : Continuous (stripExtend O k e F) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y.1 ∈ O
  · have hc' : ContinuousOn (fun y => ofStripBox e (F (toStripBox k y))) (Prod.fst ⁻¹' O) :=
      h.contMDiffOn_ofStripBox.continuousOn.comp
        (hc.comp h.contMDiffOn_toStripBox.continuousOn fun y hy => (h.toStripBox_mem hy).1)
        fun y hy => hF (h.toStripBox_mem hy).1
    have hn := (h.isOpen.preimage continuous_fst).mem_nhds hy
    exact (hc'.continuousAt hn).congr (eventually_of_mem hn fun y' hy' => (if_pos hy').symm)
  · exact continuousAt_id.congr (h.stripExtend_eventuallyEq hK hKB hid hy).symm

/-- The extension of a smooth map with compact support is smooth. -/
theorem contMDiff_stripExtend (h : IsStripChart O k e) (hK : IsCompact K)
    (hKB : K ⊆ stripBox) (hid : ∀ p ∈ stripBox, p ∉ K → F p = p) (hs : ContDiff ℝ ∞ F)
    (hF : MapsTo F stripBox stripBox) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (stripExtend O k e F) := by
  intro y
  by_cases hy : y.1 ∈ O
  · have hs' : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun y => ofStripBox e (F (toStripBox k y))) (Prod.fst ⁻¹' O) :=
      h.contMDiffOn_ofStripBox.comp (hs.contMDiff.comp_contMDiffOn h.contMDiffOn_toStripBox)
        fun y hy => hF (h.toStripBox_mem hy).1
    have hn := (h.isOpen.preimage continuous_fst).mem_nhds hy
    exact (hs'.contMDiffAt hn).congr_of_eventuallyEq
      (eventually_of_mem hn fun y' hy' => if_pos hy')
  · exact contMDiffAt_id.congr_of_eventuallyEq (h.stripExtend_eventuallyEq hK hKB hid hy)

end IsStripChart

/-- An interior diffeotopy conjugated by a diffeomorphism is an interior diffeotopy. -/
theorem IsInteriorDiffeotopy.conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy J Φ)
    (G : M ≃ₘ⟮J, J⟯ M) : IsInteriorDiffeotopy J fun u x => G.symm (Φ u (G x)) := by
  refine ⟨G.symm.contMDiff.comp (hΦ.contMDiff.comp
      (contMDiff_fst.prodMk (G.contMDiff.comp contMDiff_snd))), ?_,
    fun u hu => G.symm.injective.comp ((hΦ.injective u hu).comp G.injective), fun u hu x => ?_,
    fun u hu x hx => ?_⟩
  · funext x
    simp [hΦ.zero]
  · have h1 : MDifferentiableAt J J (fun x => Φ u (G x)) x :=
      ((hΦ.contMDiff_apply u).comp G.contMDiff).mdifferentiableAt (by simp)
    rw [show (fun x => G.symm (Φ u (G x))) = G.symm ∘ fun x => Φ u (G x) from rfl,
      mfderiv_comp x (G.symm.contMDiff.mdifferentiableAt (by simp)) h1,
      show (fun x => Φ u (G x)) = Φ u ∘ G from rfl,
      mfderiv_comp x ((hΦ.contMDiff_apply u).mdifferentiableAt (by simp))
        (G.contMDiff.mdifferentiableAt (by simp))]
    exact (G.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((hΦ.injective_mfderiv u hu _).comp
        (G.mfderivToContinuousLinearEquiv (by simp) x).injective)
  · have hne : Φ u (G x) ≠ G x := fun h => hx (by
      show G.symm (Φ u (G x)) = x
      rw [h, G.symm_apply_apply])
    obtain ⟨h1, h2⟩ := hΦ.isInteriorPoint u hu _ hne
    exact ⟨((G.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).2 h1,
      ((G.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 h2⟩

end Skein
