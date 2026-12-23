/-
Finger moves which remove bad curves.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.BendTrace
import Canon.Lemmas.Topology.CircleArc

/-!
# Good bends

In a thin window around bad curves of one kind the finger bend gives a surface with fewer bad
curves.  A curve of `R₊` or `R₋` dips across the annulus of the window and cuts it in two crossing
arcs.  A circle of an annulus swings above one edge and below the other and cuts the annulus in
two crossing arcs, of which one runs along the old circle.

## Main definitions

* `Sutured.GoodSurface.Window.IsAroundBadCurves`: the three kinds of windows.

## Main results

* `Sutured.GoodSurface.Window.exists_goodBend`: a bend with fewer bad curves.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- A point of an annulus lies in the annuli. -/
theorem mem_annuli_of_mem {i : Fin γ.numAnnuli} {q : M}
    (hq : q ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) : q ∈ γ.annuli :=
  mem_iUnion.2 ⟨i, hq⟩

/-- The annuli are disjoint. -/
theorem annulus_eq {i j : Fin γ.numAnnuli} {q : M}
    (hi : q ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    (hj : q ∈ γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) : i = j := by
  by_contra h
  exact disjoint_left.1 (γ.collar_disjoint h) (image_subset_range _ _ hi)
    (image_subset_range _ _ hj)

namespace Window

variable {W : Window S}

/-- A graph in the strip from the edge `-1` to the edge `1` with one zero is a crossing arc. -/
theorem isCrossingArc_graph {i : Fin γ.numAnnuli}
    (hi : ∀ u v, |v| ≤ 1 → W.boundaryPoint u v ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hle : ∀ s ∈ uIcc a b, |g s| ≤ 1)
    (ha : g a = -1) (hb : g b = 1) (h0 : ∃! s, s ∈ uIcc a b ∧ g s = 0) :
    IsCrossingArc γ i ((fun u => W.boundaryPoint u (g u)) '' uIcc a b) := by
  obtain ⟨htop, hbot, hsut⟩ := boundaryPoint_walls hi
  obtain ⟨z, hz⟩ := hbot a
  obtain ⟨z', hz'⟩ := htop b
  refine isCrossingArc_image (z := z) (z' := z')
    (W.continuous_boundaryPoint.comp (continuous_id.prodMk hg)).continuousOn
    (fun s _ t _ h => (W.boundaryPoint_injective h).1) ?_ ?_ ?_
  · simp only [ha, hz]
  · simp only [hb, hz']
  obtain ⟨s, ⟨hs, hs0⟩, hu⟩ := h0
  exact ⟨s, ⟨hs, (hsut _ _ (hle s hs)).2 hs0⟩,
    fun t ⟨ht, htw⟩ => hu t ⟨ht, (hsut _ _ (hle t ht)).1 htw⟩⟩

/-- With one level to a curve, the curve meets the window in that level only. -/
theorem exists_eq_boundaryPoint (hT : γ.tori = ∅)
    (hone : ∀ x x' y y', W.chart y = curvePoint S x → W.chart y' = curvePoint S x' →
      curve S x = curve S x' → y.1 2 = y'.1 2)
    {x : (𝓡∂ 2).boundary S.Surface} {y : EuclideanHalfSpace 3} (hy : W.chart y = curvePoint S x)
    {q : M} (hq : q ∈ curve S x) (hr : q ∈ range W.chart) :
    ∃ u, q = W.boundaryPoint u (y.1 2) := by
  obtain ⟨x', hx', rfl⟩ := hq
  obtain ⟨y', hy'⟩ := hr
  refine ⟨y'.1 1, ?_⟩
  rw [hone x x' y y' hy hy' (curve_eq_of_mem S (mem_image_of_mem _ hx')).symm]
  exact (eq_boundaryPoint hT hy').2

variable (W) in
/-- The dip of curves in `R₊` or `R₋`: crossing arcs and both parts. -/
theorem dip_spec (hT : γ.tori = ∅) (σ : ℤˣ) (hl : W.levels = {2 * ((σ : ℤ) : ℝ)})
    (hw : W.width ≤ fingerWidth)
    (hsub : ∀ x y, W.chart y = curvePoint S x → curve S x ⊆ signedPart γ σ \ γ.annuli) :
    ∀ x y, W.chart y = curvePoint S x →
      (∀ i, ∀ q ∈ (W.dipBend σ hl hw).move '' curve S x ∩
          γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
        IsCrossingArc γ i (connectedComponentIn ((W.dipBend σ hl hw).move '' curve S x ∩
          γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) q)) ∧
      (((W.dipBend σ hl hw).move '' curve S x ∩ γ.rPlus).Nonempty ∧
        ((W.dipBend σ hl hw).move '' curve S x ∩ γ.rMinus).Nonempty) := by
  intro x y hy
  set B := W.dipBend σ hl hw
  have hone : ∀ x x' y y', W.chart y = curvePoint S x → W.chart y' = curvePoint S x' →
      curve S x = curve S x' → y.1 2 = y'.1 2 := fun x x' y y' h h' _ => by
    have h1 := (eq_boundaryPoint hT h).1
    have h2 := (eq_boundaryPoint hT h').1
    rw [hl, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  set c := y.1 2 with hc
  have hcl : c ∈ W.levels := (eq_boundaryPoint hT hy).1
  have hc' : c = 2 * ((σ : ℤ) : ℝ) := by simpa [hl] using hcl
  set g : ℝ → ℝ := fun u => c + B.height u with hg
  have hgc : Continuous g := continuous_const.add B.contDiff_height.continuous
  have hgu : ∀ u, g u = (σ : ℤ) * (2 + dipHeight u) := fun u => by
    simp only [hg, B, dipBend, hc']
    ring
  have habs : ∀ u, |g u| ≤ 1 ↔ 2 + dipHeight u ∈ Icc (-1 : ℝ) 1 := fun u => by
    rw [hgu, abs_mul, abs_units_cast, one_mul, abs_le]
    rfl
  set f : ℝ → M := fun u => W.boundaryPoint u (g u) with hf
  have hfm : ∀ u, f u ∈ B.move '' curve S x := fun u =>
    ⟨_, boundaryPoint_mem_curve hT hy u, B.move_boundaryPoint hcl u⟩
  set σr : ℝ := ((σ : ℤ) : ℝ) with hσr
  have hσ : σr = 1 ∨ σr = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hσr]
  set a₁ := (σr - 4) / 8 with ha₁
  set b₁ := (-σr - 4) / 8 with hb₁
  set a₂ := (4 - σr) / 8 with ha₂
  set b₂ := (4 + σr) / 8 with hb₂
  have hI₁ : uIcc a₁ b₁ = Icc (-5 / 8) (-3 / 8) := by
    rcases hσ with h | h <;> norm_num [a₁, b₁, h, uIcc]
  have hI₂ : uIcc a₂ b₂ = Icc (3 / 8) (5 / 8) := by
    rcases hσ with h | h <;> norm_num [a₂, b₂, h, uIcc]
  have hmem₁ : a₁ ∈ uIcc a₁ b₁ ∧ b₁ ∈ uIcc a₁ b₁ := ⟨left_mem_uIcc, right_mem_uIcc⟩
  have hmem₂ : a₂ ∈ uIcc a₂ b₂ ∧ b₂ ∈ uIcc a₂ b₂ := ⟨left_mem_uIcc, right_mem_uIcc⟩
  have hg₁ : ∀ u ∈ uIcc a₁ b₁, g u = σr * -(8 * u + 4) := fun u hu => by
    rw [hgu, dip_eq_left (hI₁ ▸ hu)]
  have hg₂ : ∀ u ∈ uIcc a₂ b₂, g u = σr * (8 * u - 4) := fun u hu => by
    rw [hgu, dip_eq_right (hI₂ ▸ hu)]
  have hσ2 : σr * σr = 1 := by rcases hσ with h | h <;> simp [h]
  have hga : g a₁ = -1 ∧ g b₁ = 1 ∧ g a₂ = -1 ∧ g b₂ = 1 := by
    rw [hg₁ _ hmem₁.1, hg₁ _ hmem₁.2, hg₂ _ hmem₂.1, hg₂ _ hmem₂.2]
    exact ⟨by linear_combination (-1 : ℝ) * hσ2, by linear_combination hσ2,
      by linear_combination (-1 : ℝ) * hσ2, by linear_combination hσ2⟩
  refine ⟨fun i q hq => ?_, ⟨f b₁, hfm _, ?_⟩, ⟨f a₁, hfm _, ?_⟩⟩
  rotate_left
  · exact (W.boundaryPoint_mem_rPlus_iff _ _).2 hga.2.1.ge
  · exact (W.boundaryPoint_mem_rMinus_iff _ _).2 hga.1.le
  obtain ⟨j, hj⟩ := W.exists_annulus
  have hpts : ∀ k, ∀ q ∈ B.move '' curve S x ∩ γ.collar k '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
      k = j ∧ q ∈ f '' uIcc a₁ b₁ ∪ f '' uIcc a₂ b₂ := by
    rintro k _ ⟨⟨q, hqC, rfl⟩, hqA⟩
    have hA := mem_annuli_of_mem hqA
    by_cases hr : q ∈ range W.chart
    swap
    · rw [B.move_of_notMem_range hr] at hA
      exact absurd hA (hsub x y hy hqC).2
    obtain ⟨u, rfl⟩ := exists_eq_boundaryPoint hT hone hy hqC hr
    rw [B.move_boundaryPoint hcl] at hqA hA ⊢
    have hgv : |g u| ≤ 1 := (W.boundaryPoint_mem_annuli_iff _ _).1 hA
    refine ⟨annulus_eq hqA (hj _ _ hgv), ?_⟩
    rcases (dip_mem_iff u).1 ((habs u).1 hgv) with ⟨hu, -⟩ | ⟨hu, -⟩
    · exact Or.inl ⟨u, hI₁ ▸ hu, rfl⟩
    · exact Or.inr ⟨u, hI₂ ▸ hu, rfl⟩
  obtain ⟨rfl, hqs⟩ := hpts i q hq
  have hle₁ : ∀ u ∈ uIcc a₁ b₁, |g u| ≤ 1 := fun u hu =>
    (habs u).2 ((dip_mem_iff u).2 (Or.inl ⟨hI₁ ▸ hu, dip_eq_left (hI₁ ▸ hu)⟩))
  have hle₂ : ∀ u ∈ uIcc a₂ b₂, |g u| ≤ 1 := fun u hu =>
    (habs u).2 ((dip_mem_iff u).2 (Or.inr ⟨hI₂ ▸ hu, dip_eq_right (hI₂ ▸ hu)⟩))
  have hset : B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
      f '' uIcc a₁ b₁ ∪ f '' uIcc a₂ b₂ := by
    refine subset_antisymm (fun q hq => (hpts i q hq).2) ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    exacts [⟨hfm u, hj _ _ (hle₁ u hu)⟩, ⟨hfm u, hj _ _ (hle₂ u hu)⟩]
  have hfc : Continuous f := W.continuous_boundaryPoint.comp (continuous_id.prodMk hgc)
  have hd : Disjoint (f '' uIcc a₁ b₁) (f '' uIcc a₂ b₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rw [hI₁] at hu
    rw [hI₂] at hv
    linarith [hu.2, hv.1, (W.boundaryPoint_injective hvu).1]
  have hcl₁ := (isCompact_uIcc (a := a₁) (b := b₁)).image hfc
  have hcl₂ := (isCompact_uIcc (a := a₂) (b := b₂)).image hfc
  have hσ0 : σr ≠ 0 := by rcases hσ with h | h <;> simp [h]
  rw [hset]
  rcases hqs with hq1 | hq2
  · rw [connectedComponentIn_union_eq hcl₁.isClosed hcl₂.isClosed hd
      (isPreconnected_uIcc.image f hfc.continuousOn) hq1]
    refine isCrossingArc_graph hj hgc hle₁ hga.1 hga.2.1 ⟨-1 / 2, ⟨?_, ?_⟩, fun s ⟨hs, hs0⟩ => ?_⟩
    · rw [hI₁]; norm_num
    · rw [hg₁ _ (by rw [hI₁]; norm_num)]; ring
    · rw [hg₁ _ hs] at hs0
      linarith [(mul_eq_zero.1 hs0).resolve_left hσ0]
  · rw [union_comm, connectedComponentIn_union_eq hcl₂.isClosed hcl₁.isClosed hd.symm
      (isPreconnected_uIcc.image f hfc.continuousOn) hq2]
    refine isCrossingArc_graph hj hgc hle₂ hga.2.2.1 hga.2.2.2
      ⟨1 / 2, ⟨?_, ?_⟩, fun s ⟨hs, hs0⟩ => ?_⟩
    · rw [hI₂]; norm_num
    · rw [hg₂ _ (by rw [hI₂]; norm_num)]; ring
    · rw [hg₂ _ hs] at hs0
      linarith [(mul_eq_zero.1 hs0).resolve_left hσ0]

variable (W) in
/-- The swing of circles in an annulus: crossing arcs and both parts. -/
theorem swing_spec (hT : γ.tori = ∅) (hl : ∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hw : W.width ≤ fingerWidth)
    (hsub : ∀ x y, W.chart y = curvePoint S x →
      ∃ i, curve S x ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1})
    (hone : ∀ x x' y y', W.chart y = curvePoint S x → W.chart y' = curvePoint S x' →
      curve S x = curve S x' → y.1 2 = y'.1 2) :
    ∀ x y, W.chart y = curvePoint S x →
      (∀ i, ∀ q ∈ (W.swingBend hl hw).move '' curve S x ∩
          γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
        IsCrossingArc γ i (connectedComponentIn ((W.swingBend hl hw).move '' curve S x ∩
          γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) q)) ∧
      (((W.swingBend hl hw).move '' curve S x ∩ γ.rPlus).Nonempty ∧
        ((W.swingBend hl hw).move '' curve S x ∩ γ.rMinus).Nonempty) := by
  intro x y hy
  set B := W.swingBend hl hw
  set c := y.1 2
  have hcl : c ∈ W.levels := (eq_boundaryPoint hT hy).1
  have hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4) := hl c hcl
  obtain ⟨hc1, hc2⟩ := id hc
  set g : ℝ → ℝ := fun u => c + swingHeight u with hg
  have hgc : Continuous g := continuous_const.add contDiff_swingHeight.continuous
  set f : ℝ → M := fun u => W.boundaryPoint u (g u) with hf
  set l : ℝ → M := fun u => W.boundaryPoint u c with hldef
  have hlC : ∀ u, l u ∈ curve S x := fun u => boundaryPoint_mem_curve hT hy u
  have hml : ∀ u, B.move (l u) = f u := fun u => B.move_boundaryPoint hcl u
  have hfm : ∀ u, f u ∈ B.move '' curve S x := fun u => ⟨l u, hlC u, hml u⟩
  set uL := (-9 - c) / 16 with huL
  set uR := (9 - c) / 16 with huR
  refine ⟨fun i q hq => ?_,
    ⟨f uL, hfm _, (W.boundaryPoint_mem_rPlus_iff _ _).2 (swing_eq_left_end c hc).ge⟩,
    ⟨f uR, hfm _, (W.boundaryPoint_mem_rMinus_iff _ _).2 (swing_eq_right_end c hc).le⟩⟩
  obtain ⟨j, hj⟩ := W.exists_annulus
  obtain ⟨htop, hbot, hsut⟩ := boundaryPoint_walls hj
  obtain ⟨k, hk⟩ := hsub x y hy
  have hk' : curve S x ⊆ γ.collar k '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
    hk.trans (image_mono fun p hp => ⟨by linarith [hp.1], hp.2.le⟩)
  obtain rfl : k = j :=
    annulus_eq (hk' (hlC 0)) (hj 0 c (by rw [abs_le]; constructor <;> linarith))
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_move
  have hmi : Injective B.move := hΦ ▸ Φ.injective
  have hmc : Continuous B.move := hΦ ▸ Φ.continuous
  have hlc : Continuous l :=
    W.continuous_boundaryPoint.comp (continuous_id.prodMk continuous_const)
  have hli : Injective l := fun u v h => (W.boundaryPoint_injective h).1
  obtain ⟨e⟩ := nonempty_homeomorph_curve S x
  obtain ⟨P, hPc, hPi, hP1, hP3, hPimg⟩ := Topology.exists_arc_compl e hlc hli hlC
  have hPmem : ∀ {s}, s ∈ Icc (1 : ℝ) 3 → P s ∈ curve S x \ l '' Ioo (-1) 1 := fun hs =>
    hPimg.subset (mem_image_of_mem P hs)
  -- the new curve rests on the complementary arc
  have hPfix : ∀ {s}, s ∈ Icc (1 : ℝ) 3 → B.move (P s) = P s := fun {s} hs => by
    obtain ⟨hC, hn⟩ := hPmem hs
    by_cases hr : P s ∈ range W.chart
    · obtain ⟨u, hu⟩ := exists_eq_boundaryPoint hT hone hy hC hr
      have hu1 : 1 ≤ |u| := not_lt.1 fun h => hn ⟨u, abs_lt.1 h, hu.symm⟩
      rw [hu, B.move_boundaryPoint hcl, B.height_eq_zero u hu1, add_zero]
    · exact B.move_of_notMem_range hr
  set b := uL + 4 with hb
  have hL1 : -1 < uL := by simp only [huL]; linarith
  have hL0 : uL < uR := by simp only [huL, huR]; linarith
  have hR1 : uR < 1 := by simp only [huR]; linarith
  set L : ℝ → M := fun s => if s ≤ 1 then l s else if s ≤ 3 then P s else l (s - 4) with hL
  have hLl : ∀ {s}, s ≤ 1 → L s = l s := fun hs => if_pos hs
  have hLP : ∀ {s}, s ∈ Icc (1 : ℝ) 3 → L s = P s := fun {s} hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [hLl h.ge, ← h, hP1]
    · simp [hL, h.not_ge, hs.2]
  have hLr : ∀ {s}, 3 ≤ s → L s = l (s - 4) := fun {s} hs => by
    rcases hs.eq_or_lt with h | h
    · subst h
      rw [hLP ⟨by norm_num, le_rfl⟩, hP3]
      norm_num
    · simp [hL, h.not_ge, show ¬s ≤ 1 by linarith]
  have hLc : ContinuousOn L (uIcc uR b) := by
    have hU : uIcc uR b = Icc uR 1 ∪ Icc 1 3 ∪ Icc 3 b := by
      rw [uIcc_of_le (by linarith), Icc_union_Icc_eq_Icc hR1.le (by norm_num),
        Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    rw [hU]
    refine ((hlc.continuousOn.congr fun s hs => hLl hs.2).union_of_isClosed
      (hPc.congr fun s hs => hLP hs) isClosed_Icc isClosed_Icc).union_of_isClosed
      ((hlc.comp (continuous_id.sub continuous_const)).continuousOn.congr fun s hs => hLr hs.1)
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hcases : ∀ s ∈ uIcc uR b, (s ∈ Icc uR 1 ∧ L s = l s) ∨
      (s ∈ Ioc (1 : ℝ) 3 ∧ L s = P s) ∨ (s - 4 ∈ Ioc (-1) uL ∧ L s = l (s - 4)) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    rcases le_or_gt s 1 with h | h
    · exact Or.inl ⟨⟨hs.1, h⟩, hLl h⟩
    rcases le_or_gt s 3 with h' | h'
    · exact Or.inr (Or.inl ⟨⟨h, h'⟩, hLP ⟨h.le, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨by linarith, by linarith [hs.2]⟩, hLr h'.le⟩)
  have hlP : ∀ {u s}, u ∈ Ioo (-1 : ℝ) 1 → s ∈ Icc (1 : ℝ) 3 → l u ≠ P s := fun hu hs h =>
    (hPmem hs).2 ⟨_, hu, h⟩
  have hLi : InjOn L (uIcc uR b) := by
    intro s hs t ht h
    rcases hcases s hs with ⟨a1, e1⟩ | ⟨a1, e1⟩ | ⟨a1, e1⟩ <;>
      rcases hcases t ht with ⟨a2, e2⟩ | ⟨a2, e2⟩ | ⟨a2, e2⟩ <;> rw [e1, e2] at h
    · exact hli h
    · rcases a1.2.eq_or_lt with h1 | h1
      · subst h1
        exact hPi ⟨le_rfl, by norm_num⟩ (Ioc_subset_Icc_self a2) (hP1.trans h)
      · exact absurd h (hlP ⟨by linarith [a1.1], h1⟩ (Ioc_subset_Icc_self a2))
    · linarith [hli h, a1.1, a2.2]
    · rcases a2.2.eq_or_lt with h1 | h1
      · subst h1
        exact hPi (Ioc_subset_Icc_self a1) ⟨le_rfl, by norm_num⟩ (h.trans hP1.symm)
      · exact absurd h.symm (hlP ⟨by linarith [a2.1], h1⟩ (Ioc_subset_Icc_self a1))
    · exact hPi (Ioc_subset_Icc_self a1) (Ioc_subset_Icc_self a2) h
    · exact absurd h.symm (hlP ⟨a2.1, by linarith [a2.2]⟩ (Ioc_subset_Icc_self a1))
    · linarith [hli h, a1.2, a2.1]
    · exact absurd h (hlP ⟨a1.1, by linarith [a1.2]⟩ (Ioc_subset_Icc_self a2))
    · linarith [hli h]
  set Q : ℝ → M := fun s => B.move (L s) with hQ
  set R : Set M := f '' uIcc ((c + 1) / 32) ((c - 1) / 32) with hR
  have hIR : uIcc ((c + 1) / 32) ((c - 1) / 32) = Icc ((c - 1) / 32) ((c + 1) / 32) :=
    uIcc_of_ge (by linarith)
  have hgR : ∀ u ∈ uIcc ((c + 1) / 32) ((c - 1) / 32), |g u| ≤ 1 := fun u hu =>
    abs_le.2 ((swing_mem_iff hc u).2 (Or.inr (Or.inl (hIR ▸ hu))))
  have hQA : ∀ s ∈ uIcc uR b, Q s ∈ γ.collar k '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    intro s hs
    rcases hcases s hs with ⟨hu, he⟩ | ⟨hu, he⟩ | ⟨hu, he⟩ <;> simp only [hQ, he]
    · rw [hml]
      exact hj _ _ (abs_le.2 ((swing_mem_iff hc s).2 (Or.inr (Or.inr hu.1))))
    · rw [hPfix (Ioc_subset_Icc_self hu)]
      exact hk' (hPmem (Ioc_subset_Icc_self hu)).1
    · rw [hml]
      exact hj _ _ (abs_le.2 ((swing_mem_iff hc _).2 (Or.inl hu.2)))
  have hpts : ∀ m, ∀ q ∈ B.move '' curve S x ∩ γ.collar m '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
      m = k ∧ q ∈ R ∪ Q '' uIcc uR b := by
    rintro m _ ⟨⟨q, hqC, rfl⟩, hqA⟩
    by_cases hn : q ∈ l '' Ioo (-1) 1
    · obtain ⟨u, hu, rfl⟩ := hn
      rw [hml] at hqA ⊢
      have hgv : |g u| ≤ 1 := (W.boundaryPoint_mem_annuli_iff _ _).1 (mem_annuli_of_mem hqA)
      refine ⟨annulus_eq hqA (hj _ _ hgv), ?_⟩
      rcases (swing_mem_iff hc u).1 (abs_le.1 hgv) with h | h | h
      · have h' : uR ≤ u + 4 ∧ u + 4 ≤ b := ⟨by linarith [hu.1], by linarith⟩
        refine Or.inr ⟨u + 4, by rw [uIcc_of_le (by linarith)]; exact h', ?_⟩
        rw [hQ]
        simp only [hLr (show 3 ≤ u + 4 by linarith [hu.1]), add_sub_cancel_right, hml]
      · exact Or.inl ⟨u, hIR ▸ h, rfl⟩
      · refine Or.inr ⟨u, by rw [uIcc_of_le (by linarith)]; exact ⟨h, by linarith [hu.2]⟩, ?_⟩
        simp only [hQ, hLl hu.2.le, hml]
    · obtain ⟨s, hs, rfl⟩ := hPimg.symm.subset ⟨hqC, hn⟩
      refine ⟨annulus_eq hqA (by rw [hPfix hs]; exact hk' hqC), Or.inr ⟨s, ?_, ?_⟩⟩
      · rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · simp only [hQ, hLP hs]
  obtain ⟨rfl, hqs⟩ := hpts i q hq
  have hset : B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
      R ∪ Q '' uIcc uR b := by
    refine subset_antisymm (fun q hq => (hpts i q hq).2) ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨hfm u, hj _ _ (hgR u hu)⟩
    · refine ⟨mem_image_of_mem _ ?_, hQA s hs⟩
      rcases hcases s hs with ⟨hu, he⟩ | ⟨hu, he⟩ | ⟨hu, he⟩ <;> rw [he]
      exacts [hlC _, (hPmem (Ioc_subset_Icc_self hu)).1, hlC _]
  have hfc : Continuous f := W.continuous_boundaryPoint.comp (continuous_id.prodMk hgc)
  have hQc : ContinuousOn Q (uIcc uR b) := hmc.comp_continuousOn hLc
  have hd : Disjoint R (Q '' uIcc uR b) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨s, hs, hse⟩
    rw [hIR] at hu
    rw [← hml u] at hse
    have h := hmi hse
    rcases hcases s hs with ⟨hs', he⟩ | ⟨hs', he⟩ | ⟨hs', he⟩ <;> rw [he] at h
    · have := hli h
      simp only [huR] at hs'
      linarith [hs'.1, hu.2]
    · exact hlP ⟨by linarith [hu.1], by linarith [hu.2]⟩ (Ioc_subset_Icc_self hs') h.symm
    · have := hli h
      simp only [huL] at hs'
      linarith [hs'.2, hu.1]
  have hRcl := ((isCompact_uIcc (a := (c + 1) / 32) (b := (c - 1) / 32)).image hfc).isClosed
  have hQcl := ((isCompact_uIcc (a := uR) (b := b)).image_of_continuousOn hQc).isClosed
  rw [hset]
  rcases hqs with hq1 | hq2
  · rw [connectedComponentIn_union_eq hRcl hQcl hd
      (isPreconnected_uIcc.image f hfc.continuousOn) hq1]
    refine isCrossingArc_graph hj hgc hgR ?_ ?_ ⟨c / 32, ⟨?_, (swing_eq_zero_iff hc _).2
      (Or.inl rfl)⟩, fun s ⟨hs, hs0⟩ => ?_⟩
    · simp only [hg]
      rw [swing_eq_middle (by rw [abs_le]; constructor <;> linarith)]
      ring
    · simp only [hg]
      rw [swing_eq_middle (by rw [abs_le]; constructor <;> linarith)]
      ring
    · rw [hIR]; constructor <;> linarith
    · rw [hIR] at hs
      rcases (swing_eq_zero_iff hc s).1 hs0 with h | h
      · exact h
      · linarith [hs.2]
  · rw [union_comm, connectedComponentIn_union_eq hQcl hRcl hd.symm
      (isPreconnected_uIcc.image Q hQc) hq2]
    obtain ⟨z, hz⟩ := hbot uR
    obtain ⟨z', hz'⟩ := htop uL
    refine isCrossingArc_image hQc (fun s hs t ht h => hLi hs ht (hmi h)) (z := z) (z' := z')
      ?_ ?_ ⟨(10 - c) / 16, ⟨?_, ?_⟩, fun s ⟨hs, w, hw⟩ => ?_⟩
    · simp only [hQ, hLl hR1.le, hml, ← hz, hf, hg]
      rw [swing_eq_right_end c hc]
    · simp only [hQ, hLr (show 3 ≤ b by linarith), hml, ← hz', hf, hg]
      rw [show b - 4 = uL by simp [hb], swing_eq_left_end c hc]
    · rw [uIcc_of_le (by linarith)]
      constructor <;> linarith
    · simp only [hQ, hLl (show (10 - c) / 16 ≤ (1 : ℝ) by linarith), hml, hf]
      have h0 := (swing_eq_zero_iff hc _).2 (Or.inr (rfl : (10 - c) / 16 = (10 - c) / 16))
      exact (hsut _ _ (by simp only [hg, h0, abs_zero, zero_le_one])).2 h0
    · simp only [hQ] at hw
      rcases hcases s hs with ⟨hu, he⟩ | ⟨hu, he⟩ | ⟨hu, he⟩ <;> rw [he] at hw
      · rw [hml] at hw
        have h0 := (hsut _ _ (abs_le.2 ((swing_mem_iff hc s).2 (Or.inr (Or.inr hu.1))))).1
          ⟨w, hw⟩
        rcases (swing_eq_zero_iff hc s).1 h0 with h | h
        · simp only [huR] at hu
          linarith [hu.1]
        · exact h
      · rw [hPfix (Ioc_subset_Icc_self hu)] at hw
        obtain ⟨⟨z, t⟩, ht, hzt⟩ := hk (hPmem (Ioc_subset_Icc_self hu)).1
        have h : ((z, t) : Circle × ℝ) = (w, 0) :=
          (γ.collar_isEmbedding i).injective (hzt.trans hw.symm)
        simp only [Prod.mk.injEq] at h
        exact absurd h.2 ht.1.ne'
      · rw [hml] at hw
        have h0 := (hsut _ _ (abs_le.2 ((swing_mem_iff hc _).2 (Or.inl hu.2)))).1 ⟨w, hw⟩
        have hu' := hu.2
        simp only [huL] at hu'
        rcases (swing_eq_zero_iff hc _).1 h0 with h | h <;> linarith

/-- A stable bend with crossing arcs removes bad curves. -/
theorem Bend.exists_tube (hT : γ.tori = ∅) (B : W.Bend) (hw : W.width ≤ fingerWidth)
    (hB : B.IsStable) (hne : W.levels.Nonempty)
    (hbad : ∀ x y, W.chart y = curvePoint S x → curve S x ∈ badCurves S)
    (hspec : ∀ x y, W.chart y = curvePoint S x →
      (∀ i, ∀ q ∈ B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
        IsCrossingArc γ i (connectedComponentIn
          (B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) q)) ∧
      ((B.move '' curve S x ∩ γ.rPlus).Nonempty ∧ (B.move '' curve S x ∩ γ.rMinus).Nonempty)) :
    ∃ h : IsDecomposingTube γ (B.move ∘ S.tube),
      badCurves (S.withTube _ h) ⊂ badCurves S ∧
        (HasReachingCurves S → HasReachingCurves (S.withTube _ h)) :=
  let h := B.isDecomposingTube_move hT (hw.trans (fingerWidth_le.trans (by norm_num))) hB
    fun x y hy => (hspec x y hy).1
  ⟨h, B.badCurves_move_ssubset h hT hne hbad fun x y hy => (hspec x y hy).2,
    B.hasReachingCurves_move h fun x y hy => (hspec x y hy).2⟩

/-- The cases in which a finger move removes bad curves. -/
def IsAroundBadCurves (W : Window S) : Prop :=
  (W.levels = {2} ∧ ∀ x y, W.chart y = curvePoint S x →
      curve S x ∈ badCurves S ∧ curve S x ⊆ γ.rPlus \ γ.annuli) ∨
    (W.levels = {-2} ∧ ∀ x y, W.chart y = curvePoint S x →
      curve S x ∈ badCurves S ∧ curve S x ⊆ γ.rMinus \ γ.annuli) ∨
    (W.levels.Nonempty ∧ (∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
      (∀ x y, W.chart y = curvePoint S x → curve S x ∈ badCurves S ∧
        ∃ i, curve S x ⊆ γ.collar i '' {p | p.2 ∈ Ioo (0 : ℝ) 1}) ∧
      ∀ x x' y y', W.chart y = curvePoint S x → W.chart y' = curvePoint S x' →
        curve S x = curve S x' → y.1 2 = y'.1 2)

/-- **A good bend.**  In a thin window around bad curves of one kind there is a bend which gives
a decomposing surface with fewer bad curves. -/
theorem exists_goodBend (hT : γ.tori = ∅) (W : Window S) (hw : W.width ≤ fingerWidth)
    (hcase : W.IsAroundBadCurves) :
    ∃ (B : W.Bend) (h : IsDecomposingTube γ (B.move ∘ S.tube)),
      badCurves (S.withTube _ h) ⊂ badCurves S ∧
        (HasReachingCurves S → HasReachingCurves (S.withTube _ h)) ∧
        ((W.levels = {2} ∧ ∀ u, B.height u ≤ 0) ∨ (W.levels = {-2} ∧ ∀ u, 0 ≤ B.height u) ∨
          ∀ c ∈ W.levels, c ∈ Ioo (0 : ℝ) 1) := by
  rcases hcase with ⟨hl, hC⟩ | ⟨hl, hC⟩ | ⟨hne, hl, hC, hone⟩
  · have hl' : W.levels = {2 * (((1 : ℤˣ) : ℤ) : ℝ)} := by simp [hl]
    obtain ⟨h, h1, h2⟩ := (W.dipBend 1 hl' hw).exists_tube hT hw (W.isStable_dipBend 1 hl' hw)
      (by simp [hl]) (fun x y hy => (hC x y hy).1)
      (W.dip_spec hT 1 hl' hw fun x y hy => by simpa using (hC x y hy).2)
    exact ⟨_, h, h1, h2, Or.inl ⟨hl, fun u => by simpa [dipBend] using (dipHeight_mem u).2⟩⟩
  · have hl' : W.levels = {2 * (((-1 : ℤˣ) : ℤ) : ℝ)} := by simp [hl]
    obtain ⟨h, h1, h2⟩ := (W.dipBend (-1) hl' hw).exists_tube hT hw
      (W.isStable_dipBend (-1) hl' hw) (by simp [hl]) (fun x y hy => (hC x y hy).1)
      (W.dip_spec hT (-1) hl' hw fun x y hy => by simpa using (hC x y hy).2)
    exact ⟨_, h, h1, h2, Or.inr (Or.inl ⟨hl, fun u => by
      simpa [dipBend] using (dipHeight_mem u).2⟩)⟩
  · obtain ⟨h, h1, h2⟩ := (W.swingBend hl hw).exists_tube hT hw (W.isStable_swingBend hl hw) hne
      (fun x y hy => (hC x y hy).1) (W.swing_spec hT hl hw (fun x y hy => (hC x y hy).2) hone)
    exact ⟨_, h, h1, h2, Or.inr (Or.inr fun c hc =>
      ⟨by linarith [(hl c hc).1], by linarith [(hl c hc).2]⟩)⟩

end Window

end Sutured.GoodSurface
