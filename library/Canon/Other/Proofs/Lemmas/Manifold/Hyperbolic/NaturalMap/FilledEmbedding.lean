import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledInterior

/-!
# The quotient inside a filling

The map of the quotient without the open horoballs of the filled cusps into a filling extends over
these horoballs by the solid tori, the point at height `t` going to radius `h / t`. The result is a
continuous injection whose image misses exactly the cores and the unfilled boundary tori.

## Main results

* `Canon.IsFilledModel.continuous_fullMap`
* `Canon.IsFilledModel.fullMap_injective`
* `Canon.IsFilledModel.mem_range_fullMap_iff`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open SolidTorus
open Manifold.CollaredDisc (direction)

variable {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The point of the solid torus that a cusp point at height `t` over `z` goes to: over the same
point of the boundary torus, at radius `h / t`. -/
def cuspRadialPoint (A : Torus ≃ₜ Torus) (h : ℝ) (p : Torus × ℝ) : Circle × ℂ :=
  ((A.symm p.1).1, ((h / p.2 : ℝ) : ℂ) * (A.symm p.1).2)

/-- The radius of the image of a cusp point. -/
theorem norm_cuspRadialPoint (A : Torus ≃ₜ Torus) {h : ℝ} {p : Torus × ℝ} (hh : 0 < h)
    (hp : 0 < p.2) : ‖(cuspRadialPoint A h p).2‖ = h / p.2 := by
  rw [cuspRadialPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hh hp)]

open Classical in
/-- The extension of `k` over the filled horoballs by the solid tori. -/
def fullMap (h η : ι → ℝ) (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    {F : Set ι} (tori : F → SolidTorus → N) (A : F → Torus ≃ₜ Torus)
    (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N :=
  Function.extend (fun x : EndDomain Torus η => E x.1 x.2.1)
    (fun x => if hi : x.1 ∈ F then
      if hx : ‖(cuspRadialPoint (A ⟨x.1, hi⟩) (h x.1) x.2.1).2‖ ≤ 1 then
        tori ⟨x.1, hi⟩ ((cuspRadialPoint (A ⟨x.1, hi⟩) (h x.1) x.2.1).1,
          ⟨_, mem_closedBall_zero_iff.2 hx⟩)
      else k (E x.1 x.2.1)
    else k (E x.1 x.2.1)) k

namespace IsFilledModel

variable [Finite ι] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M} {η : ι → ℝ}
  {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {F : Set ι}
  {s : F → Slope} {jN : M → N} {tori : F → SolidTorus → N} {A : F → Torus ≃ₜ Torus}
  {k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}
  (hm : IsFilledModel g h a b j e η E F s jN tori A k)

include hm in
/-- The heights of truncation are positive. -/
theorem height_pos (i : ι) : 0 < h i :=
  (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)

omit [TopologicalSpace M] [TopologicalSpace N] [Finite ι] in
/-- Off the filled domain a point is a cusp point above the height of truncation. -/
theorem exists_eq_end_of_notMem {q : MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hq : q ∉ filledDomain F h E) : ∃ i ∈ F, ∃ p, h i < p.2 ∧ E i p = q := by
  simp only [filledDomain, mem_compl_iff, mem_iUnion, not_not] at hq
  obtain ⟨i, hi, p, hp, rfl⟩ := hq
  exact ⟨i, hi, p, hp, rfl⟩

include hm in
/-- Above the height of truncation the radial point is in the solid torus. -/
theorem norm_cuspRadialPoint_le {i : ι} (B : Torus ≃ₜ Torus) {p : Torus × ℝ} (hp : η i < p.2) :
    ‖(cuspRadialPoint B (h i) p).2‖ ≤ 1 ↔ h i ≤ p.2 := by
  have ht := (hm.ends.eta_pos i).trans hp
  rw [norm_cuspRadialPoint B (hm.height_pos i) ht, div_le_one ht]

include hm in
/-- Above the height of truncation the extension is the radial point in the solid torus. -/
theorem fullMap_end {i : ι} (hi : i ∈ F) {p : Torus × ℝ} (hp : h i ≤ p.2) :
    fullMap h η E tori A k (E i p) = tori ⟨i, hi⟩
      ((cuspRadialPoint (A ⟨i, hi⟩) (h i) p).1, ⟨_, mem_closedBall_zero_iff.2
        ((hm.norm_cuspRadialPoint_le (A ⟨i, hi⟩) ((hm.ends.eta_lt i).trans_le hp)).2 hp)⟩) := by
  have hη := (hm.ends.eta_lt i).trans_le hp
  refine (hm.ends.isOpenEmbedding.injective.extend_apply _ _ ⟨i, p, hη⟩).trans ?_
  exact (dif_pos hi).trans (dif_pos ((hm.norm_cuspRadialPoint_le _ hη).2 hp))

include hm in
/-- On the boundary tori both descriptions agree. -/
theorem tori_cuspRadialPoint_eq {i : ι} (hi : i ∈ F) (z : Torus) (hz : ‖(cuspRadialPoint (A ⟨i, hi⟩)
      (h i) (z, h i)).2‖ ≤ 1) :
    tori ⟨i, hi⟩ ((cuspRadialPoint (A ⟨i, hi⟩) (h i) (z, h i)).1,
        ⟨_, mem_closedBall_zero_iff.2 hz⟩) = k (E i (z, h i)) := by
  have := hm.tori_eq ⟨i, hi⟩ ((A ⟨i, hi⟩).symm z).1 ((A ⟨i, hi⟩).symm z).2
  rw [Prod.mk.eta, (A _).apply_symm_apply] at this
  rw [← this]
  exact congrArg _ (Prod.ext rfl (Subtype.ext (by
    simp [cuspRadialPoint, boundaryMap, div_self (hm.height_pos i).ne'])))

include hm in
/-- The extension is `k` on the filled domain. -/
theorem fullMap_of_mem {q : MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hq : q ∈ filledDomain F h E) : fullMap h η E tori A k q = k q := by
  by_cases hq' : ∃ x : EndDomain Torus η, E x.1 x.2.1 = q
  · obtain ⟨⟨i, ⟨z, t⟩, ht⟩, rfl⟩ := hq'
    by_cases hi : i ∈ F
    · have hle : t ≤ h i := (hm.ends.mem_filledDomain_iff (p := (z, t)) ht).1 hq hi
      rcases hle.eq_or_lt with rfl | hlt
      · rw [hm.fullMap_end hi (p := (z, h i)) le_rfl]
        exact hm.tori_cuspRadialPoint_eq hi z ((hm.norm_cuspRadialPoint_le _ ht).2 le_rfl)
      · refine (hm.ends.isOpenEmbedding.injective.extend_apply _ _ ⟨i, (z, t), ht⟩).trans ?_
        exact (dif_pos hi).trans
          (dif_neg fun hn => hlt.not_ge ((hm.norm_cuspRadialPoint_le _ ht).1 hn))
    · exact (hm.ends.isOpenEmbedding.injective.extend_apply _ _ ⟨i, (z, t), ht⟩).trans (dif_neg hi)
  · exact Function.extend_apply' _ _ _ hq'

include hm in
/-- The extension is continuous. -/
theorem continuous_fullMap : Continuous (fullMap h η E tori A k) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : ∃ i ∈ F, ∃ p, h i ≤ p.2 ∧ E i p = q
  · obtain ⟨i, hi, p, hp, rfl⟩ := hq
    have hη := (hm.ends.eta_lt i).trans_le hp
    have hEi : IsOpenEmbedding fun r : {r : Torus × ℝ // η i < r.2} => E i r.1 :=
      hm.ends.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))
    refine (hEi.continuousAt_iff (x := ⟨p, hη⟩)).1 (Continuous.continuousAt ?_)
    have hU : (univ : Set {r : Torus × ℝ // η i < r.2}) = {r | r.1.2 ≤ h i} ∪ {r | h i ≤ r.1.2}
        := by
      ext r
      simpa using le_total r.1.2 (h i)
    rw [← continuousOn_univ, hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val))
    · have hmem : MapsTo (fun r : {r : Torus × ℝ // η i < r.2} => E i r.1) {r | r.1.2 ≤ h i}
        (filledDomain F h E) :=
        fun r hr => (hm.ends.mem_filledDomain_iff r.2).2 fun _ => hr
      exact (hm.continuousOn.comp hEi.continuous.continuousOn hmem).congr fun r hr =>
        hm.fullMap_of_mem (hmem hr)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hpos : ∀ r : {r : {r : Torus × ℝ // η i < r.2} // h i ≤ r.1.2}, (r.1.1.2 : ℝ) ≠ 0 :=
          fun r =>
        ((hm.height_pos i).trans_le r.2).ne'
      refine (((hm.filling.isClosedEmbedding_solidTorus ⟨i, hi⟩).continuous.comp
        (Continuous.prodMk (f := fun r : {r : {r : Torus × ℝ // η i < r.2} // h i ≤ r.1.2} =>
          (cuspRadialPoint (A ⟨i, hi⟩) (h i) r.1.1).1) ?_
          (Continuous.subtype_mk (f := fun r : {r : {r : Torus × ℝ // η i < r.2} // h i ≤ r.1.2} =>
            (cuspRadialPoint (A ⟨i, hi⟩) (h i) r.1.1).2) ?_ fun r =>
            mem_closedBall_zero_iff.2 ((hm.norm_cuspRadialPoint_le _ r.1.2).2 r.2)))).congr
        fun r => (hm.fullMap_end hi r.2).symm)
      · unfold cuspRadialPoint
        fun_prop
      · unfold cuspRadialPoint
        exact (Complex.continuous_ofReal.comp (continuous_const.div₀ (by fun_prop) hpos)).mul
          (by fun_prop)
  · simp only [not_exists, not_and] at hq
    set O := (⋃ i ∈ F, E i '' {p : Torus × ℝ | h i ≤ p.2})ᶜ
    have hO : IsOpen O := ((Set.toFinite F).isClosed_biUnion fun i _ =>
      hm.ends.isClosed_image i _ (hm.ends.eta_lt i)).isOpen_compl
    have hsub : O ⊆ filledDomain F h E := compl_subset_compl.2
      (iUnion₂_mono fun i _ => image_mono fun (p : Torus × ℝ) (hp : h i < p.2) =>
        show h i ≤ p.2 from hp.le)
    have hqO : q ∈ O := by
      simp only [O, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      exact hq
    exact (((hm.continuousOn.mono hsub).congr fun r hr => hm.fullMap_of_mem (hsub hr))
      |>.continuousAt (hO.mem_nhds hqO))

include hm in
/-- The extension is injective. -/
theorem fullMap_injective : Function.Injective (fullMap h η E tori A k) := by
  have mixed : ∀ q ∈ filledDomain F h E, ∀ i ∈ F, ∀ p : Torus × ℝ, h i < p.2 →
      fullMap h η E tori A k q ≠ fullMap h η E tori A k (E i p) := by
    intro q hq i hi p hp heq
    rw [hm.fullMap_of_mem hq, hm.fullMap_end hi hp.le] at heq
    obtain ⟨t, ht, -⟩ := hm.eq_boundaryMap_of_tori_eq hq heq.symm
    have hn := congrArg (fun x : SolidTorus => ‖(x.2 : ℂ)‖) ht
    simp only [boundaryMap, Circle.norm_coe] at hn
    rw [norm_cuspRadialPoint _ (hm.height_pos i) ((hm.height_pos i).trans hp),
      div_eq_one_iff_eq ((hm.height_pos i).trans hp).ne'] at hn
    exact hp.ne hn
  intro q q' hqq
  by_cases hq : q ∈ filledDomain F h E <;> by_cases hq' : q' ∈ filledDomain F h E
  · rw [hm.fullMap_of_mem hq, hm.fullMap_of_mem hq'] at hqq
    exact hm.injOn hq hq' hqq
  · obtain ⟨i, hi, p, hp, rfl⟩ := exists_eq_end_of_notMem hq'
    exact absurd hqq (mixed q hq i hi p hp)
  · obtain ⟨i, hi, p, hp, rfl⟩ := exists_eq_end_of_notMem hq
    exact absurd hqq.symm (mixed q' hq' i hi p hp)
  · obtain ⟨i, hi, ⟨z, t⟩, ht, rfl⟩ := exists_eq_end_of_notMem hq
    obtain ⟨l, hl, ⟨w, u⟩, hu, rfl⟩ := exists_eq_end_of_notMem hq'
    rw [hm.fullMap_end hi (p := (z, t)) ht.le, hm.fullMap_end hl (p := (w, u)) hu.le] at hqq
    obtain rfl : i = l := by
      by_contra hil
      exact disjoint_left.1 (hm.filling.disjoint
        (show (⟨i, hi⟩ : F) ≠ ⟨l, hl⟩ from fun e => hil (congrArg Subtype.val e)))
        (mem_range_self _) ⟨_, hqq.symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hm.filling.isClosedEmbedding_solidTorus _).injective hqq)
    have h3 := congrArg Subtype.val h2
    have hn := congrArg (‖·‖) h3
    rw [norm_cuspRadialPoint _ (hm.height_pos i) ((hm.height_pos i).trans ht),
      norm_cuspRadialPoint _ (hm.height_pos i) ((hm.height_pos i).trans hu)] at hn
    obtain rfl : t = u := by
      have := (hm.height_pos i).trans ht
      have := (hm.height_pos i).trans hu
      field_simp at hn
      exact (mul_left_cancel₀ (hm.height_pos i).ne' hn).symm
    simp only [cuspRadialPoint] at h1 h3
    have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (div_ne_zero (hm.height_pos i).ne' ((hm.height_pos i).trans ht).ne')) h3
    exact congrArg (fun z => E i (z, t)) ((A _).symm.injective (Prod.ext h1 (Subtype.ext h4)))

include hm in
/-- A point of a solid torus off the core, seen in the cusp. -/
theorem fullMap_cusp {i : ι} (hi : i ∈ F) (σ : Circle) {u : ℂ} (hu : ‖u‖ ≤ 1) (hu0 : u ≠ 0) :
    fullMap h η E tori A k (E i (A ⟨i, hi⟩ (σ, direction u), h i / ‖u‖)) =
      tori ⟨i, hi⟩ (σ, ⟨u, mem_closedBall_zero_iff.2 hu⟩) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [hm.fullMap_end hi ((le_div_iff₀ hn).2 (mul_le_of_le_one_right (hm.height_pos i).le hu))]
  refine congrArg _ (Prod.ext (by simp [cuspRadialPoint]) (Subtype.ext ?_))
  simp only [cuspRadialPoint, Homeomorph.symm_apply_apply]
  rw [div_div_cancel₀ (hm.height_pos i).ne', ← Complex.real_smul, norm_smul_direction]

include hm in
/-- The image misses exactly the cores and the unfilled boundary tori. -/
theorem mem_range_fullMap_iff (H : IsHoroballTruncationBy Γ g h a b j e) {n : N} :
    n ∈ range (fullMap h η E tori A k) ↔ n ∉ jN '' (⋃ l ∈ Fᶜ, range (e l)) ∧
      ∀ (i : F) (σ : Circle), tori i (SolidTorus.core σ) ≠ n := by
  constructor
  · rintro ⟨q, rfl⟩
    by_cases hq : q ∈ filledDomain F h E
    · rw [hm.fullMap_of_mem hq]
      refine ⟨(hm.image_eq.subset (mem_image_of_mem k hq)).2, fun i σ heq => ?_⟩
      obtain ⟨t, ht, -⟩ := hm.eq_boundaryMap_of_tori_eq hq heq
      exact t.2.coe_ne_zero (congrArg (fun x : SolidTorus => (x.2 : ℂ)) ht.symm)
    · obtain ⟨l, hl, p, hp, rfl⟩ := exists_eq_end_of_notMem hq
      rw [hm.fullMap_end hl hp.le]
      refine ⟨hm.tori_notMem H ⟨l, hl⟩ _, fun i σ heq => ?_⟩
      obtain rfl : i = ⟨l, hl⟩ := by
        by_contra hil
        exact disjoint_left.1 (hm.filling.disjoint hil) (mem_range_self _) ⟨_, heq.symm⟩
      have h0 := congrArg (fun x : SolidTorus => ‖(x.2 : ℂ)‖)
        ((hm.filling.isClosedEmbedding_solidTorus _).injective heq)
      simp only [SolidTorus.core, norm_zero] at h0
      rw [norm_cuspRadialPoint _ (hm.height_pos l) ((hm.height_pos l).trans hp)] at h0
      exact (div_pos (hm.height_pos l) ((hm.height_pos l).trans hp)).ne h0
  · rintro ⟨hn', hn⟩
    rcases hm.exists_parameter (R := fun _ => 1) hn' with ⟨p, hp, rfl⟩ | ⟨i, x, hx, rfl⟩
    · exact ⟨_, hm.fullMap_of_mem (lowerRegion_subset hp)⟩
    · simp only [liftedTube, extendedTube, dif_pos hx] at hn ⊢
      have hx0 : x.2 ≠ 0 := fun h0 => hn i (Circle.exp (2 * Real.pi * x.1))
        (congrArg _ (Prod.ext rfl (Subtype.ext h0.symm)))
      exact ⟨_, hm.fullMap_cusp i.2 _ hx hx0⟩

end IsFilledModel

end Canon

end
