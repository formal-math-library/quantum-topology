/-
Lifting a system of bands cut along a wall through a cut map.
-/
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Skein.Cut.ProperLift
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.TangleStack

/-!
# Lifting cut bands to the cut surface

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  A system of bands of
`S × ℝ` cut along `W` (`Skein.IsCutBandSystem`) is the image under `(z, h) ↦ (j z, h)` of the
bands of a boundary tangle of `S₁`, with the same index sets, whose set of points is the whole
preimage of the set of points of the system.

## Main statements

* `Skein.IsCutMap.exists_isBandFamily_lift`: closed bands off the wall lift to closed bands.
* `Skein.IsCutMap.exists_isTangleParam_of_isCutBandSystem`: the lift of a system of cut bands.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

namespace IsCutMap

variable {j : S₁ → S} {W : Set S}

/-! ### The thickened cut map -/

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The map `(z, h) ↦ (j z, h)` of the thickened surfaces is smooth. -/
theorem contMDiff_prodMap (hj : IsCutMap j W) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
  hj.contMDiff.prodMap contMDiff_id

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of the map `(z, h) ↦ (j z, h)` of the thickened surfaces is injective at
every point. -/
theorem injective_mfderiv_prodMap (hj : IsCutMap j W) (p : S₁ × ℝ) :
    Function.Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map j (id : ℝ → ℝ)) p) := by
  rw [mfderiv_prodMap (hj.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id]
  exact (hj.injective_mfderiv p.1).prodMap
    ((mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := p.2)).symm ▸ Function.injective_id)

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the thickened cut surface is a boundary point exactly when its image lies over a
boundary point or over the wall. -/
theorem mem_boundary_prod_iff (hj : IsCutMap j W) (p : S₁ × ℝ) :
    p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) ↔
      j p.1 ∈ (𝓡∂ 2).boundary S ∨ j p.1 ∈ W := by
  rw [TangleStack.mem_boundary_prod_real_iff]
  exact hj.mem_boundary_iff p.1

/-! ### Closed bands -/

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Smooth maps of the plane into the thickened cut surface whose images in the thickened
surface are a family of closed bands all of whose values lie off the wall are a family of closed
bands. -/
theorem isBandFamily_of_prodMap (hj : IsCutMap j W) {n : ℕ} {c₁ : Fin n → ℝ × ℝ → S₁ × ℝ}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c₁ i))
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun i p => Prod.map j (id : ℝ → ℝ) (c₁ i p))
    (hW : ∀ i p, j (c₁ i p).1 ∉ W) : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c₁ := by
  obtain ⟨-, hper, hder, hemb, hint⟩ := hc
  have hinj : ∀ i i' p p', Prod.map j (id : ℝ → ℝ) (c₁ i p) = Prod.map j (id : ℝ → ℝ) (c₁ i' p') →
      c₁ i p = c₁ i' p' := by
    intro i i' p p' h
    have h1 : j (c₁ i p).1 = j (c₁ i' p').1 := congrArg (fun r : S × ℝ => r.1) h
    have h2 : (c₁ i p).2 = (c₁ i' p').2 := congrArg (fun r : S × ℝ => r.2) h
    exact Prod.ext (hj.eq_of_notMem_wall h1 (hW i p)) h2
  refine ⟨hsm, fun i s t => hinj _ _ _ _ (hper i s t), fun i s t ht => ?_,
    fun i i' s t s' t' ht ht' h =>
      hemb i i' s t s' t' ht ht' (congrArg (Prod.map j (id : ℝ → ℝ)) h), fun i s t ht => ?_⟩
  · have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ)) (c₁ i (s, t)) :=
      hj.contMDiff_prodMap.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c₁ i) (s, t) :=
      (hsm i).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp (s, t) h1 h2
    have h4 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ) ∘ c₁ i) (s, t)) := hder i s t ht
    rw [h3] at h4
    exact Function.Injective.of_comp h4
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    rcases (hj.mem_boundary_prod_iff _).1 hb with h | h
    · have h5 := hint i s t ht
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h5
      exact h5 (TangleStack.mem_boundary_prod_real_iff.2 h)
    · exact hW i (s, t) h

/-- Closed bands of the thickened surface which do not meet the wall are the images of closed
bands of the thickened cut surface. -/
theorem exists_isBandFamily_lift (hj : IsCutMap j W) {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (hW : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 ∉ W) :
    ∃ c₁ : Fin n → ℝ × ℝ → S₁ × ℝ, IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c₁ ∧
      ∀ i s t, |t| ≤ 1 → Prod.map j (id : ℝ → ℝ) (c₁ i (s, t)) = c i (s, t) := by
  obtain ⟨g, hg, hgj⟩ := hj.exists_leftInverse
  have hjg : ∀ y, y ∉ W → j (g y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hj.surjective y
    rw [hgj x hy]
  have hU : IsOpen {p : S × ℝ | p.1 ∉ W} := hj.isClosed_wall.isOpen_compl.preimage continuous_fst
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen (F := fun _ => c)
    (fun i => (hc.1 i).continuous.comp continuous_snd) (fun _ _ => hc) hU fun _ _ => hW
  have hcW : ∀ i (p : ℝ × ℝ), (c i (p.1, widthClamp δ p.2)).1 ∉ W := fun i p =>
    hδU 0 ⟨le_rfl, zero_le_one⟩ i p.1 _ (abs_widthClamp_lt hδ p.2)
  have hcb := hc.comp_widthClamp hδ
  have hmap : ∀ i (p : ℝ × ℝ), Prod.map j (id : ℝ → ℝ)
      (g (c i (p.1, widthClamp δ p.2)).1, (c i (p.1, widthClamp δ p.2)).2) =
      c i (p.1, widthClamp δ p.2) := fun i p => Prod.ext (hjg _ (hcW i p)) rfl
  refine ⟨fun i p => (g (c i (p.1, widthClamp δ p.2)).1, (c i (p.1, widthClamp δ p.2)).2),
    hj.isBandFamily_of_prodMap (fun i => ?_) ?_ fun i p => ?_, fun i s t ht => ?_⟩
  · exact (hg.comp_contMDiff (hcb.1 i).fst fun p => hcW i p).prodMk (hcb.1 i).snd
  · simp only [hmap]
    exact hcb
  · change j (g (c i (p.1, widthClamp δ p.2)).1) ∉ W
    rw [hjg _ (hcW i p)]
    exact hcW i p
  · rw [hmap i (s, t)]
    change c i (s, widthClamp δ t) = c i (s, t)
    rw [widthClamp_of_abs_le hδ (by linarith)]

/-! ### Rectangles: the lifts of the ends -/

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A continuous lift of a rectangle whose end `t` lies over one point is constant on that
end: a connected set in a finite fibre is a point. -/
theorem lift_end_eq [T1Space S₁] (hj : IsCutMap j W) {G : ℝ × ℝ → S₁} {β : ℝ × ℝ → S}
    (hG : ContinuousOn G bandRect) (hGj : ∀ p ∈ bandRect, j (G p) = β p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : ∀ s ∈ Icc (-1 : ℝ) 1, β (t, s) = β (t, 0)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : G (t, s) = G (t, 0) := by
  have hc : ContinuousOn (fun r : ℝ => G (t, r)) (Icc (-1 : ℝ) 1) :=
    hG.comp (by fun_prop) fun r hr => ⟨ht, hr⟩
  have hm : MapsTo (fun r : ℝ => G (t, r)) (Icc (-1 : ℝ) 1) (j ⁻¹' {β (t, 0)}) := fun r hr => by
    change j (G (t, r)) = β (t, 0)
    rw [hGj _ ⟨ht, hr⟩, hv r hr]
  exact isPreconnected_Icc.constant_of_mapsTo (hj.finite_preimage _).isDiscrete hc hm hs
    ⟨by norm_num, zero_le_one⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Near a point of the cut surface, a local equation of the wall around its image does not take
both signs at interior points: these form a connected set near the point, and they do not go to
the wall. -/
theorem exists_nhds_forall_not_pos_neg (hj : IsCutMap j W) (x : S₁) {U : Set S}
    (hU : U ∈ 𝓝 (j x)) {φ : S → ℝ} (hφ : ContinuousOn φ U) (hWU : W ∩ U = {z ∈ U | φ z = 0}) :
    ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ z' ∈ V, z ∉ (𝓡∂ 2).boundary S₁ → z' ∉ (𝓡∂ 2).boundary S₁ →
      0 < φ (j z) → ¬ φ (j z') < 0 := by
  obtain ⟨V, hVU, hVo, hxV, hVc⟩ := exists_isOpen_isPreconnected_diff_boundary x
    (hj.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨V, hVo.mem_nhds hxV, fun z hz z' hz' hzb hzb' hpos hneg => ?_⟩
  have hc : ContinuousOn (fun y => φ (j y)) (V \ (𝓡∂ 2).boundary S₁) :=
    hφ.comp hj.continuous.continuousOn fun y hy => hVU hy.1
  obtain ⟨w, hw, hw0⟩ := hVc.intermediate_value ⟨hz', hzb'⟩ ⟨hz, hzb⟩ hc
    (show (0 : ℝ) ∈ Icc (φ (j z')) (φ (j z)) from ⟨hneg.le, hpos.le⟩)
  have hwW : j w ∈ W ∩ U := by
    rw [hWU]
    exact ⟨hVU hw.1, hw0⟩
  exact hw.2 ((hj.mem_wall_iff w).1 hwW.1).1

end IsCutMap

/-- The points `(t, s)` with `t` an end parameter and `s ∈ [-1, 1]` lie in the rectangle. -/
theorem mk_mem_bandRect_of_mem_pair {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : ((t, s) : ℝ × ℝ) ∈ bandRect := by
  rcases ht with rfl | rfl
  · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩

namespace IsCutBandSystem

variable {j : S₁ → S} {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {A : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inner points of a cut rectangle lie off the wall. -/
theorem notMem_wall_of_mem_Ioo (hA : IsCutBandSystem W c A) (k : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (h0 : p.1 ≠ 0) (h1 : p.1 ≠ 1) : (A k p).1 ∉ W := fun hw =>
  ((hA.mem_iff k p hp).1 (Or.inr hw)).elim h0 h1

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A lift of a cut rectangle meets the boundary of the cut surface exactly in its two ends. -/
theorem lift_mem_boundary_iff (hA : IsCutBandSystem W c A) (hj : IsCutMap j W) (k : Fin m)
    {G : ℝ × ℝ → S₁} (hGj : ∀ p ∈ bandRect, j (G p) = (A k p).1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : G p ∈ (𝓡∂ 2).boundary S₁ ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [hj.mem_boundary_iff, hGj p hp]
  exact hA.mem_iff k p hp

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Continuous lifts of two different ends of cut rectangles which are the same segment over
the wall are different: the two rectangles approach the wall from its two sides, and the
interior points of the cut surface near one of its boundary points lie on one side. -/
theorem lift_end_ne (hA : IsCutBandSystem W c A) (hj : IsCutMap j W) {G : Fin m → ℝ × ℝ → S₁}
    (hG : ∀ k, ContinuousOn (G k) bandRect) (hGj : ∀ k, ∀ p ∈ bandRect, j (G k p) = (A k p).1)
    {k k' : Fin m} {t t' : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ))
    (hne : (k, t) ≠ (k', t')) (hw : (A k (t, 0)).1 ∈ W) (he : A k (t, 0) = A k' (t', 0)) :
    G k (t, 0) ≠ G k' (t', 0) := by
  intro hGe
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hjx : j (G k (t, 0)) = (A k (t, 0)).1 := hGj k _ (mk_mem_bandRect_of_mem_pair ht h0)
  obtain ⟨U, hU, φ, hφ, hWU, hsides⟩ := hA.sides k k' t ht t' ht' hne hw he
  obtain ⟨V, hV, hVs⟩ := hj.exists_nhds_forall_not_pos_neg (G k (t, 0)) (by rw [hjx]; exact hU)
    hφ hWU
  -- the lift of the core of a rectangle near an end: interior points of `V`
  have key : ∀ (l : Fin m) (r : ℝ), r ∈ ({0, 1} : Set ℝ) → G l (r, 0) = G k (t, 0) →
      ∀ᶠ τ in 𝓝[Ioo 0 1] r, G l (τ, 0) ∈ V ∧ G l (τ, 0) ∉ (𝓡∂ 2).boundary S₁ ∧
        j (G l (τ, 0)) = (A l (τ, 0)).1 := by
    intro l r hr hl
    have hr' : ((r, 0) : ℝ × ℝ) ∈ bandRect := mk_mem_bandRect_of_mem_pair hr h0
    have hmaps : ∀ τ ∈ Ioo (0 : ℝ) 1, ((τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ =>
      ⟨Ioo_subset_Icc_self hτ, h0⟩
    have htend : Filter.Tendsto (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) (𝓝[Ioo 0 1] r)
        (𝓝[bandRect] (r, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.prodMk_left (0 : ℝ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin hmaps)
    have h1 : ∀ᶠ τ in 𝓝[Ioo 0 1] r, G l (τ, 0) ∈ V :=
      ((hG l (r, 0) hr').tendsto.comp htend).eventually (by rw [hl]; exact hV)
    filter_upwards [h1, self_mem_nhdsWithin] with τ hτV hτ
    refine ⟨hτV, fun hb => ?_, hGj l _ (hmaps τ hτ)⟩
    rcases (hA.lift_mem_boundary_iff hj l (hGj l) (hmaps τ hτ)).1 hb with h | h
    · exact hτ.1.ne' h
    · exact hτ.2.ne h
  have hnb : ∀ r ∈ ({0, 1} : Set ℝ), (𝓝[Ioo (0 : ℝ) 1] r).NeBot := fun r hr =>
    mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioo zero_ne_one]
      rcases hr with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩)
  have := hnb t ht
  have := hnb t' ht'
  rcases hsides with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · obtain ⟨τ, ⟨hτV, hτb, hτj⟩, hτp⟩ := ((key k t ht rfl).and hp).exists
    obtain ⟨τ', ⟨hτV', hτb', hτj'⟩, hτn⟩ := ((key k' t' ht' hGe.symm).and hn).exists
    exact hVs _ hτV _ hτV' hτb hτb' (by rw [hτj]; exact hτp) (by rw [hτj']; exact hτn)
  · obtain ⟨τ, ⟨hτV, hτb, hτj⟩, hτn⟩ := ((key k t ht rfl).and hn).exists
    obtain ⟨τ', ⟨hτV', hτb', hτj'⟩, hτp⟩ := ((key k' t' ht' hGe.symm).and hp).exists
    exact hVs _ hτV' _ hτV hτb' hτb (by rw [hτj']; exact hτp) (by rw [hτj]; exact hτn)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Continuous lifts of cut rectangles are embedded and pairwise disjoint at equal heights: two
parameters with the same lift and the same height are equal. -/
theorem lift_injective [T1Space S₁] (hA : IsCutBandSystem W c A) (hj : IsCutMap j W)
    {G : Fin m → ℝ × ℝ → S₁} (hG : ∀ k, ContinuousOn (G k) bandRect)
    (hGj : ∀ k, ∀ p ∈ bandRect, j (G k p) = (A k p).1) {k k' : Fin m} {p p' : ℝ × ℝ}
    (hp : p ∈ bandRect) (hp' : p' ∈ bandRect) (hGe : G k p = G k' p')
    (hh : (A k p).2 = (A k' p').2) : k = k' ∧ p = p' := by
  have hAe : A k p = A k' p' :=
    Prod.ext (by rw [← hGj k p hp, ← hGj k' p' hp', hGe]) hh
  rcases hA.eq_of_eq k k' p hp p' hp' hAe with h | ⟨hw, h2, hs⟩
  · exact h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have ht : p.1 ∈ ({0, 1} : Set ℝ) := (hA.mem_iff k p hp).1 (Or.inr hw)
  have ht' : p'.1 ∈ ({0, 1} : Set ℝ) := (hA.mem_iff k' p' hp').1 (Or.inr (by rw [← hAe]; exact hw))
  by_cases hkt : (k, p.1) = (k', p'.1)
  · exact ⟨congrArg Prod.fst hkt, Prod.ext (congrArg Prod.snd hkt) h2⟩
  · have hw0 : (A k (p.1, 0)).1 ∈ W := by
      rw [← hA.vertical k p.1 ht p.2 hp.2]
      exact hw
    have hne := hA.lift_end_ne hj hG hGj ht ht' hkt hw0 (hs 0 h0)
    have e1 : G k p = G k (p.1, 0) :=
      hj.lift_end_eq (hG k) (hGj k) hp.1 (fun s hs => hA.vertical k p.1 ht s hs) hp.2
    have e2 : G k' p' = G k' (p'.1, 0) :=
      hj.lift_end_eq (hG k') (hGj k') hp'.1 (fun s hs => hA.vertical k' p'.1 ht' s hs) hp'.2
    exact absurd (e1.symm.trans (hGe.trans e2)) hne

end IsCutBandSystem

/-- **The tangle of given lifts.**  Let `j : S₁ → S` cut the surface `S` along the wall `W`,
and let `c`, `A` be a system of bands of `S × ℝ` cut along `W` whose boundary points have
distinct heights over the image of each connected component of the boundary of `S₁`.  Closed
bands `c₁` of `S₁ × ℝ` over the closed bands `c`, together with the rectangles
`p ↦ (G k p, height of A k p)` for any continuous lifts `G k` of the first components of the
rectangles `A k`, are a boundary tangle of `S₁` whose set of points is the whole preimage of the
set of points of the system. -/
theorem IsCutBandSystem.isTangleParam_lift [T2Space S₁] {j : S₁ → S} {W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {A : Fin m → ℝ × ℝ → S × ℝ} (hA : IsCutBandSystem W c A)
    (hj : IsCutMap j W) {c₁ : Fin n → ℝ × ℝ → S₁ × ℝ}
    (hc₁b : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c₁)
    (hc₁ : ∀ i s t, |t| ≤ 1 → Prod.map j id (c₁ i (s, t)) = c i (s, t))
    {G : Fin m → ℝ × ℝ → S₁} (hG : ∀ k, ContinuousOn (G k) bandRect)
    (hGj : ∀ k, ∀ p ∈ bandRect, j (G k p) = (A k p).1)
    (hh : ∀ x x' : S₁, x' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x → ∀ t : ℝ,
      (j x, t) ∈ bandSystemSet c A → (j x', t) ∈ bandSystemSet c A → j x = j x') :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ (fun k p => (G k p, (A k p).2)) ∧
      bandSystemSet c₁ (fun k p => (G k p, (A k p).2)) =
        Prod.map j id ⁻¹' bandSystemSet c A := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hmap : ∀ k, ∀ p ∈ bandRect, Prod.map j id (G k p, (A k p).2) = A k p := fun k p hp =>
    Prod.ext (hGj k p hp) rfl
  have hend : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, G k (t, s) = G k (t, 0) :=
    fun k t ht s hs => hj.lift_end_eq (hG k) (hGj k) (mk_mem_bandRect_of_mem_pair ht h0).1
      (fun r hr => hA.vertical k t ht r hr) hs
  -- the points of the lifted bands are the preimage
  have hset : bandSystemSet c₁ (fun k p => (G k p, (A k p).2)) =
      Prod.map j id ⁻¹' bandSystemSet c A := by
    ext ⟨x, h⟩
    constructor
    · rintro (⟨i, s, t, ht, hx⟩ | hx)
      · refine Or.inl ⟨i, s, t, ht, ?_⟩
        rw [← hc₁ i s t ht, hx]
      · obtain ⟨k, p, hp, hpx⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨k, p, hp,
          (hmap k p hp).symm.trans (congrArg (Prod.map j id) hpx)⟩)
    · rintro (⟨i, s, t, ht, hx⟩ | hx)
      · refine Or.inl ⟨i, s, t, ht, ?_⟩
        have e := (hc₁ i s t ht).trans hx
        have e1 : j (c₁ i (s, t)).1 = j x := congrArg Prod.fst e
        have e2 : (c₁ i (s, t)).2 = h := congrArg Prod.snd e
        have hw : j (c₁ i (s, t)).1 ∉ W := by
          have := hA.notMem_wall i s t ht
          rwa [← hc₁ i s t ht] at this
        exact Prod.ext (hj.eq_of_notMem_wall e1 hw) e2
      · obtain ⟨k, p, hp, hpx⟩ := mem_iUnion.1 hx
        have e1 : (A k p).1 = j x := congrArg Prod.fst hpx
        have e2 : (A k p).2 = h := congrArg Prod.snd hpx
        refine Or.inr (mem_iUnion.2 ?_)
        by_cases hw : j x ∈ W
        · have ht : p.1 ∈ ({0, 1} : Set ℝ) := (hA.mem_iff k p hp).1 (Or.inr (by rw [e1]; exact hw))
          have hv : (A k (p.1, 0)).1 = j x := by rw [← hA.vertical k p.1 ht p.2 hp.2, ← e1]
          obtain ⟨k', t', ht', hne, he⟩ := hA.exists_partner k p.1 ht (by rw [hv]; exact hw)
          have hGne := hA.lift_end_ne hj hG hGj ht ht' (fun h => hne h.symm)
            (by rw [hv]; exact hw) he.symm
          have hp0 : ((p.1, 0) : ℝ × ℝ) ∈ bandRect := mk_mem_bandRect_of_mem_pair ht h0
          have hp0' : ((t', 0) : ℝ × ℝ) ∈ bandRect := mk_mem_bandRect_of_mem_pair ht' h0
          have f1 : j x = j (G k (p.1, 0)) := by rw [hGj k _ hp0, hv]
          have f2 : j (G k (p.1, 0)) = j (G k' (t', 0)) := by
            rw [hGj k _ hp0, hGj k' _ hp0', he]
          rcases hj.fibre_le_two _ _ _ f1 f2 with h1 | h1 | h1
          · exact ⟨k, p, hp, Prod.ext ((hend k p.1 ht p.2 hp.2).trans h1.symm) e2⟩
          · exact absurd h1 hGne
          · have hs : ∀ s ∈ Icc (-1 : ℝ) 1, A k (p.1, s) = A k' (t', s) := by
              rcases hA.eq_of_eq k k' (p.1, 0) hp0 (t', 0) hp0' he.symm with h | h
              · exact absurd (Prod.ext h.1.symm (congrArg Prod.fst h.2).symm) hne
              · exact h.2.2
            refine ⟨k', (t', p.2), mk_mem_bandRect_of_mem_pair ht' hp.2, Prod.ext ?_ ?_⟩
            · exact (hend k' t' ht' p.2 hp.2).trans h1.symm
            · change (A k' (t', p.2)).2 = h
              rw [← hs p.2 hp.2]
              exact e2
        · refine ⟨k, p, hp, Prod.ext ?_ e2⟩
          exact (hj.eq_of_notMem_wall ((hGj k p hp).trans e1).symm hw).symm
  -- the lifted rectangles are smooth
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => (G k p, (A k p).2)) bandRect := fun k =>
    (contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv (hG k)
      (((contMDiffOn_prod_iff _).1 (hA.contMDiffOn k)).1.congr fun p hp => hGj k p hp)).prodMk
      ((contMDiffOn_prod_iff _).1 (hA.contMDiffOn k)).2
  refine ⟨⟨⟨hc₁b, hsm, fun k p hp => ?_, fun k k' p hp p' hp' h => ?_, fun k p hp => ?_, ?_⟩,
    fun k t ht s hs => ?_, fun k t ht => hA.strictMonoOn k t ht,
    fun p hp q hq hpb hqb hcomp hpq => ?_⟩, hset⟩
  · have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ)) (G k p, (A k p).2) :=
      hj.contMDiff_prodMap.mdifferentiableAt (by simp)
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun p => (G k p, (A k p).2)) bandRect p :=
      (hsm k p hp).mdifferentiableWithinAt (by simp)
    have h3 := mfderiv_comp_mfderivWithin p h1 h2 (TangleStack.uniqueMDiffOn_bandRect p hp)
    have h4 : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ) ∘ fun p => (G k p, (A k p).2)) bandRect p) := by
      have e : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map j (id : ℝ → ℝ) ∘ fun p => (G k p, (A k p).2)) bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (A k) bandRect p :=
        mfderivWithin_congr (fun q hq => hmap k q hq) (hmap k p hp)
      rw [e]
      exact hA.injective_mfderivWithin k p hp
    rw [h3] at h4
    exact Function.Injective.of_comp h4
  · exact hA.lift_injective hj hG hGj hp hp' (congrArg (fun r : S₁ × ℝ => r.1) h)
      (congrArg (fun r : S₁ × ℝ => r.2) h)
  · rw [TangleStack.mem_boundary_prod_real_iff]
    exact hA.lift_mem_boundary_iff hj k (hGj k) hp
  · rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : Prod.map j id x ∈ bandSet c := by
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact ⟨i, s, t, ht, (hc₁ i s t ht).symm⟩
    have h2 : Prod.map j id x ∈ arcBandSet A := by
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx'
      exact mem_iUnion.2 ⟨k, p, hp, (hmap k p hp).symm⟩
    exact Set.disjoint_left.1 hA.disjoint h1 h2
  · exact ⟨(hA.lift_mem_boundary_iff hj k (hGj k) (mk_mem_bandRect_of_mem_pair ht hs)).2 ht,
      hend k t ht s hs⟩
  · have hp1 : p.1 ∈ (𝓡∂ 2).boundary S₁ := TangleStack.mem_boundary_prod_real_iff.1 hpb
    have hq1 : q.1 ∈ (𝓡∂ 2).boundary S₁ := TangleStack.mem_boundary_prod_real_iff.1 hqb
    have hqc : q.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) p.1 := by
      rw [hcomp]
      exact mem_connectedComponentIn hq1
    rw [hset] at hp hq
    have hjeq : j p.1 = j q.1 := hh p.1 q.1 hqc p.2 hp (by rw [hpq]; exact hq)
    exact Prod.ext (hj.eq_of_mem_component _ _ hjeq hqc) hpq


/-- **Lifting cut bands.**  Let `j : S₁ → S` cut the surface `S` along the wall `W`.  A system
of bands of `S × ℝ` cut along `W`, whose boundary points have distinct heights over the image of
each connected component of the boundary of `S₁`, is the image under `(z, h) ↦ (j z, h)` of the
bands of a boundary tangle of `S₁` with the same index sets, and the set of points of this
tangle is the whole preimage of the set of points of the system. -/
theorem IsCutMap.exists_isTangleParam_of_isCutBandSystem [T2Space S₁] {j : S₁ → S}
    {W : Set S} (hj : IsCutMap j W) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {A : Fin m → ℝ × ℝ → S × ℝ} (hA : IsCutBandSystem W c A)
    (hh : ∀ x x' : S₁, x' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x → ∀ t : ℝ,
      (j x, t) ∈ bandSystemSet c A → (j x', t) ∈ bandSystemSet c A → j x = j x') :
    ∃ (c₁ : Fin n → ℝ × ℝ → S₁ × ℝ) (a₁ : Fin m → ℝ × ℝ → S₁ × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁ ∧
      bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet c A ∧
      (∀ i s t, |t| ≤ 1 → Prod.map j id (c₁ i (s, t)) = c i (s, t)) ∧
      ∀ k, ∀ p ∈ bandRect, Prod.map j id (a₁ k p) = A k p := by
  obtain ⟨c₁, hc₁b, hc₁⟩ := hj.exists_isBandFamily_lift hA.isBandFamily hA.notMem_wall
  -- continuous lifts of the rectangles
  have hlift : ∀ k, ∃ G : ℝ × ℝ → S₁, ContinuousOn G bandRect ∧
      ∀ p ∈ bandRect, j (G p) = (A k p).1 := fun k =>
    exists_continuousOn_lift_bandRect hj.continuous hj.isClosedMap hj.surjective
      hj.finite_preimage (β := fun p => (A k p).1) (hA.contMDiffOn k).continuousOn.fst (by
        rintro p ⟨hp1, hp2⟩ x x' hx hx'
        refine hj.eq_of_notMem_wall (hx.trans hx'.symm) ?_
        rw [hx]
        exact hA.notMem_wall_of_mem_Ioo k ⟨Ioo_subset_Icc_self hp1, hp2⟩ hp1.1.ne' hp1.2.ne)
  choose G hG hGj using hlift
  obtain ⟨h1, h2⟩ := hA.isTangleParam_lift hj hc₁b hc₁ hG hGj hh
  exact ⟨c₁, fun k p => (G k p, (A k p).2), h1, h2, hc₁, fun k p hp =>
    Prod.ext (hGj k p hp) rfl⟩

end Skein
