/-
Lifting a smooth family of systems of bands cut along a wall through a cut map.
-/
import Canon.Lemmas.Skein.Cut.Lift

/-!
# Lifting a smooth family of cut bands to the cut surface

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  A single system of
bands of `S × ℝ` cut along `W` is the image of a boundary tangle of `S₁`
(`Skein.IsCutMap.exists_isTangleParam_of_isCutBandSystem`).  Here the same is done for a smooth
one-parameter family of cut band systems, and the lifts are chosen so that they depend smoothly
on the parameter: the closed bands are carried back by the inverse of `j` off the wall, after
one clamp of their width which serves all times, and each rectangle is lifted for all times at
once, by one continuous lift of the map `(v, p) ↦ A v k p` on the product of the line with the
closed rectangle, which is smooth because `j` is an immersion.

## Main statements

* `Skein.IsCutMap.exists_isSmoothBandDeformation_lift`: a smooth family of systems of bands cut
  along the wall lifts to a smooth family of boundary tangles of the cut surface.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

/-- **Cutting a smooth family.**  A smooth family of systems of bands cut along the wall, all
of whose members (for every real time) are cut band systems with the height hypothesis of
CUT-II, and whose closed bands do not move before the time `0` and after the time `1`, lifts to
a smooth family of tangles of the cut surface: at every time the bands upstairs are the preimage
of the bands downstairs, and every rectangle upstairs lies over the rectangle downstairs with
the same index, point by point. -/
theorem IsCutMap.exists_isSmoothBandDeformation_lift [T2Space S₁] (hj : IsCutMap j W)
    {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hcA : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c A)
    (hc0 : ∀ v, v ≤ 0 → c v = c 0) (hc1 : ∀ v, 1 ≤ v → c v = c 1)
    (hA : ∀ v, IsCutBandSystem W (c v) (A v))
    (hh : ∀ v, ∀ y y' : S₁, y' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y → ∀ t : ℝ,
      (j y, t) ∈ bandSystemSet (c v) (A v) → (j y', t) ∈ bandSystemSet (c v) (A v) →
      j y = j y') :
    ∃ (c₁ : ℝ → Fin n → ℝ × ℝ → S₁ × ℝ) (a₁ : ℝ → Fin m → ℝ × ℝ → S₁ × ℝ),
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c₁ a₁ ∧
      ∀ v, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) (c₁ v) (a₁ v) ∧
        bandSystemSet (c₁ v) (a₁ v) = Prod.map j id ⁻¹' bandSystemSet (c v) (A v) ∧
        ∀ k, ∀ p ∈ bandRect, Prod.map j id (a₁ v k p) = A v k p := by
  obtain ⟨hcsm, hAsm⟩ := hcA
  -- the closed bands: the inverse of the cut map off the wall, after one clamp for all times
  obtain ⟨g, hg, hgj⟩ := hj.exists_leftInverse
  have hjg : ∀ y, y ∉ W → j (g y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hj.surjective y
    rw [hgj x hy]
  have hU : IsOpen {p : S × ℝ | p.1 ∉ W} := hj.isClosed_wall.isOpen_compl.preimage continuous_fst
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen (F := c)
    (fun i => (hcsm i).continuous) (fun u _ => (hA u).isBandFamily) hU
    fun u _ => (hA u).notMem_wall
  have hδW : ∀ v i s t, |t| < 1 + δ → (c v i (s, t)).1 ∉ W := by
    intro v i s t ht
    rcases le_total v 0 with h | h
    · rw [hc0 v h]
      exact hδU 0 ⟨le_rfl, zero_le_one⟩ i s t ht
    · rcases le_total 1 v with h' | h'
      · rw [hc1 v h']
        exact hδU 1 ⟨zero_le_one, le_rfl⟩ i s t ht
      · exact hδU v ⟨h, h'⟩ i s t ht
  have hcW : ∀ v i (p : ℝ × ℝ), (c v i (p.1, widthClamp δ p.2)).1 ∉ W := fun v i p =>
    hδW v i p.1 _ (abs_widthClamp_lt hδ p.2)
  set c₁ : ℝ → Fin n → ℝ × ℝ → S₁ × ℝ := fun v i p =>
    (g (c v i (p.1, widthClamp δ p.2)).1, (c v i (p.1, widthClamp δ p.2)).2) with hc₁def
  have hmap : ∀ v i (p : ℝ × ℝ), Prod.map j (id : ℝ → ℝ) (c₁ v i p) =
      c v i (p.1, widthClamp δ p.2) := fun v i p => Prod.ext (hjg _ (hcW v i p)) rfl
  have hc₁sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => c₁ q.1 i q.2 := by
    intro i
    have hclamp : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.1, widthClamp δ q.2.2) :=
      contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_widthClamp δ).comp (contDiff_snd.comp contDiff_snd))))
    have hcc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ =>
        c q.1 i (q.2.1, widthClamp δ q.2.2) := (hcsm i).comp hclamp
    exact (hg.comp_contMDiff hcc.fst fun q => hcW q.1 i q.2).prodMk hcc.snd
  have hc₁b : ∀ v, IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c₁ v) := by
    intro v
    have hcb := (hA v).isBandFamily.comp_widthClamp hδ
    refine hj.isBandFamily_of_prodMap (fun i => ?_) ?_ fun i p => ?_
    · exact (hg.comp_contMDiff (hcb.1 i).fst fun p => hcW v i p).prodMk (hcb.1 i).snd
    · simp only [hmap]
      exact hcb
    · change j (g (c v i (p.1, widthClamp δ p.2)).1) ∉ W
      rw [hjg _ (hcW v i p)]
      exact hcW v i p
  have hc₁ : ∀ v i s t, |t| ≤ 1 → Prod.map j (id : ℝ → ℝ) (c₁ v i (s, t)) = c v i (s, t) := by
    intro v i s t ht
    rw [hmap v i (s, t)]
    change c v i (s, widthClamp δ t) = c v i (s, t)
    rw [widthClamp_of_abs_le hδ (by linarith)]
  -- the rectangles: one continuous lift in the time and the point together
  have hlift : ∀ k, ∃ G : ℝ × ℝ × ℝ → S₁, ContinuousOn G ((univ : Set ℝ) ×ˢ bandRect) ∧
      ∀ q ∈ (univ : Set ℝ) ×ˢ bandRect, j (G q) = (A q.1 k q.2).1 := by
    intro k
    refine exists_continuousOn_lift_of_convex hj.isClosedMap hj.surjective hj.finite_preimage
      (R₀ := (univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (convex_univ.prod ((convex_Ioo (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
      (prod_mono subset_rfl (prod_mono Ioo_subset_Icc_self subset_rfl)) ?_
      (β := fun q => (A q.1 k q.2).1) (hAsm k).continuousOn.fst ?_
    · rw [closure_prod_eq, closure_prod_eq, closure_univ,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Icc]
    · rintro q ⟨-, hq1, hq2⟩ x x' hx hx'
      refine hj.eq_of_notMem_wall (hx.trans hx'.symm) ?_
      rw [hx]
      exact (hA q.1).notMem_wall_of_mem_Ioo k ⟨Ioo_subset_Icc_self hq1, hq2⟩ hq1.1.ne' hq1.2.ne
  choose G hG hGj using hlift
  have hGsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (G k) ((univ : Set ℝ) ×ˢ bandRect) :=
    fun k => contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv (hG k)
      (((contMDiffOn_prod_iff _).1 (hAsm k)).1.congr fun q hq => hGj k q hq)
  refine ⟨c₁, fun v k p => (G k (v, p), (A v k p).2),
    ⟨hc₁sm, fun k => (hGsm k).prodMk ((contMDiffOn_prod_iff _).1 (hAsm k)).2⟩, fun v => ?_⟩
  have hGv : ∀ k, ContinuousOn (fun p : ℝ × ℝ => G k (v, p)) bandRect := fun k =>
    (hG k).comp (by fun_prop) fun p hp => ⟨mem_univ _, hp⟩
  have hGjv : ∀ k, ∀ p ∈ bandRect, j (G k (v, p)) = (A v k p).1 := fun k p hp =>
    hGj k (v, p) ⟨mem_univ _, hp⟩
  obtain ⟨h1, h2⟩ := (hA v).isTangleParam_lift hj (hc₁b v) (hc₁ v) hGv hGjv (hh v)
  exact ⟨h1, h2, fun k p hp => Prod.ext (hGjv k p hp) rfl⟩

end Skein
