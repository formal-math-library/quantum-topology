/-
The cores of the pieces of a tangle of bands are the inverse image of the cores.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Pieces
import Canon.Lemmas.Links5.Proofs.StatedTangle.ClassEquiv
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column

/-!
# The cores of the pieces of a tangle of bands

## Main results

* `Links5.framedProj_coreFrame`: the framed cores of the pieces lie over those of the tangle.
* `Links5.isPreimage_coreTangle`: the tangles of the cores of the pieces are the inverse image of
  the tangle of the cores.
-/

open Set Canon Skein Filter
open Canon.Skein (FramedPoint thickeningModel)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- The framed core of a band of a piece lies over that of the band below. -/
theorem framedProj_coreFrame {k : Fin G.numPieces} {b₁ : ℝ × ℝ → (G.piece k).punctured × ℝ}
    {b : ℝ × ℝ → S.punctured × ℝ} {t t' : ℝ}
    (hb₁ : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => b₁ (t, s)) 0)
    (h : ∀ s, |s| ≤ 1 → Prod.map (G.proj k) id (b₁ (t, s)) = b (t', s)) :
    G.framedProj k (coreFrame b₁ t) = coreFrame b t' := by
  refine Bundle.TotalSpace.ext (h 0 (by simp)) (heq_of_eq ?_)
  have he : (fun s => b (t', s)) =ᶠ[𝓝 0] G.thickProj k ∘ fun s => b₁ (t, s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    exact (h s (by simpa using (mem_ball_zero_iff.1 hs).le)).symm
  have hk : MDifferentiableAt thickeningModel thickeningModel (G.thickProj k) (b₁ (t, 0)) :=
    ((G.proj_contMDiff k).prodMap contMDiff_id : ContMDiff thickeningModel thickeningModel ∞
      (G.thickProj k)).mdifferentiableAt (by simp)
  have h' := mfderiv_comp (0 : ℝ) hk hb₁
  rw [← he.mfderiv_eq] at h'
  exact (DFunLike.congr_fun h' (1 : ℝ)).symm

/-- The transversal of a closed band is smooth. -/
theorem mdifferentiableAt_transversal_loop {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {X : Set F} (hp : IsTangleParam (𝓡∂ 2) X c a) (i : Fin n) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => c i (t, s)) 0 := by
  have h := (hp.1.1.1 i).comp
    (f := fun s : ℝ => (t, s)) (contDiff_const.prodMk contDiff_id).contMDiff
  exact h.mdifferentiableAt (by simp)

/-- The transversal of a band with ends is smooth. -/
theorem mdifferentiableAt_transversal_arc {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {X : Set F} (hp : IsTangleParam (𝓡∂ 2) X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => a j (t, s)) 0 := by
  have h := (hp.1.2.1 j).comp (f := fun s : ℝ => (t, s)) (s := Icc (-1 : ℝ) 1)
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun s hs => ⟨ht, hs⟩
  exact (h.contMDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt (by simp)

/-- **The cores of the pieces are the inverse image of the cores.** -/
theorem isPreimage_coreTangle {n m : ℕ} {c : Fin n → ℝ × ℝ → S.punctured × ℝ}
    {a : Fin m → ℝ × ℝ → S.punctured × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hi : IsInner c (KRel.clampArc a)) {n₁ m₁ : Fin G.numPieces → ℕ}
    {c₁ : ∀ k, Fin (n₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    {a₁ : ∀ k, Fin (m₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    (hp₁ : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) (c₁ k) (a₁ k))
    (hi₁ : ∀ k, IsInner (c₁ k) (KRel.clampArc (a₁ k)))
    (hcut : ∀ k, IsCutInto (G.proj k) c a (c₁ k) (a₁ k)) :
    G.IsPreimage (coreTangle hp.isTangleGerm_clampArc hi)
      fun k => coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k) := by
  intro k
  set α := coreTangle hp.isTangleGerm_clampArc hi
  set β := coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k)
  have hloop : ∀ i t, coreFrame (c i) t ∈ α.support := fun i t =>
    .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreFrame (a j) t ∈ α.support := fun j t ht =>
    .inr (mem_iUnion.2 ⟨j, t, ht, congrFun (coreFrame_clampArc a j) t⟩)
  have hloop₁ : ∀ i t, coreFrame (c₁ k i) t ∈ β.support := fun i t =>
    .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have harc₁ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreFrame (a₁ k j) t ∈ β.support := fun j t ht =>
    .inr (mem_iUnion.2 ⟨j, t, ht, congrFun (coreFrame_clampArc (a₁ k) j) t⟩)
  have hsub : ∀ w ∈ β.support, G.framedProj k w ∈ α.support := by
    rintro w (hw | hw)
    · obtain ⟨i₁, t, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨i, hi⟩ := (hcut k).loop i₁
      rw [show β.loop i₁ t = coreFrame (c₁ k i₁) t from rfl,
        framedProj_coreFrame (mdifferentiableAt_transversal_loop (hp₁ k) i₁ t) (hi t)]
      exact hloop i t
    · obtain ⟨j₁, t, ht, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨b, u, v, hb, huv, hbp⟩ := (hcut k).arc j₁
      rw [show β.arc j₁ t = coreFrame (a₁ k j₁) t from congrFun (coreFrame_clampArc (a₁ k) j₁) t,
        framedProj_coreFrame (t' := u + t * (v - u))
          (mdifferentiableAt_transversal_arc (hp₁ k) j₁ ht)
          fun s hs => hbp (t, s) ⟨ht, abs_le.1 hs⟩]
      rcases hb with ⟨i, rfl⟩ | ⟨j, rfl, hu, hv⟩
      · exact hloop i _
      · refine harc j _ ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
  have hzero : ∀ w, G.framedProj k w ∈ α.support → ∀ (b : ℝ × ℝ → S.punctured × ℝ) (q : ℝ × ℝ),
      |q.2| ≤ 1 → ((∃ i, b = c i) ∨ ∃ j, b = a j ∧ q.1 ∈ Icc (0 : ℝ) 1) →
      b q = Prod.map (G.proj k) id w.proj → q.2 = 0 := by
    rintro w (hw | hw) b q hq hb hbw
    · obtain ⟨i, t, hw⟩ := mem_iUnion.1 hw
      have hc : c i (t, 0) = Prod.map (G.proj k) id w.proj := congrArg (·.proj) hw
      rcases hb with ⟨i', rfl⟩ | ⟨j, rfl, hq'⟩
      · exact (hp.1.1.2.2.2.1 i' i q.1 q.2 t 0 hq (by simp) (hbw.trans hc.symm)).2.1
      · exact (disjoint_left.1 hp.1.2.2.2.2.2 ⟨i, t, 0, by simp, hc.trans hbw.symm⟩
          (mem_iUnion.2 ⟨j, q, ⟨hq', abs_le.1 hq⟩, rfl⟩)).elim
    · obtain ⟨j, t, ht, hw⟩ := mem_iUnion.1 hw
      have ha : a j (t, 0) = Prod.map (G.proj k) id w.proj :=
        (KRel.clampArc_zero a j t).symm.trans (congrArg (·.proj) hw)
      have ht0 : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by simp⟩
      rcases hb with ⟨i, rfl⟩ | ⟨j', rfl, hq'⟩
      · exact (disjoint_left.1 hp.1.2.2.2.2.2 ⟨i, q.1, q.2, hq, hbw.trans ha.symm⟩
          (mem_iUnion.2 ⟨j, _, ht0, rfl⟩)).elim
      · exact congrArg Prod.snd (hp.1.2.2.2.1 j' j q ⟨hq', abs_le.1 hq⟩ _ ht0
          (hbw.trans ha.symm)).2
  refine Subset.antisymm hsub fun w hw => ?_
  obtain ⟨w', hw', hww'⟩ : ∃ w' ∈ β.support, w'.proj = w.proj := by
    have hmem : Prod.map (G.proj k) id w.proj ∈ bandSystemSet c a := by
      rcases hw with hw | hw
      · obtain ⟨i, t, hw⟩ := mem_iUnion.1 hw
        exact .inl ⟨i, t, 0, by simp, congrArg (·.proj) hw⟩
      · obtain ⟨j, t, ht, hw⟩ := mem_iUnion.1 hw
        exact .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by simp⟩,
          (KRel.clampArc_zero a j t).symm.trans (congrArg (·.proj) hw)⟩)
    have hmem' : w.proj ∈ bandSystemSet (c₁ k) (a₁ k) := (hcut k).preimage ▸ hmem
    rcases hmem' with ⟨i₁, s, t, ht, hst⟩ | hj
    · obtain ⟨i, hi⟩ := (hcut k).loop i₁
      obtain rfl : t = 0 := hzero w hw (c i) (s, t) ht (.inl ⟨i, rfl⟩)
        ((hi s t ht).symm.trans (congrArg _ hst))
      exact ⟨_, hloop₁ i₁ s, hst⟩
    · obtain ⟨j₁, ⟨t, s⟩, hts, hst⟩ := mem_iUnion.1 hj
      obtain ⟨b, u, v, hb, huv, hbp⟩ := (hcut k).arc j₁
      obtain rfl : s = 0 := hzero w hw b (u + t * (v - u), s) (abs_le.2 hts.2)
        (hb.imp id fun ⟨j, hj, hu, hv⟩ => ⟨j, hj, by
          constructor <;> nlinarith [hts.1.1, hts.1.2]⟩)
        ((hbp _ hts).symm.trans (congrArg _ hst))
      exact ⟨_, harc₁ j₁ t hts.1, hst⟩
  have hf := α.eq_of_mem_support (hsub w' hw') hw (congrArg (G.thickProj k) hww')
  exact G.framedProj_injective_at hww' hf ▸ hw'

end Links5
