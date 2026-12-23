/-
Homologous fields of a sutured manifold: one puncture, or one ball, on each component is enough.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.Spinc.Equivalence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One puncture is enough

`Sutured.SuturedManifold.AreHomologousFields` asks for a homotopy off every interior point.  A
push inside a ball of a chart in the interior carries a homotopy off one point to one off any
nearby point, and a radial push carries a homotopy outside an open ball to one off its centre.
So a homotopy off one point, or outside one ball, of each component is enough.

## Main results

* `Sutured.SuturedManifold.exists_homotopy_pullBack`: homotopies pulled back by an isotopy of
  the interior supported in a chart.
* `Sutured.SuturedManifold.areHomologousFields_of_homotopy_off_point`: one point of each component.
* `Sutured.SuturedManifold.exists_homotopy_off_center`: from outside a ball to off its centre.
-/

open scoped Manifold Topology ContDiff
open Set Metric Filter

noncomputable section

namespace Sutured.SuturedManifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x}

/-- At an interior point nothing is asked of a vector. -/
theorem isBoundaryVector_of_isInteriorPoint {x : M} (hx : x ∈ (𝓡∂ 3).interior M)
    (w : TangentSpace (𝓡∂ 3) x) : γ.IsBoundaryVector x w := by
  have hb : x ∉ (𝓡∂ 3).boundary M := fun h =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 h hx
  refine ⟨fun h => absurd ?_ hb, fun h => absurd ?_ hb,
    fun i z t _ he => absurd (γ.collar_subset i ⟨(z, t), he⟩) hb⟩
  · rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inl h.1))
  · rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inr h.1))

omit [CompactSpace M] [T2Space M] in
/-- Tangent vectors at the images under an isotopy supported in a chart are carried back to the
base points by the trivialisation of the tangent bundle, without new zeros. -/
private theorem exists_transport {a : M} {K : Set M} (hK : IsClosed K)
    (hKs : K ⊆ (extChartAt (𝓡∂ 3) a).source) {S : Set (ℝ × M)}
    {A : ℝ × M → TangentBundle (𝓡∂ 3) M}
    (hA : ContinuousOn A S) (hA0 : ∀ q ∈ S, (A q).snd ≠ 0)
    (hAp : ∀ q ∈ S, q.2 ∈ (extChartAt (𝓡∂ 3) a).source →
      (A q).proj ∈ (extChartAt (𝓡∂ 3) a).source)
    (hAK : ∀ q ∈ S, q.2 ∉ K → (A q).proj = q.2) :
    ∃ G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡∂ 3) M)) S ∧
      (∀ q ∈ S, G q.1 q.2 ≠ 0) ∧ ∀ t y w, A (t, y) = ⟨y, w⟩ → G t y = w := by
  classical
  set e := trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) a with he
  have hes : (extChartAt (𝓡∂ 3) a).source = e.baseSet := by
    rw [extChartAt_source, he, TangentBundle.trivializationAt_baseSet]
  rw [hes] at hKs hAp
  let G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun t y =>
    if y ∈ e.baseSet then e.symm y (e (A (t, y))).2 else (A (t, y)).snd
  have key : ∀ (t : ℝ) (y : M) (w : TangentSpace (𝓡∂ 3) y), A (t, y) = ⟨y, w⟩ → G t y = w := by
    intro t y w h
    by_cases hys : y ∈ e.baseSet
    · refine (if_pos hys).trans ?_
      rw [h]
      exact e.symm_apply_apply_mk hys w
    · exact (if_neg hys).trans (congrArg (fun P : TangentBundle (𝓡∂ 3) M => (P.snd : E3)) h)
  have hGA : ∀ q ∈ S, q.2 ∉ K → (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡∂ 3) M) = A q := by
    rintro ⟨t, y⟩ hq hqK
    have h1 := hAK (t, y) hq hqK
    cases hP : A (t, y) with
    | mk y' w =>
      rw [hP] at h1
      dsimp only at h1
      subst h1
      rw [key t _ w hP]
  refine ⟨G, ?_, fun q hq => ?_, key⟩
  · have hs : ContinuousOn (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡∂ 3) M))
        (S ∩ {q | q.2 ∈ e.baseSet}) := by
      refine (e.continuousOn_symm.comp
        (f := fun q : ℝ × M => (q.2, (e (A q)).2)) (continuousOn_snd.prodMk
          ((e.continuousOn.comp (hA.mono inter_subset_left)
            fun q hq => e.mem_source.2 (hAp q hq.1 hq.2)).snd))
        fun q hq => e.mem_target.2 hq.2).congr fun q hq => ?_
      have h1 : G q.1 q.2 = e.symm q.2 (e (A q)).2 := if_pos hq.2
      simp only [h1, Function.comp_apply, e.mk_symm hq.2]
    intro q hq
    by_cases hqK : q.2 ∈ K
    · refine (hs q ⟨hq, hKs hqK⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((e.open_baseSet.preimage continuous_snd).mem_nhds (hKs hqK))] with r hr hr'
      exact ⟨hr, hr'⟩
    · refine (hA q hq).congr_of_eventuallyEq ?_ (hGA q hq hqK)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hqK)] with r hr hr'
      exact hGA r hr hr'
  · by_cases hys : q.2 ∈ e.baseSet
    · have hp : (A q).proj ∈ e.baseSet := hAp q hq hys
      show G q.1 q.2 ≠ 0
      rw [show G q.1 q.2 = e.symm q.2 (e (A q)).2 from if_pos hys]
      intro h0
      refine hA0 q hq ?_
      have hzero : ∀ z ∈ e.baseSet, (e ⟨z, (0 : TangentSpace (𝓡∂ 3) z)⟩).2 = 0 := fun z hz =>
        (e.linear ℝ hz).map_zero
      have h1 := e.apply_mk_symm hys (e (A q)).2
      rw [h0] at h1
      have h2 : (e (A q)).2 = 0 := (congrArg Prod.snd h1).symm.trans (hzero _ hys)
      rw [← e.symm_apply_apply_mk hp (A q).snd, ← e.symm_apply_apply_mk hp 0, hzero _ hp]
      exact congrArg _ h2
    · show G q.1 q.2 ≠ 0
      rw [show (G q.1 q.2 : E3) = (A q).snd from if_neg hys]
      exact hA0 q hq

/-- Homotopies pulled back: if a deformation `Q` of the identity on `D`, supported in a closed
set `K` of interior points of a chart, ends in `S`, a homotopy of two compatible fields on `S`
gives one on `D`. -/
theorem exists_homotopy_pullBack (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v)
    {D S K : Set M} {a : M} (hK : IsClosed K)
    (hKi : K ⊆ (extChartAt (𝓡∂ 3) a).source ∩ (𝓡∂ 3).interior M) {Q : ℝ → M → M}
    (hQc : ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ D))
    (hQ0 : ∀ y ∈ D, Q 0 y = y)
    (hQs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, y ∈ (extChartAt (𝓡∂ 3) a).source →
      Q s y ∈ (extChartAt (𝓡∂ 3) a).source)
    (hQK : ∀ s y, y ∈ D → y ∉ K → Q s y = y) (hQ1 : MapsTo (Q 1) D S)
    {F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y}
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ S))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y))
    (hF01 : ∀ y ∈ S, F 0 y = u y ∧ F 1 y = v y) :
    ∃ G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ D) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, G t y ≠ 0 ∧ γ.IsBoundaryVector y (G t y)) ∧
      ∀ y ∈ D, G 0 y = u y ∧ G 1 y = v y := by
  classical
  let A : ℝ × M → TangentBundle (𝓡∂ 3) M := fun q =>
    if q.1 ≤ 1 / 3 then ⟨Q (3 * q.1) q.2, u (Q (3 * q.1) q.2)⟩
    else if q.1 ≤ 2 / 3 then ⟨Q 1 q.2, F (3 * q.1 - 1) (Q 1 q.2)⟩
    else ⟨Q (3 - 3 * q.1) q.2, v (Q (3 - 3 * q.1) q.2)⟩
  have hQcomp : ∀ (f : ℝ → ℝ) (J : Set ℝ), Continuous f → MapsTo f J (Icc 0 1) →
      ContinuousOn (fun q : ℝ × M => Q (f q.1) q.2) (J ×ˢ D) := fun f J hf hJ =>
    hQc.comp (f := fun q : ℝ × M => (f q.1, q.2))
      ((hf.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq => ⟨hJ hq.1, hq.2⟩
  have hA : ContinuousOn A (Icc 0 1 ×ˢ D) := by
    have hge : ∀ (r : ℝ) (q : ℝ × M), q ∈ closure {q : ℝ × M | ¬ q.1 ≤ r} → r ≤ q.1 :=
      fun r q hq => (isClosed_le continuous_const continuous_fst).closure_subset
        (closure_mono (fun z hz => (not_le.1 hz).le) hq : q ∈ closure {q : ℝ × M | r ≤ q.1})
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h1 : q.1 = 1 / 3 := frontier_le_subset_eq (f := fun q : ℝ × M => q.1)
        (g := fun _ => (1 / 3 : ℝ)) continuous_fst continuous_const hq.2
      rw [if_pos (by linarith), show 3 * q.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by ring,
        (hF01 _ (hQ1 hq.1.2)).1]
    · exact (hu.1.comp_continuousOn (hQcomp (fun t => 3 * t) (Icc 0 (1 / 3)) (by fun_prop)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mono fun q hq => ⟨⟨hq.1.1.1,
          (isClosed_le continuous_fst continuous_const).closure_subset hq.2⟩, hq.1.2⟩
    · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
      · have h1 : q.1 = 2 / 3 := frontier_le_subset_eq (f := fun q : ℝ × M => q.1)
          (g := fun _ => (2 / 3 : ℝ)) continuous_fst continuous_const hq.2
        rw [show 3 * q.1 - 1 = 1 by linarith, show 3 - 3 * q.1 = 1 by linarith,
          (hF01 _ (hQ1 hq.1.1.2)).2]
      · exact (hF.comp (s := Icc (1 / 3) (2 / 3) ×ˢ D)
          (f := fun q : ℝ × M => (3 * q.1 - 1, Q 1 q.2))
          ((Continuous.continuousOn (by fun_prop)).prodMk
            (hQcomp (fun _ => 1) _ continuous_const fun _ _ => ⟨zero_le_one, le_rfl⟩))
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hQ1 hq.2⟩).mono
            fun q hq => ⟨⟨hge _ q hq.1.2,
              (isClosed_le continuous_fst continuous_const).closure_subset hq.2⟩, hq.1.1.2⟩
      · exact (hv.1.comp_continuousOn (hQcomp (fun t => 3 - 3 * t) (Icc (2 / 3) 1) (by fun_prop)
          fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).mono
            fun q hq => ⟨⟨hge _ q hq.2, hq.1.1.1.2⟩, hq.1.1.2⟩
  -- a property of the vectors of the three stages is one of `A`
  have hcases : ∀ (C : TangentBundle (𝓡∂ 3) M → Prop) (q : ℝ × M),
      (q.1 ≤ 1 / 3 → C ⟨Q (3 * q.1) q.2, u (Q (3 * q.1) q.2)⟩) →
      (1 / 3 < q.1 → q.1 ≤ 2 / 3 → C ⟨Q 1 q.2, F (3 * q.1 - 1) (Q 1 q.2)⟩) →
      (2 / 3 < q.1 → C ⟨Q (3 - 3 * q.1) q.2, v (Q (3 - 3 * q.1) q.2)⟩) → C (A q) := by
    intro C q h1 h2 h3
    show C (if _ then _ else if _ then _ else _)
    split_ifs with e1 e2
    exacts [h1 e1, h2 (not_le.1 e1) e2, h3 (not_le.1 e2)]
  obtain ⟨G, hG, hG0, hGe⟩ := exists_transport hK (fun y hy => (hKi hy).1) hA
    (fun q hq => hcases (fun P => P.snd ≠ 0) q (fun _ => hu.2.1 _)
      (fun h1 h2 => (hF0 _ ⟨by linarith, by linarith⟩ _ (hQ1 hq.2)).1) fun _ => hv.2.1 _)
    (fun q hq hy => hcases (fun P => P.proj ∈ (extChartAt (𝓡∂ 3) a).source) q
      (fun h => hQs _ ⟨by linarith [hq.1.1], by linarith⟩ _ hq.2 hy)
      (fun _ _ => hQs 1 ⟨zero_le_one, le_rfl⟩ _ hq.2 hy)
      fun h => hQs _ ⟨by linarith [hq.1.2], by linarith⟩ _ hq.2 hy)
    (fun q hq hqK => hcases (fun P => P.proj = q.2) q (fun _ => hQK _ _ hq.2 hqK)
      (fun _ _ => hQK _ _ hq.2 hqK) fun _ => hQK _ _ hq.2 hqK)
  refine ⟨G, hG, fun t ht y hy => ⟨hG0 (t, y) ⟨ht, hy⟩, ?_⟩, fun y hy => ⟨hGe 0 y _ ?_,
    hGe 1 y _ ?_⟩⟩
  · by_cases hyK : y ∈ K
    · exact isBoundaryVector_of_isInteriorPoint (hKi hyK).2 _
    obtain ⟨w, hw, hwA⟩ :
        ∃ w, γ.IsBoundaryVector y w ∧ A (t, y) = ⟨y, w⟩ := by
      refine hcases (fun P => ∃ w, γ.IsBoundaryVector y w ∧ P = ⟨y, w⟩) (t, y) (fun _ => ?_)
        (fun h1 h2 => ?_) fun _ => ?_
      · exact ⟨u y, hu.2.2.1 y, by rw [hQK _ _ hy hyK]⟩
      · have hyS : y ∈ S := hQK 1 y hy hyK ▸ hQ1 hy
        exact ⟨F (3 * t - 1) y,
          (hF0 _ ⟨by linarith [show (1 : ℝ) / 3 < t from h1],
            by linarith [show t ≤ (2 : ℝ) / 3 from h2]⟩ y hyS).2,
          by rw [hQK _ _ hy hyK]⟩
      · exact ⟨v y, hv.2.2.1 y, by rw [hQK _ _ hy hyK]⟩
    rw [hGe t y w hwA]
    exact hw
  · refine (if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans ?_
    dsimp only
    rw [mul_zero, hQ0 y hy]
  · refine (if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3)).trans
      ((if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)).trans ?_)
    dsimp only
    rw [mul_one, sub_self, hQ0 y hy]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A point of a chart whose coordinates lie in the interior of the range is interior. -/
private theorem symm_mem_interior [IsManifold (𝓡∂ 3) 1 M] {c : M} {z : E3}
    (hz : z ∈ (extChartAt (𝓡∂ 3) c).target) (hz' : z ∈ interior (range (𝓡∂ 3))) :
    (extChartAt (𝓡∂ 3) c).symm z ∈ (𝓡∂ 3).interior M := by
  have hsrc : (extChartAt (𝓡∂ 3) c).symm z ∈ (chartAt (EuclideanHalfSpace 3) c).source := by
    have := (extChartAt (𝓡∂ 3) c).map_target hz
    rwa [extChartAt_source] at this
  refine ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas one_ne_zero
    (chart_mem_atlas _ c) hsrc).2 ?_
  have hz2 : (chartAt (EuclideanHalfSpace 3) c).extend (𝓡∂ 3)
      ((extChartAt (𝓡∂ 3) c).symm z) = z := (extChartAt (𝓡∂ 3) c).right_inv hz
  rw [hz2, mem_interior_iff_mem_nhds]
  have hO : (extChartAt (𝓡∂ 3) c).target ∈ 𝓝 z := by
    have hm := extChartAt_target_mem_nhdsWithin_of_mem hz
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hz')] at hm
  rwa [← extChartAt] 

omit [CompactSpace M] in
/-- A deformation of the ball of radius `R` about `p` in a chart, extended by the identity: the
data asked by `exists_homotopy_pullBack`. -/
private theorem exists_deformation {c : M} {p : E3} {R : ℝ}
    (hball : closedBall p R ⊆ (extChartAt (𝓡∂ 3) c).target ∩ interior (range (𝓡∂ 3)))
    {P : ℝ → E3 → E3} {T : Set E3}
    (hPc : ContinuousOn (fun q : ℝ × E3 => P q.1 q.2) (Icc 0 1 ×ˢ T))
    (hP0 : ∀ z, P 0 z = z) (hPm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall p R ∩ T,
      P s z ∈ closedBall p R)
    (hPo : ∀ s z, z ∈ T → R ≤ dist z p → P s z = z) :
    ∃ (K : Set M) (Q : ℝ → M → M), IsClosed K ∧
      K ⊆ (extChartAt (𝓡∂ 3) c).source ∩ (𝓡∂ 3).interior M ∧
      (∀ D : Set M, (∀ y ∈ D, y ∈ (extChartAt (𝓡∂ 3) c).source → extChartAt (𝓡∂ 3) c y ∈ T) →
        ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ D) ∧
        (∀ y, Q 0 y = y) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, y ∈ (extChartAt (𝓡∂ 3) c).source →
          Q s y ∈ (extChartAt (𝓡∂ 3) c).source ∧
            extChartAt (𝓡∂ 3) c (Q s y) = P s (extChartAt (𝓡∂ 3) c y)) ∧
        ∀ s y, y ∈ D → y ∉ K → Q s y = y) ∧
      (∀ s y, y ∉ (extChartAt (𝓡∂ 3) c).source → Q s y = y) := by
  classical
  set e := extChartAt (𝓡∂ 3) c
  have ht : closedBall p R ⊆ e.target := fun z hz => (hball hz).1
  have hKs : e.symm '' closedBall p R ⊆ e.source ∩ (𝓡∂ 3).interior M := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨e.map_target (ht hz), symm_mem_interior (ht hz) (hball hz).2⟩
  have hKc : IsClosed (e.symm '' closedBall p R) :=
    ((isCompact_closedBall p R).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono ht)).isClosed
  let Q : ℝ → M → M := fun s y => if y ∈ e.source then e.symm (P s (e y)) else y
  refine ⟨e.symm '' closedBall p R, Q, hKc, hKs, fun D hD => ?_, fun s y hy => if_neg hy⟩
  have hQK : ∀ s y, y ∈ D → y ∉ e.symm '' closedBall p R → Q s y = y := by
    intro s y hyD hy
    by_cases hys : y ∈ e.source
    · have hR : R ≤ dist (e y) p := le_of_lt (not_le.1 fun hle => hy
        ⟨e y, mem_closedBall.2 hle, e.left_inv hys⟩)
      simp only [Q, if_pos hys, hPo s _ (hD y hyD hys) hR, e.left_inv hys]
    · exact if_neg hys
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, y ∈ e.source → P s (e y) ∈ e.target := by
    intro s hs y hyD hy
    by_cases hyB : e y ∈ closedBall p R
    · exact ht (hPm s hs _ ⟨hyB, hD y hyD hy⟩)
    · rw [mem_closedBall, not_le] at hyB
      simpa only [hPo s _ (hD y hyD hy) hyB.le] using e.map_source hy
  refine ⟨?_, fun y => ?_, fun s hs y hyD hy => ?_, hQK⟩
  · have h1 : ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ (D ∩ e.source)) := by
      refine ((continuousOn_extChartAt_symm c).comp (f := fun q : ℝ × M => P q.1 (e q.2))
        (hPc.comp (f := fun q : ℝ × M => (q.1, e q.2)) ?_ fun q hq => ⟨hq.1, hD _ hq.2.1 hq.2.2⟩)
        fun q hq => hpt q.1 hq.1 q.2 hq.2.1 hq.2.2).congr fun q hq => if_pos hq.2.2
      exact continuousOn_fst.prodMk ((continuousOn_extChartAt c).comp continuousOn_snd
        fun q hq => hq.2.2)
    intro q hq
    by_cases hqK : q.2 ∈ e.symm '' closedBall p R
    · refine (h1 q ⟨hq.1, hq.2, (hKs hqK).1⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_extChartAt_source c).preimage continuous_snd).mem_nhds (hKs hqK).1)] with r hr hr'
      exact ⟨hr.1, hr.2, hr'⟩
    · refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ (hQK q.1 q.2 hq.2 hqK)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds hqK)] with r hr hr'
      exact hQK r.1 r.2 hr.2 hr'
  · by_cases hy : y ∈ e.source
    · simp only [Q, if_pos hy, hP0, e.left_inv hy]
    · exact if_neg hy
  · simp only [Q, if_pos hy]
    exact ⟨e.map_target (hpt s hs y hyD hy), e.right_inv (hpt s hs y hyD hy)⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- A deformation of the identity keeps the connected components. -/
private theorem mem_connectedComponent_of_deformation {D : Set M} {Q : ℝ → M → M}
    (hQc : ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ D))
    (hQ0 : ∀ y, Q 0 y = y) {x y : M} (hy : y ∈ D) (hyx : y ∈ connectedComponent x) :
    Q 1 y ∈ connectedComponent x := by
  rw [connectedComponent_eq hyx]
  have h : ContinuousOn (fun s => Q s y) (Icc (0 : ℝ) 1) :=
    hQc.comp (f := fun s : ℝ => (s, y)) (by fun_prop) fun s hs => ⟨hs, hy⟩
  exact (isPreconnected_Icc.image _ h).subset_connectedComponent
    ⟨0, ⟨le_rfl, zero_le_one⟩, hQ0 y⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- Two compatible fields are homotopic, with the boundary condition, on the set `D`. -/
private def HomotopicOn (γ : SuturedManifold o) (u v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
    (D : Set M) : Prop :=
  ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ D) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
    ∀ y ∈ D, F 0 y = u y ∧ F 1 y = v y

/-- Inside one ball of a chart the puncture can be moved from `a` to the centre `b`. -/
private theorem HomotopicOn.move (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v)
    {x c a b : M} {R : ℝ} (ha : a ∈ (extChartAt (𝓡∂ 3) c).source)
    (hb : b ∈ (extChartAt (𝓡∂ 3) c).source) (hR : 0 < R)
    (hball : closedBall (extChartAt (𝓡∂ 3) c b) R ⊆
      (extChartAt (𝓡∂ 3) c).target ∩ interior (range (𝓡∂ 3)))
    (hd : ‖extChartAt (𝓡∂ 3) c a - extChartAt (𝓡∂ 3) c b‖ < R)
    (h : HomotopicOn γ u v (connectedComponent x \ {a})) :
    HomotopicOn γ u v (connectedComponent x \ {b}) := by
  set e := extChartAt (𝓡∂ 3) c
  set p : E3 := e b
  set d : E3 := e a - p
  let ρ : E3 → ℝ := fun z => max 0 (1 - ‖z - p‖ / R)
  let P : ℝ → E3 → E3 := fun s z => z + (s * ρ z) • d
  have hρnn : ∀ z, 0 ≤ ρ z := fun z => le_max_left _ _
  have hρ0 : ∀ z, R ≤ ‖z - p‖ → ρ z = 0 := fun z hz =>
    max_eq_left (sub_nonpos.2 ((one_le_div hR).2 hz))
  have hρin : ∀ z, ‖z - p‖ ≤ R → ρ z = 1 - ‖z - p‖ / R := fun z hz =>
    max_eq_right (sub_nonneg.2 ((div_le_one hR).2 hz))
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall p R ∩ univ, P s z ∈ closedBall p R := by
    rintro s hs z ⟨hz, -⟩
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 : ‖(s * ρ z) • d‖ ≤ ρ z * R := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (hρnn z))]
      exact mul_le_mul (mul_le_of_le_one_left (hρnn z) hs.2) hd.le (norm_nonneg _) (hρnn z)
    calc ‖P s z - p‖ = ‖(z - p) + (s * ρ z) • d‖ := by rw [add_sub_right_comm]
      _ ≤ ‖z - p‖ + ‖(s * ρ z) • d‖ := norm_add_le _ _
      _ ≤ ‖z - p‖ + ρ z * R := add_le_add le_rfl h1
      _ = R := by rw [hρin z hz]; field_simp; ring
  have hend : ∀ z, P 1 z = e a → z = p := by
    intro z hz
    have e1 : z - p = (1 - ρ z) • d := by
      rw [sub_smul, one_smul]
      show z - p = e a - p - ρ z • d
      rw [← hz]
      simp only [P, one_mul]
      abel
    by_contra hne
    have hpos : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have e2 := congrArg norm e1
    rw [norm_smul] at e2
    rcases le_or_gt R ‖z - p‖ with h | h
    · rw [hρ0 z h, sub_zero, norm_one, one_mul] at e2
      linarith
    · rw [hρin z h.le, sub_sub_cancel, Real.norm_of_nonneg (by positivity)] at e2
      have h2 : ‖z - p‖ / R * ‖d‖ < ‖z - p‖ / R * R :=
        mul_lt_mul_of_pos_left hd (by positivity)
      rw [div_mul_cancel₀ _ hR.ne', ← e2] at h2
      exact lt_irrefl _ h2
  obtain ⟨K, Q, hKc, hKi, hQ, hQout⟩ := exists_deformation hball (P := P) (T := univ)
    (Continuous.continuousOn (by fun_prop)) (fun z => by simp [P]) hmap
    fun s z _ hz => by
      rw [dist_eq_norm] at hz
      simp [P, hρ0 z hz]
  obtain ⟨hQc, hQ0, hQs, hQK⟩ := hQ (connectedComponent x \ {b}) fun _ _ _ => trivial
  obtain ⟨F, hF, hF0, hF01⟩ := h
  exact exists_homotopy_pullBack (S := connectedComponent x \ {a}) hu hv hKc hKi hQc
    (fun y _ => hQ0 y)
    (fun s hs y hy hys => (hQs s hs y hy hys).1) hQK
    (fun y hy => ⟨mem_connectedComponent_of_deformation hQc hQ0 hy hy.1, fun hQa => hy.2 (by
      by_cases hys : y ∈ e.source
      · have h1 := (hQs 1 ⟨zero_le_one, le_rfl⟩ y hy hys).2
        rw [show Q 1 y = a from hQa] at h1
        exact e.injOn hys hb (hend _ h1.symm)
      · exact absurd ((hQout 1 y hys).symm.trans hQa ▸ ha) hys)⟩)
    hF hF0 hF01

/-- **One puncture is enough.**  Two compatible fields that are homotopic, with the boundary
condition, off one interior point of each component are homologous. -/
theorem areHomologousFields_of_homotopy_off_point (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v)
    (h : ∀ x : M, ∃ a ∈ (𝓡∂ 3).interior M, a ∈ connectedComponent x ∧
      ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
        ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
          (Icc 0 1 ×ˢ (connectedComponent x \ {a})) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {a},
          F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
        ∀ y ∈ connectedComponent x \ {a}, F 0 y = u y ∧ F 1 y = v y) :
    γ.AreHomologousFields u v := by
  intro x hx
  let O : M → Prop := fun b => HomotopicOn γ u v (connectedComponent x \ {b})
  -- near an interior point nothing changes
  have hloc : ∀ a ∈ (𝓡∂ 3).interior M, ∀ᶠ b in 𝓝 a, (O b ↔ O a) := by
    intro a ha
    set e := extChartAt (𝓡∂ 3) a
    have hai : e a ∈ interior (range (𝓡∂ 3)) := ModelWithCorners.isInteriorPoint_iff.1 ha |>
      interior_mono (extChartAt_target_subset_range a)
    obtain ⟨r, hr, hrt⟩ : ∃ r > 0, closedBall (e a) r ⊆ e.target ∩ interior (range (𝓡∂ 3)) :=
      Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (by
        have hm := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) a
        rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hai)] at hm)
        (isOpen_interior.mem_nhds hai))
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 3) a,
      (continuousAt_extChartAt a).preimage_mem_nhds
      (ball_mem_nhds (e a) (show 0 < r / 2 by linarith))] with b hb hbn
    rw [mem_preimage, mem_ball, dist_eq_norm] at hbn
    have hsub : closedBall (e b) (r / 2) ⊆ e.target ∩ interior (range (𝓡∂ 3)) := fun z hz => hrt (by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖z - e a‖ ≤ ‖z - e b‖ + ‖e b - e a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r := by linarith)
    have hsub' : closedBall (e a) (r / 2) ⊆ e.target ∩ interior (range (𝓡∂ 3)) :=
      (closedBall_subset_closedBall (by linarith)).trans hrt
    exact ⟨fun h => h.move hu hv hb (mem_extChartAt_source a) (by linarith) hsub' hbn,
      fun h => h.move hu hv (mem_extChartAt_source a) hb (by linarith) hsub
        (by rwa [norm_sub_rev])⟩
  let S : Set M := {p | ∀ᶠ b in 𝓝[(𝓡∂ 3).interior M] p, O b}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun p hp => eventually_nhdsWithin_iff.1 hp |>
    eventually_nhds_iff.1 |> fun ⟨U, hU, hUo, hpU⟩ => mem_of_superset (hUo.mem_nhds hpU)
      fun q hq => eventually_nhdsWithin_iff.2 (mem_of_superset (hUo.mem_nhds hq) hU)
  have hSc : IsClosed S := isClosed_iff_nhds.2 fun p hp => by
    obtain ⟨B, hBo, hpB, -, hBc⟩ :=
      Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 3) p univ_mem
    obtain ⟨q, hqB, hqS⟩ := hp B (hBo.mem_nhds hpB)
    obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hqS)
    obtain ⟨b, hb, hbi⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty (B ∩ U)
      (hBo.inter hUo) ⟨q, hqB, hqU⟩
    have hall : ∀ z ∈ B ∩ (𝓡∂ 3).interior M, O z := by
      refine fun z hz => (hBc.induction₂ (fun s t => O s ↔ O t) (fun s hs => ?_)
        (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
        ⟨hb.1, hbi⟩ hz).1 (hU b hb.2 hbi)
      filter_upwards [nhdsWithin_le_nhds (hloc s hs.2)] with t ht using ht.symm
    exact eventually_nhdsWithin_iff.2 (mem_of_superset (hBo.mem_nhds hpB) fun z hz hzi =>
      hall z ⟨hz, hzi⟩)
  obtain ⟨a, hai, hax, hF⟩ := h x
  have haS : a ∈ S := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hloc a hai] with b hb using hb.2 hF
  exact (IsClopen.connectedComponent_subset (⟨hSc, hSo⟩ : IsClopen S) haS
    (connectedComponent_eq hax ▸ mem_connectedComponent) :
      ∀ᶠ b in 𝓝[(𝓡∂ 3).interior M] x, O b).self_of_nhdsWithin hx

/-- A homotopy of compatible fields outside the open ball of radius `R` about `p` in a chart in
the interior gives one off the centre of the ball. -/
theorem exists_homotopy_off_center (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) {x c : M} {p : E3} {R : ℝ} (hR : 0 < R)
    (hball : closedBall p R ⊆ (extChartAt (𝓡∂ 3) c).target ∩ interior (range (𝓡∂ 3)))
    (h : ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ (connectedComponent x \ (extChartAt (𝓡∂ 3) c).symm '' ball p R)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ∀ y ∈ connectedComponent x \ (extChartAt (𝓡∂ 3) c).symm '' ball p R,
          F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
      ∀ y ∈ connectedComponent x \ (extChartAt (𝓡∂ 3) c).symm '' ball p R,
        F 0 y = u y ∧ F 1 y = v y) :
    ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ (connectedComponent x \ {(extChartAt (𝓡∂ 3) c).symm p})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {(extChartAt (𝓡∂ 3) c).symm p},
        F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
      ∀ y ∈ connectedComponent x \ {(extChartAt (𝓡∂ 3) c).symm p},
        F 0 y = u y ∧ F 1 y = v y := by
  classical
  obtain ⟨F, hF, hF0, hF01⟩ := h
  set e := extChartAt (𝓡∂ 3) c
  let P : ℝ → E3 → E3 := fun s z => p + max 1 ((1 - s) + s * (R / ‖z - p‖)) • (z - p)
  have hPid : ∀ s z, z ≠ p → R ≤ ‖z - p‖ → 0 ≤ s → P s z = z := fun s z hz hRz hs => by
    have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have h2 : s * (R / ‖z - p‖) ≤ s := mul_le_of_le_one_right hs ((div_le_one h0).2 hRz)
    simp only [P, max_eq_left (show (1 - s) + s * (R / ‖z - p‖) ≤ 1 by linarith), one_smul,
      add_sub_cancel]
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall p R ∩ {z | z ≠ p},
      P s z ∈ closedBall p R ∧ (s = 1 → ‖P s z - p‖ = R) := by
    rintro s hs z ⟨hz, hzp⟩
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzp)
    have h2 : s ≤ s * (R / ‖z - p‖) := le_mul_of_one_le_right hs.1 ((one_le_div h0).2 hz)
    have h3 : ‖P s z - p‖ = (1 - s) * ‖z - p‖ + s * R := by
      simp only [P, max_eq_right (show 1 ≤ (1 - s) + s * (R / ‖z - p‖) by linarith),
        add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg (by linarith)]
      field_simp
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hs.2)],
      fun h1 => by rw [h3, h1]; ring⟩
  -- outside the unit interval the deformation is stopped
  let P' : ℝ → E3 → E3 := fun s => P (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hP's : ∀ s ∈ Icc (0 : ℝ) 1, P' s = P s := fun s hs => by simp [P', projIcc_of_mem _ hs]
  obtain ⟨K, Q, hKc, hKi, hQ, hQout⟩ := exists_deformation hball (P := P') (T := {z | z ≠ p})
    (by
      refine ContinuousOn.congr (f := fun q : ℝ × E3 => P q.1 q.2) ?_
        fun q hq => congrFun (hP's q.1 hq.1) q.2
      refine continuousOn_const.add (ContinuousOn.smul
        (continuous_max.comp_continuousOn (continuousOn_const.prodMk
          ((continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul
            (continuousOn_const.div (continuousOn_snd.sub continuousOn_const).norm fun q hq =>
              norm_ne_zero_iff.2 (sub_ne_zero.2 hq.2))))))
        (continuousOn_snd.sub continuousOn_const)))
    (fun z => by simp [P', P])
    (fun s hs z hz => by rw [hP's s hs]; exact (hmap s hs z hz).1)
    fun s z hz hRz => hPid _ z hz (by rwa [← dist_eq_norm]) (projIcc (0 : ℝ) 1 zero_le_one s).2.1
  have hpt : p ∈ e.target := (hball (mem_closedBall_self hR.le)).1
  obtain ⟨hQc, hQ0, hQs, hQK⟩ := hQ (connectedComponent x \ {e.symm p}) fun y hy hys h1 =>
    hy.2 (show y = e.symm p by rw [← h1, e.left_inv hys])
  refine exists_homotopy_pullBack (S := connectedComponent x \ e.symm '' ball p R) hu hv hKc hKi
    hQc (fun y _ => hQ0 y)
    (fun s hs y hy hys => (hQs s hs y hy hys).1) hQK
    (fun y hy => ⟨mem_connectedComponent_of_deformation hQc hQ0 hy hy.1, ?_⟩) hF hF0 hF01
  rintro ⟨z, hz, hzQ⟩
  have hzt : z ∈ e.target := (hball (ball_subset_closedBall hz)).1
  by_cases hys : y ∈ e.source
  · have h1 := (hQs 1 ⟨zero_le_one, le_rfl⟩ y hy hys).2
    rw [← hzQ, e.right_inv hzt, hP's 1 ⟨zero_le_one, le_rfl⟩] at h1
    have hne : e y ≠ p := fun h2 => hy.2 (show y = e.symm p by rw [← h2, e.left_inv hys])
    rw [mem_ball, dist_eq_norm, h1] at hz
    by_cases hyR : e y ∈ closedBall p R
    · rw [(hmap 1 ⟨zero_le_one, le_rfl⟩ _ ⟨hyR, hne⟩).2 rfl] at hz
      exact lt_irrefl _ hz
    · rw [mem_closedBall, dist_eq_norm, not_le] at hyR
      rw [hPid 1 _ hne hyR.le zero_le_one] at hz
      linarith
  · have h1 := e.map_target hzt
    rw [hzQ, hQout 1 y hys] at h1
    exact hys h1

end Sutured.SuturedManifold
