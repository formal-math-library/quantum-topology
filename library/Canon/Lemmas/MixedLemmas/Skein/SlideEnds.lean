/-
The ends of a link diagram slide to given places after the marked points.
-/
import Canon.Lemmas.MixedLemmas.Skein.BoundaryCircle
import Canon.Lemmas.MixedLemmas.Skein.EndOrder
import Canon.Lemmas.MixedLemmas.Skein.LevelSkein
import Canon.Lemmas.MixedLemmas.Skein.DiagramEnds

/-!
# Sliding the ends of a link diagram after the marked points

The ends of a link diagram lie on the boundary of the surface, on components with marked points.
If these components are compact, an isotopy which fixes the marked points slides each end back to a
place just after a marked point, one after the other, and from there to the centres of the framed
points of `MixedLemmas.Skein.levelEnds`.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_isSlide_image_subset_parking`: parking after marked points.
* `MixedLemmas.Skein.IsEndCharts.exists_isSlide_image_eq_levelPoints`: lining up.
* `FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints_of_isSlide`: the diagram with the given ends.
* `MixedLemmas.Skein.IsEndCharts.exists_isotopicB_levelPoints`: its existence on circles.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F] {r : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The places just after the marked points: the points of the edges of the end charts with a
coordinate between `0` and `1`. -/
def parking (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) : Set F :=
  {x | ∃ i, ∃ w ∈ Ioo (0 : ℝ) 1, (κ i).symm (halfPoint 0 w) = x}

/-- **Parking one point.**  A boundary point on a compact boundary component with marked points is
carried to a place just after a marked point by a slide which fixes the marked points and finitely
many points that are there already. -/
theorem IsEndCharts.exists_isSlide_mem_parking (hκ : IsEndCharts o B κ) {Q : Set F} (hQ : Q.Finite)
    (hQp : Q ⊆ parking κ) {x : F} (hx : x ∈ (𝓡∂ 2).boundary F) (hxK : x ∉ B ∪ Q)
    (hc : IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    (hb : ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide (B ∪ Q) φ ∧ φ x ∈ parking κ := by
  have hinj : ∀ i, Injective fun w : ℝ => (κ i).symm (halfPoint 0 w) := fun i v w h =>
    (hκ.eq_of_symm_eq h).2
  have hK : (B ∪ Q).Finite := by
    refine Set.Finite.union ?_ hQ
    rw [← hκ.range_eq]
    exact finite_range _
  -- there is room just after every fixed point
  have hroom : ∀ k ∈ B ∪ Q, ∃ (i : Fin r) (y s : ℝ), (κ i).symm (halfPoint 0 y) = k ∧ 0 ≤ y ∧
      y < s ∧ s < 1 ∧ ∀ w ∈ Ioc y s, (κ i).symm (halfPoint 0 w) ∉ B ∪ Q := by
    intro k hk
    obtain ⟨i, y, hy, hy0, hy1⟩ : ∃ (i : Fin r) (y : ℝ), (κ i).symm (halfPoint 0 y) = k ∧ 0 ≤ y ∧
        y < 1 := by
      rcases hk with hk | hk
      · rw [← hκ.range_eq] at hk
        obtain ⟨i, rfl⟩ := hk
        exact ⟨i, 0, rfl, le_rfl, one_pos⟩
      · obtain ⟨i, w, hw, hwk⟩ := hQp hk
        exact ⟨i, w, hwk, hw.1.le, hw.2⟩
    have hT : ((fun w : ℝ => (κ i).symm (halfPoint 0 w)) ⁻¹' (B ∪ Q) \ {y}).Finite :=
      (hK.preimage (hinj i).injOn).subset sdiff_subset
    have h1 : ((fun w : ℝ => (κ i).symm (halfPoint 0 w)) ⁻¹' (B ∪ Q) \ {y})ᶜ ∈ 𝓝 y :=
      hT.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min (lt_add_of_pos_right y hε) hy1)
    refine ⟨i, y, s, hy, hy0, hs, hs'.trans_le (min_le_right _ _), fun w hw hwK => ?_⟩
    refine hball ?_ ⟨hwK, hw.1.ne'⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hw.1], (hw.2.trans_lt hs').trans_le (min_le_left _ _)⟩
  set C := connectedComponentIn ((𝓡∂ 2).boundary F) x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨e⟩ := nonempty_homeomorph_circle_of_isCompact hx hc
  set P : Set C := Subtype.val ⁻¹' (B ∪ Q) with hP
  obtain ⟨b, hbB, hbC⟩ := hb
  obtain ⟨f, hfP, hf⟩ := exists_circle_predecessor e
    (hK.isClosed.preimage continuous_subtype_val) (K := P) ⟨⟨b, hbC⟩, Or.inl hbB⟩
  have himg : ∀ {J : Set C}, IsPreconnected J → Disjoint J P → IsPreconnected (Subtype.val '' J) ∧
      Subtype.val '' J ⊆ (𝓡∂ 2).boundary F ∧ Disjoint (Subtype.val '' J) (B ∪ Q) :=
    fun {J} hJ hJP => by
      refine ⟨hJ.image _ continuous_subtype_val.continuousOn, ?_, disjoint_left.2 ?_⟩
      · rintro _ ⟨w, -, rfl⟩
        exact connectedComponentIn_subset _ _ w.2
      · rintro _ ⟨w, hw, rfl⟩ hwK
        exact disjoint_left.1 hJP hw hwK
  -- the place just after each fixed point of the component
  choose ι y s hy hy0 hys hs1 hs using fun k : P => hroom k.1.1 k.2
  have hrC : ∀ k : P, (κ (ι k)).symm (halfPoint 0 (s k)) ∈ C := fun k => by
    have h0 : range (fun w : ℝ => (κ (ι k)).symm (halfPoint 0 w)) ⊆ (𝓡∂ 2).boundary F :=
      range_subset_iff.2 fun w => hκ.isBoundaryPoint (ι k) w
    have h1 := (isPreconnected_range (hκ.contMDiff_symm_halfPoint
      (ι k)).continuous).subset_connectedComponentIn ⟨y k, hy k⟩ h0 ⟨s k, rfl⟩
    rw [hC, connectedComponentIn_eq k.1.2]
    exact h1
  let ρ : P → C := fun k => ⟨_, hrC k⟩
  have hρ : ∀ k, ρ k ∉ P := fun k => hs k _ ⟨hys k, le_rfl⟩
  have hg : Injective fun k : P => (⟨f (ρ k), hfP _⟩ : P) := by
    intro k k' h
    obtain ⟨J, hJ, hJP, h1, h2⟩ := hf _ (hρ k) _ (hρ k') (congrArg Subtype.val h)
    obtain ⟨i1, i2, i3⟩ := himg hJ hJP
    refine Subtype.ext (Subtype.ext ?_)
    have h3 := hκ.symm_eq_symm_of_isPreconnected hK.isClosed (hys k) (hys k')
      ((hy k).symm ▸ k.2) ((hy k').symm ▸ k'.2) (hs k') (hs k) i1 i2 i3 ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
    rwa [hy k, hy k'] at h3
  have : Finite P := hK.preimage Subtype.val_injective.injOn
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.1 hg ⟨f ⟨x, hxC⟩, hfP _⟩
  obtain ⟨J, hJ, hJP, h1, h2⟩ := hf ⟨x, hxC⟩ hxK _ (hρ k) (congrArg Subtype.val hk).symm
  obtain ⟨i1, i2, i3⟩ := himg hJ hJP
  obtain ⟨φ, hφ, hφx⟩ := exists_isSlide_of_isPreconnected hK.isClosed i1 i2 i3 ⟨_, h1, rfl⟩
    ⟨_, h2, rfl⟩
  exact ⟨φ, hφ, ι k, s k, ⟨(hy0 k).trans_lt (hys k), hs1 k⟩, hφx.symm⟩

/-- **Parking.**  Finitely many boundary points off the marked points, on compact boundary
components with marked points, are carried to places just after the marked points by a slide
which fixes the marked points. -/
theorem IsEndCharts.exists_isSlide_image_subset_parking (hκ : IsEndCharts o B κ) {E : Set F}
    (hE : E.Finite) (hEb : E ⊆ (𝓡∂ 2).boundary F) (hEB : Disjoint E B)
    (hc : ∀ x ∈ E, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x) ∧
      ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide B φ ∧ φ '' E ⊆ parking κ := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨_, IsSlide.refl B, by simp⟩
  | @insert a E ha hE ih =>
    obtain ⟨φ, hφ, hφE⟩ := ih ((subset_insert _ _).trans hEb)
      (hEB.mono_left (subset_insert _ _)) fun x hx => hc x (mem_insert_of_mem _ hx)
    obtain ⟨hac, b, hb, hba⟩ := hc a (mem_insert _ _)
    have hcomp : connectedComponentIn ((𝓡∂ 2).boundary F) (φ a) =
        φ '' connectedComponentIn ((𝓡∂ 2).boundary F) a := by
      have h1 := SurfaceDiagram.connectedComponentIn_image_homeomorph φ.toHomeomorph
        ((𝓡∂ 2).boundary F) a
      rwa [SurfaceDiagram.image_boundary_homeomorph] at h1
    have haB : φ a ∉ B := fun h => by
      have h1 : φ a = a := φ.injective (hφ.apply_eq h)
      exact disjoint_left.1 hEB (mem_insert _ _) (h1 ▸ h)
    obtain ⟨ψ, hψ, hψa⟩ := hκ.exists_isSlide_mem_parking (hE.image φ) hφE (x := φ a)
      ((SurfaceDiagram.isBoundaryPoint_homeomorph_iff φ.toHomeomorph a).2 (hEb (mem_insert _ _)))
      (fun h => h.elim haB fun h => ha (φ.injective.mem_set_image.1 h))
      (hcomp ▸ hac.image φ.continuous) ⟨b, hb, hcomp ▸ ⟨b, hba, hφ.apply_eq hb⟩⟩
    refine ⟨φ.trans ψ, hφ.trans (hψ.mono subset_union_left), ?_⟩
    rintro _ ⟨x, rfl | hx, rfl⟩
    · exact hψa
    · have h1 : ψ (φ x) = φ x := hψ.apply_eq (Or.inr ⟨x, hx, rfl⟩)
      show ψ (φ x) ∈ parking κ
      rw [h1]
      exact hφE ⟨x, hx, rfl⟩

omit [SecondCountableTopology F] in
/-- Points just after the marked points, in their order, are carried to the places of the framed
points after the marked points, the last one first. -/
theorem IsEndCharts.exists_isSlide_apply_eq (hκ : IsEndCharts o B κ) {k : ℕ} {β : Fin k → Fin r}
    {w : Fin k → ℝ} (hw : ∀ n, w n ∈ Ioo (0 : ℝ) 1)
    (hlt : ∀ n m, n < m → β n = β m → w n < w m) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide B φ ∧ ∀ n, φ ((κ (β n)).symm (halfPoint 0 (w n))) =
      (κ (β n)).symm (halfPoint 0 (Real.exp (n + 1))) := by
  suffices key : ∀ d ≤ k, ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide B φ ∧ ∀ n : Fin k,
      φ ((κ (β n)).symm (halfPoint 0 (w n))) =
        (κ (β n)).symm (halfPoint 0 (if k ≤ n + d then Real.exp (n + 1) else w n)) by
    obtain ⟨φ, hφ, h⟩ := key k le_rfl
    exact ⟨φ, hφ, fun n => by rw [h n, if_pos (Nat.le_add_left k n)]⟩
  intro d
  induction d with
  | zero => exact fun _ => ⟨_, IsSlide.refl B, fun n => by rw [if_neg (by lia)]; rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨φ, hφ, h⟩ := ih (by lia)
    set a : Fin k → ℝ := fun n => if k ≤ n + d then Real.exp (n + 1) else w n with ha
    let j : Fin k := ⟨k - (d + 1), by lia⟩
    have hj1 : w j < Real.exp (j + 1) := (hw j).2.trans (Real.one_lt_exp_iff.2 (by positivity))
    have hKf : (B ∪ (fun n => (κ (β n)).symm (halfPoint 0 (a n))) '' {n | n ≠ j}).Finite := by
      refine Set.Finite.union ?_ (Set.toFinite _)
      rw [← hκ.range_eq]
      exact finite_range _
    have hdis : Disjoint
        ((fun v : ℝ => (κ (β j)).symm (halfPoint 0 v)) '' Icc (w j) (Real.exp (j + 1)))
        (B ∪ (fun n => (κ (β n)).symm (halfPoint 0 (a n))) '' {n | n ≠ j}) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ (hB | ⟨n, hn, hnv⟩)
      · rw [← hκ.range_eq] at hB
        obtain ⟨i, hi⟩ := hB
        linarith [(hκ.eq_of_symm_eq hi).2, (hw j).1, hv.1]
      · obtain ⟨h1, h2⟩ := hκ.eq_of_symm_eq hnv
        rcases lt_or_gt_of_ne hn with h3 | h3
        · have : ¬ k ≤ n + d := by
            have : (n : ℕ) < k - (d + 1) := h3
            lia
          simp only [ha, if_neg this] at h2
          linarith [hlt n j h3 h1, hv.1]
        · have h4 : k - (d + 1) < (n : ℕ) := h3
          have : k ≤ n + d := by lia
          simp only [ha, if_pos this] at h2
          have h5 : Real.exp (j + 1) < Real.exp (n + 1) :=
            Real.exp_lt_exp.2 (by exact_mod_cast Nat.succ_lt_succ h4)
          linarith [hv.2]
    obtain ⟨ψ, hψ, hψj⟩ := exists_isSlide_of_isPreconnected hKf.isClosed
      (isPreconnected_Icc.image _ (hκ.contMDiff_symm_halfPoint (β j)).continuous.continuousOn)
      (by rintro _ ⟨v, -, rfl⟩; exact hκ.isBoundaryPoint _ _) hdis
      ⟨w j, ⟨le_rfl, hj1.le⟩, rfl⟩ ⟨_, ⟨hj1.le, le_rfl⟩, rfl⟩
    refine ⟨φ.trans ψ, hφ.trans (hψ.mono subset_union_left), fun n => ?_⟩
    show ψ (φ _) = _
    rw [h n]
    by_cases hn : n = j
    · subst hn
      rw [if_neg (by lia), if_pos (by lia)]
      exact hψj
    · have h1 : ψ ((κ (β n)).symm (halfPoint 0 (a n))) = _ := hψ.apply_eq (Or.inr ⟨n, hn, rfl⟩)
      refine h1.trans ?_
      have : (k ≤ n + d) ↔ (k ≤ n + (d + 1)) := by
        have : (n : ℕ) ≠ k - (d + 1) := fun h => hn (Fin.ext h)
        lia
      simp only [ha, this]

omit [SecondCountableTopology F] in
/-- **Lining up.**  Finitely many points just after the marked points are carried to the centres of
the framed points after the marked points by a slide which fixes the marked points. -/
theorem IsEndCharts.exists_isSlide_image_eq_levelPoints (hκ : IsEndCharts o B κ) {E : Set F}
    (hE : E.Finite) (hEp : E ⊆ parking κ) :
    ∃ (k : ℕ) (β : Fin k → Fin r), Monotone β ∧
      ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide B φ ∧ φ '' E = levelPoints κ β := by
  let g : Fin r ×ₗ ℝ → F := fun p => (κ (ofLex p).1).symm (halfPoint 0 (ofLex p).2)
  have hg : Injective g := fun p q h => by
    obtain ⟨h1, h2⟩ := hκ.eq_of_symm_eq h
    exact ofLex.injective (Prod.ext h1 h2)
  have hP : (g ⁻¹' E).Finite := hE.preimage hg.injOn
  set T := hP.toFinset with hT
  let u := T.orderEmbOfFin rfl
  have hu : ∀ n, u n ∈ g ⁻¹' E := fun n => hP.mem_toFinset.1 (T.orderEmbOfFin_mem rfl n)
  have hur : g '' range u = E := by
    rw [show range u = T from T.range_orderEmbOfFin rfl, hT, hP.coe_toFinset]
    refine image_preimage_eq_of_subset fun x hx => ?_
    obtain ⟨i, w, -, rfl⟩ := hEp hx
    exact ⟨toLex (i, w), rfl⟩
  have hw : ∀ n, (ofLex (u n)).2 ∈ Ioo (0 : ℝ) 1 := fun n => by
    obtain ⟨i, w, hw, hwu⟩ := hEp (hu n)
    rwa [← (hκ.eq_of_symm_eq hwu).2]
  have hlt : ∀ n m, n < m → (ofLex (u n)).1 = (ofLex (u m)).1 → (ofLex (u n)).2 < (ofLex (u m)).2 :=
    fun n m hnm h => ((Prod.Lex.lt_iff.1 (u.strictMono hnm)).resolve_left h.not_lt).2
  obtain ⟨φ, hφ, h⟩ := hκ.exists_isSlide_apply_eq hw hlt
  refine ⟨T.card, fun n => (ofLex (u n)).1, fun n m hnm => ?_, φ, hφ, ?_⟩
  · rcases Prod.Lex.le_iff.1 (u.monotone hnm) with h | h
    · exact h.le
    · exact h.1.le
  · rw [levelPoints_eq_range, ← hur, ← range_comp, ← range_comp]
    refine congrArg range (funext fun n => (h n).trans ?_)
    rw [levelEnds, zero_add]

omit [SecondCountableTopology F] in
/-- **Lining up the ends of a link diagram.**  If a slide which fixes the marked points carries the
ends of a link diagram without crossings to places just after the marked points, the diagram is
isotopic to one whose ends are the centres of the framed points after the marked points. -/
theorem _root_.FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints_of_isSlide
    (hκ : IsEndCharts o B κ) {D : SurfaceDiagram B} (hD : D.crossings = ∅)
    {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F} (hφ : IsSlide B φ)
    (hφE : φ '' (D.carrier ∩ (𝓡∂ 2).boundary F) ⊆ parking κ) :
    ∃ (k : ℕ) (β : Fin k → Fin r), Monotone β ∧ ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧
      D'.crossings = ∅ ∧ D'.carrier ∩ (𝓡∂ 2).boundary F = levelPoints κ β := by
  obtain ⟨k, β, hβ, ψ, hψ, hψE⟩ :=
    hκ.exists_isSlide_image_eq_levelPoints
      ((FurtherNotions.MarkedLinks.finite_carrier_inter_boundary D).image φ) hφE
  have hs := hφ.trans hψ
  obtain ⟨D', hD'⟩ := SurfaceDiagram.exists_isImage (φ.trans ψ) (fun b hb => hs.apply_eq hb) D
  refine ⟨k, β, hβ, D', hs.isotopicB hD', ?_, ?_⟩
  · rw [SurfaceDiagram.IsImage.crossings_eq (φ.trans ψ).toHomeomorph hD', hD, image_empty]
  · have h1 := SurfaceDiagram.image_boundary_homeomorph (φ.trans ψ).toHomeomorph
    rw [← hψE, ← hD'.1, image_image]
    exact (congrArg (_ ∩ ·) h1.symm).trans (image_inter (φ.trans ψ).injective).symm

/-- **The ends of a link diagram slide to the places after the marked points.**  If the boundary
components with marked points are compact, every link diagram without crossings is isotopic to one
whose ends are the centres of the framed points after the marked points. -/
theorem IsEndCharts.exists_isotopicB_levelPoints (hκ : IsEndCharts o B κ)
    (hB : ∀ b ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) b))
    {D : SurfaceDiagram B} (hD : D.crossings = ∅) :
    ∃ (k : ℕ) (β : Fin k → Fin r), Monotone β ∧ ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧
      D'.crossings = ∅ ∧ D'.carrier ∩ (𝓡∂ 2).boundary F = levelPoints κ β := by
  obtain ⟨φ, hφ, hφE⟩ := hκ.exists_isSlide_image_subset_parking
    (FurtherNotions.MarkedLinks.finite_carrier_inter_boundary D) inter_subset_right
    (disjoint_left.2 fun p hp => (D.end_mem p hp.1 hp.2).1) fun p hp => by
      obtain ⟨-, b, hb, hbp⟩ := D.end_mem p hp.1 hp.2
      exact ⟨connectedComponentIn_eq hbp ▸ hB b hb, b, hb, hbp⟩
  exact FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints_of_isSlide hκ hD hφ hφE

end MixedLemmas.Skein
