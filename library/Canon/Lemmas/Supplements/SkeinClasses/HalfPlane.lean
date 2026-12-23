/-
The skein classes of the multicurves of a marked half-plane.
-/
import Canon.Lemmas.Supplements.SkeinClasses.SignFunctional
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.MixedLemmas.Skein.DrawnMulticurve
import Canon.Lemmas.MixedLemmas.Skein.MovedClass
import Canon.Lemmas.MixedLemmas.Skein.SkeinClass
import Canon.Lemmas.MixedLemmas.Skein.SlideEnds

/-!
# The skein classes of multicurves of the half-plane

The boundary of the half-plane `{x₀ ≥ 0}` is a line, and its direction is that of decreasing `x₁`.
A multicurve of the half-plane with finitely many marked points has a skein class exactly when there
is a marked point above each of its ends.  Then the ends come from the next marked points above
them, which shows that the skein classes of two disjoint arcs need not commute.

## Main results

* `Supplements.isPreconnected_of_isFlatlyDrawnBy`: a link drawn by a connected curve is connected.
* `Supplements.exists_isSkeinClassOf_iff_halfPlane`: the multicurves with skein classes.
* `Supplements.exists_isSkeinClassOf_mul_not_comm`: the order of the factors.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.HalfPlaneBoundary MixedLemmas.Skein

noncomputable section

namespace Supplements

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {L : MarkedLink (𝓡∂ 2) B} {C : Set F}

/-- A link which is drawn by a connected curve is connected. -/
theorem isPreconnected_of_isFlatlyDrawnBy (h : IsFlatlyDrawnBy o L C) (hC : IsPreconnected C) :
    IsPreconnected L.1 := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hP, hL, -, hgr, rfl⟩ := h
  have hsub := relCoreSet_subset_bandSystemSet c a
  have hcore : IsPreconnected (relCoreSet c a) := by
    rw [← hφ.lift_image_push (η := η) fun x hx => hgr x (hL ▸ hsub hx)]
    exact hC.image _ (((hφ.1.continuous.comp ((Real.continuous_exp.comp hη.continuous).neg.prodMk
      continuous_id)).prodMk hη.continuous).continuousOn)
  have hmeet : ∀ k, (systemPiece c a k ∩ relCoreSet c a).Nonempty := by
    rintro (i | j)
    · exact ⟨c i (0, 0), ⟨(0, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩, Or.inl ⟨i, 0, rfl⟩⟩
    · exact ⟨a j (0, 0), ⟨(0, 0), ⟨by norm_num, by norm_num⟩, rfl⟩,
        Or.inr ⟨j, 0, le_rfl, zero_le_one, rfl⟩⟩
  rw [hL, ← iUnion_systemPiece]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨l, hl⟩ := mem_iUnion.1 hy
  have hpc := fun k => (hP.1.isConnected_systemPiece k).isPreconnected
  obtain ⟨p, hp, hp'⟩ := hmeet k
  obtain ⟨q, hq, hq'⟩ := hmeet l
  refine ⟨systemPiece c a k ∪ relCoreSet c a ∪ systemPiece c a l, union_subset (union_subset
    (subset_iUnion _ k) ?_) (subset_iUnion _ l), Or.inl (Or.inl hk), Or.inr hl, ?_⟩
  · rw [iUnion_systemPiece]
    exact hsub
  · exact ((hpc k).union p hp hp' hcore).union q (Or.inr hq') hq (hpc l)

end General

section HalfPlane

variable {B : Set (EuclideanHalfSpace 2)}

local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

local instance : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- A boundary point of the half-plane is a point of the boundary line. -/
theorem eq_bpt_of_mem_boundary {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : x = bpt (x.1 1) :=
  eq_bpt ((Manifold.HalfPlaneCollar.mem_boundary_iff _).1 hx)

/-- Each end of a diagram of a link on the half-plane lies below a marked point, and the link has a
point over the next marked point above the end. -/
theorem exists_next_of_isDrawnBy {L : MarkedLink (𝓡∂ 2) B} {D : SurfaceDiagram B}
    (h : IsDrawnBy halfPlaneOrientation L D) {e : EuclideanHalfSpace 2}
    (he : e ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    ∃ b ∈ B, e.1 1 < b.1 1 ∧ (∃ z, (b, z) ∈ L.1) ∧ ∀ b' ∈ B, e.1 1 < b'.1 1 → b.1 1 ≤ b'.1 1 := by
  obtain ⟨φ, hφ, -, hend⟩ := h.exists_push_ends
  obtain ⟨x, ⟨hx, hxB⟩, rfl⟩ := hend.subset he
  have h1 := hφ.strictAnti hxB (Real.exp_pos x.2)
  beta_reduce at h1
  rw [hφ.2.1] at h1
  refine ⟨x.1, hxB, h1, ⟨x.2, hx⟩, fun b' hb' h2 => not_lt.1 fun h3 => ?_⟩
  exact lt_asymm h2 (hφ.lt_val_one hxB hb' h3 _)

/-- A slide of the half-plane which fixes a boundary point does not carry other boundary points past
it. -/
theorem lt_iff_of_isSlide {K : Set (EuclideanHalfSpace 2)}
    {φ : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2} (hφ : IsSlide K φ)
    {e b : EuclideanHalfSpace 2} (he : e ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (hb : b ∈ K)
    (hb0 : b ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : (φ e).1 1 < b.1 1 ↔ e.1 1 < b.1 1 := by
  rcases eq_or_ne e b with rfl | hne
  · rw [hφ.apply_eq hb]
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hφ
  have hc : Continuous fun t : ℝ => (Φ (t, e)).2.1 1 - b.1 1 := by
    have h5 : Continuous fun t : ℝ => (Φ (t, e)).2 :=
      continuous_snd.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))
    exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp h5)).sub continuous_const
  have hn : ∀ t : ℝ, (Φ (t, e)).2.1 1 - b.1 1 ≠ 0 := fun t h5 => hne <| by
    have h6 : SurfaceDiagram.timeDiffeo Φ h1 t e ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
        (SurfaceDiagram.timeDiffeo Φ h1 t).toHomeomorph e).2 he
    have h7 : (Φ (t, e)).2 = b := by
      rw [eq_bpt_of_mem_boundary hb0, ← sub_eq_zero.1 h5]
      exact eq_bpt_of_mem_boundary h6
    have h8 : Φ (t, e) = (t, b) := Prod.ext (h1 _) h7
    exact (Prod.ext_iff.1 (Φ.injective (h8.trans (h3 t b hb).symm))).2
  have h5 : (Φ (1, e)).2 = φ e := congrArg Prod.snd (h4 e)
  have h6 : (Φ (0, e)).2 = e := congrArg Prod.snd (h2 e)
  have key : ∀ s t : ℝ, (Φ (s, e)).2.1 1 < b.1 1 → (Φ (t, e)).2.1 1 < b.1 1 := fun s t hs => by
    by_contra! ht
    obtain ⟨u, -, hu⟩ := (isPreconnected_univ (α := ℝ)).intermediate_value (mem_univ s) (mem_univ t)
      hc.continuousOn ⟨(sub_neg.2 hs).le, sub_nonneg.2 ht⟩
    exact hn u hu
  rw [← h5]
  conv_rhs => rw [← h6]
  exact ⟨key 1 0, key 0 1⟩

variable {r : ℕ} {κ : Fin r → OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)}

/-- Points just after a point of the edge of an end chart of the half-plane lie just below it. -/
theorem exists_lt_symm_halfPoint (hκ : IsEndCharts halfPlaneOrientation B κ) (i : Fin r) {y s : ℝ}
    (hy : y < 1) (hs : s < ((κ i).symm (RelFibred.halfPoint 0 y)).1 1) :
    ∃ w ∈ Ioo y 1, ((κ i).symm (RelFibred.halfPoint 0 w)).1 1 ∈
      Ioo s (((κ i).symm (RelFibred.halfPoint 0 y)).1 1) := by
  have hc : Continuous fun w : ℝ => ((κ i).symm (RelFibred.halfPoint 0 w)).1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (hκ.contMDiff_symm_halfPoint i).continuous)
  have h1 : ∀ᶠ w in 𝓝[>] y, s < ((κ i).symm (RelFibred.halfPoint 0 w)).1 1 :=
    (hc.continuousAt.eventually (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, hw, hw'⟩ := (h1.and (Ioo_mem_nhdsGT hy)).exists
  refine ⟨w, hw', hw, ?_⟩
  have h2 : ∀ w, SurfaceDiagram.flipChart (bpt (-w)) = RelFibred.halfPoint 0 w := fun w => by
    rw [show bpt (-w) = RelFibred.halfPoint 0 (-w) from ?_, flipChart_halfPoint, neg_neg]
    exact Subtype.ext (by ext k; fin_cases k <;> simp [bpt, RelFibred.halfPoint])
  have h3 := snd_lt_snd_of_isOrientedHalfDisc (hκ.isOrientedHalfDisc i) (bpt_val_zero (-y))
    (bpt_val_zero (-w)) (by rw [bpt_val_one, bpt_val_one]; exact neg_lt_neg hw'.1)
  rwa [h2, h2] at h3

/-- Finitely many boundary points of the half-plane which lie below marked points are carried to
places just after marked points by a slide which fixes the marked points. -/
theorem exists_isSlide_image_subset_parking (hκ : IsEndCharts halfPlaneOrientation B κ)
    (hB : B.Finite) (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    {E : Set (EuclideanHalfSpace 2)} (hE : E.Finite)
    (hEb : E ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (hEB : Disjoint E B)
    (h : ∀ e ∈ E, ∃ b ∈ B, e.1 1 < b.1 1) :
    ∃ φ : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      IsSlide B φ ∧ φ '' E ⊆ parking κ := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨_, IsSlide.refl B, by simp⟩
  | @insert a E ha hE ih =>
    obtain ⟨φ, hφ, hφE⟩ := ih ((subset_insert _ _).trans hEb)
      (hEB.mono_left (subset_insert _ _)) fun x hx => h x (mem_insert_of_mem _ hx)
    have hbd : ∀ {x}, x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
        φ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun {x} hx =>
      (SurfaceDiagram.isBoundaryPoint_homeomorph_iff φ.toHomeomorph x).2 hx
    have hab := hEb (mem_insert a E)
    have hKb : B ∪ φ '' E ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
      refine union_subset hBb ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hbd (hEb (mem_insert_of_mem _ hx))
    have hK : (B ∪ φ '' E).Finite := hB.union (hE.image φ)
    have haK : φ a ∉ B ∪ φ '' E := by
      rintro (h1 | ⟨x, hx, h1⟩)
      · have h2 : φ a = a := φ.injective (hφ.apply_eq h1)
        exact disjoint_left.1 hEB (mem_insert a E) (h2 ▸ h1)
      · exact ha (φ.injective h1 ▸ hx)
    -- the next fixed point above
    obtain ⟨b, hb, hab'⟩ := h a (mem_insert a E)
    obtain ⟨k, ⟨hk, hak⟩, hmin⟩ := Set.exists_min_image
      {k ∈ B ∪ φ '' E | (φ a).1 1 < k.1 1} (fun k => k.1 1) (hK.subset (sep_subset _ _))
      ⟨b, Or.inl hb, (lt_iff_of_isSlide hφ hab hb (hBb hb)).2 hab'⟩
    obtain ⟨i, y, hy0, hy1, rfl⟩ : ∃ (i : Fin r) (y : ℝ), 0 ≤ y ∧ y < 1 ∧
        (κ i).symm (RelFibred.halfPoint 0 y) = k := by
      rcases hk with hk | hk
      · rw [← hκ.range_eq] at hk
        obtain ⟨i, rfl⟩ := hk
        exact ⟨i, 0, le_rfl, one_pos, rfl⟩
      · obtain ⟨i, w, hw, hwk⟩ := hφE hk
        exact ⟨i, w, hw.1.le, hw.2, hwk⟩
    obtain ⟨w, hw, hw'⟩ := exists_lt_symm_halfPoint hκ i hy1 hak
    have hwb := eq_bpt_of_mem_boundary (hκ.isBoundaryPoint i w)
    have hJ : Disjoint (bpt '' Icc ((φ a).1 1) (((κ i).symm (RelFibred.halfPoint 0 w)).1 1))
        (B ∪ φ '' E) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ hsK
      rcases hs.1.eq_or_lt with h1 | h1
      · exact haK (by rwa [eq_bpt_of_mem_boundary (hbd hab), h1])
      · have h2 := hmin _ ⟨hsK, by rwa [bpt_val_one]⟩
        rw [bpt_val_one] at h2
        exact (hs.2.trans_lt hw'.2).not_ge h2
    obtain ⟨ψ, hψ, hψa⟩ := exists_isSlide_of_isPreconnected hK.isClosed
      (isPreconnected_Icc.image _ continuous_bpt.continuousOn)
      (by rintro _ ⟨s, -, rfl⟩
          exact (Manifold.HalfPlaneCollar.mem_boundary_iff _).2 (bpt_val_zero s)) hJ
      ⟨_, ⟨le_rfl, hw'.1.le⟩, (eq_bpt_of_mem_boundary (hbd hab)).symm⟩
      ⟨_, ⟨hw'.1.le, le_rfl⟩, hwb.symm⟩
    refine ⟨φ.trans ψ, hφ.trans (hψ.mono subset_union_left), ?_⟩
    rintro _ ⟨x, rfl | hx, rfl⟩
    · exact ⟨i, w, ⟨hy0.trans_lt hw.1, hw.2⟩, hψa.symm⟩
    · have h1 : ψ (φ x) = φ x := hψ.apply_eq (Or.inr ⟨x, hx, rfl⟩)
      show ψ (φ x) ∈ parking κ
      rw [h1]
      exact hφE ⟨x, hx, rfl⟩

/-- **Links of multicurves on the half-plane.**  If each end of a multicurve lies below a marked
point, the multicurve is the diagram of a link up to isotopy. -/
theorem exists_isFlatlyDrawnBy_of_halfPlane (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {D : SurfaceDiagram B} (hD : D.IsMulticurve)
    (h : ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), ∃ b ∈ B, e.1 1 < b.1 1) :
    ∃ (L : MarkedLink (𝓡∂ 2) B) (D' : SurfaceDiagram B), D.IsotopicB D' ∧ D'.IsMulticurve ∧
      IsFlatlyDrawnBy halfPlaneOrientation L D'.carrier := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts halfPlaneOrientation hB hBb
  obtain ⟨φ, hφ, hφE⟩ := exists_isSlide_image_subset_parking hκ hB hBb
    (FurtherNotions.MarkedLinks.finite_carrier_inter_boundary D) inter_subset_right
    (disjoint_left.2 fun p hp => (D.end_mem p hp.1 hp.2).1) h
  obtain ⟨k, β, -, D', hDD', -, hP⟩ :=
    FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints_of_isSlide hκ hD.1 hφ hφE
  have hD' := hD.of_isotopic hDD'
  obtain ⟨L, hL⟩ := hκ.exists_isFlatlyDrawnBy (hP ▸ isSmoothRelMulticurve_of_isMulticurveOf
    ⟨hD'.1, fun p hp h => hD'.2 p hp h.isContractibleCurve⟩)
  exact ⟨L, D', hDD', hD', hL⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **The multicurves of the half-plane with skein classes.**  They are those with a marked point
above each end. -/
theorem exists_isSkeinClassOf_iff_halfPlane (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {D : SurfaceDiagram B}
    (hD : D.IsMulticurve) :
    (∃ x : MarkedSkeinModule halfPlaneOrientation B R A, IsSkeinClassOf x D.carrier) ↔
      ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), ∃ b ∈ B, e.1 1 < b.1 1 := by
  constructor
  · rintro ⟨_, D₀, L, hc, -, hL, -⟩ e he
    obtain ⟨b, hb, heb, -⟩ := exists_next_of_isDrawnBy hL (hc ▸ he)
    exact ⟨b, hb, heb⟩
  · intro h
    obtain ⟨L, D', hDD', hD', hL⟩ := exists_isFlatlyDrawnBy_of_halfPlane hB hBb hD h
    exact ⟨_, IsSkeinClassOf.isotopicB ⟨D', L, rfl, hD', hL.isDrawnBy, rfl⟩ hDD'.symm⟩

/-- The skein class of a connected multicurve of the half-plane is the class of a connected link
with a point over the next marked point above each end of the curve. -/
theorem exists_mk_eq_of_isPreconnected (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {D : SurfaceDiagram B}
    {x : MarkedSkeinModule halfPlaneOrientation B R A} (hD : D.IsMulticurve)
    (hx : IsSkeinClassOf x D.carrier) (hc : IsPreconnected D.carrier) :
    ∃ L : MarkedLink (𝓡∂ 2) B, MarkedSkeinModule.mk halfPlaneOrientation R A L = x ∧
      IsPreconnected L.1 ∧ ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), ∀ b ∈ B,
        e.1 1 < b.1 1 → (∀ b' ∈ B, e.1 1 < b'.1 1 → b.1 1 ≤ b'.1 1) → ∃ z, (b, z) ∈ L.1 := by
  obtain ⟨L, D', hDD', hD', hL⟩ := exists_isFlatlyDrawnBy_of_halfPlane hB hBb hD
    ((exists_isSkeinClassOf_iff_halfPlane hB hBb hD).1 ⟨x, hx⟩)
  have hx' := IsSkeinClassOf.isotopicB (x := MarkedSkeinModule.mk halfPlaneOrientation R A L)
    ⟨D', L, rfl, hD', hL.isDrawnBy, rfl⟩ hDD'.symm
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := hDD'
  have hφ : IsSlide B (SurfaceDiagram.timeDiffeo Φ h1 1) :=
    ⟨Φ, h1, h2, h3, fun p => Prod.ext (h1 _) rfl⟩
  set φ := SurfaceDiagram.timeDiffeo Φ h1 1
  have h5 : φ '' D.carrier = D'.carrier := h4
  refine ⟨L, hx'.unique hB hx, isPreconnected_of_isFlatlyDrawnBy hL
    (h5 ▸ hc.image φ φ.continuous.continuousOn), fun e he b hb heb hnext => ?_⟩
  obtain ⟨b', hb', heb', hz, hnext'⟩ := exists_next_of_isDrawnBy (e := φ e) hL.isDrawnBy
    ⟨h5 ▸ mem_image_of_mem φ he.1,
      (SurfaceDiagram.isBoundaryPoint_homeomorph_iff φ.toHomeomorph e).2 he.2⟩
  have h6 : b' = b := by
    rw [eq_bpt_of_mem_boundary (hBb hb), eq_bpt_of_mem_boundary (hBb hb')]
    exact congrArg bpt (le_antisymm
      (hnext' b hb ((lt_iff_of_isSlide hφ he.2 hb (hBb hb)).2 heb))
      (hnext b' hb' ((lt_iff_of_isSlide hφ he.2 hb' (hBb hb')).1 heb')))
  exact h6 ▸ hz

/-! ### Two arcs of parabola -/

open SurfaceDiagram.Parabolas

/-- An arc of parabola as a diagram of a marked half-plane. -/
theorem exists_isMulticurve_arc (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hne : B.Nonempty) {c : ℝ} (hd : Disjoint (arc c) B) :
    ∃ D : SurfaceDiagram B, D.carrier = arc c ∧ D.IsMulticurve := by
  obtain ⟨b, hb⟩ := hne
  have hbd : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range bpt := Subset.antisymm
    (fun x hx => ⟨_, (eq_bpt_of_mem_boundary hx).symm⟩) (by
      rintro _ ⟨s, rfl⟩
      exact (Manifold.HalfPlaneCollar.mem_boundary_iff _).2 (bpt_val_zero s))
  let D : SurfaceDiagram B :=
    { carrier := arc c
      mark := fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
      isCompact_carrier := isCompact_arc c
      local_model := fun _ hp => (isArcAt_or_isEndAt_arc hp).elim Or.inl fun h => Or.inr (Or.inr h)
      mark_eq := fun _ _ => rfl
      end_mem := fun p hp hpb => ⟨disjoint_left.1 hd hp, b, hb,
        (hbd ▸ isPreconnected_range continuous_bpt).subset_connectedComponentIn hpb subset_rfl
          (hBb hb)⟩ }
  refine ⟨D, rfl, ?_, fun _ _ => not_isContractibleCurve_of_subset_arc
    (connectedComponentIn_subset _ _)⟩
  ext p
  simp [D, SurfaceDiagram.mem_crossings_iff]

/-- An arc of parabola is connected. -/
theorem isPreconnected_arc (c : ℝ) : IsPreconnected (arc c) := by
  have h : arc c = (fun t => RelFibred.halfPoint (1 - (t - c) ^ 2) t) '' Icc (c - 1) (c + 1) := by
    ext x
    constructor
    · intro hx
      have h1 : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx
      have h2 : (0 : ℝ) ≤ x.1 0 := x.2
      refine ⟨x.1 1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      beta_reduce
      rw [← h1, RelFibred.halfPoint_eta]
    · rintro ⟨t, ht, rfl⟩
      show max (1 - (t - c) ^ 2) 0 = 1 - (t - c) ^ 2
      exact max_eq_left (by nlinarith [ht.1, ht.2])
  rw [h]
  exact isPreconnected_Icc.image _ (RelFibred.continuous_halfPoint.comp
    (f := fun t : ℝ => (1 - (t - c) ^ 2, t)) (by fun_prop)).continuousOn

/-- A boundary point lies on an arc of parabola if and only if it is one of its two ends. -/
theorem bpt_mem_arc_iff {c s : ℝ} : bpt s ∈ arc c ↔ s = c + 1 ∨ s = c - 1 := by
  have h : bpt s ∈ arc c ↔ (0 : ℝ) = 1 - (s - c) ^ 2 := Iff.rfl
  rw [h]
  constructor
  · intro h
    have h1 : (s - c - 1) * (s - c + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- **The order of the factors.**  On the half-plane with the marked points `(0, 5)`, `(0, 3)` and
`(0, 0)`, the arc of parabola with the ends `(0, 4)` and `(0, 2)` and that with the ends `(0, 1)`
and `(0, -1)` are disjoint, and the former ends before the latter.  The product of their skein
classes in this order is the skein class of their union, but in characteristic two at `A = 1` the
product in the other order is not. -/
theorem exists_isSkeinClassOf_mul_not_comm (R : Type*) [CommRing R] [CharP R 2] :
    ∃ x y : MarkedSkeinModule halfPlaneOrientation {bpt 5, bpt 3, bpt 0} R 1,
      Disjoint (arc 3) (arc 0) ∧ IsSkeinClassOf x (arc 3) ∧ IsSkeinClassOf y (arc 0) ∧
      IsSkeinClassOf (x * y) (arc 3 ∪ arc 0) ∧ ¬ IsSkeinClassOf (y * x) (arc 3 ∪ arc 0) := by
  set B : Set (EuclideanHalfSpace 2) := {bpt 5, bpt 3, bpt 0} with hBdef
  have hB : B.Finite := by simp [B]
  have hmem : ∀ {s : ℝ}, bpt s ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun {s} =>
    (Manifold.HalfPlaneCollar.mem_boundary_iff _).2 (bpt_val_zero s)
  have hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rintro _ (rfl | rfl | rfl) <;> exact hmem
  have hd₁ : Disjoint (arc 3) B := disjoint_right.2 (by
    rintro _ (rfl | rfl | rfl) <;> rw [bpt_mem_arc_iff] <;> norm_num)
  have hd₂ : Disjoint (arc 0) B := disjoint_right.2 (by
    rintro _ (rfl | rfl | rfl) <;> rw [bpt_mem_arc_iff] <;> norm_num)
  obtain ⟨D₁, e₁, h₁⟩ := exists_isMulticurve_arc hBb ⟨_, Or.inl rfl⟩ hd₁
  obtain ⟨D₂, e₂, h₂⟩ := exists_isMulticurve_arc hBb ⟨_, Or.inl rfl⟩ hd₂
  have hlt : ∀ {c s : ℝ}, bpt s ∈ arc c → c - 1 ≤ s ∧ s ≤ c + 1 := fun {c s} h => by
    rcases bpt_mem_arc_iff.1 h with rfl | rfl <;> constructor <;> linarith
  have hex : ∀ {c : ℝ}, c < 4 → ∀ {D : SurfaceDiagram B}, D.carrier = arc c → D.IsMulticurve →
      ∃ x : MarkedSkeinModule halfPlaneOrientation B R 1, IsSkeinClassOf x D.carrier := by
    intro c hc D hD hm
    refine (exists_isSkeinClassOf_iff_halfPlane hB hBb hm).2 fun e he => ⟨bpt 5, Or.inl rfl, ?_⟩
    rw [hD, eq_bpt_of_mem_boundary he.2] at he
    rw [bpt_val_one]
    linarith [(hlt he.1).2]
  obtain ⟨x, hx⟩ := hex (by norm_num) e₁ h₁
  obtain ⟨y, hy⟩ := hex (by norm_num) e₂ h₂
  obtain ⟨L₁, rfl, hc₁, hL₁⟩ := exists_mk_eq_of_isPreconnected hB hBb h₁ hx
    (e₁ ▸ isPreconnected_arc 3)
  obtain ⟨L₂, rfl, hc₂, hL₂⟩ := exists_mk_eq_of_isPreconnected hB hBb h₂ hy
    (e₂ ▸ isPreconnected_arc 0)
  rw [e₁] at hx hL₁
  rw [e₂] at hy hL₂
  have hd : Disjoint (arc 3) (arc 0) := disjoint_left.2 fun p hp hp' => by
    have h3 : p.1 0 = 1 - (p.1 1 - 3) ^ 2 := hp
    have h4 : p.1 0 = 1 - (p.1 1 - 0) ^ 2 := hp'
    have h5 : (0 : ℝ) ≤ p.1 0 := p.2
    nlinarith
  have hmul := isSkeinClassOf_mul hB hx hy hd fun ψ hψ _ u _ v _ hu0 hv0 huC hvC => by
    have hψb : ∀ {w : EuclideanHalfSpace 2}, w.1 0 = 0 → ψ w = bpt ((ψ w).1 1) := fun {w} hw =>
      eq_bpt_of_mem_boundary ((hψ.2.2.2 w).2 hw)
    rw [hψb hu0] at huC
    rw [hψb hv0] at hvC
    by_contra! h
    have h1 : (ψ u).1 1 ≤ (ψ v).1 1 := by
      rcases h.eq_or_lt with h | h
      · rw [eq_bpt hu0, eq_bpt hv0, h]
      · exact (snd_lt_snd_of_isOrientedHalfDisc hψ hv0 hu0 h).le
    linarith [(hlt huC).1, (hlt hvC).2]
  refine ⟨_, _, hd, hx, hy, hmul, fun h => ?_⟩
  obtain ⟨z₁, hz₁⟩ := hL₁ (bpt 4) ⟨bpt_mem_arc_iff.2 (by norm_num), hmem⟩ (bpt 5) (Or.inl rfl)
    (by simp only [bpt_val_one]; norm_num) (by
      rintro _ (rfl | rfl | rfl) <;> simp only [bpt_val_one] <;> norm_num)
  obtain ⟨w₁, hw₁⟩ := hL₁ (bpt 2) ⟨bpt_mem_arc_iff.2 (by norm_num), hmem⟩ (bpt 3)
    (Or.inr (Or.inl rfl)) (by simp only [bpt_val_one]; norm_num) (by
      rintro _ (rfl | rfl | rfl) <;> simp only [bpt_val_one] <;> norm_num)
  obtain ⟨w₂, hw₂⟩ := hL₂ (bpt 1) ⟨bpt_mem_arc_iff.2 (by norm_num), hmem⟩ (bpt 3)
    (Or.inr (Or.inl rfl)) (by simp only [bpt_val_one]; norm_num) (by
      rintro _ (rfl | rfl | rfl) <;> simp only [bpt_val_one] <;> norm_num)
  obtain ⟨z₂, hz₂⟩ := hL₂ (bpt (-1)) ⟨bpt_mem_arc_iff.2 (by norm_num), hmem⟩ (bpt 0)
    (Or.inr (Or.inr rfl)) (by simp only [bpt_val_one]; norm_num) (by
      rintro _ (rfl | rfl | rfl) <;> simp only [bpt_val_one] <;> norm_num)
  have hne : ∀ {s t : ℝ}, s ≠ t → bpt s ≠ bpt t := fun {s t} h h' => h (by
    rw [← bpt_val_one s, h', bpt_val_one])
  exact SkeinClasses.mk_mul_mk_ne halfPlaneOrientation hB hBb R hc₁ hc₂ (Or.inr (Or.inl rfl))
    (Or.inl rfl) (Or.inr (Or.inr rfl)) (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num))
    hz₁ hw₁ hz₂ hw₂ (hmul.unique hB h)

end HalfPlane

end Supplements
