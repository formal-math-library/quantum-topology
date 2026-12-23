/-
The turnback of a boundary relation is isotopic to the cap of an exchange of states.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.ColumnOutlet
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotMoves
import Canon.Other.Proofs.Lemmas.Manifold.TangentBundleTopology

/-!
# From the turnback to the cap

A boundary relation of tangles given by framed curves contains a turnback in a column at the edge.
In a slot inside the column it is moved to the cap of an exchange of states. So a boundary relation
of framed curves is an exchange of states of tangles given by bands.

## Main results

* `Links5.exists_isIsotopic_capTurn`: the turnback may be replaced by the cap.
* `Links5.exists_isStateExchange_of_isBoundaryTriple`: a boundary relation of framed curves is an
  exchange of states.
-/

open Set Filter Function Skein
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart AgreesInColumn IsColumn IsHeightGap
  TangleClass column columnPiece halfBox halfPlanePoint scalePoint turnbackModel)
open Canon.Skein.Splitting (Outlet)
open Canon.Skein.Bigon (uCurve coordSet)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {c r : ℝ} {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}
  {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
  {γ : Canon.Skein.StatedTangle F} {ξ η : ℝ → ℝ}

/-! ### The ends of a curve in a column -/

/-- The framed points of a tangle form a closed set. -/
theorem isClosed_support [T2Space F] (γ : Canon.Skein.StatedTangle F) : IsClosed γ.support := by
  have : T2Space (FramedPoint F) := Canon.t2Space_tangentBundle
  exact ((isCompact_iUnion fun i => Periodic.compact_of_continuous
    (γ.isTangleBand.loops.periodic i) one_ne_zero (γ.isTangleBand.loops.smooth i).continuous).union
      (isCompact_iUnion fun i =>
        isCompact_Icc.image_of_continuousOn (γ.isTangleBand.smooth i).continuousOn)).isClosed

/-- The framed points of a column depend continuously on their coordinates. -/
theorem continuous_colFrame (hψ : Continuous ψ) : Continuous (colFrame ψ c r) := by
  have h : Continuous fun x : F × ℝ => Canon.Skein.vertPoint x.1 x.2 r :=
    (Canon.Skein.contMDiff_vertPoint contMDiff_fst contMDiff_snd contMDiff_const).continuous
  have hp : Continuous halfPlanePoint := by
    unfold halfPlanePoint
    fun_prop
  exact h.comp ((hψ.comp hp).prodMk (by fun_prop))

/-- If a curve in the column leaves it at the far side, its ends belong to the fixed part. -/
theorem colFrame_mem_of_end [T2Space F] (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ)
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) (hS : S ∩ halfBox = p '' Ioo (-1) 1)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h1 : p s 0 = 1) : colFrame ψ c r (p s) ∈ K := by
  have hm : MapsTo (fun s => colFrame ψ c r (p s)) (Ioo (-1) 1) γ.support := fun t ht =>
    colFrame_mem_support h (hS.superset ⟨t, ht, rfl⟩)
  have hm := hm.closure ((continuous_colFrame hψ.1.continuous).comp hp)
  rw [closure_Ioo (by norm_num), (isClosed_support γ).closure_eq] at hm
  rcases mem_support_cases h (hm hs) with hK | ⟨q, hq, e⟩
  · exact hK
  · have e1 : max (p s 0) 0 = max (q 0) 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0)
      (hψ.1.injective (congrArg (fun x : FramedPoint F => x.proj.1) e))
    rw [h1, max_eq_left hq.2.1, max_eq_left zero_le_one] at e1
    exact absurd e1 (abs_lt.1 (hq.2.2 0)).2.ne'

/-! ### The isotopy -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem scalePoint_scalePoint {k l : ℝ} (h : k * l = 1) (x : FramedPoint F) :
    scalePoint k (scalePoint l x) = x := by
  show (⟨x.proj, k • l • x.2⟩ : FramedPoint F) = x
  rw [smul_smul, h, one_smul]

/-- The framed points of a turnback in the slot. -/
theorem frame_image_coordSet {O : Outlet o.toOther}
    (hO : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |y| ≤ 1 / 4 →
      O.frame (x, y, 1 / 2 - y / 2) = scalePoint (1 / 2) (colFrame ψ c r (slantPoint x y)))
    (hξ : ∀ s ∈ Icc (-1 : ℝ) 1, ξ s ∈ Icc (0 : ℝ) 1) (hη : ∀ s, |η s| ≤ 1 / 4) :
    O.frame '' coordSet (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => uCurve ξ η fun s => 1 / 2 - η s / 2) =
      scalePoint (1 / 2) '' ((fun s => colFrame ψ c r (slantPoint (ξ s) (η s))) '' Icc (-1) 1) := by
  have key : ∀ s ∈ Icc (-1 : ℝ) 1, O.frame (ξ s, η s, 1 / 2 - η s / 2) =
      scalePoint (1 / 2) (colFrame ψ c r (slantPoint (ξ s) (η s))) := fun s hs =>
    hO _ (hξ s hs) _ (hη s)
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with hq | hq
    · obtain ⟨i, -⟩ := mem_iUnion.1 hq
      exact i.elim0
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
      have hs := Canon.Skein.Bigon.two_mul_sub_one_mem ht
      exact ⟨_, ⟨_, hs, rfl⟩, (key _ hs).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨_, .inr (mem_iUnion.2 ⟨0, (s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      rfl⟩), ?_⟩
    rw [← key s hs]
    show O.frame (ξ (2 * ((s + 1) / 2) - 1), η (2 * ((s + 1) / 2) - 1),
      1 / 2 - η (2 * ((s + 1) / 2) - 1) / 2) = _
    rw [show 2 * ((s + 1) / 2) - 1 = s by ring]

/-- **From the turnback to the cap.** The turnback in a column of a boundary relation may be moved
to the cap of an exchange of states. -/
theorem exists_isIsotopic_capTurn [T2Space F] (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hK : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hγ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ γ) :
    ∃ γ', AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E capTurnModel ∅ γ' ∧
      γ.IsIsotopic γ' := by
  have hpos : ∀ p ∈ turnbackModel, 0 < p 0 := by
    rintro p ⟨θ, h, -⟩
    rw [h]
    linarith [Real.cos_le_one θ]
  obtain ⟨O, hO, hOE, hf⟩ := exists_columnOutlet hψ hK hg (E := E) (by
    rintro e he ⟨p, hp, hpe⟩
    obtain ⟨a, rfl⟩ := hγ.2.superset (.inl he)
    exact Set.disjoint_left.1 hK.2.2.2 ⟨_, mem_of_mem_statedEnds hψ hpos hγ
      (γ.endPoint_mem_support a) ⟨a, rfl⟩, rfl⟩ ⟨p, hp, hpe⟩)
  -- the ends of both curves
  have hends : ∀ s, s = -1 ∨ s = 1 → colFrame ψ c r (slantPoint (turnbackX s) (turnbackY s)) ∈ K ∧
      colFrame ψ c r (slantPoint (capX s) (capY s)) ∈ K := by
    intro s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have hc : Continuous fun s => slantPoint (turnbackX s) (turnbackY s) := by
      have := contDiff_turnbackX.continuous
      have := contDiff_turnbackY.continuous
      unfold slantPoint
      fun_prop
    have h := colFrame_mem_of_end hψ hγ hc turnbackModel_inter_halfBox hs' (by
      rcases hs with rfl | rfl
      exacts [isUShape_turnbackCurve.ends.1, isUShape_turnbackCurve.ends.2])
    obtain ⟨e1, e2⟩ := turnback_eq_cap hs' (by rcases hs with rfl | rfl <;> norm_num)
    exact ⟨h, by rwa [← e1, ← e2]⟩
  -- the column with the ends of a curve
  have hset : ∀ {ξ η : ℝ → ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))},
      S ∩ halfBox = (fun s => slantPoint (ξ s) (η s)) '' Ioo (-1) 1 →
      (∀ s, s = -1 ∨ s = 1 → colFrame ψ c r (slantPoint (ξ s) (η s)) ∈ K) →
      K ∪ (fun s => colFrame ψ c r (slantPoint (ξ s) (η s))) '' Icc (-1) 1 =
        K ∪ columnPiece (ψ ∘ halfPlanePoint) c r (S ∩ halfBox) := by
    intro ξ η S hS he
    rw [hS, columnPiece, image_image]
    refine Subset.antisymm (union_subset subset_union_left ?_)
      (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_ne s (-1) with h | h
    · exact .inl (he s (.inl h))
    rcases eq_or_ne s 1 with h' | h'
    · exact .inl (he s (.inr h'))
    exact .inr ⟨s, ⟨lt_of_le_of_ne hs.1 h.symm, lt_of_le_of_ne hs.2 h'⟩, rfl⟩
  have hicc : ∀ {ξ η ζ : ℝ → ℝ}, Canon.Skein.Bigon.IsUShape (1 / 192) 1 1 ξ η ζ →
      ∀ s ∈ Icc (-1 : ℝ) 1, ξ s ∈ Icc (0 : ℝ) 1 := by
    intro ξ η ζ h s hs
    rcases eq_or_ne s (-1) with rfl | h1
    · rw [h.ends.1]
      norm_num
    rcases eq_or_ne s 1 with rfl | h2
    · rw [h.ends.2]
      norm_num
    exact Ioo_subset_Icc_self (h.interior s ⟨lt_of_le_of_ne hs.1 h1.symm, lt_of_le_of_ne hs.2 h2⟩)
  have hedge : ∀ {ξ η ζ : ℝ → ℝ}, Canon.Skein.Bigon.IsUShape (1 / 192) 1 1 ξ η ζ →
      Canon.Skein.Splitting.edgeEnds (fun _ : Fin 1 => uCurve ξ η ζ) (fun _ => 1) (fun _ => 1) =
        ∅ := by
    intro ξ η ζ h
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨i, b, -, h0⟩ := Canon.Skein.Splitting.exists_of_mem_edgeEnds he
    cases b <;> norm_num [uCurve, Canon.Skein.endTime, h.ends] at h0
  have hfill : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => uCurve turnbackX turnbackY fun s => 1 / 2 - turnbackY s / 2) (fun _ => 1)
      (fun _ => 1) (γ.scale (one_half_pos (α := ℝ))) := by
    refine ⟨?_, ?_⟩
    · rw [γ.support_scale, hO, frame_image_coordSet hf (hicc isUShape_turnbackCurve)
        abs_turnbackY_le, ← image_union, hγ.1,
        hset turnbackModel_inter_halfBox fun s hs => (hends s hs).1]
    · rw [γ.statedEnds_scale, hOE, hedge isUShape_turnbackCurve, image_empty, hγ.2]
      simp [Canon.Skein.columnEnds]
  obtain ⟨γ₁, h₁, i₁⟩ := exists_isotopic_of_isUShape (by norm_num) isUShape_turnbackCurve
    isUShape_capCurve (by
      rw [turnbackY, turnbackY]
      norm_num [Canon.Skein.turnWidth_of_le, Canon.Skein.turnWidth_of_ge])
    (fun s hs h => by
      obtain ⟨e1, e2⟩ := turnback_eq_cap hs h
      exact ⟨e1, e2, by simp only [e2]⟩) hfill
  refine ⟨γ₁.scale two_pos, ⟨?_, ?_⟩,
    (γ.isIsotopic_scale _).trans _ _ _ (i₁.trans _ _ _ (γ₁.isIsotopic_scale _))⟩
  · rw [γ₁.support_scale, h₁.support_eq, hO, frame_image_coordSet hf (hicc isUShape_capCurve)
      abs_capY_le, ← image_union, image_image]
    simp only [scalePoint_scalePoint (show (2 : ℝ) * (1 / 2) = 1 by norm_num), image_id']
    exact hset capTurnModel_inter_halfBox fun s hs => (hends s hs).2
  · rw [γ₁.statedEnds_scale, h₁.statedEnds_eq, hOE, hedge isUShape_capCurve]
    simp [Canon.Skein.columnEnds]

/-! ### The exchange of states -/

/-- **Boundary relations of framed curves are exchanges of states.** -/
theorem exists_isStateExchange_of_isBoundaryTriple [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)
    {α α' β : Canon.Skein.StatedTangle F} (h : Canon.Skein.IsBoundaryTriple o.toOther α α' β) :
    ∃ T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ ∧
      tangleClassEquiv o (Quot.mk _ T₁) = TangleClass.mk α ∧
      tangleClassEquiv o (Quot.mk _ T₂) = TangleClass.mk α' ∧
      tangleClassEquiv o (Quot.mk _ T₃) = TangleClass.mk β := by
  obtain ⟨ψ, c, r, K, E, hψ, hK, hg, hα, hα', hβ⟩ := h
  obtain ⟨β', hβ', hi⟩ := exists_isIsotopic_capTurn hψ hK hg hβ
  obtain ⟨T, hT, e⟩ := exists_isStateExchange_of_agreesInColumn hψ hK hg (μ := -1) (ν := 1)
    (γ := ![α, α', β']) fun j => by
      fin_cases j
      exacts [hα, hα', hβ']
  exact ⟨T 0, T 1, T 2, hT, e 0, e 1, (e 2).trans (Quotient.sound hi.symm)⟩

end Links5
