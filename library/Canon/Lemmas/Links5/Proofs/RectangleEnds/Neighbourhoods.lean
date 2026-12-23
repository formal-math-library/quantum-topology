/-
The neighbourhoods of broken rectangles and the ends of a space of rectangles.
-/
import Canon.Lemmas.Links5.Proofs.RectangleEnds.EndCurve
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Limits

/-!
# Neighbourhoods of broken rectangles

Each broken rectangle has shrinking open neighbourhoods, away from all rectangles, that are the
neighbourhoods for the published limits.  So in a one-dimensional space of rectangles they form an
end, in the sense of the proofs, exactly when the limits are the sequences that run out along one
half line.

## Main definitions

* `Links5.IsNhdFamily`: the neighbourhoods of the sequences that converge to a broken rectangle.

## Main results

* `Links5.IsNhdFamily.isGluedEnd_iff`: the ends.
* `Links5.isNhdFamily_vertex`, `Links5.isNhdFamily_last`, `Links5.isNhdFamily_tall`,
  `Links5.isNhdFamily_flat`: the neighbourhoods of the broken rectangles.
-/

open Set Filter Metric Topology FloerAnalysis
open FloerAnalysis.GLUB (stripPointIn)
open FloerAnalysis.StripPath (topPoint bottomPoint)

noncomputable section

namespace Links5

variable {X : Type*} [MetricSpace X]

/-- The sets `N ε` are open neighbourhoods, away from all rectangles, for the sequences `L` of
rectangles. -/
structure IsNhdFamily (L : Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)))
    (N : ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, X))) : Prop where
  /-- The sequences are those that are finally in each set. -/
  mem_iff : ∀ p, (∀ n, 0 < (p n).1) → (p ∈ L ↔ ∀ ε > 0, ∀ᶠ n in atTop, p n ∈ N ε)
  /-- The sets are open among the rectangles. -/
  isOpen : ∀ A : Set (ℝ × C(closedBall (0 : ℂ) 1, X)), (∀ a ∈ A, 0 < a.1) →
    ∀ ε, IsOpen {a : A | a.1 ∈ N ε}
  /-- The sets shrink. -/
  mono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε'
  /-- The sets stay away from each rectangle. -/
  no_limit : ∀ a, 0 < a.1 → ∃ ε > 0, ∀ᶠ u in 𝓝 a, u ∉ N ε

variable {L : Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, X))}
  {N : ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, X))}

/-- **The two descriptions of an end of a space of rectangles.** -/
theorem IsNhdFamily.isGluedEnd_iff (h : IsNhdFamily L N)
    {A : Set (ℝ × C(closedBall (0 : ℂ) 1, X))} (hA : ∀ a ∈ A, 0 < a.1)
    (hM : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source) :
    IsGluedEnd (fun ε => {a : A | a.1 ∈ N ε}) ↔ ∃ γ : ℝ → A, IsOpenEmbedding γ ∧
      ∀ p : ℕ → A, (fun n => (p n).1) ∈ L ↔
        ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ᶠ n in atTop, p n = γ (t n) :=
  (Links5.isGluedEnd_iff hM (h.isOpen A hA) (fun hε hle _ ha => h.mono hε hle ha) fun a =>
    (h.no_limit a.1 (hA _ a.2)).imp fun _ hε =>
      ⟨hε.1, continuous_subtype_val.continuousAt.eventually hε.2⟩).trans <|
    exists_congr fun _ => and_congr_right fun _ => forall_congr' fun p =>
      iff_congr (h.mem_iff (fun n => (p n).1) fun n => hA _ (p n).2).symm Iff.rfl

/-! ### A disc at a vertex -/

/-- No rectangle is a limit of rectangles with a disc at a vertex. -/
theorem exists_eventually_notMem_vertexEndSet (m : Fin 4) (h₀ : ℝ)
    (U : C(closedBall (0 : ℂ) 1, X)) {D : C(closedBall (0 : ℂ) 1, X)} (hD : ∃ z z', D z ≠ D z')
    {a : ℝ × C(closedBall (0 : ℂ) 1, X)} (ha : 0 < a.1) :
    ∃ ε > 0, ∀ᶠ u in 𝓝 a, u ∉ vertexEndSet Prod.snd Prod.fst m h₀ U D ε := by
  obtain ⟨s, t, hst⟩ := GLUB.exists_stripCurve_ne (e := id) Function.injective_id hD
    (a.2 (rectangleVertex a.1 m))
  have hδ := div_pos (dist_pos.2 hst) three_pos
  set δ := dist (D (stripPointIn s t)) (a.2 (rectangleVertex a.1 m)) / 3
  obtain ⟨R, hR⟩ := (hasLimits_rectangleReading a.2 m ha).atTop δ hδ
  have hc : ContinuousAt
      (fun u : ℝ × C(closedBall (0 : ℂ) 1, X) => u.2.comp (vertexTurn m u.1)) a :=
    continuousAt_snd.compCM (((continuousOn_vertexTurn m).continuousAt (Ioi_mem_nhds ha)).comp
      continuousAt_fst)
  refine ⟨min δ (|R| + 2 * |t| + 1)⁻¹, by positivity, ?_⟩
  filter_upwards [hc.eventually (ball_mem_nhds _ hδ)] with u hu hmem
  obtain ⟨b, δ', hδ', hb, hd⟩ := hmem.2
  have hb' : |R| + 2 * |t| + 1 < b :=
    ((inv_inv _).symm.trans_le (inv_anti₀ (by positivity) (min_le_right _ _))).trans_lt hb
  have ht := neg_abs_le t
  have h1 := hd s (b + t)
  rw [GLUB.splice_add_right _ _ (show -((b - 0) / 2) < t by linarith [abs_nonneg R])] at h1
  have h2 := (ContinuousMap.dist_apply_le_dist (f := u.2.comp (vertexTurn m u.1))
    (g := a.2.comp (vertexTurn m a.1)) (stripPointIn s (b + t))).trans_lt hu
  have h3 := hR s (b + t) (by linarith [le_abs_self R, abs_nonneg t])
  have h4 := dist_triangle4 (D (stripPointIn s t)) (u.2 (rectangleReading m u.1 s (b + t)))
    (a.2 (rectangleReading m a.1 s (b + t))) (a.2 (rectangleVertex a.1 m))
  rw [dist_comm] at h1
  have h5 : dist (D (stripPointIn s t)) (a.2 (rectangleVertex a.1 m)) = 3 * δ := by
    simp only [δ]; ring
  have h6 := min_le_left δ (|R| + 2 * |t| + 1)⁻¹
  change dist (u.2 (rectangleReading m u.1 s (b + t))) (a.2 (rectangleReading m a.1 s (b + t))) < δ
    at h2
  linarith

/-- The neighbourhoods of a rectangle with a disc at a vertex. -/
theorem isNhdFamily_of_vertex {m : Fin 4} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}
    {D : C(closedBall (0 : ℂ) 1, X)} (hD : ∃ z z', D z ≠ D z')
    (hL : ∀ p, p ∈ L ↔ ∀ ε > 0, ∀ᶠ n in atTop,
      p n ∈ vertexEndSet Prod.snd Prod.fst m q.1 q.2 D ε) :
    IsNhdFamily L (vertexEndSet Prod.snd Prod.fst m q.1 q.2 D) where
  mem_iff p _ := hL p
  isOpen A hA ε := by
    have hc : Continuous fun a : A => a.1.1 := continuous_fst.comp continuous_subtype_val
    exact (isOpen_lt (hc.sub continuous_const).abs continuous_const).inter
      (isOpen_isNearVertex ((continuous_snd.comp continuous_subtype_val).compCM
        ((continuousOn_vertexTurn m).comp_continuous hc fun a => hA _ a.2))
        (fun s t => stripPointIn s t) _ _ ε)
  mono hε hle a ha := ⟨ha.1.trans_le hle, ha.2.mono hε hle⟩
  no_limit a ha := exists_eventually_notMem_vertexEndSet m q.1 q.2 hD ha

variable {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {f g v : C(closedBall (0 : ℂ) 1, X)}

/-- **The neighbourhoods of a disc at one of the first three vertices.** -/
theorem isNhdFamily_vertex (hq : 0 < q.1) (m : Fin 3) (hv : ∃ z z', v z ≠ v z')
    (hnode : v topPoint = q.2 (rectangleVertex q.1 m.castSucc)) :
    IsNhdFamily {p | Published5.BreaksAtVertex v q p m.castSucc m.succ}
      (vertexEndSet Prod.snd Prod.fst m.castSucc q.1 q.2 (Duality.halfTurn v)) := by
  obtain ⟨z, z', hz⟩ := hv
  have e : ∀ z, Duality.halfTurn v (Duality.negDisk z) = v z := fun z =>
    congrArg v (Subtype.ext (neg_neg (z : ℂ)))
  exact isNhdFamily_of_vertex ⟨Duality.negDisk z, Duality.negDisk z', by rwa [e, e]⟩ fun p =>
    breaksAtVertex_iff hq m hnode

/-- **The neighbourhoods of a disc at the last vertex.** -/
theorem isNhdFamily_last (hv : ∃ z z', v z ≠ v z') (hnode : q.2 topPoint = v bottomPoint) :
    IsNhdFamily {p | Published5.BreaksAtVertex v q p 0 3}
      (vertexEndSet Prod.snd Prod.fst 3 q.1 q.2 v) :=
  isNhdFamily_of_vertex hv fun _ => breaksAtVertex_last_iff hnode

/-! ### Two triangles -/

/-- **The neighbourhoods of two triangles in tall rectangles.** -/
theorem isNhdFamily_tall (hfg : f topPoint = g bottomPoint) :
    IsNhdFamily {p | Published5.BreaksTall f g p} (neckEndSet Prod.snd Prod.fst f g) where
  mem_iff p _ := breaksTall_iff hfg
  isOpen A _ ε := isOpen_isNearSplit (continuous_snd.comp continuous_subtype_val)
    (continuous_fst.comp continuous_subtype_val) (fun s t => stripPointIn s t) _ _ ε
  mono hε hle _ ha := IsNearSplit.mono ha hε hle
  no_limit a _ := by
    obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_neckEndSet (ev := Prod.snd)
      (ℓ := (Prod.fst : ℝ × C(closedBall (0 : ℂ) 1, X) → ℝ)) (U₁ := f) (U₂ := g) (a.1 + 1)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [continuousAt_fst.eventually_lt_const (lt_add_one a.1)] with u hu hmem
    exact (h u hmem).not_gt hu

/-- **The neighbourhoods of two triangles in flat rectangles.** -/
theorem isNhdFamily_flat (hfg : f topPoint = g (heightPoint 0)) :
    IsNhdFamily {p | Published5.BreaksFlat f g p}
      (lowerNeckEndSet Prod.snd Prod.fst f (turnedUpperTriangle g)) where
  mem_iff p hp := breaksFlat_iff hp hfg
  isOpen A hA ε := by
    have hc : Continuous fun a : A => dualHeight a.1.1 :=
      contDiffOn_dualHeight.continuousOn.comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun a => hA _ a.2
    exact isOpen_isNearSplit ((continuous_snd.comp continuous_subtype_val).compCM
      (continuous_turnMap.comp hc)) hc (fun s t => stripPointIn s t) _ _ ε
  mono hε hle _ ha := IsNearSplit.mono ha hε hle
  no_limit a ha := by
    obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_neckEndSet
      (ev := fun u : ℝ × C(closedBall (0 : ℂ) 1, X) => u.2.comp (turnMap (dualHeight u.1)))
      (ℓ := fun u => dualHeight u.1) (U₁ := f) (U₂ := turnedUpperTriangle g) (dualHeight a.1 + 1)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [((contDiffOn_dualHeight.continuousOn.continuousAt (Ioi_mem_nhds ha)).comp
      continuousAt_fst).eventually_lt_const (lt_add_one (dualHeight a.1))] with u hu hmem
    exact (h u hmem).not_gt hu

end Links5

end
