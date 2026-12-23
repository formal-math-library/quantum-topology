/-
The joined propagator on the blown-up pairs off the seam and on the parts of the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Transport
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GraphBalance
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPoints

/-!
# The joined propagator on the region off the seam

Over the pairs of points off the seam the joined propagator is smooth on the blown-up pairs, as the
propagators of the pieces are, and it vanishes on the parts of the boundary of the glued manifold:
between the pieces one of the two propagators joined at each seam point does.

## Main results

* `QuantisationTheory.BVBFV.IsJoinedForms.isSmoothOnTwoPointsIn_eta`: smoothness.
* `QuantisationTheory.BVBFV.IsJoinedForms.vanishesOnParts_eta`: vanishing on the parts.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A boundary point of the glued manifold is one of a piece, off the seam. -/
theorem exists_outer_eq (z : P.N) :
    (∃ a, G.outer z = Sum.inl a ∧ P₁.incl a ∉ range (seamPointFst G) ∧
        P.incl z = G.fold (Sum.inl (P₁.incl a)) ∧ (z ∈ P.aPart ↔ a ∈ P₁.aPart)) ∨
      ∃ a, G.outer z = Sum.inr a ∧ P₂.incl a ∉ range (seamPointSnd G) ∧
        P.incl z = G.fold (Sum.inr (P₂.incl a)) ∧ (z ∈ P.aPart ↔ a ∈ P₂.aPart) := by
  obtain ⟨-, -, hrange, hincl, hA⟩ := G.outer_spec
  rcases hrange.subset (mem_range_self z) with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · exact Or.inl ⟨a, he.symm, fun ⟨s, hs⟩ => ha ⟨s, injective_incl P₁ hs⟩,
      (hincl z).trans (by rw [← he]; rfl), by rw [hA, mem_preimage, ← he]; simp⟩
  · exact Or.inr ⟨a, he.symm, fun ⟨s, hs⟩ => ha ⟨s, injective_incl P₂ hs⟩,
      (hincl z).trans (by rw [← he]; rfl), by rw [hA, mem_preimage, ← he]; simp⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)

/-- The propagator between the pieces vanishes with the first point on the first part of the
boundary. -/
theorem seamFibre_crossEdges_fst_eq_zero {a : P₂.N} (ha : a ∈ P₂.aPart)
    (hx : P₂.incl a ∉ range (seamPointSnd G)) {y : P₁.M} (hy : y ∉ range (seamPointFst G)) :
    (seamFibre G.seamOrientation n (crossEdges G c₁ c₂ (P₂.incl a) y)).compContinuousLinearMap
      ((show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a).prodMap
          (ContinuousLinearMap.id ℝ (PointVector n))) = 0 := by
  rw [← seamFibre_crossEdges_comp G c₁ c₂ hx hy]
  refine seamFibre_eq_zero_of_mem (Gl := G) fun s => ⟨n, List.mem_map.2
    ⟨_, List.mem_cons_self, congrArg (fun f => (⟨n, f⟩ : HomForm _))
      (ContinuousAlternatingMap.ext fun v => ?_)⟩⟩
  exact gf₂.isPropagator.2.1 a ha _ (fun h => hx ⟨s, h.symm⟩) (fun i => (v i).1.1)
    fun i => seamTangentSnd G s (v i).2

/-- The propagator between the pieces vanishes with the second point on the second part of the
boundary. -/
theorem seamFibre_crossEdges_snd_eq_zero {a : P₁.N} (ha : a ∈ P₁.bPart)
    (hy : P₁.incl a ∉ range (seamPointFst G)) {x : P₂.M} (hx : x ∉ range (seamPointSnd G)) :
    (seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x (P₁.incl a))).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap
        (show SeamVector n →L[ℝ] PointVector n from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl a)) = 0 := by
  rw [← seamFibre_crossEdges_comp G c₁ c₂ hx hy]
  refine seamFibre_eq_zero_of_mem (Gl := G) fun s => ⟨n, List.mem_map.2
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, congrArg (fun f => (⟨n, f⟩ : HomForm _))
      (ContinuousAlternatingMap.ext fun v => ?_)⟩⟩
  exact gf₁.isPropagator.2.2.1 a ha _ (fun h => hy ⟨s, h⟩) (fun i => (v i).1.2)
    fun i => seamTangentFst G s (v i).2

variable {G c₁ c₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
include hJ

/-- **The joined propagator is smooth on the blown-up pairs off the seam.** -/
theorem IsJoinedForms.isSmoothOnTwoPointsIn_eta :
    IsSmoothOnTwoPointsIn P ((range G.seam)ᶜ ×ˢ (range G.seam)ᶜ) eta := by
  have ho₁ := (isClosed_range_seamPointFst G).isOpen_compl
  have ho₂ := (isClosed_range_seamPointSnd G).isOpen_compl
  have hl₁ : ∀ y ∈ (range (seamPointFst G))ᶜ, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
      (G.fold ∘ Sum.inl) y := fun _ hy => isLocalDiffeomorphAt_fold_inl G hy
  have hl₂ : ∀ y ∈ (range (seamPointSnd G))ᶜ, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
      (G.fold ∘ Sum.inr) y := fun _ hy => isLocalDiffeomorphAt_fold_inr G hy
  have hI₁ := isOpen_image_of_isLocalDiffeomorphAt ho₁ hl₁
  have hI₂ := isOpen_image_of_isLocalDiffeomorphAt ho₂ hl₂
  refine isSmoothOnTwoPointsIn_of_local
    ((isClosed_range_joinedSeam G).isOpen_compl.prod (isClosed_range_joinedSeam G).isOpen_compl) ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  rcases exists_fold_eq_of_notMem_seam G ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases exists_fold_eq_of_notMem_seam G hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · refine ⟨_, hI₁.prod hI₁, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩,
      Union.isSmoothOnTwoPointsIn_image ho₁ hl₁ ?_⟩
    exact ((isSmoothOnTwoPointsIn_univ_iff.2 gf₁.isPropagator.1).mono (subset_univ _)).congr
      (ho₁.prod ho₁) fun p hp _ => hJ.pullback_eta_fst hp.1 hp.2
  · refine ⟨_, hI₁.prod hI₂, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩,
      isSmoothOnTwoPointsIn_of_isSmoothFormOn (hJ.isSmoothFormOn_eta.mono ?_)⟩
    rintro ⟨_, _⟩ ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩
    exact ⟨⟨inl_notMem_preimage_seam G hx', inr_notMem_preimage_seam G hy'⟩, fun h =>
      Sum.inl_ne_inr (injOn_fold_offSeam G (inl_notMem_preimage_seam G hx')
        (inr_notMem_preimage_seam G hy') h)⟩
  · refine ⟨_, hI₂.prod hI₁, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩,
      isSmoothOnTwoPointsIn_of_isSmoothFormOn (hJ.isSmoothFormOn_eta.mono ?_)⟩
    rintro ⟨_, _⟩ ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩
    exact ⟨⟨inr_notMem_preimage_seam G hx', inl_notMem_preimage_seam G hy'⟩, fun h =>
      Sum.inr_ne_inl (injOn_fold_offSeam G (inr_notMem_preimage_seam G hx')
        (inl_notMem_preimage_seam G hy') h)⟩
  · refine ⟨_, hI₂.prod hI₂, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩,
      Union.isSmoothOnTwoPointsIn_image ho₂ hl₂ ?_⟩
    exact ((isSmoothOnTwoPointsIn_univ_iff.2 gf₂.isPropagator.1).mono (subset_univ _)).congr
      (ho₂.prod ho₂) fun p hp _ => hJ.pullback_eta_snd hp.1 hp.2

/-- The joined propagator with the first point on the first part of the boundary. -/
theorem IsJoinedForms.eta_incl_fst_eq_zero {z : P.N} (hz : z ∈ P.aPart) {y : P.M}
    (hy : y ∉ range G.seam) (hne : P.incl z ≠ y) (u : Fin n → SeamVector n)
    (w : Fin n → PointVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from eta (P.incl z, y))
      (fun i => ((show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) (u i), w i)) = 0 := by
  rcases exists_fold_eq_of_notMem_seam G hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rcases exists_outer_eq G z with ⟨a, he, ha, hincl, hA⟩ | ⟨a, he, ha, hincl, hA⟩
  all_goals
    first | rw [mfderiv_incl_of_outer_inl G he] | rw [mfderiv_incl_of_outer_inr G he]
    rw [hincl] at hne ⊢
  · choose w' hw using fun i => (bijective_foldTangentFst G b).2 (w i)
    rw [← funext hw]
    refine (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl a (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i)),
        w' i))) (hJ.eta_fst _ b ha hb)).trans ?_
    exact gf₁.isPropagator.2.1 a (hA.1 hz) b (fun h => hne (by rw [h])) _ w'
  · choose w' hw using fun i => (bijective_foldTangentFst G b).2 (w i)
    rw [← funext hw]
    exact (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i)),
        w' i))) (hJ.eta_cross _ b ha hb)).trans
      (congrArg (fun f : (SeamVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
        f (fun i => (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i), w' i)))
        (seamFibre_crossEdges_fst_eq_zero G c₁ c₂ (hA.1 hz) ha hb))
  · exact congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => f _)
      (hJ.eta_opposite _ b ha hb)
  · choose w' hw using fun i => (bijective_foldTangentSnd G b).2 (w i)
    rw [← funext hw]
    refine (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i)),
        w' i))) (hJ.eta_snd _ b ha hb)).trans ?_
    exact gf₂.isPropagator.2.1 a (hA.1 hz) b (fun h => hne (by rw [h])) _ w'

/-- The joined propagator with the second point on the second part of the boundary. -/
theorem IsJoinedForms.eta_incl_snd_eq_zero {z : P.N} (hz : z ∈ P.bPart) {x : P.M}
    (hx : x ∉ range G.seam) (hne : x ≠ P.incl z) (u : Fin n → SeamVector n)
    (w : Fin n → PointVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from eta (x, P.incl z))
      (fun i => (w i, (show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) (u i))) = 0 := by
  rcases exists_fold_eq_of_notMem_seam G hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rcases exists_outer_eq G z with ⟨a, he, ha, hincl, hA⟩ | ⟨a, he, ha, hincl, hA⟩
  all_goals
    first | rw [mfderiv_incl_of_outer_inl G he] | rw [mfderiv_incl_of_outer_inr G he]
    rw [hincl] at hne ⊢
  · choose w' hw using fun i => (bijective_foldTangentFst G b).2 (w i)
    rw [← funext hw]
    refine (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (w' i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl a
        (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))))) (hJ.eta_fst b _ hb ha)).trans ?_
    exact gf₁.isPropagator.2.2.1 a (fun h => hz (hA.2 h)) b (fun h => hne (by rw [h])) _ w'
  · exact congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => f _)
      (hJ.eta_opposite b _ hb ha)
  · choose w' hw using fun i => (bijective_foldTangentSnd G b).2 (w i)
    rw [← funext hw]
    exact (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (w' i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl a
        (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))))) (hJ.eta_cross b _ hb ha)).trans
      (congrArg (fun f : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ =>
        f (fun i => (w' i, mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))))
        (seamFibre_crossEdges_snd_eq_zero G c₁ c₂ (fun h => hz (hA.2 h)) ha hb))
  · choose w' hw using fun i => (bijective_foldTangentSnd G b).2 (w i)
    rw [← funext hw]
    refine (congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
      f (fun i => (w' i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a
        (mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))))) (hJ.eta_snd b _ hb ha)).trans ?_
    exact gf₂.isPropagator.2.2.1 a (fun h => hz (hA.2 h)) b (fun h => hne (by rw [h])) _ w'

/-- **The joined propagator vanishes on the parts of the boundary**, off the seam. -/
theorem IsJoinedForms.vanishesOnParts_eta :
    VanishesOnParts P ((range G.seam)ᶜ ×ˢ (range G.seam)ᶜ) eta := by
  refine ⟨fun z hz y hne hO => ContinuousAlternatingMap.ext fun v => ?_,
    fun z hz x hne hO => ContinuousAlternatingMap.ext fun v => ?_⟩
  · refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_prodMap (p := (z, y)) (P.smooth_incl.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact hJ.eta_incl_fst_eq_zero hz hO.2 hne (fun i => (v i).1) fun i => (v i).2
  · refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_prodMap (p := (x, z)) mdifferentiableAt_id
      (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
    exact hJ.eta_incl_snd_eq_zero hz hO.1 hne (fun i => (v i).2) fun i => (v i).1

end QuantisationTheory.BVBFV
