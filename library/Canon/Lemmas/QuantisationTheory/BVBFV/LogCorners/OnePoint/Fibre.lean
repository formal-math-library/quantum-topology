/-
The fibre of forgetting the last point in a pair of tree charts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Coords
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Pair

/-!
# Parametrizing the last point in tree charts

In compatible charts with and without the last point the fibre over a configuration is
parametrized by coordinates of the last point.  Pulled back, a form given on the compactified
configurations becomes its pull-back to the coordinates, contracted with their frame and carried
by the derivative of the coordinates of the other points.

## Main definitions

* `QuantisationTheory.BVBFV.blowupForm`: a monomial times a pull-back from the blow-up space.
* `QuantisationTheory.BVBFV.ForgetPair`: compatible charts.
* `QuantisationTheory.BVBFV.ForgetPair.fillPoint`: the last point with given coordinates.

## Main results

* `QuantisationTheory.BVBFV.ForgetPair.fillPoint_spec`
* `QuantisationTheory.BVBFV.ForgetPair.exists_fill_eq`
* `QuantisationTheory.BVBFV.ForgetPair.lastSlot_fill`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- A monomial in the logarithms of the scales times the pull-back of a form on the blow-up
space. -/
def blowupForm (ε : N → EuclideanSpace ℝ (Fin D)) (p : Finset (Fin m) → ℕ)
    (Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ) (y : Fin m → N) :
    (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ :=
  logarithmicMonomial (ε ∘ y) p •
    (Θ (blowupMap (ε ∘ y))).compContinuousLinearMap (blowupTangent ε y)

/-- The derivative at one of the points. -/
theorem embeddingTangent_apply_of_eq {y : Fin m → N} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {i : Fin m} {x : N} {u : EuclideanSpace ℝ (Fin n)} (hy : y i = x) (hv : v i = u) :
    embeddingTangent ε y v i = (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x) u := by
  subst hy hv
  rfl

theorem blowupForm_apply (p : Finset (Fin m) → ℕ)
    (Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ) (y : Fin m → N)
    (w : Fin r → Fin m → EuclideanSpace ℝ (Fin n)) :
    blowupForm ε p Θ y w = logarithmicMonomial (ε ∘ y) p * blowupPullback ε Θ y w :=
  rfl

/-- Charts of configurations with and without the last point whose trees and centres are
compatible. -/
structure ForgetPair (ε : N → EuclideanSpace ℝ (Fin D)) (m : ℕ) where
  /-- The chart with the point. -/
  upper : TreeChart (n := n) ε (m + 1)
  /-- The chart without the point. -/
  lower : TreeChart (n := n) ε m
  /-- The tree can forget the point. -/
  isForgettable : upper.tree.IsForgettable
  /-- The tree without the point. -/
  tree_eq : lower.tree = upper.tree.forget isForgettable
  /-- The centres without the point. -/
  centre_eq : lower.centre = upper.centre ∘ Fin.castSucc

namespace ForgetPair

variable (P : ForgetPair (n := n) ε m)
  {par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
    Fin (m + 1) → EuclideanSpace ℝ (Fin n)}

/-- The last point with given coordinates. -/
def fillPoint
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (Q : Fin m → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) : N :=
  (extChartAt (𝓡 n) (P.upper.centre (Fin.last m))).symm
    (P.upper.tree.position (par (Q, a)) (Fin.last m))

variable {y : Fin m → N} {a : EuclideanSpace ℝ (Fin n)}

/-- **The configuration with given coordinates of the last point.** -/
theorem fillPoint_spec (hpar : P.upper.tree.IsFill P.isForgettable par)
    (hy : Injective y) (hz : blowupMap (ε ∘ y) ∈ P.lower.domain)
    (ha : par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.tree.posCoords)
    (hac : par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.coords) :
    P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a ∉ range y ∧
      Injective (Fin.snoc y (P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a) :
        Fin (m + 1) → N) ∧
      P.upper.immersed (par (P.lower.toCoords (blowupMap (ε ∘ y)), a)) =
        ε ∘ Fin.snoc y (P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a) ∧
      P.upper.blowup (par (P.lower.toCoords (blowupMap (ε ∘ y)), a)) =
        blowupMap (ε ∘ Fin.snoc y (P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a)) := by
  obtain ⟨-, -, -, him, -⟩ := P.lower.toCoords_spec hy hz
  set Q := P.lower.toCoords (blowupMap (ε ∘ y))
  set q := par (Q, a)
  set x := P.fillPoint par Q a
  have himm : P.upper.immersed q = ε ∘ Fin.snoc y x := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [comp_apply, Fin.snoc_last]
      rfl
    | cast i =>
      simp only [comp_apply, Fin.snoc_castSucc]
      refine Eq.trans ?_ (congrFun him i)
      show chartImmersion ε (P.upper.centre i.castSucc) (P.upper.tree.position q i.castSucc) = _
      rw [← P.upper.tree.position_forgetCoords P.isForgettable q i, hpar.forget_eq _ ha]
      simp only [TreeChart.immersed, P.centre_eq, P.tree_eq, comp_apply]
  have hinj : Injective (ε ∘ Fin.snoc y x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)) :=
    himm ▸ (P.upper.blowup_eq q hac ha).1
  have hinj' : Injective (Fin.snoc y x : Fin (m + 1) → N) := hinj.of_comp
  exact ⟨(Fin.snoc_injective_iff.1 hinj').2, hinj', himm,
    (P.upper.blowup_eq q hac ha).2.trans (congrArg blowupMap himm)⟩

/-- **Every point whose configuration lies in the charts is such a point.** -/
theorem exists_fill_eq (hpar : P.upper.tree.IsFill P.isForgettable par) (hy : Injective y)
    {x : N} (hx : x ∉ range y)
    (hz' : blowupMap (ε ∘ Fin.snoc y x) ∈ P.upper.domain)
    (hz : blowupMap (ε ∘ y) ∈ P.lower.domain) :
    ∃ a, par (P.lower.toCoords (blowupMap (ε ∘ y)), a) =
        P.upper.toCoords (blowupMap (ε ∘ Fin.snoc y x)) ∧
      P.fillPoint par (P.lower.toCoords (blowupMap (ε ∘ y))) a = x := by
  have hy' : Injective (Fin.snoc y x : Fin (m + 1) → N) := Fin.snoc_injective_iff.2 ⟨hy, hx⟩
  obtain ⟨-, hpos', hpt', -, -⟩ := P.upper.toCoords_spec hy' hz'
  obtain ⟨-, hpos, hpt, -, -⟩ := P.lower.toCoords_spec hy hz
  set q := P.upper.toCoords (blowupMap (ε ∘ Fin.snoc y x))
  set Q := P.lower.toCoords (blowupMap (ε ∘ y))
  have hpq := ClusterTree.forgetCoords_mem_posCoords (hT := P.isForgettable) hpos'
  rw [P.tree_eq] at hpos hpt
  have hQ : P.upper.tree.forgetCoords P.isForgettable q = Q := by
    have h1 := (P.upper.tree.forget P.isForgettable).coordinates_position fun S => (hpq S).ne'
    have h2 := (P.upper.tree.forget P.isForgettable).coordinates_position fun S => (hpos S).ne'
    rw [← h1, ← h2]
    refine congrArg _ (funext fun i => ?_)
    rw [P.upper.tree.position_forgetCoords, (hpt' i.castSucc).2, (hpt i).2, P.centre_eq]
    simp
  refine ⟨q (Fin.last m), ?_, ?_⟩
  · rw [← hQ]
    exact hpar.eq_self q hpos'
  · rw [fillPoint, ← hQ, hpar.eq_self q hpos', (hpt' (Fin.last m)).2,
      (extChartAt (𝓡 n) _).left_inv (hpt' (Fin.last m)).1, Fin.snoc_last]

variable [IsManifold (𝓡 n) ∞ N]

/-- **The pull-back to the coordinates of the last point.** The derivative of the last point, and
the contraction of a pulled-back form with the image of the frame. -/
theorem lastSlot_fill (hpar : P.upper.tree.IsFill P.isForgettable par)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (hy : Injective y) (hz : blowupMap (ε ∘ y) ∈ P.lower.domain)
    (ha : par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.tree.posCoords)
    (hac : par (P.lower.toCoords (blowupMap (ε ∘ y)), a) ∈ P.upper.coords)
    (A : BlowupSpace D (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ) :
    let Q := P.lower.toCoords (blowupMap (ε ∘ y))
    let x := P.fillPoint par Q a
    let L := P.upper.tree.lastDeriv par (Q, a)
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      tangentCoordChange (𝓡 n) (P.upper.centre (Fin.last m)) x x
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (P.fillPoint par Q) a ∧
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (P.fillPoint par Q) a :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = T.comp L ∧
      lastSlot (((A.compContinuousLinearMap
          (blowupTangent ε (Fin.snoc y x))).compContinuousLinearMap
          (appendLast m (EuclideanSpace ℝ (Fin n)))).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ _).prodMap (T.comp L))) =
        (lastSlot (A.compContinuousLinearMap
          ((fderiv ℝ P.upper.blowup (par (Q, a))).comp
            (fderiv ℝ par (Q, a))))).compContinuousLinearMap
            ((fderiv ℝ P.lower.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) := by
  intro Q x L T
  obtain ⟨-, hinj, himm, -⟩ := P.fillPoint_spec hpar hy hz ha hac
  obtain ⟨hQc, -, -, -, -⟩ := P.lower.toCoords_spec hy hz
  set q := par (Q, a)
  set c := P.upper.centre (Fin.last m)
  set U := par ⁻¹' P.upper.tree.posCoords
  have hdpar : DifferentiableAt ℝ par (Q, a) :=
    ((hpar.contDiffOn _ ha).contDiffAt (hpar.isOpen_preimage.mem_nhds ha)).differentiableAt
      (by simp)
  set v := fun z : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
    P.upper.tree.position (par z) (Fin.last m)
  have hv : HasFDerivAt v (fderiv ℝ v (Q, a)) (Q, a) :=
    (((contDiff_pi.1 P.upper.tree.contDiff_position (Fin.last m)).differentiable (by simp) q).comp
      (Q, a) hdpar).hasFDerivAt
  have hmem : v (Q, a) ∈ (extChartAt (𝓡 n) c).target := P.upper.position_mem q hac (Fin.last m)
  have hx : x ∈ (extChartAt (𝓡 n) c).source := (extChartAt (𝓡 n) c).map_target hmem
  have hvx : extChartAt (𝓡 n) c x = v (Q, a) := (extChartAt (𝓡 n) c).right_inv hmem
  have hva : HasFDerivAt (fun a' => v (Q, a')) L a := hv.comp a (hasFDerivAt_prodMk_right Q a)
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (extChartAt (𝓡 n) c).symm (v (Q, a)) :=
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hmem)).mdifferentiableAt (n := ∞) (by simp)
  refine ⟨hsymm.comp a hva.differentiableAt.mdifferentiableAt, ?_, ?_⟩
  · rw [show P.fillPoint par Q = (extChartAt (𝓡 n) c).symm ∘ fun a' => v (Q, a') from rfl,
      mfderiv_comp a hsymm hva.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hva.fderiv]
    refine congrArg (fun t : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => t.comp L) ?_
    show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) c).symm (v (Q, a)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = _
    rw [← hvx, ← mfderivWithin_univ, ← (𝓡 n).range_eq_univ]
    exact Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
      (extChartAt_source (𝓡 n) c ▸ hx)
  set Lw := (fderiv ℝ P.lower.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent (n := n) ε y)
  set S : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((fderiv ℝ v (Q, a)).comp (ContinuousLinearMap.inl ℝ _ _)).comp Lw
  set sh := (ContinuousLinearMap.fst ℝ (Fin m → EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).prod (ContinuousLinearMap.snd ℝ _ _ +
      S.comp (ContinuousLinearMap.fst ℝ _ _))
  set idL := (ContinuousLinearMap.id ℝ (Fin m → EuclideanSpace ℝ (Fin n))).prodMap L
  set M := (blowupTangent (n := n) ε (Fin.snoc y x)).comp
    ((appendLast m (EuclideanSpace ℝ (Fin n))).comp
    ((ContinuousLinearMap.id ℝ (Fin m → EuclideanSpace ℝ (Fin n))).prodMap T))
  -- the derivative of the immersed configuration
  have hUc : ∀ᶠ z in 𝓝 (Q, a), z ∈ U ∧ par z ∈ P.upper.coords :=
    Filter.Eventually.and (hpar.isOpen_preimage.mem_nhds ha)
      (hdpar.continuousAt.preimage_mem_nhds (P.upper.isOpen_coords.mem_nhds hac))
  have hdimm : DifferentiableAt ℝ P.upper.immersed q :=
    ((P.upper.contDiffOn_immersed h₁).contDiffAt
      (P.upper.isOpen_coords.mem_nhds hac)).differentiableAt (by simp)
  have hX : HasFDerivAt (fun z => P.upper.immersed (par z))
      ((fderiv ℝ P.upper.immersed q).comp (fderiv ℝ par (Q, a))) (Q, a) :=
    hdimm.hasFDerivAt.comp (Q, a) hdpar.hasFDerivAt
  have htan : ((fderiv ℝ P.upper.immersed q).comp (fderiv ℝ par (Q, a))).comp
      (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
      (embeddingTangent (n := n) ε (Fin.snoc y x)).comp
        ((appendLast m (EuclideanSpace ℝ (Fin n))).comp
        (((ContinuousLinearMap.id ℝ (Fin m → EuclideanSpace ℝ (Fin n))).prodMap T).comp
          (sh.comp idL))) := by
    refine ContinuousLinearMap.ext fun w => funext fun i => ?_
    have hi := hasFDerivAt_pi'.1 hX i
    simp only [ContinuousLinearMap.comp_apply, appendLast_apply]
    induction i using Fin.lastCases with
    | last =>
      have hc : HasFDerivAt (chartImmersion (n := n) ε c) (fderiv ℝ (chartImmersion ε c) (v (Q, a)))
          (v (Q, a)) :=
        (((contDiffOn_chartImmersion h₁ c).contDiffAt
          ((isOpen_extChartAt_target c).mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun z => P.upper.immersed (par z) (Fin.last m))
          ((fderiv ℝ (chartImmersion ε c) (v (Q, a))).comp (fderiv ℝ v (Q, a))) (Q, a) :=
        hc.comp (Q, a) hv
      have h2 := congrArg (fun t => t (Lw w.1, w.2)) (hi.unique h1)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
      rw [show (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) w = (Lw w.1, w.2)
        from rfl, h2, embeddingTangent_apply_of_eq
        (Fin.snoc_last (α := fun _ => N) x y)
        (Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin n)) _ _)]
      refine (fderiv_comp_extChartAt_symm h₁ c hmem _).trans ?_
      refine congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x) (congrArg T ?_)
      simp only [sh, idL, S, L, ClusterTree.lastDeriv, ContinuousLinearMap.prod_apply,
        add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_prodMap', Prod.map_snd, Prod.map_fst,
        ContinuousLinearMap.id_apply, v]
      rw [← map_add]
      simp
    | cast i =>
      have h1 : HasFDerivAt (fun z => P.upper.immersed (par z) i.castSucc)
          (((ContinuousLinearMap.proj i).comp (fderiv ℝ P.lower.immersed Q)).comp
            (ContinuousLinearMap.fst ℝ _ _)) (Q, a) := by
        have h2 : DifferentiableAt ℝ P.lower.immersed Q :=
          ((P.lower.contDiffOn_immersed h₁).contDiffAt
            (P.lower.isOpen_coords.mem_nhds hQc)).differentiableAt (by simp)
        refine (((hasFDerivAt_pi'.1 h2.hasFDerivAt i)).comp (Q, a)
          hasFDerivAt_fst).congr_of_eventuallyEq (hUc.mono fun z hz => ?_)
        show chartImmersion ε (P.upper.centre i.castSucc) (P.upper.tree.position (par z) i.castSucc)
          = P.lower.immersed z.1 i
        rw [← P.upper.tree.position_forgetCoords P.isForgettable, hpar.forget_eq _ hz.1]
        simp only [TreeChart.immersed, P.centre_eq, P.tree_eq, comp_apply]
      have h2 := congrArg (fun t => t (Lw w.1, w.2)) (hi.unique h1)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst'] at h2
      rw [show (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) w = (Lw w.1, w.2)
        from rfl, h2, embeddingTangent_apply_of_eq
          (Fin.snoc_castSucc (α := fun _ => N) x y i)
          (Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin n)) _ _ i)]
      exact congrArg (fun t => t w.1 i) (P.lower.fderiv_comp_toCoords h₁ h₂ hy hz)
  have hblow : (fderiv ℝ P.upper.blowup q).comp (fderiv ℝ par (Q, a)) =
      (fderiv ℝ blowupMap (ε ∘ Fin.snoc y x)).comp
        ((fderiv ℝ P.upper.immersed q).comp (fderiv ℝ par (Q, a))) := by
    have h1 : DifferentiableAt ℝ P.upper.blowup q :=
      (P.upper.contDiffOn_blowup.contDiffAt (P.upper.isOpen_coords.mem_nhds hac)).differentiableAt
        (by simp)
    have h2 : HasFDerivAt blowupMap (fderiv ℝ blowupMap (ε ∘ Fin.snoc y x))
        (P.upper.immersed q) := by
      rw [himm]
      exact ((contDiffAt_blowupMap (h₂.comp hinj)).differentiableAt (by simp)).hasFDerivAt
    refine (h1.hasFDerivAt.comp (Q, a) hdpar.hasFDerivAt).unique ((h2.comp (Q, a) hX
      ).congr_of_eventuallyEq (hUc.mono fun z hz => ?_))
    exact (P.upper.blowup_eq _ hz.2 hz.1).2
  have key : ((fderiv ℝ P.upper.blowup q).comp (fderiv ℝ par (Q, a))).comp
      (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) = M.comp (sh.comp idL) :=
    by
    rw [hblow, ContinuousLinearMap.comp_assoc, htan]
    rfl
  rw [lastSlot_compContinuousLinearMap]
  have e1 : (A.compContinuousLinearMap ((fderiv ℝ P.upper.blowup q).comp
      (fderiv ℝ par (Q, a)))).compContinuousLinearMap
        (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
      ((A.compContinuousLinearMap M).compContinuousLinearMap sh).compContinuousLinearMap idL := by
    show A.compContinuousLinearMap (((fderiv ℝ P.upper.blowup q).comp (fderiv ℝ par (Q, a))).comp
      (Lw.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) =
        A.compContinuousLinearMap (M.comp (sh.comp idL))
    rw [key]
  conv_rhs => rw [e1, lastSlot_prodMap, lastSlot_shear, ← lastSlot_prodMap]
  exact congrArg lastSlot (ContinuousAlternatingMap.ext fun _ => rfl)

end ForgetPair

end QuantisationTheory.BVBFV

end
