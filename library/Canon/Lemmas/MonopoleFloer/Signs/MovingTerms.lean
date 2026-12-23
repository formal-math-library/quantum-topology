/-
The linearised monopole equations along a path of pairs as an operator over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LinearPaths

/-!
# The linearised equations along a path of pairs

The monopole equations on a cylinder are perturbed by terms which change with the time.  Linearised
at any path of pairs, with gauge fixing, they are an operator over the cylinder.  Its terms of order
zero are those of the pairs on the path.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.fst_linearization_eq_line`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (contMDiff_timeDeriv)
open SeibergWitten (contMDiff_direction direction)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

open InstantonKnot

/-- **Evolution operators** whose operators over the slices are known on smooth sections. -/
private theorem InstantonKnot.IsParallelSymbol.evolution_eq_of_slices {E H V : Type*} {N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {A : ℝ → SmoothSection F → SmoothSection F}
    (hB : ∀ t (v : SmoothSection F), B t v = (A t v - h.operator v : SmoothSection F))
    {J : F.cylinder.jets} {u w : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hw : F.cylinder.IsSmooth w)
    (hwu : ∀ t, hw.path t = hJ.isSmooth.cylinder_deriv_zero.path t + A t (hJ.isSmooth.path t))
    {f : Lp V 2 T.cylinder.volume} (hf : f =ᵐ[T.cylinder.volume] w) : F.evolution β B J = f := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [h.coeFn_sliceEquiv_evolution hs hcl (B := B) hJ, hw.coeFn_sliceEquiv hf]
    with t h1 h2
  rw [h1, h2, hwu, hB, ← Completion.coe_add, add_add_sub_cancel]

namespace MonopoleKnot

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : ℝ → Y → ℝ} {z κ : ℝ → MonopoleFloer.Field Y}
  (hκ : IsSmoothFamily κ)
  (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)

include hκ hc

/-- The velocity of a path of triples. -/
private theorem hasDerivAt_toPath_slices (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (h0 : ∀ x, u x ≠ 0) (p : ℝ × Y) : HasDerivAt (fun s => toPath he hu h0 c κ (s, p.2))
      (toPath he hu h0 (fun t y => deriv (fun s => c s y) t) (timeDeriv 1 κ) p) p.1 := by
  let L : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →ₗ[ℝ] PairSpace :=
    { toFun := fun q => toPath he hu h0 (fun _ _ => q.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) p
      map_add' := fun q q' => toPath_add he hu h0 (fun _ _ => q.1) (fun _ _ => q'.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) (fun _ => (fun _ => q'.2.1, fun _ => q'.2.2)) p
      map_smul' := fun s q => toPath_smul he hu h0 (fun _ _ => q.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) p fun _ => s }
  have h1 : HasDerivAt (fun s => c s p.2) (deriv (fun s => c s p.2) p.1) p.1 :=
    ((hc.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) _).hasDerivAt
  have h2 := hasDerivAt_timeDeriv hκ p.1 p.2
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (h1.prodMk (h2.1.prodMk h2.2))

/-- The linearised equation along a smooth path is smooth. -/
private theorem isSmooth_movingEquation {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ∀ t, IsSmoothMap (p t))
    (hz : IsSmoothFamily z) (hs : IsSmoothFamily fun t => fieldDerivative (p t) ![κ t] (z t)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Y => deriv (fun s => c s q.2) q.1 +
      (pairHessian he u (p q.1) (z q.1) (c q.1, κ q.1)).1 q.2) ∧
    IsSmoothFamily fun t => timeDeriv 1 κ t + (pairHessian he u (p t) (z t) (c t, κ t)).2 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h1 := isSmoothFamily_fieldDerivative (isSmoothMap_gradient hn isSmoothMap_zero) (h := ![κ])
    (fun i => by simpa using hκ) hz
  have h2 (t : ℝ) : (fun i => ![κ] i t) = ![κ t] := funext fun i => by simp
  simp only [h2] at h1
  have h3 (t : ℝ) := fieldDerivative_gradient_eq_add (he := e.isFrame) (u := u) hn (hp t)
    (isSmoothField_slice hz t) (isSmoothField_slice hκ t)
  refine ⟨(contMDiff_timeDeriv hc).add
      (isSmoothFamily_orbitAdjoint hn hz hκ), ?_⟩
  simp only [pairHessian, h3]
  exact isSmoothFamily_add (MonopoleFloer.isSmoothFamily_timeDeriv hκ 1)
      (isSmoothFamily_add (isSmoothFamily_add h1 hs) (isSmoothFamily_orbitDirection hn hz hc))

end Paths

namespace SliceDatum

variable {D : SliceDatum} {p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (hp : ∀ t, IsSmoothMap (p t)) {z κ : ℝ → MonopoleFloer.Field D.Slice} {c : ℝ → D.Slice → ℝ}

variable (D p z c κ) in
/-- The linearised equation along the path `z` at the function `c` and the path `κ`. -/
private def movingEquation : ℝ × D.Slice → PairSpace :=
  D.pathEquiv (fun t y => deriv (fun s => c s y) t +
      (pairHessian D.isLocalFrameOn D.field (p t) (z t) (c t, κ t)).1 y,
    fun t => timeDeriv 1 κ t + (pairHessian D.isLocalFrameOn D.field (p t) (z t) (c t, κ t)).2)

/-- The extended Hessians along the path `z` as operators on the sections of the bundle. -/
private def hessianAt (hz : IsSmoothFamily z) (t : ℝ) (v : SmoothSection D.pairs) :
    SmoothSection D.pairs :=
  D.sectionEquiv (sliceOperator (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero) (hp t) (isSmoothField_slice hz t) (D.sectionEquiv.symm v))

private theorem hessianAt_mk (hz : IsSmoothFamily z) (t : ℝ) {w : Extended D.Slice}
    (hw : IsSmoothExtended w) (y : D.Slice) :
    hessianAt hp hz t (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) y =
      D.toSection (pairHessian D.isLocalFrameOn D.field (p t) (z t) w) y := by
  have h : D.sectionEquiv (.mk _ (extendedSection w) (contMDiff_extendedSection hw)) =
      .mk D.pairs (D.toSection w) (D.isSmooth_toSection hw) := DFunLike.ext _ _ fun y =>
    congrArg (D.toSection · y) (extendedSection.symm_apply_apply w)
  rw [← h, hessianAt, LinearIsometryEquiv.symm_apply_apply]
  refine congrArg (D.toSection · y) ((extendedSection.symm_apply_apply _).trans ?_)
  exact congrArg (pairHessian _ _ _ (z t)) (extendedSection.symm_apply_apply w)

/-- The slices of the linearised equation. -/
private theorem path_movingEquation (hz : IsSmoothFamily z)
    (hu : D.pairs.cylinder.IsSmooth fun p => slicePair (D.pathEquiv (c, κ) p))
    (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)))
    (hw : D.pairs.cylinder.IsSmooth fun q => slicePair (D.movingEquation p z κ c q)) (t : ℝ) :
    hw.path t = hu.cylinder_deriv_zero.path t + hessianAt hp hz t (hu.path t) := by
  have hk := isSmooth_path.1 hs
  have h1 : IsSmoothExtended (c t, κ t) := ⟨hk.1.comp (contMDiff_const.prodMk contMDiff_id),
    isSmoothField_slice hk.2 t⟩
  have h2 : hu.path t = .mk D.pairs (D.toSection (c t, κ t)) (D.isSmooth_toSection h1) :=
    DFunLike.ext _ _ fun y => D.slicePair_pathEquiv c κ (t, y)
  refine DFunLike.ext _ _ fun y => ?_
  have h3 := (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt (t, y))).unique
    (slicePair.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_toPath_slices D.isLocalFrameOn hk.2 hk.1 D.contMDiff_field D.field_ne_zero
        (t, y)))
  have h4 := hessianAt_mk hp hz t h1 y
  rw [← h2] at h4
  refine Eq.trans ?_ (congrArg₂ (· + ·) h3.symm h4.symm)
  exact (congrArg slicePair (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (fun t y => deriv (fun s => c s y) t)
    (fun t => (pairHessian D.isLocalFrameOn D.field (p t) (z t) (c t, κ t)).1) (timeDeriv 1 κ)
    (fun t => (pairHessian D.isLocalFrameOn D.field (p t) (z t) (c t, κ t)).2) (t, y))).trans
      (map_add slicePair _ _)

variable {b : ℝ →ᵇ D.ZeroTerm} (hb : ∀ t, D.IsPairTerm (p t) (z t) (b t)) {J : D.spinc.pairs.jets}

include hp hb in
/-- The operator over the cylinder at smooth fields. -/
private theorem evolution_pairJets_eq_of_moving (hz : IsSmoothFamily z)
    (hs : IsSmoothFamily fun t => fieldDerivative (p t) ![κ t] (z t))
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)))
    {f : Lp SlicePair 2 D.metric.cylinder.volume}
    (hf : f =ᵐ[D.metric.cylinder.volume] fun q => slicePair (D.movingEquation p z κ c q)) :
    D.pairs.evolution slicePairSymbol b (D.pairJets J) = f := by
  have hk := isSmooth_path.1 hJ.isSmooth
  have h1 := isSmooth_movingEquation D.isLocalFrameOn hk.2 hk.1 (contMDiff_direction
    D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero) hp hz hs
  refine D.isParallelSymbol_slicePairSymbol.evolution_eq_of_slices inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (A := hessianAt hp hz) (fun t v => ?_) (isJet_pairJets hJ)
      (D.isParallel_slicePair.isSmooth (isSmooth_path.2 h1))
        (path_movingEquation hp hz _ hJ.isSmooth _) hf
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  obtain ⟨_, _, h⟩ := hb t
  rw [h, hessianAt, LinearIsometryEquiv.symm_apply_apply]

variable {Φ : Type*} {P : Problem D.spinc.theory Unit Φ} (hP : P.metric () = 1)
  {a : ℝ → MonopoleFloer.Field D.Slice} (hPp : ∀ v, D.spinc.theory.IsField v →
    P.term () v = D.pathEquiv (0, fun t => a t + p t ((D.pathEquiv.symm v).2 t)))
  (hz : D.spinc.theory.IsField (D.pathEquiv (0, z)))
include hp hP hPp hz

/-- The linearised equations at smooth fields. -/
private theorem hasDerivAt_sliceEquation_moving
    (hw : D.spinc.theory.IsField (D.pathEquiv (c, κ))) (q : ℝ × D.Slice) :
    HasDerivAt (fun s : ℝ => P.sliceEquation ((), D.pathEquiv (0, z))
      (s • (((), D.pathEquiv (c, κ)) : Unit × _)) q) (D.movingEquation p z κ c q) (0 : ℝ) := by
  obtain ⟨hc, hk⟩ := isSmooth_path.1 hw.1
  have h1 := hasDerivAt_equation (hp q.1) (isSmooth_path.1 hz.1).2 hw.1 q
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const
    (SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (c, κ)) q)
  rw [one_smul] at h2
  refine (((h1.add_const (D.pathEquiv (0, a) q)).add h2).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · rw [show SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (c, κ)) = _ from
      fixing_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
        (hc.prodMk_space (hk.1.prodMk_space hk.2))]
    have h3 : (fun t => pairFlow D.isLocalFrameOn D.field (p q.1) z κ t +
          orbitDirection D.isLocalFrameOn D.field (z t) (c t)) + 0 = fun t => timeDeriv 1 κ t +
        (pairHessian D.isLocalFrameOn D.field (p q.1) (z t) (c t, κ t)).2 :=
      funext fun t => (add_zero _).trans (add_assoc _ _ _)
    have h4 := congrArg₂ (fun c z => D.pathEquiv (c, z) q) (zero_add fun t y =>
      deriv (fun s => c s y) t + orbitAdjoint D.isLocalFrameOn D.field (z t) (κ t) y) h3
    exact (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ _ _ q).symm.trans h4
  · have h3 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z) + s • D.pathEquiv (c, κ)) :=
      hz.1.add (hw.1.const_smul s)
    obtain ⟨C, hC⟩ := hz.2
    obtain ⟨K, hK⟩ := hw.2
    have h4 := hPp (D.pathEquiv (0, z) + s • D.pathEquiv (c, κ)) ⟨h3, C + |s| * K, fun x =>
      (norm_add_le _ _).trans (add_le_add (hC x) ((norm_smul s _).trans_le
        (mul_le_mul_of_nonneg_left (hK x) (abs_nonneg s))))⟩
    have h5 : ∀ᶠ y in 𝓝 q, (P.metric ()).toFun y = 1 := .of_forall fun y => by rw [hP]; rfl
    refine congrArg₂ (· + ·) ((congrArg₂ (· + ·) (D.spinc.theory_equation_eq h3 h5)
      (congrFun h4 q)).trans ?_) ((SpincBundle.theory_fixing_eq (hw.1.const_smul s) h5).trans
        (SpincBundle.fixing_smul hw.1 s))
    obtain ⟨L, hL⟩ := exists_pathEquiv_eq (D := D) q
    refine Eq.trans (congrArg (D.spinc.equation _ q + ·) ?_) (add_assoc _ _ _).symm
    rw [hL, hL, hL, add_comm (L _), ← map_add]
    rfl

include hb

/-- **The linearised equations along a path of pairs**, as an operator over the cylinder.  The terms
`p t` of the equations change with the time `t`. -/
theorem fst_linearization_eq_line [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (hs : ∀ κ, IsSmoothFamily κ → IsSmoothFamily fun t => fieldDerivative (p t) ![κ t] (z t))
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : P.IsLinearization ((), D.pathEquiv (0, z)) L) (J : D.spinc.pairs.jets) :
    (L ((), J)).1 = D.line b J := by
  refine MetricBundle.jets_induction (P := fun J => (L ((), J)).1 = D.line b J)
    (isClosed_eq (by fun_prop) (D.line b).continuous) (fun J w hw hJ => ?_) J
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  obtain ⟨K, hK⟩ := hw.norm.exists_bound_of_continuous hJ.isSmooth.continuous_norm
  refine D.pairLp.injective (Eq.trans (evolution_pairJets_eq_of_moving hp hb
    (isSmooth_path.1 hz.1).2 (hs κ (isSmooth_path.1 hJ.isSmooth).2) hJ ?_).symm
      (evolution_pairJets b J))
  filter_upwards [slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := D.metric.cylinder.volume) (L ((), J)).1, (hL () J _ hJ).1] with q h1 h2
  exact h1.trans (congrArg slicePair (h2.unique (hasDerivAt_sliceEquation_moving hp hP hPp hz
    ⟨hJ.isSmooth, K, fun q => (norm_norm _).symm.trans_le (hK q)⟩ q)))

end SliceDatum

end MonopoleKnot

end FurtherProofs
