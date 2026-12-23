/-
The signs of the linearised equations with clocks at isolated solutions.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.MovingTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock
import Canon.Lemmas.SeibergWitten.VortexSurface.LinePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidDimension
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidRegular

/-!
# The sign of an isolated solution

Let a solution of the Seiberg-Witten equations for a moving one-form be isolated for some clocks.
Then the linearised monopole equations with the clocks as conditions are invertible.  Their sign is
that of an operator on square integrable paths with the clocks as further equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.hasClockSign`: **the sign**.
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set Topology UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

/-- The sign of an operator with conditions, which are further equations. -/
private theorem apply_bordered_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟)
    {K : E →L[ℝ] F} (hK : K ∈ 𝒟) {m : ℕ} {ℓ : Fin m → E →L[ℝ] ℝ}
    {L : Unit × E →L[ℝ] F × (Fin m → ℝ)} (hL : ∀ x, L ((), x) = (K x, fun i => ℓ i x))
    (hi : L.IsInvertible) : (borderedBy (p := 0) K ![] ℓ 0).IsInvertible ∧
      σ (bordered L) = frameSign (Pi.basisFun ℝ (Fin m)) * σ (borderedBy (p := 0) K ![] ℓ 0) := by
  obtain ⟨S, hS⟩ : ∃ S, S = borderedBy (p := 0) K ![] ℓ 0 := ⟨_, rfl⟩
  have h1 (x : E × (Fin 0 → ℝ)) : S x = L ((), x.1) := by
    rw [hL, hS]
    simp [borderedBy_apply]
  have h2 : S.IsInvertible := by
    have h3 : S = L ∘L ((ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ)).trans
        (ContinuousLinearEquiv.uniqueProd ℝ E Unit).symm : E × (Fin 0 → ℝ) →L[ℝ] Unit × E) :=
      ContinuousLinearMap.ext h1
    rw [h3]
    exact hi.comp ⟨_, rfl⟩
  rw [← hS]
  refine ⟨h2, ?_⟩
  choose x hx using fun j : Fin m => hi.surjective (0, Pi.single j 1)
  have h3 := (hσ.orientation h𝒟).signOf_eq_mul_sign_det (z := ⟨K, hK⟩) (S := S)
    (Pi.basisFun ℝ (Fin m)) (L := L) (x := fun j => (x j).2) ?_ hi ?_ h2 (fun j => ?_) ?_
  · refine h3.trans ?_
    have h4 : (fun j => (L ((), (x j).2)).2) = Pi.basisFun ℝ (Fin m) :=
      funext fun j => (congrArg Prod.snd (hx j)).trans (Pi.basisFun_apply ℝ (Fin m) j).symm
    rw [h4, Basis.det_self, sign_one, SignType.coe_one, mul_one]
    rfl
  · exact ContinuousLinearMap.ext fun J => congrArg Prod.fst (hL J)
  · rw [hS]
    exact corner_borderedBy _ _ _ _
  · exact congrArg Prod.fst ((hL _).symm.trans (hx j))
  · have h4 : (Matrix.of fun i j => (S ((x j).2, 0)).2 i) = 1 := by
      ext i j
      rw [Matrix.of_apply, h1]
      exact (congrFun (congrArg Prod.snd (hx j)) i).trans (by
        simp [Matrix.one_apply, Pi.single_apply])
    rw [h4, Matrix.det_one]
    exact one_pos

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {c : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c)
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (R : D.IsRigidLine w S b η x y z)

variable (b η) in
/-- The clocks on the cylinder. -/
private abbrev clocks (_ : Unit) (v : ℝ × D.Slice → PairSpace) (i : Fin m) : ℝ :=
  curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2

include hD R

/-- The dimension of an isolated solution with its clocks, for constant perturbations. -/
private theorem exists_hasDimension {C : Unit → (ℝ × D.Slice → PairSpace) → Fin m → ℝ}
    (hC : D.spinc.theory.IsCondition C) : ∃ P : D.spinc.Family Unit, P.metric () = 1 ∧
      P.IsTermDeriv () (D.pathEquiv (0, z)) 0 ∧
        (P.problem C).HasDimension ((), D.pathEquiv (0, z)) 0 := by
  let W := D.cylinder.change ⟨fun _ => (w (-S), 0), R.isTame _, D.allowed, D.gaugeField_mem⟩
    ⟨fun _ => (w S, 0), R.isTame _, D.allowed, D.gaugeField_mem⟩
  obtain ⟨P, hP, hPG, -, hPn⟩ := W.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  have hx := R.isNondegenerate_left
  have hy := R.isNondegenerate_right
  let x' : ∀ i, MonopoleFloer.Field (W.toEnd i).datum.Slice
    | .inl _ => x
    | .inr _ => y
  have hx' (i) : (W.toEnd i).datum.IsNondegenerate (x' i) := by
    rcases i with i | i
    exacts [hx, hy]
  have hz (a : ℝ) : IsSmoothFamily fun t => z (t + a) :=
    isSmoothFamily_comp R.isMovingLine.smooth (contDiff_id.add contDiff_const)
  have hf {a t : ℝ} {q : D.Slice → Fin 3 → ℝ} (h : w (t + a) = q) :
      timeDeriv 1 (fun t => z (t + a)) t = -MonopoleFloer.gradient D.isLocalFrameOn D.field
        (fun _ => (q, 0)) (z (t + a)) := by
    rw [timeDeriv_shift, ← h]
    exact R.isMovingLine.flow (t + a)
  have hS := R.neg_half_le
  have hua : SpincBundle.IsAsymptotic W.toEnd (D.pathEquiv (0, z)) x' := by
    refine ⟨isSmooth_path.2 ⟨contMDiff_const, R.isMovingLine.smooth⟩, ?_⟩
    rintro (k | k)
    · refine (W.toEnd (.inl k)).exists_isAsymptotic_of_isNondegenerate (x := x) hx
        (z := fun t => z (t + -1)) (hz _) (r := S) (fun t ht =>
          ⟨(W.toEnd (.inl k)).time_slice_eq (c := 0) (z := fun t => z (t + -1)) fun y => rfl,
            hf (R.eq_left ?_)⟩) ?_
      · linarith [show S < -1 * t from ht]
      · have h9 : Tendsto (fun t : ℝ => -1 * t + -1) atTop atBot := by
          simp only [neg_one_mul]
          exact tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
        exact ⟨fun l ε hε => h9.eventually (R.isMovingLine.tendsto_atBot.1 l ε hε),
          fun l ε hε => h9.eventually (R.isMovingLine.tendsto_atBot.2 l ε hε)⟩
    · refine (W.toEnd (.inr k)).exists_isAsymptotic_of_isNondegenerate (x := y) hy
        (z := fun t => z (t + 1)) (hz _) (r := S) (fun t ht =>
          ⟨(W.toEnd (.inr k)).time_slice_eq (c := 0) (z := fun t => z (t + 1)) fun y => rfl,
            hf (R.eq_right ?_)⟩) ?_
      · linarith [show S < 1 * t from ht]
      · have h9 : Tendsto (fun t : ℝ => 1 * t + 1) atTop atTop := by
          simp only [one_mul]
          exact tendsto_atTop_add_const_right _ _ tendsto_id
        exact ⟨fun l ε hε => h9.eventually (R.tendsto_atTop.1 l ε hε),
          fun l ε hε => h9.eventually (R.tendsto_atTop.2 l ε hε)⟩
  have hxs := hx.1.smooth
  have hys := hy.1.smooth
  obtain ⟨k, hk⟩ := exists_hasFlow (D := D.perturb (R.isTame (-S))) (zeroPart_mem_symmOps hxs)
  obtain ⟨k', hk'⟩ := exists_hasFlow (D := D.perturb (R.isTame S)) (zeroPart_mem_symmOps hys)
  have hkk : k - k' = m :=
    (((hasDegree_iff_of_const hD (R.isTame (-S)) hxs).1 hk).sub_eq_flow
      ((hasDegree_iff_of_const hD (R.isTame S) hys).1 hk') hxs hys).trans
        ((flow_eq_of_const hD (R.isTame 0) hxs hys).symm.trans R.flow_eq)
  have hd := SpincBundle.Family.hasDimension_of_hasDegree (Φ := W.toEnd) (P := P) (l := ())
    (C := C) W.isEndSystem
    (φ := fun p => toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 1 p.2) (R' := 0)
    (d := fun
      | .inl _ => k
      | .inr _ => k') ?_ ?_ ?_ hP.isAdapted hx' (by rintro (_ | _); exacts [hk, hk'])
    (hP.posDef ()) hC hua (n := k - k') ?_
  · refine ⟨P, hPG (), hP.isTermDeriv_zero hPn (by rintro (_ | _); exacts [⟨_, rfl⟩, ⟨_, rfl⟩]) ()
      (D.pathEquiv (0, z)), ?_⟩
    convert hd using 1
    simp [hkk, finrank_zero_of_subsingleton]
  · exact (isSmooth_cylinder_toSpinor D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero (Φ := fun _ => 1)).2 contMDiff_const
  · exact fun p => (norm_toSpinor _ _ _).trans norm_one
  · have h1 (t : ℝ) (w : D.Slice) : spinorPair (toSpinor D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero 1 w) = D.pathEquiv (0, fun _ => (0, fun _ => 1)) (t, w) := by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
      exact Fin.cases rfl (fun i => (zero_div 2).symm) i
    rintro (_ | _) t _ w
    exacts [h1 t w, h1 t w]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Int.cast_sub]
    show (k : ℝ) - k' = -(-1 * k + 1 * k')
    ring

/-- The linearised equations with the clocks are invertible. -/
private theorem exists_isInvertible :
    ∃ L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ),
      ((D.family Unit).problem (clocks b η)).IsLinearization ((), D.pathEquiv (0, z)) L ∧
        L.IsInvertible := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hC : D.spinc.theory.IsCondition (clocks b η) := isCondition_pi fun i =>
    D.isCondition_curvatureMean (R.contDiff_weight i).continuous (R.hasCompactSupport_weight i)
      (R.contMDiff_test i)
  have hz := D.isField_pathEquiv R.isMovingLine.smooth R.isMovingLine.tendsto_atBot R.tendsto_atTop
  obtain ⟨P, hP, hP0, hd⟩ := exists_hasDimension hD R hC
  obtain ⟨δ, hδ, h1⟩ := IsRigidWith.exists_isRegular (D := D)
    (fun i => (R.contDiff_weight i).continuous) R.hasCompactSupport_weight R.contMDiff_test
    R.isRigidWith R.isMovingLine.smooth (MetricFrame.volume_cylinder D.metric) Iff.rfl
    (fun _ => rfl) hz (.refl ℝ _) hC (c := 0) (fun v => funext fun i => (sub_zero _).symm) hP hP0 hd
    le_rfl
  refine h1 (P' := D.family Unit) (B := 0) hz (fun q => by simp [hδ.le]) rfl (fun J v _ => ?_)
    (by simp [hδ.le])
  filter_upwards [Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p hp
  have h2 (v : ℝ × D.Slice → PairSpace) : (D.family Unit).term () v =
      D.pathEquiv (0, fun _ => c) := by
    rw [family_term, hD]
  exact ((hasDerivAt_const (0 : ℝ) (D.pathEquiv (0, fun _ => c) p)).congr_of_eventuallyEq
    (.of_forall fun s => congrFun (h2 _) p)).congr_deriv hp.symm

variable {B : ℝ →ᵇ D.ZeroTerm}
  (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice R.isMovingLine.smooth t))
include hB

/-- The linearised equations with the clocks as operators over the cylinder. -/
private theorem linearization_apply
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)}
    (hL : ((D.family Unit).problem (clocks b η)).IsLinearization ((), D.pathEquiv (0, z)) L)
    (J : D.spinc.pairs.jets) : L ((), J) = (D.line B J, fun i =>
      ⟪D.quaternionLp (clockField D.isLocalFrameOn (b i) (η i)), D.spinc.pairs.jetValue J⟫) := by
  have hz := D.isField_pathEquiv R.isMovingLine.smooth R.isMovingLine.tendsto_atBot R.tendsto_atTop
  refine Prod.ext (fst_linearization_eq_line (p := fun _ => D.perturbation) (a := 0)
    (fun _ => D.isTame.smooth) (fun t => hB t ▸ isPairTerm_limitTerm _) rfl (fun v _ => ?_) hz
      (fun κ hκ => ?_) hL J) (funext fun i => ?_)
  · simp only [Pi.zero_apply, zero_add]
    exact family_term D () v
  · simp only [hD, fieldDerivative_const_succ]
    exact ⟨contMDiff_const, contMDiff_const⟩
  · refine MetricBundle.jets_induction (P := fun J => (L ((), J)).2 i = ⟪D.quaternionLp
      (clockField D.isLocalFrameOn (b i) (η i)), D.spinc.pairs.jetValue J⟫)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
    obtain ⟨U, hU⟩ := exists_forall_isometry D
    obtain ⟨V, hV, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
    have h1 := hasDerivAt_clock hU (R.contDiff_weight i).continuous (R.hasCompactSupport_weight i)
      (R.contMDiff_test i) hz.1 hV 0
    simp only [sub_zero] at h1
    have h2 : D.spinc.pairs.jetValue J = D.quaternionLp V := Lp.ext (hJ.fst_ae_eq.trans
      (coeFn_quaternionLp hU (IsTestField.isCompactPath hV)).symm)
    rw [h2, inner_quaternionLp (IsTestField.isCompactPath (isTestField_clockField
      (R.contDiff_weight i) (R.hasCompactSupport_weight i) (R.contMDiff_test i)))
        (IsTestField.isCompactPath hV)]
    exact (hasDerivAt_pi.1 (hL () J _ hJ).2 i).unique h1

/-- **The sign of the linearised equations with the clocks** at an isolated solution. -/
theorem IsRigidLine.hasClockSign {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsLimitLine ρ) {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))} (hτ : IsPathLine β ρ τ)
    {s t : D.Limit} (hs : Tendsto B atBot (𝓝 s.term)) (ht : Tendsto B atTop (𝓝 t.term))
    {T : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin 0 → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin m → ℝ)}
    (hT : T = borderedBy (greenOperator (D.green β) (B - .const ℝ β)) ![] (fun i => innerSL ℝ
      (D.squarePath (clockField D.isLocalFrameOn (b i) (η i))) ∘L D.green β) 0) :
    T.IsInvertible ∧
      D.HasClockSign ρ b η s t z (frameSign (Pi.basisFun ℝ (Fin m)) * τ t s T) := by
  obtain ⟨L, hL, hi⟩ := exists_isInvertible hD R
  have h2 : D.line B ∈ D.lines (-1) (by norm_num) t.term s.term :=
    ⟨B, ht.comp (tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm),
      hs.comp (tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm), rfl⟩
  obtain ⟨h3, h4⟩ := apply_bordered_eq (hρ.orients t s) (isOperatorClass_lines t.isInvertible_line
    s.isInvertible_line) h2 (ℓ := fun i => innerSL ℝ (D.quaternionLp (clockField D.isLocalFrameOn
      (b i) (η i))) ∘L D.spinc.pairs.jetValue) (linearization_apply hD R hB hL) hi
  have h5 := hτ.eq_borderedBy hβ h2 h3 (S := T) (hT.trans ?_)
  · exact ⟨h5.1, L, hL, hi, h4.trans (congrArg (_ * ·) h5.2.symm)⟩
  · congr 1
    exact Subsingleton.elim _ _

end FurtherProofs.MonopoleKnot.SliceDatum
