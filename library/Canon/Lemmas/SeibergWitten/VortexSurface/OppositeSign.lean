/-
The sign of the linearised monopole equations along a path of pairs which is read backwards.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidSign
import Canon.Lemmas.SeibergWitten.VortexSurface.TermPaths

/-!
# Signs of opposite equations

Let an isolated solution of the Seiberg-Witten equations be read backwards, in the opposite frame
and in another gauge.  The linearised monopole equations with its clocks have a sign.  This is the
sign of the linearised equations along the first path with the same clocks, as operators on square
integrable paths with opposite coherent signs.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_hasClockSign`: **the sign**.
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set Topology UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

/-- Signs of operators whose further equations have the other sign. -/
private theorem InstantonKnot.Orients.carried_apply_neg {E F E' F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟) (hi : S.IsInvertible)
    {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {S' : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)}
    (h : ∀ x r, S' (a x, r) = (b (S (x, r)).1, -(S (x, r)).2)) :
    S'.IsInvertible ∧ σ S = (-1) ^ q * σ.carried a b S' := by
  have hi' (n : ℕ) : (ContinuousLinearMap.id ℝ (Fin n → ℝ)).IsInvertible := isInvertible_id _
  have hn : (-ContinuousLinearMap.id ℝ (Fin q → ℝ)).IsInvertible := ⟨.neg ℝ, rfl⟩
  set T := (ContinuousLinearMap.id ℝ F).prodMap (-.id ℝ (Fin q → ℝ)) ∘L S ∘L
    (ContinuousLinearMap.id ℝ E).prodMap (.id ℝ (Fin p → ℝ)) with hT
  have h1 : T.IsInvertible := ((isInvertible_id F).prodMap hn).comp
    (hi.comp ((isInvertible_id E).prodMap (hi' p)))
  have h2 : corner T = corner S := ContinuousLinearMap.ext fun x => rfl
  have h3 : S' = InstantonKnot.carried a b T := ContinuousLinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := a.surjective x.1
    have h3 : InstantonKnot.carried a b T (a y, x.2) =
        (b (T (a.symm (a y), x.2)).1, (T (a.symm (a y), x.2)).2) := rfl
    rw [← Prod.mk.eta (p := x), ← hy, h, h3, a.symm_apply_apply]
    rfl
  have h4 : (SignType.sign (LinearMap.det (-ContinuousLinearMap.id ℝ (Fin q → ℝ)).toLinearMap) :
      ℤ) = (-1) ^ q := by
    have h5 : (-ContinuousLinearMap.id ℝ (Fin q → ℝ)).toLinearMap = (-1 : ℝ) • LinearMap.id := by
      ext
      simp
    rw [h5, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_fin_fun, sign_pow,
      Left.sign_neg, sign_one]
    simp
  rw [h3]
  refine ⟨isInvertible_carried h1, ?_⟩
  rw [BorderFunction.carried_apply, hσ.eq_mul_sign hS (h2 ▸ hS) hi h1,
    sign_comp_id_prodMap hi (hi' p) hn, h4]
  have h5 : ((-1) ^ q * (-1) ^ q : ℤ) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h6 : (SignType.sign (LinearMap.det (ContinuousLinearMap.id ℝ (Fin p → ℝ)).toLinearMap) :
      ℤ) = 1 := by simp
  rw [h6]
  linear_combination -σ S * h5

/-- Opposite operators with further equations. -/
private theorem InstantonKnot.Orients.apply_opposite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H} {b b' : ℝ →ᵇ H →L[ℝ] H}
    (h : ∀ t, b' t = -b (-t)) {m : ℕ} {W W' : Fin m → SquarePaths H}
    (hW : ∀ i, W' i = backwardPath (W i)) {β₀ β₁ : H →L[ℝ] H} (h₀ : Tendsto b atBot (𝓝 β₀))
    (h₁ : Tendsto b atTop (𝓝 β₁)) {σ : BorderFunction (SquarePaths H) (SquarePaths H)}
    (hσ : Orients (greenHull (-1) R β₁ β₀) σ) (hi : (borderedBy (p := 0) (greenOperator R b) ![]
      (fun i => innerSL ℝ (W i) ∘L R) 0).IsInvertible) :
    let T := borderedBy (p := 0) (greenOperator (oppositeOperator R) b') ![]
      (fun i => innerSL ℝ (W' i) ∘L oppositeOperator R) 0
    T.IsInvertible ∧ σ (borderedBy (p := 0) (greenOperator R b) ![] (fun i => innerSL ℝ (W i) ∘L R)
      0) = (-1) ^ m * σ.carried backwardPath.toContinuousLinearEquiv
        backwardPath.toContinuousLinearEquiv T := by
  refine hσ.carried_apply_neg (mem_of_eq_of_mem (corner_borderedBy _ _ _ _) (subset_hull _
    ⟨b, h₁.comp (tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm),
      h₀.comp (tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm), rfl⟩)) hi fun x r => ?_
  have h1 : oppositeOperator R (backwardPath x) = -backwardPath (R x) := by
    rw [← oppositeOperator_neg_backwardPath, map_neg, neg_neg]
  have h2 : greenOperator (oppositeOperator R) b' (backwardPath x) =
      backwardPath (greenOperator R b x) := by
    rw [greenOperator_oppositeOperator h]
    exact congrArg (fun x => backwardPath (greenOperator R b x)) (backwardPath_backwardPath x)
  have h3 (i : Fin m) : ⟪W' i, oppositeOperator R (backwardPath x)⟫ = -⟪W i, R x⟫ := by
    rw [h1, hW, inner_neg_right, LinearIsometryEquiv.inner_map_map]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simpa [borderedBy_apply] using h2
  · simpa [borderedBy_apply] using h3 i

namespace MonopoleKnot.SliceDatum

variable {D : SliceDatum} {c : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c)
  {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (h : AreOpposite e D.frame u D.field 0 0)
  {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsSmoothFamily z) {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  (R : D.IsRigidLine w S (fun i t => b i (-t)) η x y fun t =>
    gaugeField D.isLocalFrameOn D.field g (reverseField z t))

include hD h hg hz R

/-- **The sign of the linearised equations** along a path which is read backwards, in terms of the
operators on paths along the first path. -/
theorem IsRigidLine.exists_hasClockSign {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsLimitLine ρ) {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))} (hτ : IsPathLine β ρ τ)
    {s t : D.Limit} (hs : D.IsLimitAt (w (-S)) x s) (ht : D.IsLimitAt (w S) y t) :
    ∃ b₀ : ℝ →ᵇ D.ZeroTerm, Tendsto b₀ atBot (𝓝 (β - t.term)) ∧
      Tendsto b₀ atTop (𝓝 (β - s.term)) ∧
      IsPairOperator he u (D.oppositePath g) (oppositeOperator (D.green β)) b₀
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) ∧
      let T := borderedBy (p := 0) (greenOperator (oppositeOperator (D.green β)) b₀) ![]
        (fun i => innerSL ℝ (D.oppositePath g (clockField he (b i) (η i))) ∘L
          oppositeOperator (D.green β)) 0
      T.IsInvertible ∧ D.HasClockSign ρ (fun i t => b i (-t)) η s t
        (fun t => gaugeField D.isLocalFrameOn D.field g (reverseField z t))
          (frameSign (Pi.basisFun ℝ (Fin m)) * (-1) ^ m * (τ t s).carried
            backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv T) := by
  have hp := R.isMovingLine.smooth
  have hx := R.isNondegenerate_left.1.smooth
  have hy := R.isNondegenerate_right.1.smooth
  obtain ⟨B, hB, hBx, hBy⟩ := exists_limitTerm_of_tendsToField hp hx hy
    R.isMovingLine.tendsto_atBot R.tendsto_atTop
  have key {v : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice} {s : D.Limit}
      (h : D.IsLimitAt v x s) (hx : IsSmoothField x) : D.limitTerm hx = s.term := by
    obtain ⟨ht, hx', t, h1, rfl⟩ := h
    have h2 : (D.perturb ht).limitTerm hx' = Limit.term (.inl t : D.Limit) :=
      (congrArg Prod.snd h1).symm
    refine (IsPairTerm.eq (isPairTerm_limitTerm hx) (isPairTerm_limitTerm (D := D.perturb ht) hx')
      fun k _ => ?_).trans h2
    rw [hD]
    exact (fieldDerivative_const_succ _ _ _).trans (fieldDerivative_const_succ _ _ _).symm
  rw [key hs hx] at hBx
  rw [key ht hy] at hBy
  have h1 := R.hasClockSign hD hB hρ hβ hτ hBx hBy rfl
  let b₀ : ℝ →ᵇ D.ZeroTerm := .const ℝ β - B.compContinuous ⟨Neg.neg, continuous_neg⟩
  have hb₀ (t : ℝ) : b₀ t = β - D.limitTerm (isSmoothField_slice hp (-t)) :=
    congrArg (β - ·) (hB (-t))
  refine ⟨b₀, tendsto_const_nhds.sub (hBy.comp tendsto_neg_atBot_atTop),
    tendsto_const_nhds.sub (hBx.comp tendsto_neg_atTop_atBot),
    isPairOperator_opposite hg h hz hp hD hβ hb₀, ?_⟩
  have hW (i : Fin m) : D.oppositePath g (clockField he (b i) (η i)) = backwardPath
      (D.squarePath (clockField D.isLocalFrameOn (fun t => b i (-t)) (η i))) := by
    have h3 := (isTestField_clockField (he := D.isLocalFrameOn) (R.contDiff_weight i)
      (R.hasCompactSupport_weight i) (R.contMDiff_test i)).reversePair
    rw [reversePair_clockField h.symm (he := D.isLocalFrameOn) (he' := he)] at h3
    simp only [neg_neg] at h3
    rw [← backwardPath_gaugePair hg h3, reversePair_clockField h (he' := D.isLocalFrameOn)]
    refine congrArg (fun V => backwardPath (D.squarePath V)) (funext₂ fun t y => ?_)
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [clockField, gaugePair, spinorSMul]))
  have h2 (t : ℝ) : b₀ t = -(B - .const ℝ β) (-t) := (neg_sub (B (-t)) β).symm
  have h3 : Tendsto (B - .const ℝ β : ℝ →ᵇ D.ZeroTerm) atBot (𝓝 (s.term - β)) := hBx.sub_const β
  have h4 : Tendsto (B - .const ℝ β : ℝ →ᵇ D.ZeroTerm) atTop (𝓝 (t.term - β)) := hBy.sub_const β
  have h5 := InstantonKnot.Orients.apply_opposite (H := Completion (SmoothSection D.pairs))
    h2 hW h3 h4 (hτ.isGreenLine.isSignedLine.orients t s) h1.1
  refine ⟨h5.1, ?_⟩
  rw [mul_assoc, ← h5.2]
  exact h1.2

end MonopoleKnot.SliceDatum

end FurtherProofs
