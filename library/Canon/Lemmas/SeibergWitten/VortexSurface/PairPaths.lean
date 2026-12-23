/-
The linearised Seiberg-Witten equations along a path of pairs, as operators on paths.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticPairs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The linearised equations along a path of pairs

Let a pair move such that its change is a continuous function of a function which converges at both
ends. Then the linearised equations are a continuous path of operators with static limits. If there
are estimates for all pairs, the first operator is invertible together with finitely many products,
and its static limits are invertible, then this is true for all pairs.

## Main definition

* `SeibergWitten.VortexSurface.IsPairPath`: such paths of operators.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isPairPath`: **operators along a path of pairs.**
-/

open Filter Manifold MeasureTheory FurtherProofs.InstantonKnot Set Topology UniformSpace
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

open FurtherProofs.MonopoleKnot

/-- The operators `1 + b R` are the linearised equations along the path of pairs `(A, φ)`. They have
static limits, which are invertible, and they are invertible together with the products with the
fields `W i`. -/
structure IsPairPath {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (R : SquarePaths H →L[ℝ] SquarePaths H) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair)
    (A φ : unitInterval → ℝ → Y → ℍ[ℝ]) (b : unitInterval → ℝ →ᵇ H →L[ℝ] H)
    (p q : unitInterval → H →L[ℝ] H) : Prop where
  continuous : Continuous b ∧ Continuous p ∧ Continuous q
  isPairOperator (s : unitInterval) : IsPairOperator he u ι R (b s) (A s) (φ s)
  tendsto (s : unitInterval) : Tendsto (b s) atBot (𝓝 (p s)) ∧ Tendsto (b s) atTop (𝓝 (q s))
  isInvertible (s : unitInterval) : (greenOperator R (.const ℝ (p s))).IsInvertible ∧
    (greenOperator R (.const ℝ (q s))).IsInvertible ∧
    (borderedBy (p := 0) (greenOperator R (b s)) ![] (fun i => innerSL ℝ (ι (W i)) ∘L R)
      0).IsInvertible

/-- Continuous functions that are linear in one variable are continuous families of linear maps. -/
private theorem exists_continuous_clm {X V W : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : X → V → W} (hT : Continuous fun p : X × V => T p.1 p.2) (h : ∀ x, IsLinearMap ℝ (T x)) :
    ∃ L : X → V →L[ℝ] W, Continuous L ∧ ∀ x v, L x v = T x v :=
  ⟨fun x => (h x).mk'.toContinuousLinearMap, continuous_clm_apply.2 fun _ =>
    hT.comp (continuous_id.prodMk continuous_const), fun _ _ => rfl⟩

/-- The terms of order zero are linear. -/
theorem isLinearMap_fieldTerm (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) :
    IsLinearMap ℝ (fieldTerm s n a φ) where
  map_add V V' := by
    rw [fieldTerm, fieldTerm, fieldTerm, map_add, add_add_add_comm]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (add_zero _).symm ?_))
    change (1 / 2 : ℝ) • (_ * (V.snd + V'.snd) * _) =
      (1 / 2 : ℝ) • (_ * V.snd * _) + (1 / 2 : ℝ) • (_ * V'.snd * _)
    rw [mul_add, add_mul, smul_add]
  map_smul c V := by
    rw [fieldTerm, fieldTerm, map_smul, smul_add]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm ?_))
    change (1 / 2 : ℝ) • (_ * (c • V.snd) * _) = c • (1 / 2 : ℝ) • (_ * V.snd * _)
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]

/-- The terms of order zero are a continuous family of linear maps. -/
private theorem exists_continuous_fieldTerm :
    ∃ L : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] → SpinorPair →L[ℝ] SpinorPair, Continuous L ∧
      ∀ n a φ V, L (n, a, φ) V = fieldTerm 1 n a φ V := by
  have h1 : Continuous fun p : ((Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ]) × SpinorPair =>
      (p.1.1, p.1.2.1, p.1.2.2, p.2) := by fun_prop
  have h2 := (contDiff_fieldTerm 1).continuous.comp h1
  obtain ⟨L, hL, h⟩ := exists_continuous_clm
    (T := fun (p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ]) V => fieldTerm 1 p.1 p.2.1 p.2.2 V) h2
    fun p => isLinearMap_fieldTerm 1 p.1 p.2.1 p.2.2
  exact ⟨L, hL, fun n a φ => h (n, a, φ)⟩

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SeibergWitten SeibergWitten.VortexSurface MonopoleFloer

/-- Fields of linear maps in other coordinates. -/
private theorem exists_coordinateChange {Y V : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J J' : C(Y, V →L[ℝ] V)) :
    ∃ M : C(Y, V →L[ℝ] V) →L[ℝ] C(Y, V →L[ℝ] V), ∀ T y v, M T y v = J y (T y (J' y v)) :=
  ⟨{  toFun := fun T => J * T * J'
      map_add' := fun T T' => by rw [mul_add, add_mul]
      map_smul' := fun c T => by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      cont := (continuous_const.mul continuous_id).mul continuous_const }, fun _ _ _ => rfl⟩

/-- Compositions along a path. -/
private theorem compLeftContinuousBounded_comp {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (N : V →L[ℝ] W) (M : V →L[ℝ] V)
    (E : ℝ →ᵇ V) : (N ∘L M).compLeftContinuousBounded ℝ E =
      N.compLeftContinuousBounded ℝ (M.compLeftContinuousBounded ℝ E) := rfl

/-- Fields of linear maps of pairs in other coordinates. -/
private theorem exists_pairCoordinates {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (J J' : C(Y, SpinorPair →L[ℝ] SpinorPair)) :
    ∃ M : C(Y, SpinorPair →L[ℝ] SpinorPair) →L[ℝ] C(Y, SpinorPair →L[ℝ] SpinorPair),
      ∀ T y v, M T y v = J y (T y (J' y v)) :=
  exists_coordinateChange J J'

/-- Paths of terms and their limits. -/
private theorem exists_limits {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (M : V →L[ℝ] W) {E : unitInterval → ℝ →ᵇ V}
    (hE : Continuous E) (h0 : ∀ t, E 0 t = 0)
    (h : ∀ s, (∃ a, Tendsto (E s) atBot (𝓝 a)) ∧ ∃ a, Tendsto (E s) atTop (𝓝 a)) {b₀ : ℝ →ᵇ W}
    {β β' : W} (hβ : Tendsto b₀ atBot (𝓝 β)) (hβ' : Tendsto b₀ atTop (𝓝 β')) :
    ∃ (b : unitInterval → ℝ →ᵇ W) (p q : unitInterval → W),
      (∀ s, b s = b₀ + M.compLeftContinuousBounded ℝ (E s)) ∧ Continuous b ∧ Continuous p ∧
        Continuous q ∧ b 0 = b₀ ∧ p 0 = β ∧ q 0 = β' ∧
        ∀ s, Tendsto (b s) atBot (𝓝 (p s)) ∧ Tendsto (b s) atTop (𝓝 (q s)) := by
  choose a ha using fun s => (h s).1
  choose a' ha' using fun s => (h s).2
  have h1 : Continuous fun s => b₀ + M.compLeftContinuousBounded ℝ (E s) :=
    continuous_const.add ((M.compLeftContinuousBounded ℝ).continuous.comp hE)
  have h2 (s : unitInterval) : Tendsto (b₀ + M.compLeftContinuousBounded ℝ (E s)) atBot
      (𝓝 (β + M (a s))) := hβ.add ((M.continuous.tendsto _).comp (ha s))
  have h3 (s : unitInterval) : Tendsto (b₀ + M.compLeftContinuousBounded ℝ (E s)) atTop
      (𝓝 (β' + M (a' s))) := hβ'.add ((M.continuous.tendsto _).comp (ha' s))
  have h4 : E 0 = 0 := BoundedContinuousFunction.ext h0
  have h5 {l : Filter ℝ} : Tendsto (E 0) l (𝓝 0) := by
    rw [h4]
    exact tendsto_const_nhds
  refine ⟨_, _, _, fun _ => rfl, h1, continuous_of_forall_tendsto h1 h2,
    continuous_of_forall_tendsto h1 h3, by simp [h4], ?_, ?_, fun s => ⟨h2 s, h3 s⟩⟩
  · rw [tendsto_nhds_unique (ha 0) h5, map_zero, add_zero]
  · rw [tendsto_nhds_unique (ha' 0) h5, map_zero, add_zero]

variable {D : SliceDatum}

/-- Changes of gauge are smooth. -/
private theorem contDiff_gaugePair : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℂ =>
    (gaugePair p.1 p.2).toContinuousLinearMap :=
  contDiff_clm_apply_iff.2 fun _ =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp
      (contDiff_const.prodMk (contDiff_spinorSMul.comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))

/-- Changes of gauge are smooth fields of linear maps. -/
private theorem contMDiff_gaugePair {n : D.Slice → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {g : D.Slice → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun y => (gaugePair (n y) (g y)).toContinuousLinearMap := by
  have h1 := contDiff_gaugePair.comp_contMDiff (hn.prodMk_space hg)
  exact h1

/-- Coordinates in the opposite frame and in the gauge `g`. -/
private theorem exists_coordinates {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ J J' : D.Slice → SpinorPair →L[ℝ] SpinorPair,
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ J ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ J' ∧ (∀ y V, J y (J' y V) = V) ∧
      (∀ y V, J' y (J y V) = V) ∧
      ∀ V, D.oppositePath g V = D.squarePath fun t y => J y (V t y) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  let F : SpinorPair →L[ℝ] SpinorPair := flipPair.toContinuousLinearEquiv.toContinuousLinearMap
  have hF (V : SpinorPair) : F (F V) = V :=
    WithLp.ofLp_injective 2 (Prod.ext (neg_neg _) rfl)
  have h1 {c c' : ℂ} (hc : c' * c = 1) (y : D.Slice) (V : SpinorPair) :
      gaugePair (direction D.isLocalFrameOn D.field y) c
        (gaugePair (direction D.isLocalFrameOn D.field y) c' V) = V := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    refine (spinorSMul_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
      (D.field_ne_zero y)) _ _ _).trans ?_
    rw [hc]
    simp [spinorSMul]
  have h0 (y : D.Slice) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  refine ⟨fun y =>
      (gaugePair (direction D.isLocalFrameOn D.field y) (g y)).toContinuousLinearMap ∘L F,
    fun y => F ∘L (gaugePair (direction D.isLocalFrameOn D.field y) (g y)⁻¹).toContinuousLinearMap,
    (contMDiff_gaugePair hn hg.1).clm_comp contMDiff_const,
    contMDiff_const.clm_comp (contMDiff_gaugePair hn (inv_mem_gaugeGroup hg).1), fun y V => ?_,
    fun y V => ?_, fun V => rfl⟩
  · exact (congrArg _ (hF _)).trans (h1 (inv_mul_cancel₀ (h0 y)) y V)
  · exact (congrArg F (h1 (mul_inv_cancel₀ (h0 y)) y _)).trans (hF V)

/-- Translates of test fields. -/
private theorem squarePath_comp_add {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (c : ℝ) : D.squarePath (fun t y => V (t + c) y) = movePath c (D.squarePath V) :=
  (exists_frameFields hV).elim fun v hv => Lp.ext ((coeFn_squarePath (isTestField_comp_add hV c)
    (v := fun t => v (t + c)) fun t y => hv (t + c) y).trans
      ((coeFn_cutPath_one c (D.squarePath V)).trans
        ((measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
          (coeFn_squarePath hV hv))).symm)

/-- Test fields and their images under a bounded field of linear maps. -/
private theorem fibreMul_squarePath_eq {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ W) {E : ℝ →ᵇ C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hE : ∀ t y, E t y (V t y) = W t y) :
    fibreMul volume 2 (D.fieldTerm.compLeftContinuousBounded ℝ E) (D.squarePath V) =
      D.squarePath W :=
  (exists_frameFields hV).elim fun v hv => (exists_frameFields hW).elim fun w hw =>
    fibreMul_eq_of_ae (coeFn_squarePath hV hv) (coeFn_squarePath hW hw) fun t =>
      fieldTerm_coe fun y => by rw [hw, hv, hE]

variable {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
include hg

/-- Terms of order zero in the opposite frame and in the gauge `g`. -/
private theorem exists_oppositeTerm :
    ∃ N : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) →L[ℝ] D.ZeroTerm,
      ∀ {E : ℝ →ᵇ C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {V W : ℝ → D.Slice → SpinorPair},
        IsTestField univ V → IsTestField univ W → (∀ t y, E t y (V t y) = W t y) →
          fibreMul volume 2 (N.compLeftContinuousBounded ℝ E) (D.oppositePath g V) =
            D.oppositePath g W := by
  refine (exists_coordinates hg).elim fun J h => h.elim fun J' ⟨hJ, hJ', h1, h2, h3⟩ =>
    (exists_pairCoordinates ⟨J, hJ.continuous⟩ ⟨J', hJ'.continuous⟩).elim fun M hM =>
      ⟨D.fieldTerm ∘L M, fun {E V W} hV hW h => ?_⟩
  have h4 {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :=
    isTestField_clm_apply hV (A := fun _ => J) (hJ.comp contMDiff_snd)
  refine (congrArg₂ (fun b f => fibreMul volume 2 b f) (compLeftContinuousBounded_comp _ M E)
    (h3 V)).trans ((fibreMul_squarePath_eq (h4 hV) (h4 hW) fun t y => ?_).trans (h3 W).symm)
  exact (hM _ _ _).trans (congrArg (J y) ((congrArg (E t y) (h2 _ _)).trans (h t y)))

/-- Sums of variations in the opposite frame. -/
theorem oppositePath_add {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ W) : D.oppositePath g (fun t y => V t y + W t y) =
      D.oppositePath g V + D.oppositePath g W := by
  refine (exists_coordinates hg).elim fun J h => h.elim fun J' ⟨hJ, hJ', h1, h2, h3⟩ => ?_
  have h4 {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :=
    isTestField_clm_apply hV (A := fun _ => J) (hJ.comp contMDiff_snd)
  refine (h3 _).trans (Eq.trans ?_ ((squarePath_add (h4 hV) (h4 hW)).trans
    (congrArg₂ (· + ·) (h3 V).symm (h3 W).symm)))
  simp only [map_add]

/-- Translates of variations in the opposite frame. -/
theorem oppositePath_comp_add {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (c : ℝ) :
    D.oppositePath g (fun t y => V (t + c) y) = movePath c (D.oppositePath g V) :=
  (exists_coordinates hg).elim fun J h => h.elim fun _ h =>
    (h.2.2.2.2 _).trans ((squarePath_comp_add (isTestField_clm_apply hV (A := fun _ => J)
      (h.1.comp contMDiff_snd)) c).trans (congrArg (movePath c) (h.2.2.2.2 V).symm))

/-- Variations in the opposite frame are dense. -/
theorem dense_oppositePath : Dense (D.oppositePath g '' {V | IsTestField univ V}) := by
  refine (exists_coordinates hg).elim fun J h => h.elim fun J' ⟨hJ, hJ', h1, h2, h3⟩ => ?_
  refine (dense_squarePath (D := D)).mono ?_
  rintro _ ⟨V, hV, rfl⟩
  refine ⟨fun t y => J' y (V t y), isTestField_clm_apply hV (A := fun _ => J')
    (hJ'.comp contMDiff_snd), (h3 _).trans ?_⟩
  simp only [h1]

variable {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
include ho

omit hg in
/-- The opposite field is smooth without zeros. -/
theorem contMDiff_of_areOpposite :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) D.Slice)) ∧ ∀ y, u y ≠ 0 := by
  obtain rfl : u = fun y => -D.field y := ho.symm.field
  exact ⟨D.contMDiff_field.neg_section, fun y => neg_ne_zero.2 (D.field_ne_zero y)⟩

/-- **Static limits** of pair operators in the opposite frame. -/
theorem isPairOperator_const_of_tendsto {R : PathOperator (Completion (SmoothSection D.pairs))}
    (hR : IsGreen R) {b : ℝ →ᵇ D.ZeroTerm} {A φ : ℝ → D.Slice → ℍ[ℝ]}
    (h : IsPairOperator he u (D.oppositePath g) R b A φ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) {A' φ' : D.Slice → ℍ[ℝ]}
    (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A') (hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ')
    (hAl : TendstoUniformly A A' l) (hφl : TendstoUniformly φ φ' l) {β : D.ZeroTerm}
    (hb : Tendsto b l (𝓝 β)) :
    IsPairOperator he u (D.oppositePath g) R (.const ℝ β) (fun _ => A') fun _ => φ' := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  rcases hl with rfl | rfl
  · exact IsPairOperator.tendsto (fun V V' => inner_oppositePath (he := he) hg ho)
      (fun V V' => oppositePath_add hg) (fun c V hV => oppositePath_comp_add hg hV c) hu hu0
        (fun r => tendsto_atBot_add_left_of_ge' _ r
          (eventually_prod_principal_iff.2 (.of_forall fun _ _ h => h.2)) tendsto_fst)
        hA hφ hA' hφ' hAl hφl hR h hb
  · exact IsPairOperator.tendsto (fun V V' => inner_oppositePath (he := he) hg ho)
      (fun V V' => oppositePath_add hg) (fun c V hV => oppositePath_comp_add hg hV c) hu hu0
        (fun r => tendsto_atTop_add_left_of_le' _ (-r)
          (eventually_prod_principal_iff.2 (.of_forall fun _ _ h => h.1)) tendsto_fst)
        hA hφ hA' hφ' hAl hφl hR h hb

/-- **Pair operators along a path of pairs.** Let the change of the pair be a continuous function of
a function that converges at both ends, and let there be estimates for all pairs. If the operator at
the first pair is invertible together with the products with the fields `W i`, and if its static
limits are so, then this is true for all pairs. -/
theorem exists_isPairPath {R : PathOperator (Completion (SmoothSection D.pairs))} (hR : IsGreen R)
    {b₀ : ℝ →ᵇ D.ZeroTerm} {A φ : unitInterval → ℝ → D.Slice → ℍ[ℝ]}
    (h : IsPairOperator he u (D.oppositePath g) R b₀ (A 0) (φ 0))
    (hA : ∀ s, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A s p.1 p.2)
    (hφ : ∀ s, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ s p.1 p.2)
    {F : Type*} [UniformSpace F] {d : ℝ → D.Slice → F}
    (hd : Continuous fun p : ℝ × D.Slice => d p.1 p.2) {x y : D.Slice → F}
    (hx : TendstoUniformly d x atBot) (hy : TendstoUniformly d y atTop)
    {a c : unitInterval → D.Slice → F → ℍ[ℝ]}
    (ha : Continuous fun p : unitInterval × D.Slice × F => a p.1 p.2.1 p.2.2)
    (hc : Continuous fun p : unitInterval × D.Slice × F => c p.1 p.2.1 p.2.2)
    (hA' : ∀ s t y, A s t y - A 0 t y = a s y (d t y))
    (hφ' : ∀ s t y, φ s t y - φ 0 t y = c s y (d t y))
    {k : ℕ} {W : Fin k → ℝ → D.Slice → SpinorPair} (hW : ∀ i, IsTestField univ (W i))
    (hC : ∀ s, ∃ C, ∀ V, IsTestField univ V → pathMean e V ≤
      C * (pathMean e (pathHessian he u 1 (A s) (φ s) V) +
        ‖fun i => ∫ p : ℝ × D.Slice, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖))
    {β β' : D.ZeroTerm} (hβ : Tendsto b₀ atBot (𝓝 β)) (hβ' : Tendsto b₀ atTop (𝓝 β'))
    (hi : (greenOperator R (.const ℝ β)).IsInvertible)
    (hi' : (greenOperator R (.const ℝ β')).IsInvertible)
    (hS : (borderedBy (p := 0) (greenOperator R b₀) ![]
      (fun i => innerSL ℝ (D.oppositePath g (W i)) ∘L R) 0).IsInvertible) :
    ∃ (b : unitInterval → ℝ →ᵇ D.ZeroTerm) (p q : unitInterval → D.ZeroTerm),
      IsPairPath he u (D.oppositePath g) R W A φ b p q ∧ b 0 = b₀ ∧ p 0 = β ∧ q 0 = β' := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have hn := (contMDiff_direction he u hu hu0).continuous
  obtain ⟨L, hL, hL'⟩ := exists_continuous_fieldTerm
  obtain ⟨E, hE, hE', hE''⟩ := exists_boundedPaths hd hx hy
    (Φ := fun s y f => L (direction he u y, a s y f, c s y f))
    (hL.comp ((hn.comp (continuous_fst.comp continuous_snd)).prodMk (ha.prodMk hc)))
  have h0 (t : ℝ) : E 0 t = 0 := ContinuousMap.ext fun y => ContinuousLinearMap.ext fun V => by
    rw [hE', ← hA', ← hφ', sub_self, sub_self]
    refine (hL' ..).trans ?_
    simp [VortexSurface.fieldTerm]
  refine (exists_oppositeTerm hg).elim fun N hN => ?_
  obtain ⟨b, p, q, hb, hbc, hp, hq, hb0, hp0, hq0, ht⟩ := exists_limits N hE h0
    (fun s => ⟨(hE'' s).1.imp fun _ h => h.2, (hE'' s).2.imp fun _ h => h.2⟩) hβ hβ'
  have h1 (s : unitInterval) : IsPairOperator he u (D.oppositePath g) R (b s) (A s) (φ s) := by
    rw [hb]
    refine h.add (fun V V' => inner_oppositePath (he := he) hg ho) hu hu0 (hA 0) (hφ 0)
      (fun V V' => oppositePath_add hg) (dense_oppositePath hg) (hA s) (hφ s)
        fun V hV => hN hV ?_ fun t y => ?_
    · exact hV.of_eq_zero (contMDiff_fieldTerm hu hu0 (A := fun t y => A s t y - A 0 t y)
        (φ := fun t y => φ s t y - φ 0 t y) ((hA s).sub (hA 0)) ((hφ s).sub (hφ 0)) hV.1 1)
          fun t y h => by simp [VortexSurface.fieldTerm, h]
    · rw [hE', hA', hφ', hL']
  have h2 (s : unitInterval) : ∃ C, ∀ f, ‖R f‖ ≤ C * (‖greenOperator R (b s) f‖ +
      ‖fun i => ⟪D.oppositePath g (W i), R f⟫‖) :=
    (hC s).imp fun C hC => (h1 s).norm_apply_le (fun V V' => inner_oppositePath (he := he) hg ho)
      hu hu0 (hA s) (hφ s) hW hC
  refine ⟨b, p, q, ⟨⟨hbc, hp, hq⟩, h1, ht, fun s => ⟨?_, ?_, ?_⟩⟩, hb0, hp0, hq0⟩
  · exact hR.isInvertible_const_of_path hbc h2
      (fun t => tendsto_atBot_add_const_left _ t tendsto_id) atBot_le_cocompact
        (fun s => (ht s).1) (by rwa [hp0]) s
  · exact hR.isInvertible_const_of_path hbc h2
      (fun t => tendsto_atTop_add_const_left _ t tendsto_id) atTop_le_cocompact
        (fun s => (ht s).2) (by rwa [hq0]) s
  · exact isInvertible_borderedBy_of_path hbc h2 (by rwa [hb0]) s

end FurtherProofs.MonopoleKnot.SliceDatum
