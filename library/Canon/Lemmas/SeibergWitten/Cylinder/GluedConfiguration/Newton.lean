/-
The gauge fixed equations near an approximate monopole.
-/
import Canon.Lemmas.Analysis.LongNeck.QuadraticZero
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# Newton's step at an approximate monopole

At a configuration `c` the gauge fixed equations of a triple `J = (h, f)` are those of `c + h` with
the column of `f` and the condition of the slice added: residual, linearised operator at `c` and
part of degree two.  If the operator is invertible and the embedding of `L²_1` in `L⁴` is bounded,
a small residual gives exactly one small solution, by constants which do not see the manifold.
This is what is applied to glued configurations on ever longer necks.

## Main definitions

* `SeibergWitten.Cylinder.IsGaugedZero`: a solution of the gauge fixed equations.

## Main results

* `SeibergWitten.Cylinder.existsUnique_isGaugedZero`: Newton's step.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Pairs as Euclidean triples. -/
def pairToTripleSpace : C₇ →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple

/-- The bound of the part of degree two on triples, the same for all framed manifolds. -/
def quadraticConstant : ℝ :=
  ‖pairToTripleSpace‖ * exists_norm_monopoleQuadratic_le.choose * ‖tripleToPair‖ ^ 2

/-- It is not negative. -/
theorem quadraticConstant_nonneg : 0 ≤ quadraticConstant :=
  mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    exists_norm_monopoleQuadratic_le.choose_spec.1) (sq_nonneg _)

/-- A bilinear map composed with linear maps. -/
theorem exists_bilinearComp {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : X →L[ℝ] X →L[ℝ] Z) (C : Y →L[ℝ] X)
    (P : Z →L[ℝ] W) : ∃ B : Y →L[ℝ] Y →L[ℝ] W, ∀ J K, B J K = P (Q (C J) (C K)) :=
  ⟨(ContinuousLinearMap.compL ℝ Y Z W P).comp (Q.bilinearComp C C), fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The triple `J` solves the gauge fixed equations at `c`. -/
def IsGaugedZero (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he)
    (J : ↥(frameSobolevJets V₈ he)) : Prop :=
  ∀ᵐ y ∂frameVolume e,
    pairToTriple (seibergWittenAt he u η y (c.1 y) + monopoleQuadratic (direction he u y)
      (tripleToPair (J.1 y).1) (tripleToPair (J.1 y).1)) +
      linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y) = 0

variable {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [T2Space M] [CompactSpace M] in
/-- The bound of the part of degree two on triples. -/
theorem norm_le_of_ae_eq_monopoleQuadratic {he : IsLocalFrameOn I E ∞ e univ} {S : ℝ}
    (hS0 : 0 ≤ S) {J K : ↥(frameSobolevJets V₈ he)}
    (hJ : eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    (hK : eLpNorm (fun y => (K.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖K‖))
    {v : Lp TripleSpace 2 (frameVolume e)}
    (hv : v =ᵐ[frameVolume e] fun y => pairToTripleSpace
      (monopoleQuadratic (direction he u y) (tripleToPair (J.1 y).1) (tripleToPair (K.1 y).1))) :
    ‖v‖ ≤ quadraticConstant * S ^ 2 * ‖J‖ * ‖K‖ := by
  obtain ⟨hK0, hKb⟩ := exists_norm_monopoleQuadratic_le.choose_spec
  set f : M → V₈ := fun y => (J.1 y).1
  set g : M → V₈ := fun y => (K.1 y).1
  have hfm : AEStronglyMeasurable f (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)
  have hgm : AEStronglyMeasurable g (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable K.1)
  have hpt : ∀ᵐ y ∂frameVolume e, ‖v y‖ ≤ quadraticConstant * ‖‖f y‖ * ‖g y‖‖ := by
    filter_upwards [hv] with y hy
    rw [hy, norm_mul, norm_norm, norm_norm]
    calc ‖pairToTripleSpace (monopoleQuadratic (direction he u y) (tripleToPair (J.1 y).1)
          (tripleToPair (K.1 y).1))‖
        ≤ ‖pairToTripleSpace‖ * (exists_norm_monopoleQuadratic_le.choose *
            (‖tripleToPair‖ * ‖f y‖ * (‖tripleToPair‖ * ‖g y‖))) :=
          pairToTripleSpace.le_opNorm_of_le ((hKb _ (norm_direction_le_one he u y) _ _).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul (tripleToPair.le_opNorm _)
              (tripleToPair.le_opNorm _) (norm_nonneg _) (by positivity)) hK0))
      _ = _ := by simp only [quadraticConstant]; ring
  have h4 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four
  have hfg : eLpNorm (fun y => ‖f y‖ * ‖g y‖) 2 (frameVolume e) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 4 (frameVolume e) * eLpNorm g 4 (frameVolume e) :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hfm hgm (fun a b => ‖a‖ * ‖b‖) 1
      (ae_of_all _ fun y => by simp)
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (mul_nonneg
    quadraticConstant_nonneg (sq_nonneg S)) (norm_nonneg J)) (norm_nonneg K)) ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2).trans ?_
  refine (mul_le_mul' le_rfl (hfg.trans (mul_le_mul' (mul_le_mul' le_rfl hJ) hK))).trans
    (le_of_eq ?_)
  rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul quadraticConstant_nonneg]
  congr 1
  ring


/-- The part of degree two on triples as a bilinear map with the uniform bound. -/
theorem exists_gaugedQuadratic (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖)) :
    ∃ B : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e),
      (∀ J K, B J K =ᵐ[frameVolume e] fun y => pairToTripleSpace
        (monopoleQuadratic (direction he u y) (tripleToPair (J.1 y).1) (tripleToPair (K.1 y).1))) ∧
      ∀ J K, ‖B J K‖ ≤ quadraticConstant * S ^ 2 * ‖J‖ * ‖K‖ := by
  obtain ⟨Q', hQ'⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  obtain ⟨C, hC⟩ := exists_jetComp he tripleToPair
  obtain ⟨B, hBeq⟩ := exists_bilinearComp Q' C
    (pairToTripleSpace.compLpL 2 (frameVolume e))
  have hB : ∀ J K, B J K =ᵐ[frameVolume e] fun y => pairToTripleSpace
      (monopoleQuadratic (direction he u y) (tripleToPair (J.1 y).1) (tripleToPair (K.1 y).1)) := by
    intro J K
    filter_upwards [pairToTripleSpace.coeFn_compLp (Q' (C J) (C K)), hQ' (C J) (C K), hC J, hC K]
      with y h1 h2 h3 h4
    rw [hBeq]
    show pairToTripleSpace.compLp (Q' (C J) (C K)) y = _
    rw [h1, h2, h3, h4]
  exact ⟨B, hB, fun J K => norm_le_of_ae_eq_monopoleQuadratic hS0 (hS J) (hS K) (hB J K)⟩

omit [T2Space M] [CompactSpace M] in
/-- The gauge fixed equations as an equation in `L²`. -/
theorem isGaugedZero_iff {he : IsLocalFrameOn I E ∞ e univ} {c : Configuration he}
    {J : ↥(frameSobolevJets V₈ he)} {a t b : Lp TripleSpace 2 (frameVolume e)}
    (ha : a =ᵐ[frameVolume e] fun y => pairToTripleSpace (seibergWittenAt he u η y (c.1 y)))
    (ht : t =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y)))
    (hb : b =ᵐ[frameVolume e] fun y => pairToTripleSpace (monopoleQuadratic (direction he u y)
      (tripleToPair (J.1 y).1) (tripleToPair (J.1 y).1))) :
    a + t + b = 0 ↔ IsGaugedZero he u η c J := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor <;> intro h
  · filter_upwards [h, Lp.coeFn_add (a + t) b, Lp.coeFn_add a t, ha, ht, hb]
      with y h0 h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, Pi.zero_apply] at h0
    refine tripleEquiv.map_eq_zero_iff.1 ?_
    simp only [pairToTripleSpace, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_add] at h0 ⊢
    rw [← h0]
    abel
  · filter_upwards [h, Lp.coeFn_add (a + t) b, Lp.coeFn_add a t, ha, ht, hb]
      with y h0 h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
    have h6 := congrArg tripleEquiv h0
    simp only [pairToTripleSpace, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_add, map_zero] at h6 ⊢
    rw [Pi.zero_apply, ← h6]
    abel

/-- **Newton's step**: with `‖T⁻¹‖ ≤ c₀`, the embedding in `L⁴` bounded by `S`, a radius `r` below
the threshold and a residual below it, there is exactly one solution of norm at most `r`. -/
theorem existsUnique_isGaugedZero (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e))
    {c : Configuration he}
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y)))
    (hsurj : Function.Surjective T) {c₀ S r : ℝ} (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r)
    (hinv : ∀ J, ‖J‖ ≤ c₀ * ‖T J‖)
    (hS0 : 0 ≤ S) (hS : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    (hsmall : 4 * (c₀ * (quadraticConstant * S ^ 2) * r) ≤ 1)
    (hres : 2 * (c₀ * (‖pairToTripleSpace‖ *
      (eLpNorm (fun y => seibergWittenAt he u η y (c.1 y)) 2 (frameVolume e)).toReal)) ≤ r) :
    ∃! J : ↥(frameSobolevJets V₈ he), ‖J‖ ≤ r ∧ IsGaugedZero he u η c J := by
  obtain ⟨Q, D, -, -, hF⟩ := exists_monopoleMap hE he hu.1 hu.2
  obtain ⟨F, hF0, -, -⟩ := hF η hη
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨B, hB, hBn⟩ := exists_gaugedQuadratic hE he hu hS0 hS
  set a : Lp TripleSpace 2 (frameVolume e) := pairToTripleSpace.compLp (F c)
  have ha : a =ᵐ[frameVolume e]
      fun y => pairToTripleSpace (seibergWittenAt he u η y (c.1 y)) := by
    filter_upwards [pairToTripleSpace.coeFn_compLp (F c), (hF0 c).1] with y h1 h2
    rw [h1, h2]
  have han : ‖a‖ ≤ ‖pairToTripleSpace‖ *
      (eLpNorm (fun y => seibergWittenAt he u η y (c.1 y)) 2 (frameVolume e)).toReal := by
    refine (pairToTripleSpace.norm_compLp_le (F c)).trans_eq ?_
    rw [Lp.norm_def, eLpNorm_congr_ae (hF0 c).1]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun J hJ => by
    have h := hinv J
    rw [hJ, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  set L := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have hL : ∀ w, ‖L.symm w‖ ≤ c₀ * ‖w‖ := fun w => by
    have h := hinv (L.symm w)
    rwa [show T (L.symm w) = w from L.apply_symm_apply w] at h
  have hiff : ∀ J, a + L J + B J J = 0 ↔ IsGaugedZero he u η c J := fun J =>
    isGaugedZero_iff ha (hT J) (hB J J)
  obtain ⟨J, hJn, hJ0, huniq⟩ := LongNeck.existsUnique_zero_of_quadratic a L B hc₀ hr hL hBn
    (mul_nonneg quadraticConstant_nonneg (sq_nonneg S)) hsmall
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left han hc₀) two_pos.le).trans hres)
  refine ⟨J, ⟨?_, (hiff J).1 hJ0⟩, fun K hK => huniq K hK.1 ((hiff K).2 hK.2)⟩
  exact hJn.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left han hc₀)
    two_pos.le).trans hres)

end SeibergWitten.Cylinder
