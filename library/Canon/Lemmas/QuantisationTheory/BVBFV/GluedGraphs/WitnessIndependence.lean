/-
Any two witnesses of a glued average differ by an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearSubstitution
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessReduction
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Symmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualShear

/-!
# Independence of the witness of a glued average

Read in a space of residual fields of the glued manifold with the coordinates and representatives
of the two pieces and the differential of the seam, every fibre integral of the exponential of
the seam times a closed series differs from the average of the series along a reduction, with any
homotopy tensor, by a value of the operator of the master equation.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_of_witness`: **independence of the witness.**
-/

open scoped Manifold ContDiff Classical Matrix
open Module _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
  {U : ResidualSpace P} {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  (hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r))

omit [Fintype ι] in
/-- The entries of an identification between one component do not depend on it. -/
theorem identificationMatrix_component (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)
    (k : Bool) (i j : ι) (t : c.gaugeData.Res) (w : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    identificationMatrix c₁ c₂ c ι Φ (k, i, t) (k, i, w) =
      identificationMatrix c₁ c₂ c ι Φ (k, j, t) (k, j, w) := by
  obtain ⟨p, a⟩ := t
  obtain ⟨p', b⟩ | ⟨p', b⟩ := w <;> cases k <;> simp [identificationMatrix]

omit [Fintype ι] in
/-- A row of `1 + H` against a column. -/
theorem sum_one_add_mul {R : Type} [Fintype R] [DecidableEq R] (H : Matrix R R ℝ) (f : R → ℝ)
    (t : R) : ∑ u, ((1 : Matrix R R ℝ) t u + H t u) * f u = f t + ∑ u, H t u * f u := by
  simp [Matrix.one_apply, add_mul, Finset.sum_add_distrib]

variable [Nonempty ι] {V : Interaction n P.M ι}

/-- **Independence of the witness.** -/
theorem exists_primitive_of_witness (hn : n ≠ 0)
    (hD : ∀ r s, U.differential r s = chiDifferential G c₁ c₂ (σ r) (σ s))
    (hA₁ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inl k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inl k))).1 x v =
        c₁.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    (hA₀ : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inr k))).1 = 0)
    (hA₂ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inr k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
          (U.chi (σ.symm (Sum.inr k))).1 x v =
        c₂.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hR₀ : PowerSeries.coeff 0 (R []) ≠ 0)
    (hdeg₀ : HasDegree 0 (comap (pairCoordinates G c₁ c₂ U σ hσ) R))
    (hvan : ∀ K w, ∃ m, VanishesBeyond K w m (comap (pairCoordinates G c₁ c₂ U σ hσ) R))
    (hmaster : feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ) R) = 0)
    {Ψ₀ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing}
    (hΨ : IsResidualPushforward G c₁ c₂ c (mul (exp (seamQuadratic G c₁ c₂)) R) Ψ₀) :
    ∃ M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ,
      IsResidualReduction U (ResidualSpace.ofBases c) M ∧
      ∀ (C : Matrix (Bool × ι × U.Res) (Bool × ι × U.Res) ℝ),
        IsHomotopyTensor U (ResidualSpace.ofBases c) M C →
        ∀ Ψ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing,
          (∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
            (mul (exp (ResidualSpace.ofBases c).residualAction)
              (comap (substitutionMap (componentMatrix ι M))
                (contractionExp C N (comap (pairCoordinates G c₁ c₂ U σ hσ) R))) l)) →
          ∃ ξ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing,
            ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing ∧
            HasDegree (-1) ξ ∧
            (IsWordSymmetric U.gaugeData (comap (pairCoordinates G c₁ c₂ U σ hσ) R) →
              IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ) ∧
            masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
              P.boundaryOrientation ξ = Ψ₀ - Ψ := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, hav⟩ :=
    exists_average_of_witness G c₁ c₂ c hσ hD hR hR₂ hR₀ hvan hΨ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let Mw : Bool → c.gaugeData.Res → U.Res → ℝ := fun k t r =>
    identificationMatrix c₁ c₂ c ι Φ (k, i₀, t) (k, i₀, σ r)
  have hMw : ∀ (k : Bool) (i : ι) t r,
      Mw k t r = identificationMatrix c₁ c₂ c ι Φ (k, i, t) (k, i, σ r) :=
    fun k i t r => identificationMatrix_component c₁ c₂ c Φ k i₀ i t _
  -- the rows of the identification are killed by the differential
  have hzero : ∀ (k : Bool) (t : c.gaugeData.Res) (s : U.Res),
      ∑ r, Mw k t r * (if k then U.differential r s else U.differential s r) = 0 := by
    intro k t s
    have hdg : ∀ r, U.deg r ≠ c.gaugeData.deg t → Mw k t r = 0 := fun r hr => by
      obtain ⟨p, a⟩ := t
      have hs := hσ r
      simp only [Mw]
      generalize σ r = w at hs
      obtain ⟨p', j⟩ | ⟨p', j⟩ := w <;> cases k <;>
        simp [identificationMatrix, show p' ≠ p from fun e => hr (hs.trans (congrArg Fin.val e))]
    set y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) := (!k, i₀, σ s)
    have h := (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ (k, i₀, t) y).1
    let E := (Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr σ)
    rw [← Equiv.sum_comp E] at h
    have hterm : ∀ z : Bool × ι × U.Res, identificationMatrix c₁ c₂ c ι Φ (k, i₀, t) (E z) *
        seamMatrix G c₁ c₂ (E z) y =
        componentMatrix ι Mw (k, i₀, t) z * U.actionCoefficient z (!k, i₀, s) := fun z => by
      rw [actionCoefficient_eq_seamMatrix G c₁ c₂ U σ (fun r => (hσ r).symm) hD]
      exact congrArg (· * _) (identificationMatrix_eq_componentMatrix c₁ c₂ c σ
        (fun k i t r => (hMw k i t r).symm) _ _)
    rw [Finset.sum_congr rfl fun z _ => hterm z, Fintype.sum_prod_type, Finset.sum_eq_single k,
      Fintype.sum_prod_type, Finset.sum_eq_single i₀] at h
    · simp only [componentMatrix, and_self, if_true] at h
      cases k
      · simp only [Bool.not_false, ResidualSpace.actionCoefficient, if_true, Bool.false_eq_true,
          if_false] at h ⊢
        rw [← Finset.sum_congr rfl fun r _ => mul_left_comm _ (Mw false t r) _,
          ← Finset.mul_sum] at h
        exact (mul_eq_zero.1 h).resolve_left (by simp)
      · simp only [Bool.not_true, ResidualSpace.actionCoefficient, if_true] at h ⊢
        have hsign : ∀ r, Mw true t r *
            (koszulSign ℝ (1 - (U.deg r : ℤ)) ((U.deg s : ℤ) - 2) *
              ((((1 - (U.deg r : ℤ)) * ((n : ℤ) + 1 - U.deg r)).negOnePow : ℤ) *
                U.differential r s)) =
            (koszulSign ℝ (1 - (c.gaugeData.deg t : ℤ)) ((U.deg s : ℤ) - 2) *
              (((1 - (c.gaugeData.deg t : ℤ)) *
                ((n : ℤ) + 1 - c.gaugeData.deg t)).negOnePow : ℤ)) *
              (Mw true t r * U.differential r s) := fun r => by
          by_cases hr : U.deg r = c.gaugeData.deg t
          · rw [hr]
            ring
          · rw [hdg r hr]
            ring
        rw [Finset.sum_congr rfl fun r _ => hsign r, ← Finset.mul_sum] at h
        exact (mul_eq_zero.1 h).resolve_left (by simp [koszulSign])
    · exact fun j _ hj => Finset.sum_eq_zero fun u _ => by simp [componentMatrix, Ne.symm hj]
    · exact fun hm => absurd (Finset.mem_univ _) hm
    · exact fun k' _ hk => Finset.sum_eq_zero fun u _ => by simp [componentMatrix, Ne.symm hk]
    · exact fun hm => absurd (Finset.mem_univ _) hm
  obtain ⟨h, M, hdeg, hh, hM, htrue, hfalse⟩ := exists_reduction_identificationMatrix G c₁ c₂ c U σ
    hσ hA₁ hA₀ hA₂ hb₁ hb₂ hb hΦ Mw hMw (fun t s => hzero true t s) fun t s => hzero false t s
  refine ⟨M, hM, fun Cs hCs Ψs hΨs => ?_⟩
  let W' := ResidualSpace.ofBases c
  let G' : GaugeData n P.M P.N := { W'.gaugeData with eta := U.propagator }
  let Sh : Bool → W'.Res → W'.Res → ℝ := fun k t r =>
    (1 : Matrix W'.Res W'.Res ℝ) t r + shearMatrix (G := G') h k t r
  obtain ⟨C, Ψ, hC, hΨm, hΨd, hlim, rfl⟩ := hav M Sh
    (fun k t r => (1 - shearMatrix (G := G') h k : Matrix W'.Res W'.Res ℝ) t r) hM
    (fun k t u hu => (congrArg₂ (· + ·)
      (Matrix.one_apply_ne fun e => hu (congrArg W'.deg e).symm)
      (shearMatrix_eq_zero (G := G') h hdeg k (Ne.symm hu))).trans (add_zero _))
    (fun k t v => by
      have h1 : (1 - shearMatrix (G := G') h k : Matrix W'.Res W'.Res ℝ) *
          (1 + shearMatrix (G := G') h k) = 1 := by
        rw [sub_mul, one_mul, mul_add, mul_one, shearMatrix_mul_self (G := G') h hh, add_zero,
          add_sub_cancel_right]
      exact ((Matrix.mul_apply (M := (1 - shearMatrix (G := G') h k : Matrix W'.Res W'.Res ℝ))
        (N := 1 + shearMatrix (G := G') h k)).symm.trans (congrFun (congrFun h1 t) v)).trans
          Matrix.one_apply)
    fun k i t r => by
      rw [← hMw]
      cases k
      · refine ((hfalse t r).trans ((sub_eq_add_neg _ _).trans (congrArg (_ + ·) ?_))).trans
          (sum_one_add_mul (shearMatrix (G := G') h false) (fun u => M false u r) t).symm
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => (neg_mul _ _).symm
      · exact (htrue t r).trans
          (sum_one_add_mul (shearMatrix (G := G') h true) (fun u => M true u r) t).symm
  have hX := comap_mem (pairCoordinates G c₁ c₂ U σ hσ) hR
  obtain ⟨ξ₁, hag₁, hmem₁, hdeg₁, -, heq₁⟩ := exists_primitive_sub_contractionExp_of_master hn hX
    hdeg₀ hmaster hvan hM hCs hC hΨs hlim
  obtain ⟨ξ₂, hmem₂, hdeg₂, hsym₂, heq₂⟩ := exists_primitive_shear (G := G') hdeg hh V
    P.isClopen_aPart hn P.boundaryOrientation hΨm (hΨd hdeg₀)
    (masterOperator_eq_zero_of_contractionExp hn hM hC hX hmaster hvan hlim)
  refine ⟨ξ₁ + ξ₂, Submodule.add_mem _ hmem₁ hmem₂,
    fun l hl => by rw [Pi.add_apply, hdeg₁ l hl, hdeg₂ l hl, add_zero], fun hw => ?_, ?_⟩
  · intro pre post inA u v a b q α
    simp only [Pi.add_apply, mul_add]
    rw [isWordSymmetric_of_eventuallyAgree_primitiveTerm hw hag₁ pre post inA u v a b q α]
    exact congrArg (_ + ·) (hsym₂ (isWordSymmetric_of_eventually_contractionExp hw hlim)
      pre post inA u v a b q α)
  have hadd := masterOperator_sum V P.isClopen_aPart hn P.boundaryOrientation (G := G')
    (Finset.univ : Finset Bool) fun k => bif k then ξ₁ else ξ₂
  simp only [Fintype.sum_bool, cond_true, cond_false] at hadd
  refine hadd.trans ?_
  have hSh : comap (substitutionMap (componentMatrix ι Sh)) Ψ =
      comap (shearMap (G := G') ι h) Ψ := by
    funext l
    refine (Eq.trans ?_
      (comap_shearMap_eq_substitutionMap (W := W') (h := h) hdeg hΨm l).symm).trans ?_
    · rfl
    · refine congrArg (fun L : GradedMap (W'.gaugeData.variables ι) (W'.gaugeData.variables ι) 0 =>
        comap L Ψ l) ?_
      unfold shearMap
      congr 1
      funext x
      rcases x with ⟨_, _, _⟩ | _ <;> rfl
  rw [heq₁, heq₂, hSh]
  abel

end QuantisationTheory.BVBFV
