/-
Stokes' formula with a cutoff on one factor of two points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitFace
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterWeight
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorDifferential
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Faces

/-!
# Cutting off a form at two points

A form smooth on the two-point space times a function vanishing near the diagonal is smooth.  In
a product of regular factors the differential of the cut-off factor tends to that of the factor
less the faces of the strata containing its two points.

## Main definitions

* `QuantisationTheory.BVBFV.pairCutoff`: the function.
* `QuantisationTheory.BVBFV.cutoffForm`: the form cut off.

## Main results

* `QuantisationTheory.BVBFV.isSmoothForm_cutoffForm`
* `QuantisationTheory.BVBFV.tendsto_integral_cutoffFactor`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {A : Type} [Fintype A] (e : A → P.M → ℝ)

/-- The cutoff at scale `ε` of the distance of two points measured by the functions `e`. -/
def pairCutoff (ε : ℝ) (z : P.M × P.M) : ℝ :=
  faceCutoff ε (∑ a, (e a z.1 - e a z.2) ^ 2)

/-- A form cut off near the diagonal. -/
def cutoffForm {q : ℕ} (ε : ℝ) (lam : P.PairForm q) : P.PairForm q :=
  fun z => pairCutoff e ε z • lam z

/-- The cutoff is at most one. -/
theorem abs_pairCutoff_le (ε : ℝ) (z : P.M × P.M) : |pairCutoff e ε z| ≤ 1 :=
  abs_faceCutoff_le _ _

variable (he : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a))

include he

/-- The cutoff is smooth. -/
theorem contMDiff_pairCutoff (ε : ℝ) :
    ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ℝ) ∞ (pairCutoff e ε) := by
  have h : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, A → ℝ) ∞
      fun z : P.M × P.M => fun a => e a z.1 - e a z.2 :=
    contMDiff_pi_space.2 fun a => ((he a).comp contMDiff_fst).sub ((he a).comp contMDiff_snd)
  exact ((contDiff_faceCutoff ε).comp (ContDiff.sum fun a _ =>
    ((contDiff_apply ℝ ℝ a).pow 2))).contMDiff.comp h

/-- It vanishes near the diagonal. -/
theorem eventually_pairCutoff_eq_zero (ε : ℝ) (z : P.M × P.M) (hz : z.1 = z.2) :
    ∀ᶠ z' in 𝓝 z, pairCutoff e ε z' = 0 := by
  have hc : Continuous fun z : P.M × P.M => (∑ a, (e a z.1 - e a z.2) ^ 2) / ε ^ 2 :=
    (continuous_finsetSum _ fun a _ => (((he a).continuous.comp continuous_fst).sub
      ((he a).continuous.comp continuous_snd)).pow 2).div_const _
  have h0 : (∑ a, (e a z.1 - e a z.2) ^ 2) / ε ^ 2 = 0 := by
    rw [Finset.sum_eq_zero fun a _ => by rw [hz, sub_self, zero_pow two_ne_zero], zero_div]
  filter_upwards [(hc.tendsto z).eventually_lt_const (h0.trans_lt zero_lt_one)] with z' h
  exact faceCutoff_eq_zero h.le

/-- The cut-off form is smooth. -/
theorem isSmoothForm_cutoffForm {q : ℕ} (ε : ℝ) {lam : P.PairForm q}
    (hlam : IsSmoothOnTwoPoints P lam) :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε lam) := by
  refine IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (U := {z : P.M × P.M | z.1 ≠ z.2})
    (fun z hz => hlam.contDiffWithinAt z hz.2) (contMDiff_pairCutoff e he ε) fun z hz hd => ?_)
  exact notMem_tsupport_iff_eventuallyEq.2 (eventually_pairCutoff_eq_zero e he ε z hd) hz

omit [Fintype A] in
/-- A weight on configurations that reads the cutoff at two of their points. -/
theorem exists_pairWeight [Fintype A] {k m : ℕ} (p p' : Fin k ⊕ Fin m) (ε : ℝ) :
    ∃ φ : PointFunction k m P.M P.N, φ.IsSmooth (n := n) ∧ ∀ x y, φ.eval P.incl x y =
      pairCutoff e ε (configurationPoint P.incl x y p, configurationPoint P.incl x y p') := by
  set E := (Fintype.equivFin A).symm
  obtain ⟨Q, hQ, hQe⟩ := exists_squareSum (P := P) (k := k) (m := m)
    (fun i => .point p (e (E i))) (fun i => .point p' (e (E i))) (fun _ => he _) (fun _ => he _)
  refine ⟨Q.comp (faceCutoff ε), hQ.comp (contDiff_faceCutoff ε), fun x y => ?_⟩
  rw [PointFunction.eval_comp, hQe, pairCutoff]
  exact congrArg (faceCutoff ε) (E.sum_comp fun a =>
    (e a (configurationPoint P.incl x y p) - e a (configurationPoint P.incl x y p')) ^ 2)

omit he

variable (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x')

include hinj in
/-- Off the diagonal it tends to one. -/
theorem tendsto_pairCutoff {z : P.M × P.M} (hz : z.1 ≠ z.2) :
    Tendsto (fun ε => pairCutoff e ε z) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_faceCutoff ?_
  obtain ⟨a, ha⟩ := not_forall.1 fun h => hz (hinj _ _ h)
  exact Finset.sum_pos' (fun b _ => sq_nonneg _)
    ⟨a, Finset.mem_univ a, pow_two_pos_of_ne_zero (sub_ne_zero.2 ha)⟩

variable {k m : ℕ} {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}
  {i : Fin S.length} {p p' : Fin k ⊕ Fin m} {q : ℕ} {lam : P.PairForm q}

omit [Fintype A] in
/-- The product is homogeneous in a factor of two points. -/
theorem wedgeValue_valueList_set_pair (L : List (PointFactor n k m P.M P.N)) (j : ℕ)
    (hj : j < L.length) (f : P.M × P.M → ℝ) (x : Fin k → P.M) (y : Fin m → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n k m) :
    wedgeValue (valueList G
        (L.set j (PointFactor.pair p p' q ((fun z => f z • lam z) : P.PairForm q))) x y) w =
      f (configurationPoint G.incl x y p, configurationPoint G.incl x y p') *
        wedgeValue (valueList G (L.set j (PointFactor.pair p p' q lam)) x y) w := by
  simp only [valueList, List.set_eq_take_append_cons_drop, if_pos hj, List.map_append,
    List.map_cons]
  exact wedgeValue_smul (V := ConfigurationVector n k m) _ _
    (f (configurationPoint G.incl x y p, configurationPoint G.incl x y p'))
    (PointFactor.value G x y (PointFactor.pair p p' q lam)) w

/-- The term of the differential with one factor differentiated. -/
def differentiatedTerm (G : GaugeData n P.M P.N) (S : List (PointFactor n k m P.M P.N))
    (i : Fin S.length) (x : Fin k → P.M) (y : Fin m → P.N)
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) : ℂ :=
  (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
    (wedgeValue (valueList G (S.set i ((S.get i).differential G)) x y) w : ℂ)

variable (hn : n = 0 → m ≤ 1) (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hS : ∀ j ∈ S, j.IsRegular)
  (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
  (hmeet : ∀ j ∈ S, ∀ b b', j.pointPair = some (Sum.inr b, Sum.inr b') →
    ∀ y : Fin m → P.N, y b = y b' →
      ∃ b₀ q f, PointFactor.boundary b₀ q f ∈ S ∧ ∀ᶠ z in 𝓝 (y b₀), f z = 0)
  (hget : S.get i = PointFactor.pair p p' q lam)

omit [Fintype A] in
include hS hget in
/-- The two points of the factor differ and its form is smooth on the two-point space. -/
theorem ne_and_smooth_of_get : p ≠ p' ∧ IsSmoothOnTwoPoints P lam := by
  have h : (PointFactor.pair p p' q lam : PointFactor n k m P.M P.N).IsRegular :=
    hget ▸ hS _ (List.get_mem S i)
  exact h

include hincl heta hS hdeg hmeet hget he in
/-- Where the points are distinct the term of the cut-off factor is the differential of the cutoff
against the product plus the cutoff times the term of the factor. -/
theorem differentiatedTerm_cutoff (ε : ℝ) {φ : PointFunction k m P.M P.N}
    (hφ : φ.IsSmooth (n := n))
    (hφe : ∀ x y, φ.eval P.incl x y =
      pairCutoff e ε (configurationPoint P.incl x y p, configurationPoint P.incl x y p'))
    {x : Fin k → P.M} {y : Fin m → P.N} (hx : Injective x) (hy : Injective y)
    (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) :
    (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
        (wedgeValue (valueList G (S.set i (PointFactor.pair p p' (q + 1)
          (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε lam)))) x y) w : ℂ) =
      covectorProduct G S φ x y w + (φ.eval G.incl x y : ℂ) * differentiatedTerm G S i x y w := by
  classical
  obtain ⟨hpp, hlam⟩ := ne_and_smooth_of_get hS hget
  set pc : PointFactor n k m P.M P.N := PointFactor.pair p p' q (cutoffForm e ε lam)
  set Sε := S.set i pc with hSε
  have hlen : Sε.length = S.length := List.length_set
  have hcp : Injective (configurationPoint G.incl x y) :=
    injective_configurationPoint_of_isInteriorPoint hincl hx hy hxi
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hincl ▸ P.smooth_incl
  have hSεr : ∀ j ∈ Sε, j.IsRegular := fun j hj => by
    rcases List.mem_or_eq_of_mem_set hj with h | rfl
    · exact hS j h
    · exact ⟨hpp, isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_cutoffForm e he ε hlam)⟩
  have hdegs : Sε.map PointFactor.degree = S.map PointFactor.degree := by
    rw [hSε, List.map_set]
    refine List.ext_getElem (by simp) fun j hj hj' => ?_
    rw [List.getElem_set]
    split_ifs with h
    · subst h
      simp only [List.getElem_map]
      rw [show S[i.1] = PointFactor.pair p p' q lam from hget]
      rfl
    · rfl
  have hne : ∀ {L : List (PointFactor n k m P.M P.N)}, (∀ j ∈ L, j.IsRegular) →
      ∀ j ∈ L, ∀ a a', j.pointPair = some (a, a') →
        configurationPoint G.incl x y a ≠ configurationPoint G.incl x y a' :=
    fun hL j hj a a' h e' => PointFactor.ne_of_pointPair (hL j hj) h (hcp e')
  have hd : ∀ {L : List (PointFactor n k m P.M P.N)}, ∀ j ∈ L,
      j.HasDifferential G (j.differential G) := fun j _ => j.hasDifferential_differential
  set Q := (S.map PointFactor.degree).sum with hQ
  have hl := configurationDifferential_factorForm hincl heta hSεr hd (q := Q)
    (by rw [hdegs, hQ]) hxi (hne hSεr) hdeg w
  have hr := configurationDifferential_factorForm hincl heta hS hd (q := Q) hQ.symm hxi
    (hne hS) hdeg w
  have heval : ∀ a b, φ.eval G.incl a b = pairCutoff e ε
      (configurationPoint G.incl a b p, configurationPoint G.incl a b p') := fun a b => by
    rw [hincl]
    exact hφe a b
  have hset : ∀ (L : List (PointFactor n k m P.M P.N)) (hL : i.1 < L.length) a b {N : ℕ}
      (u : Fin N → ConfigurationVector n k m),
      wedgeValue (valueList G (L.set i pc) a b) u = φ.eval G.incl a b *
        wedgeValue (valueList G (L.set i (PointFactor.pair p p' q lam)) a b) u :=
    fun L hL a b N u => by
      rw [heval]
      exact wedgeValue_valueList_set_pair L i hL (pairCutoff e ε) a b u
  have hself : S.set i (PointFactor.pair p p' q lam) = S := by
    rw [← hget, List.get_eq_getElem, List.set_getElem_self]
  have hfun : factorForm G Sε Q = fun a b => φ.eval G.incl a b • factorForm G S Q a b := by
    funext a b
    ext u
    simp only [factorForm, ContinuousAlternatingMap.smul_apply, wedgeForm_apply, smul_eq_mul]
    exact (hset S i.2 a b u).trans (congrArg (fun L => φ.eval G.incl a b *
      wedgeValue (valueList G L a b) u) hself)
  obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
  have hu := isInteriorCoordinate_configurationCoordinates y hxi
  obtain ⟨L, hL, hLw⟩ := PointFunction.hasFDerivAt_eval (G := G) hsm hφ hu
  have hdφ : HasFDerivAt
      (fun u => φ.eval G.incl (configurationBulkPoint x u) (configurationBoundaryPoint y u))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)).symm
        (φ.covector G x y)) (configurationCoordinates x y) := by
    refine hL.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [hLw, h1, h2, chartTangent_configurationCoordinates]
    exact congrArg (φ.covector G x y) (funext fun j => by fin_cases j; rfl)
  have hdiff : DifferentiableAt ℝ (configurationReading (factorForm G S Q) x y)
      (configurationCoordinates x y) :=
    (contDiffAt_configurationReading_factorForm hincl heta hS hd (fun _ => hmeet) hu
      (h1.symm ▸ hx) fun _ => h2.symm ▸ hy).differentiableAt (by simp)
  rw [hfun, configurationDifferential_smul (fun a b => φ.eval G.incl a b) _ hdφ hdiff] at hl
  rw [Equiv.apply_symm_apply] at hl
  push_cast at hl
  rw [hr] at hl
  have hcov : covectorProduct G S φ x y w = ((wedgeAt (φ.covector G x y) (factorForm G S Q x y)
      ((w ∘ Fin.cast hdeg) ∘ Fin.cast (Nat.add_comm 1 Q)) : ℝ) : ℂ) := by
    rw [covectorProduct, wedgeValue_cons_wedgeForm _ _ (M := Q) (by rw [degreeSum_map])
      ((Nat.add_comm 1 Q).trans hdeg)]
    rfl
  rw [← hcov] at hl
  -- the terms of the other factors
  set F : Fin S.length → ℂ := fun j => differentiatedTerm G S j x y w
  have hrest : ∀ j : Fin Sε.length, (Fin.cast hlen j) ≠ i →
      (-1 : ℂ) ^ ((Sε.take j).map PointFactor.degree).sum *
        (wedgeValue ((Sε.set j ((Sε.get j).differential G)).map fun a =>
          (⟨a.degree, a.value G x y⟩ : HomForm (ConfigurationVector n k m))) w : ℂ) =
      (φ.eval G.incl x y : ℂ) * F (Fin.cast hlen j) := by
    intro j hj
    have hij : i.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
    have hgj : Sε.get j = S.get (Fin.cast hlen j) := by
      simp [hSε, hij]
    have hdj : ((Sε.take j).map PointFactor.degree).sum =
        ((S.take j).map PointFactor.degree).sum := by
      rw [List.map_take, List.map_take, hdegs]
    rw [hgj, hdj]
    simp only [F, differentiatedTerm, Fin.val_cast]
    rw [mul_left_comm (φ.eval G.incl x y : ℂ)]
    refine congrArg (_ * ·) ?_
    rw [show Sε.set j.1 ((S.get (Fin.cast hlen j)).differential G) =
      (S.set j.1 ((S.get (Fin.cast hlen j)).differential G)).set i pc from List.set_comm _ _ hij]
    rw [← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ((hset _ (by simp [i.2]) x y w).trans ?_)
    refine congrArg (fun M => φ.eval G.incl x y * wedgeValue (valueList G M x y) w) ?_
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
    rw [List.getElem_set]
    split_ifs with h
    · subst h
      simp [Ne.symm hij, show S[i.1] = PointFactor.pair p p' q lam from hget]
    · rfl
  let E : Fin Sε.length ≃ Fin S.length := finCongr hlen
  have hlhs : differentialProduct G Sε (PointFactor.differential G) x y w =
      (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
        (wedgeValue (valueList G (S.set i (PointFactor.pair p p' (q + 1)
          (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε lam)))) x y) w : ℂ) +
      (φ.eval G.incl x y : ℂ) * ∑ j ∈ Finset.univ.erase i, F j := by
    rw [differentialProduct, ← E.symm.sum_comp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
    · have hgi : Sε.get (E.symm i) = pc := by simp [hSε, E]
      rw [hgi, List.map_take, hdegs, ← List.map_take]
      simp only [hSε, E, finCongr_symm, finCongr_apply, Fin.val_cast, List.set_set]
      rfl
    · exact (hrest (E.symm j) (by simpa [E] using (Finset.mem_erase.1 hj).1)).trans
        (by simp [E, F])
  have hrhs : differentialProduct G S (PointFactor.differential G) x y w =
      differentiatedTerm G S i x y w + ∑ j ∈ Finset.univ.erase i, F j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hlhs, hrhs] at hl
  linear_combination -hl

include hn hincl heta hS hdeg hmeet hget he hinj in
/-- **The differential of the cut-off factor tends to that of the factor less the faces of the
strata containing its two points.** -/
theorem tendsto_integral_cutoffFactor :
    Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
          (wedgeValue (valueList G (S.set i (PointFactor.pair p p' (q + 1)
            (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε lam)))) x y) w :
              ℂ))
      (𝓝[>] 0) (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          (differentiatedTerm G S i) -
        ∑ T ∈ Finset.univ.filter (fun T => p ∈ stratumMembers T ∧ p' ∈ stratumMembers T),
          stratumFace G S T fun _ => 1)) := by
  classical
  obtain ⟨hpp, hlam⟩ := ne_and_smooth_of_get hS hget
  have hc : Continuous G.incl := hincl ▸ P.smooth_incl.continuous
  choose Q hQ hQ0 hlim using fun T => exists_stratumWeight hincl heta hS hdeg T
  have hface := fun T => isStratumFaceIntegrable hincl heta hS T
  have hstokes := fun φ hφ hφ0 => configurationIntegral_factor_stokes hincl heta hS
    (fun j _ => j.hasDifferential_differential) (fun j hj => (hS j hj).differential heta) hdeg
    (fun _ => hmeet) φ hφ hφ0
  set dW := differentialProduct G S (PointFactor.differential G)
  have hdW : IsConfigurationIntegrable P.orientation P.boundaryOrientation dW :=
    isConfigurationIntegrable_differentialProduct hincl heta hS
      fun j hj => (hS j hj).differential heta
  have hTi : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (differentiatedTerm G S i) := by
    refine isConfigurationIntegrable_regular hincl heta _ (fun j hj => ?_) _
    rcases List.mem_or_eq_of_mem_set hj with h | rfl
    · exact hS j h
    · exact (hS _ (List.get_mem S i)).differential heta
  choose φ hφ hφe using fun ε => exists_pairWeight e he p p' ε
  let χ : ℝ → (Fin k → P.M) × (Fin m → P.N) → ℝ := fun ε z =>
    pairCutoff e ε (configurationPoint P.incl z.1 z.2 p, configurationPoint P.incl z.1 z.2 p')
  have hχe : ∀ ε x y, (φ ε).eval G.incl x y = χ ε (x, y) := fun ε x y => by
    rw [hincl]
    exact hφe ε x y
  have hχc : ∀ ε, Continuous (χ ε) := fun ε =>
    (PointFunction.continuous_eval (n := n) hc (hφ ε)).congr fun z => hχe ε z.1 z.2
  have hterm : ∀ ε, configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
      (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
        (wedgeValue (valueList G (S.set i (PointFactor.pair p p' (q + 1)
          (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε lam)))) x y) w : ℂ))
      = ((∑ T : Stratum k m, stratumFace G S T (χ ε)) -
          configurationIntegral P.orientation P.boundaryOrientation
            fun x y w => (χ ε (x, y) : ℂ) * dW x y w) +
        configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => (χ ε (x, y) : ℂ) * differentiatedTerm G S i x y w := by
    intro ε
    have hst := stokes_strata hincl heta hS hdW hstokes hQ hQ0 hlim hface Finset.univ (φ ε) (hφ ε)
      (fun T hT => absurd (Finset.mem_univ T) hT) fun h z hz =>
        (hz (@injective_of_subsingleton _ _ (Fin.subsingleton_iff_le_one.2 (hn h)) z.2)).elim
    simp only [hχe] at hst
    rw [show (fun z : (Fin k → P.M) × (Fin m → P.N) => χ ε (z.1, z.2)) = χ ε from rfl] at hst
    rw [← hst, add_sub_cancel_left, ← configurationIntegral_add (by
      simpa using PointFunction.isConfigurationIntegrable_covector hincl heta (hφ ε) S hS 1)
      (IsConfigurationIntegrable.mul_continuous hTi (hχc ε))]
    refine (configurationIntegral_congr fun x y hx hy hxi w => ?_).2
    rw [differentiatedTerm_cutoff e he hincl heta hS hdeg hmeet hget ε (hφ ε) (hφe ε) hx hy hxi
      w, hχe]
  simp only [hterm]
  -- the limits
  have hone : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      Tendsto (fun ε => χ ε (x, y)) (𝓝[>] 0) (𝓝 1) := fun x y hx hy hxi =>
    tendsto_pairCutoff e hinj fun he' =>
      hpp (injective_configurationPoint_of_isInteriorPoint rfl hx hy hxi
        (G := { G with incl := P.incl }) he')
  have hA : ∀ {F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ},
      IsConfigurationIntegrable P.orientation P.boundaryOrientation F →
      Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => (χ ε (x, y) : ℂ) * F x y w) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation F)) := fun hF => by
    simpa using tendsto_configurationIntegral_mul (χ₀ := fun _ => 1) hF (Eventually.of_forall hχc)
      (Eventually.of_forall fun ε z => abs_pairCutoff_le e _ _) hone
  have hfaces : ∀ T : Stratum k m, Tendsto (fun ε => stratumFace G S T (χ ε)) (𝓝[>] 0)
      (𝓝 (if p ∈ stratumMembers T ∧ p' ∈ stratumMembers T then 0
        else stratumFace G S T fun _ => 1)) := by
    intro T
    split_ifs with hT
    · refine tendsto_const_nhds.congr fun ε => ?_
      have h0 : ∀ z : (Fin k → P.M) × (Fin m → P.N),
          configurationPoint P.incl z.1 z.2 p = configurationPoint P.incl z.1 z.2 p' →
          χ ε z = 0 := fun z hz =>
        (eventually_pairCutoff_eq_zero e he ε
          (configurationPoint P.incl z.1 z.2 p, configurationPoint P.incl z.1 z.2 p')
            hz).self_of_nhds
      have hzero : ∀ {k' m' : ℕ}
          (F : (Fin k' → P.M) → (Fin m' → P.N) →
            (Fin (k' * (n + 1) + m' * n) → ConfigurationVector n k' m') → ℂ),
          (∀ x y w, F x y w = 0) →
          configurationIntegral P.orientation P.boundaryOrientation F = 0 := fun F hF => by
        rw [show F = fun _ _ _ => 0 from funext fun x => funext fun y => funext (hF x y)]
        simp [configurationIntegral, configurationIntegrand]
      symm
      rcases T with T | T <;> refine hzero _ fun x' y' w => ?_ <;>
        refine mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 (h0 _ ?_)) _
      · have hloc : ∀ a ∈ stratumMembers (Sum.inl T : Stratum k m),
            configurationPoint P.incl (boundaryCollapse P T.bulk T.side x' y').1
              (boundaryCollapse P T.bulk T.side x' y').2 a = P.incl (y' 0) := by
          rintro (v | b) ha
          · obtain ⟨r, rfl⟩ := T.bulk_symm (Finset.inl_mem_disjSum.1 ha)
            simp [configurationPoint, boundaryCollapse]
          · obtain ⟨r, rfl⟩ := T.side_symm (Finset.inr_mem_disjSum.1 ha)
            simp [configurationPoint, boundaryCollapse]
        rw [hloc _ hT.1, hloc _ hT.2]
      · have hloc : ∀ a ∈ stratumMembers (Sum.inr T : Stratum k m),
            configurationPoint P.incl (interiorCollapse P T.points x' y').1
              (interiorCollapse P T.points x' y').2 a = x' 0 := by
          rintro (v | b) ha
          · obtain ⟨r, rfl⟩ := T.points_symm (Finset.inl_mem_disjSum.1 ha)
            simp [configurationPoint, interiorCollapse]
          · exact absurd (Finset.inr_mem_disjSum.1 ha) (Finset.notMem_empty _)
        rw [hloc _ hT.1, hloc _ hT.2]
    · rcases T with T | T
      · exact tendsto_configurationIntegral_mul
          (χ := fun ε z => χ ε (boundaryCollapse P T.bulk T.side z.1 z.2))
          (χ₀ := fun _ => 1) (hface (Sum.inl T))
          (Eventually.of_forall fun ε =>
            (hχc ε).comp (continuous_boundaryCollapse P T.bulk T.side))
          (Eventually.of_forall fun ε z => abs_pairCutoff_le e _ _)
          fun x y hx hy hxi => tendsto_pairCutoff e hinj (configurationPoint_boundaryCollapse_ne T
            (injective_configurationPoint_of_isInteriorPoint rfl hx hy hxi
              (G := { G with incl := P.incl })) hpp hT)
      · exact tendsto_configurationIntegral_mul
          (χ := fun ε z => χ ε (interiorCollapse P T.points z.1 z.2))
          (χ₀ := fun _ => 1) (hface (Sum.inr T))
          (Eventually.of_forall fun ε => (hχc ε).comp (continuous_interiorCollapse P T.points))
          (Eventually.of_forall fun ε z => abs_pairCutoff_le e _ _)
          fun x y hx hy hxi => tendsto_pairCutoff e hinj (configurationPoint_interiorCollapse_ne T
            (injective_configurationPoint_of_isInteriorPoint rfl hx hy hxi
              (G := { G with incl := P.incl })) hpp hT)
  have hsum := tendsto_finsetSum Finset.univ fun T (_ : T ∈ (Finset.univ : Finset (Stratum k m))) =>
    hfaces T
  have hdWsum : configurationIntegral P.orientation P.boundaryOrientation dW =
      ∑ T : Stratum k m, stratumFace G S T fun _ => 1 :=
    configurationIntegral_differentialProduct_eq_sum_stratumFace hincl heta hS hdeg
      (fun _ => hmeet) hQ hQ0 hlim hface
  refine ((hsum.sub (hA hdW)).add (hA hTi)).congr' (Eventually.of_forall fun _ => rfl) |>.trans
    (le_of_eq (congrArg 𝓝 ?_))
  rw [hdWsum, ← Finset.sum_sub_distrib, Finset.sum_filter, eq_sub_iff_add_eq, add_right_comm,
    ← Finset.sum_add_distrib]
  rw [add_comm, add_eq_left]
  exact Finset.sum_eq_zero fun T _ => by split_ifs <;> ring

end QuantisationTheory.BVBFV
