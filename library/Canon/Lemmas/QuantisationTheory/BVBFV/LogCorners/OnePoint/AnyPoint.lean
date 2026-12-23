/-
Forgetting any one point in an integral over configurations.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Renumbering
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrameSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# Forgetting one point

Smooth forms at points of a configuration multiply to one form at each point.  So by Fubini the
integral of a form `γ` times such forms at all points but one is, up to a sign and a constant that
depend on the degree of `γ` alone, the integral over the other points of the fibre integral of `γ`
times these forms.

## Main results

* `QuantisationTheory.BVBFV.exists_tupleFactors`: one form at each point.
* `QuantisationTheory.BVBFV.configurationIntegral_forgetLastPoint`: the last point integrated out.
* `QuantisationTheory.BVBFV.exists_forgetPoint`: **one point integrated out.**
-/

open Module Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector ConfigurationVector
  configurationIntegral wedgeValue_cons_congr wedgeValue_swap wedgeValue_cons_wedgeForm
  wedgeValue_of_degreeSum_ne wedgeForm_apply wedgeValue_eq_zero_of_mem wedgeValue_wedgeAt_cons
  wedgeValue_map_comp wedgeValue_smul)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section Factors

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A product of constants one is the empty product. -/
theorem wedgeValue_ofFn_one : ∀ {k N : ℕ} (w : Fin N → V),
    wedgeValue (List.ofFn fun _ : Fin k =>
      (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1⟩ : HomForm V)) w =
        wedgeValue [] w
  | 0, _, w => by simp
  | k + 1, N, w => by
    rw [List.ofFn_succ, wedgeValue_cons_congr _ (l' := []) (c := 1)
      (by rw [degreeSum_ofFn]; simp [degreeSum])
      (fun M v => by rw [one_mul, wedgeValue_ofFn_one]) w,
      one_mul]
    by_cases hN : N = 0
    · subst hN
      rw [wedgeValue_cons_wedgeForm _ [] (M := 0) rfl rfl]
      refine (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).trans ?_
      rw [wedgeForm_apply]
      exact one_mul _
    · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using Ne.symm hN),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using Ne.symm hN)]

/-- **A factor in front joins the factor with a given number.** -/
theorem wedgeValue_cons_ofFn_update (a : HomForm V) :
    ∀ {k : ℕ} (F : Fin k → HomForm V) (i : Fin k) {N : ℕ} (w : Fin N → V),
      wedgeValue (a :: List.ofFn F) w =
        (-1) ^ (a.1 * ((List.ofFn fun j => (F j).1).take i).sum) *
          wedgeValue (List.ofFn (update F i ⟨a.1 + (F i).1, Manifold.wedgeAt a.2 (F i).2⟩)) w := by
  intro k
  induction k with
  | zero => exact fun _ i => i.elim0
  | succ k ih =>
    intro F i N w
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.take_zero, List.sum_nil, mul_zero, pow_zero, one_mul,
        update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true, update_of_ne]
      exact (wedgeValue_wedgeAt_cons a (F 0) _ w).symm
    | succ j =>
      have hupd : (fun x : Fin k => update F j.succ
            ⟨a.1 + (F j.succ).1, Manifold.wedgeAt a.2 (F j.succ).2⟩ x.succ) =
          update (fun x => F x.succ) j ⟨a.1 + (F j.succ).1, Manifold.wedgeAt a.2 (F j.succ).2⟩ :=
        update_comp_eq_of_injective _ (Fin.succ_injective _) _ _
      rw [hupd, update_of_ne (Fin.succ_ne_zero j).symm, wedgeValue_swap,
        wedgeValue_cons_congr _ (l' := List.ofFn (update (fun x => F x.succ) j
          ⟨a.1 + (F j.succ).1, Manifold.wedgeAt a.2 (F j.succ).2⟩)) ?_
          (fun M v => ih (fun x => F x.succ) j v) w, ← mul_assoc, ← pow_add]
      · simp [Fin.val_succ, List.take_succ_cons, Nat.mul_add]
      · rw [degreeSum, degreeSum_ofFn, degreeSum_ofFn]
        rw [Finset.sum_congr rfl fun x _ => apply_update (fun _ (b : HomForm V) => b.1)
          (fun x => F x.succ) j _ x,
          Finset.sum_update_of_mem (Finset.mem_univ j),
          ← Finset.sum_sdiff (Finset.singleton_subset_iff.2 (Finset.mem_univ j)),
          Finset.sum_singleton]
        ring

end Factors

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

omit [T2Space N] [CompactSpace N] in
/-- **Forms at the points multiply to one form at each point.** -/
theorem exists_tupleFactors
    (L : List (Fin m × Σ e, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin e]→L[ℝ] ℝ))
    (hL : ∀ f ∈ L, IsSmoothForm (𝓡 n) f.2.2) :
    ∃ (q : Fin m → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ) (s : ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) ∧ (∑ r, q r) = (L.map fun f => f.2.1).sum ∧
      ∀ (y : Fin m → N) {M : ℕ} (w : Fin M → PowerVector n m),
        wedgeValue (L.map fun f =>
          (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m))) w =
        s * wedgeValue (tupleFactors θ y) w := by
  induction L with
  | nil =>
    refine ⟨fun _ => 0, fun _ z => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, 1,
      fun _ => isSmoothForm_constOfIsEmpty_const 1, by simp, fun y M w => ?_⟩
    rw [one_mul, List.map_nil, ← wedgeValue_ofFn_one (k := m) w]
    rfl
  | cons f L ih =>
    obtain ⟨q, θ, s, hθ, hq, hval⟩ := ih fun g hg => hL g (List.mem_cons_of_mem f hg)
    let Θ : Fin m → Σ e, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ :=
      update (fun r => ⟨q r, θ r⟩) f.1 ⟨f.2.1 + q f.1, wedgeForms f.2.2 (θ f.1)⟩
    refine ⟨fun r => (Θ r).1, fun r => (Θ r).2,
      s * (-1) ^ (f.2.1 * ((List.ofFn fun j => q j).take f.1).sum), fun r => ?_, ?_,
      fun y M w => ?_⟩
    · by_cases h : r = f.1
      · subst h
        simp only [Θ]
        rw [update_self]
        exact WedgeAlgebra.isSmoothForm_wedgeForms (hL f List.mem_cons_self) (hθ _)
      · simp only [Θ]
        rw [update_of_ne h]
        exact hθ r
    · simp only [Θ]
      rw [Finset.sum_congr rfl fun r _ => apply_update
          (fun (_ : Fin m) (b : Σ e, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ) => b.1) _ f.1
          _ r,
        Finset.sum_update_of_mem (Finset.mem_univ f.1), List.map_cons, List.sum_cons, ← hq,
        ← Finset.sum_sdiff (Finset.singleton_subset_iff.2 (Finset.mem_univ f.1)),
        Finset.sum_singleton]
      ring
    · rw [List.map_cons, wedgeValue_cons_congr _ (l' := tupleFactors θ y) ?_
        (fun M v => hval y v) w, mul_assoc]
      · congr 1
        rw [tupleFactors, wedgeValue_cons_ofFn_update]
        refine congrArg (_ * ·)
          (congrArg (wedgeValue · w) (congrArg List.ofFn (funext fun r => ?_)))
        by_cases h : r = f.1
        · subst h
          rw [update_self]
          simp only [Θ]
          rw [update_self]
          exact congrArg (Sigma.mk _) (WedgeAlgebra.wedgeAt_compContinuousLinearMap _ _ _)
        · rw [update_of_ne h]
          simp only [Θ]
          rw [update_of_ne h]
      · rw [tupleFactors, degreeSum_ofFn, _root_.BVBFV.degreeSum_map]
        exact hq.symm

/-- **The last point integrated out**, with the sign of moving the forms at the other points
past it. -/
theorem configurationIntegral_forgetLastPoint {r : ℕ}
    {γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hγ : IsLogForm γ)
    (L : List (Fin m × Σ e, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin e]→L[ℝ] ℝ))
    (hL : ∀ f ∈ L, IsSmoothForm (𝓡 n) f.2.2) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (⟨r + n, γ y⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ :
            HomForm (PowerVector n (m + 1)))) (fun a => (w a).2) : ℂ)) =
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (⟨r, ((-1 : ℝ) ^ ((m * n - r) * n)) • lastPointIntegral oN γ y⟩ ::
          L.map fun f => (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m)))
            (fun a => (w a).2) : ℂ)) := by
  classical
  obtain ⟨q, θ, s, hθ, hq, hval⟩ := exists_tupleFactors L hL
  by_cases hd : (∑ a, q a) + r = 0 * (n + 1) + m * n
  swap
  · have h1 : ∀ (y : Fin (m + 1) → N) (a : (Fin (m + 1) → EuclideanSpace ℝ (Fin n))
        [⋀^Fin (r + n)]→L[ℝ] ℝ) (w : Fin (0 * (n + 1) + (m + 1) * n) → PowerVector n (m + 1)),
        wedgeValue (⟨r + n, a⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ : HomForm (PowerVector n (m + 1)))) w = 0 :=
      fun y a w => wedgeValue_of_degreeSum_ne (by
        rw [degreeSum, _root_.BVBFV.degreeSum_map, ← hq]
        show r + n + _ ≠ _
        rw [Nat.add_mul, Nat.one_mul]
        omega) w
    have h2 : ∀ (y : Fin m → N) (a : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ)
        (w : Fin (0 * (n + 1) + m * n) → PowerVector n m),
        wedgeValue (⟨r, a⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m))) w = 0 :=
      fun y a w => wedgeValue_of_degreeSum_ne (by
        rw [degreeSum, _root_.BVBFV.degreeSum_map, ← hq]
        show r + _ ≠ _
        omega) w
    simp only [h1, h2]
    simp [configurationIntegral, _root_.BVBFV.configurationIntegrand]
  set R := lastPointList γ
  set Q := ∑ a, q a
  have hR : ∀ (p : Fin m → ℕ)
      (φ : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (p a)]→L[ℝ] ℝ),
      (∀ a, IsSmoothForm (𝓡 n) (φ a)) →
        _root_.BVBFV.IsConfigurationIntegrable (emptyOrientation n) oN (frontIntegrand R φ) := by
    intro p φ hφ
    convert isConfigurationIntegrable_wedgeValue oN ((List.ofFn fun a =>
      (⟨p a, pointForm (Fin.castAdd 1 a) (φ a)⟩ : Σ e, (Fin (m + 1) → N) →
        PowerVector n (m + 1) [⋀^Fin e]→L[ℝ] ℝ)) ++ [⟨r + n, γ⟩]) (fun a ha => ?_) using 1
    · funext x y w
      refine congrArg Complex.ofReal ?_
      show _ = wedgeValue _ (⇑(ContinuousLinearMap.snd ℝ _ _) ∘ w)
      rw [← wedgeValue_map_comp, List.map_append, List.map_append, List.map_ofFn, List.map_ofFn]
      rfl
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
        exact isLogForm_pointForm _ (hφ b)
      · obtain rfl := List.mem_singleton.1 ha
        exact hγ
  have hleft : ∀ (x : Fin 0 → Empty) (y : Fin (m + 1) → N)
      (w : Fin (0 * (n + 1) + (m + 1) * n) → ConfigurationVector n 0 (m + 1)),
      (wedgeValue (⟨r + n, γ y⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ :
            HomForm (PowerVector n (m + 1)))) (fun a => (w a).2) : ℂ) =
        ((s * (-1) ^ ((r + n) * Q) : ℝ) : ℂ) * frontIntegrand R θ x y w := by
    intro x y w
    let P : PowerVector n (m + 1) →L[ℝ] PowerVector n m :=
      ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc
    have hmap : (L.map fun f => (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ :
        HomForm (PowerVector n (m + 1)))) = (L.map fun f =>
          (⟨f.2.1, pointForm f.1 f.2.2 (y ∘ Fin.castSucc)⟩ :
            HomForm (PowerVector n m))).map (fun b : HomForm (PowerVector n m) => b.comp P) := by
      rw [List.map_map]
      rfl
    have hsum : degreeSum ((tupleFactors θ (y ∘ Fin.castSucc)).map
        (fun b : HomForm (PowerVector n m) => b.comp P)) = Q := by
      rw [tupleFactors, List.map_ofFn, degreeSum_ofFn]
      rfl
    rw [hmap, wedgeValue_cons_congr _ (l' := (tupleFactors θ (y ∘ Fin.castSucc)).map
        (fun b : HomForm (PowerVector n m) => b.comp P))
      (c := s) ?_ (fun M v => by
        rw [wedgeValue_map_comp, wedgeValue_map_comp, hval])]
    · have hmove := wedgeValue_move_front ((tupleFactors θ (y ∘ Fin.castSucc)).map
          (fun b : HomForm (PowerVector n m) => b.comp P))
        (⟨r + n, γ y⟩ : HomForm (PowerVector n (m + 1))) [] (fun a => (w a).2)
      rw [hsum, List.append_nil] at hmove
      have hfront : frontIntegrand R θ x y w = ((wedgeValue ((tupleFactors θ
          (y ∘ Fin.castSucc)).map (fun b : HomForm (PowerVector n m) => b.comp P) ++
            [⟨r + n, γ y⟩]) (fun a => (w a).2) : ℝ) : ℂ) := by
        show _ = (Complex.ofReal (wedgeValue _
          (⇑(ContinuousLinearMap.snd ℝ _ _) ∘ w)))
        rw [← wedgeValue_map_comp, List.map_append, tupleFactors, List.map_ofFn, List.map_ofFn]
        rfl
      have hpow : ((-1 : ℝ) ^ ((r + n) * Q)) * (-1) ^ ((r + n) * Q) = 1 := by
        rw [← mul_pow]; simp
      rw [hfront, hmove, Nat.mul_comm Q]
      push_cast
      rw [← mul_assoc, mul_assoc (s : ℂ)]
      have := congrArg Complex.ofReal hpow
      push_cast at this
      rw [this, mul_one]
    · rw [hsum, ← hmap, _root_.BVBFV.degreeSum_map]
      exact hq.symm
  have hright : ∀ (y : Fin m → N) (a : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) {M : ℕ}
      (w : Fin M → PowerVector n m),
      wedgeValue (⟨r, a⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m))) w =
        s * (-1) ^ (r * Q) * wedgeValue (tupleFactors θ y ++ [⟨r, a⟩]) w := by
    intro y a M w
    have hsum : degreeSum (tupleFactors θ y) = Q := by
      rw [tupleFactors, degreeSum_ofFn]
    rw [wedgeValue_cons_congr _ (l' := tupleFactors θ y) (c := s)
      (by rw [hsum, _root_.BVBFV.degreeSum_map]; exact hq.symm) (fun M v => hval y v),
      wedgeValue_move_front _ (⟨r, a⟩ : HomForm (PowerVector n m)), hsum, List.append_nil,
      Nat.mul_comm Q, mul_assoc s, ← mul_assoc ((-1 : ℝ) ^ (r * Q))]
    rw [← mul_pow]
    simp
  refine ((_root_.BVBFV.configurationIntegral_congr (F' := fun x y w =>
    ((s * (-1) ^ ((r + n) * Q) : ℝ) : ℂ) * frontIntegrand R θ x y w)
      fun x y _ _ _ w => hleft x y w).2).trans ?_
  rw [_root_.BVBFV.configurationIntegral_mul_left,
    (configurationIntegral_frontIntegrand (M' := Empty) (R := R) (θ := θ) (D := r)
      (emptyOrientation n) hR hθ hd).2, frameConstant_eq_one, ← mul_assoc,
    ← _root_.BVBFV.configurationIntegral_mul_left]
  refine (_root_.BVBFV.configurationIntegral_congr fun x y _ hy _ w => ?_).2
  rw [hright, wedgeValue_smul (tupleFactors θ y) [], ← fibreForm_eq_lastPointIntegral oN γ hy]
  simp only [tupleIntegrand, R]
  rw [show m * n - r = Q by omega]
  have hexp : ((-1 : ℝ) ^ ((r + n) * Q)) = (-1) ^ (Q * n) * (-1) ^ (r * Q) := by
    rw [← pow_add]; congr 1; ring
  rw [hexp]
  push_cast
  ring

/-- **One point integrated out** of a form with logarithmic corners. -/
theorem exists_forgetPoint {d : ℕ}
    {γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (v : Fin (m + 1)) :
    ∃ γ' : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (d - n)]→L[ℝ] ℝ,
      IsLogForm γ' ∧
      ∀ L : List (Fin m × Σ e, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin e]→L[ℝ] ℝ),
        (∀ f ∈ L, Manifold.IsSmoothForm (𝓡 n) f.2.2) →
        configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (⟨d, γ y⟩ :: L.map fun f =>
              (⟨f.2.1, pointForm (v.succAbove f.1) f.2.2 y⟩ :
                HomForm (PowerVector n (m + 1)))) (fun r => (w r).2) : ℂ)) =
          configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (⟨d - n, γ' y⟩ :: L.map fun f =>
              (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m)))
                (fun r => (w r).2) : ℂ)) := by
  rcases lt_or_ge d n with hd | hd
  · refine ⟨0, isLogForm_zero, fun L hL => ?_⟩
    obtain ⟨q, θ, s, hθ, hq, hval⟩ := exists_tupleFactors L hL
    have h0 : ∀ (y : Fin (m + 1) → N) (a : (Fin (m + 1) → EuclideanSpace ℝ (Fin n))
        [⋀^Fin d]→L[ℝ] ℝ) (w : Fin (0 * (n + 1) + (m + 1) * n) → PowerVector n (m + 1)),
        wedgeValue (⟨d, a⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm (v.succAbove f.1) f.2.2 y⟩ :
            HomForm (PowerVector n (m + 1)))) w = 0 := by
      intro y a w
      by_cases hdeg : d + (∑ a, q a) = 0 * (n + 1) + (m + 1) * n
      swap
      · exact wedgeValue_of_degreeSum_ne (by
          rw [degreeSum, _root_.BVBFV.degreeSum_map, ← hq]; exact hdeg) w
      obtain ⟨i, hi⟩ : ∃ i, n < q i := by
        by_contra h
        simp only [not_exists, not_lt] at h
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
        rw [Nat.add_mul] at hdeg
        simp at this
        omega
      let P : PowerVector n (m + 1) →L[ℝ] PowerVector n m :=
        ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (v.succAbove a)
      have hmap : (L.map fun f => (⟨f.2.1, pointForm (v.succAbove f.1) f.2.2 y⟩ :
          HomForm (PowerVector n (m + 1)))) = (L.map fun f =>
            (⟨f.2.1, pointForm f.1 f.2.2 (y ∘ v.succAbove)⟩ :
              HomForm (PowerVector n m))).map (fun b : HomForm (PowerVector n m) => b.comp P) := by
        rw [List.map_map]
        rfl
      rw [hmap, wedgeValue_cons_congr _ (l' := (tupleFactors θ (y ∘ v.succAbove)).map
          (fun b : HomForm (PowerVector n m) => b.comp P))
        (c := s) ?_ (fun M v => by rw [wedgeValue_map_comp, wedgeValue_map_comp, hval])]
      · refine mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨q i, 0⟩, List.mem_ofFn.2 ⟨i, ?_⟩, rfl⟩)) _)
        refine congrArg (Sigma.mk (q i)) (ContinuousAlternatingMap.ext fun u => ?_)
        rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
          (by rw [finrank_euclideanSpace_fin]; exact hi)
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q i)]→L[ℝ] ℝ from θ i ((y ∘ v.succAbove) i))]
        rfl
      · rw [← hmap, tupleFactors, List.map_ofFn, degreeSum_ofFn, _root_.BVBFV.degreeSum_map]
        exact hq.symm
    simp only [h0]
    rw [show configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty)
        (_ : Fin (m + 1) → N) (_ : Fin (0 * (n + 1) + (m + 1) * n) →
          ConfigurationVector n 0 (m + 1)) => ((0 : ℝ) : ℂ)) = 0 by
      simp [configurationIntegral, _root_.BVBFV.configurationIntegrand]]
    symm
    refine ((_root_.BVBFV.configurationIntegral_congr (F' := fun _ _ _ => 0)
      fun x y _ _ _ w => ?_).2).trans (by
        simp [configurationIntegral, _root_.BVBFV.configurationIntegrand])
    exact Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem List.mem_cons_self _)
  obtain ⟨r, rfl⟩ : ∃ r, d = r + n := ⟨d - n, (Nat.sub_add_cancel hd).symm⟩
  -- number the point last
  let σ : Equiv.Perm (Fin (m + 1)) := finSuccEquivLast.trans (finSuccEquiv' v).symm
  have hσ : ∀ i : Fin m, σ i.castSucc = v.succAbove i := fun i => by simp [σ]
  let γσ := pointsPullback σ.symm γ
  have hγσ : IsLogForm γσ := hγ.pointsPullback σ.symm.injective
  let c : ℝ := (-1) ^ ((m * n - r) * n)
  let u : ℝ := (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℝ)
  rw [Nat.add_sub_cancel]
  refine ⟨(u * c) • lastPointIntegral oN γσ, (isLogForm_lastPointIntegral oN hγσ).smul _,
    fun L hL => ?_⟩
  set F : (Fin 0 → Empty) → (Fin (m + 1) → N) →
      (Fin (0 * (n + 1) + (m + 1) * n) → ConfigurationVector n 0 (m + 1)) → ℂ := fun _ y w =>
    (wedgeValue (⟨r + n, γσ y⟩ :: L.map fun f =>
      (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ : HomForm (PowerVector n (m + 1))))
        (fun a => (w a).2) : ℂ) with hF
  have hperm := configurationIntegral_permute (emptyOrientation n) oN σ F fun x y π w => by
    simp only [F]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    exact congrArg _ (wedgeValue_comp_perm _ π fun a => (w a).2)
  refine Eq.trans ?_ (hperm.trans ?_)
  · refine (_root_.BVBFV.configurationIntegral_congr fun x y _ _ _ w => ?_).2
    let Pσ : PowerVector n (m + 1) →L[ℝ] PowerVector n (m + 1) :=
      ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (σ a)
    show _ = (Complex.ofReal (wedgeValue _ (⇑Pσ ∘ fun a => (w a).2)))
    rw [← wedgeValue_map_comp, List.map_cons, List.map_map]
    refine congrArg (fun l : List (HomForm (PowerVector n (m + 1))) =>
      Complex.ofReal (wedgeValue l _)) (congrArg₂ List.cons ?_ (List.map_congr_left fun f _ => ?_))
    · refine congrArg (Sigma.mk (r + n)) (ContinuousAlternatingMap.ext fun z => ?_)
      show γ y z = γ ((y ∘ σ) ∘ σ.symm) fun b i => z b (σ (σ.symm i))
      simp [Function.comp_def]
    · show _ = (⟨f.2.1, (pointForm f.1.castSucc f.2.2 (y ∘ σ)).compContinuousLinearMap Pσ⟩ :
        HomForm (PowerVector n (m + 1)))
      refine congrArg (Sigma.mk f.2.1) (ContinuousAlternatingMap.ext fun z => ?_)
      show f.2.2 (y (v.succAbove f.1)) (fun b => z b (v.succAbove f.1)) =
        f.2.2 (y (σ f.1.castSucc)) fun b => z b (σ f.1.castSucc)
      rw [hσ]
  · rw [hF, configurationIntegral_forgetLastPoint oN hγσ L hL,
      show (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) = ((u : ℝ) : ℂ) by simp [u],
      ← _root_.BVBFV.configurationIntegral_mul_left]
    refine (_root_.BVBFV.configurationIntegral_congr fun x y _ _ _ w => ?_).2
    rw [← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ((wedgeValue_smul [] _ u _ _).symm.trans ?_)
    rw [smul_smul]
    rfl

end QuantisationTheory.BVBFV

end
