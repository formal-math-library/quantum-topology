/-
Collapsing fields of boundary variables that are symmetric on states with test coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional

/-!
# Fields symmetric on test states keep the symmetric functionals

A field of constants and words with finitely many orders whose values on the states with test
coordinates agree to these orders with symmetric functionals respects, by induction on the length
of the lists, all relations among lists on these states.  These separate the constants and the
words, so the values of the field on any formal functional symmetric in the letters are symmetric.

## Main results

* `QuantisationTheory.BVBFV.listKernelValue_relation_of_testsStates`
* `QuantisationTheory.BVBFV.isSymmetricFunctional_of_testsStates`: the values are symmetric.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Combinations

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A combination whose coefficients stop at `K` and which kills the symmetric functionals up to
`K` kills them at every order. -/
theorem listKernelValue_eq_zero_of_coeff {K : ℕ}
    {p : List (StateRing × List (G.variables ι).Point)}
    (hp : ∀ c ∈ p, ∀ i, K < i → PowerSeries.coeff i c.1 = 0)
    (h : ∀ g, IsSymmetricFunctional g → ∀ i ≤ K, PowerSeries.coeff i (listKernelValue p g) = 0)
    {g : List (G.variables ι).Point → StateRing} (hg : IsSymmetricFunctional g) :
    listKernelValue p g = 0 := by
  ext1 k
  rw [map_zero, listKernelValue, map_list_sum, List.map_map]
  simp only [Function.comp_def, PowerSeries.coeff_mul]
  rw [← Fin.sum_univ_fun_getElem p fun c => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
    PowerSeries.coeff x.1 c.1 * PowerSeries.coeff x.2 (g c.2), Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : K < x.1
  · exact Finset.sum_eq_zero fun e _ => by rw [hp _ (List.getElem_mem _) _ hx, zero_mul]
  · let φ : StateRing →ₗ[ℝ] StateRing :=
      { toFun := fun f => PowerSeries.C (PowerSeries.coeff x.2 f)
        map_add' := fun f f' => by simp
        map_smul' := fun r f => by
          ext i
          simp [PowerSeries.coeff_C, apply_ite] }
    have h0 := h _ (hg.comp φ) x.1 (not_lt.1 hx)
    rw [listKernelValue, map_list_sum, List.map_map] at h0
    simp only [Function.comp_def, φ, LinearMap.coe_mk, AddHom.coe_mk,
      PowerSeries.coeff_mul_C] at h0
    rw [← Fin.sum_univ_fun_getElem p fun c =>
      PowerSeries.coeff x.1 c.1 * PowerSeries.coeff x.2 (g c.2)] at h0
    exact h0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The values of a field on a relation as a combination. -/
theorem exists_combination_relation
    {κ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)} {K m : ℕ}
    (hshape : IsWordKernel G κ) (hbound : ∀ S, ∀ c ∈ κ S, ∀ i, K < i → PowerSeries.coeff i c.1 = 0)
    {r : List (StateRing × List (G.variables ι).Point)}
    (hr : IsRelation G m r) :
    ∃ p : List (StateRing × List (G.variables ι).Point),
      (∀ c ∈ p, (c.2 = [] ∨ ∃ inA J q α, c.2 = [wordPoint inA J q α]) ∧
        ∀ i, K < i → PowerSeries.coeff i c.1 = 0) ∧
      ∀ g, listKernelValue r (fun U => listKernelValue (κ U) g) = listKernelValue p g := by
  refine ⟨r.flatMap fun e => (κ e.2).map fun c => (e.1 * (1 * c.1), c.2),
    fun c hc => ?_, fun g => ?_⟩
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    refine ⟨hshape e.2 d hd, fun i hi => ?_⟩
    rw [one_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h0 : x.1 = 0
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [hbound e.2 d hd x.2 (by omega), mul_zero]
    · rw [(hr.1 e he).2 _ h0, zero_mul]
  · rw [listKernelValue_flatMap]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [listKernelValue_map_mul, one_mul]

end Combinations

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  {κ : List ((boundaryFieldData W).variables ι).Point →
    List (StateRing × List ((boundaryFieldData W).variables ι).Point)}

section Tests

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

omit [Fintype ι] [DecidableEq ι] in
include hβ in
/-- If the field respects the shorter relations it respects a relation on the test states. -/
theorem coeff_relation_testsState {K m : ℕ}
    (ih : ∀ k < m, ∀ r, IsRelation (boundaryFieldData W) (ι := ι) k r →
      ∀ g, IsSymmetricFunctional g →
        listKernelValue r (fun U => listKernelValue (κ U) g) = 0)
    {r : List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
    (hr : IsRelation (boundaryFieldData W) m r)
    {L : List ((withTests W inA hp β).variables ι).Point}
    (hL : ∃ F : List ((boundaryFieldData W).variables ι).Point → StateRing,
      IsSymmetricFunctional F ∧ ∀ U, AgreeUpTo K (collapseField κ (testsState W V L) U) (F U))
    {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (listKernelValue r fun U =>
      listKernelValue (κ U) (testsState W V L)) = 0 := by
  set f := testsState W V L
  have hf : IsSymmetricFunctional f := testsState_mem W hβ L
  let κ' := fun S => if S.length < m then κ S else []
  have hκ' : ∀ g, IsSymmetricFunctional g →
      IsSymmetricFunctional fun S => listKernelValue (κ' S) g := fun g hg => by
    refine isSymmetricFunctional_of_relations fun k r' hr' => ?_
    by_cases hk : k < m
    · rw [listKernelValue_congr (g := fun U => listKernelValue (κ U) g) fun e he => by
        simp [κ', (hr'.1 e he).1, hk]]
      exact ih k hk r' hr' g hg
    · rw [listKernelValue_congr (g := 0) fun e he => by simp [κ', (hr'.1 e he).1, hk]]
      simp [listKernelValue]
  have htop : ∀ U : List ((boundaryFieldData W).variables ι).Point, U.length = m →
      collapseField κ f U = collapseField κ' f U + listKernelValue (κ U) f := fun U hU => by
    let Φ := fun S T => (listKernelValue (κ S) fun m' => f (m' ++ T)) -
      listKernelValue (κ' S) fun m' => f (m' ++ T)
    have h : splitSum Φ U = Φ U [] := by
      have h0 := dvd_splitSum_append_sub (a := (0 : StateRing)) (A := U) (B := [])
        (p := fun _ => False) (Φ := Φ) (fun x hx => absurd hx List.not_mem_nil)
        (fun S T ⟨_, _, h⟩ => h.elim) fun S T hS hne => by
          have hlen : S.length < m := hU ▸ hS.length_le.lt_of_ne fun e => hne (hS.eq_of_length e)
          simp [Φ, κ', hlen]
      simpa [sub_eq_zero] using h0
    have hsum : collapseField κ f U = collapseField κ' f U + splitSum Φ U := by
      rw [collapseField, collapseField, ← splitSum_add]
      exact splitSum_congr fun S T _ => by simp [Φ]
    rw [hsum, h]
    simp [Φ, κ', hU]
  obtain ⟨F, hF, hagree⟩ := hL
  have hfull : PowerSeries.coeff i (listKernelValue r (collapseField κ f)) = 0 := by
    have h := AgreeUpTo.list_sum r (fun e _ => (hagree e.2).mul_left e.1) i hi
    rw [show (r.map fun e => e.1 * F e.2).sum = 0 from hr.2 F hF, map_zero] at h
    exact h
  have hlow : listKernelValue r (collapseField κ' f) = 0 :=
    hr.2 _ (isSymmetricFunctional_collapseField hκ' hf)
  rw [listKernelValue_congr (g := fun U => collapseField κ' f U + listKernelValue (κ U) f)
    fun e he => htop e.2 (hr.1 e he).1] at hfull
  rwa [listKernelValue_add, hlow, zero_add] at hfull

end Tests

variable {K : ℕ} (hshape : IsWordKernel (boundaryFieldData W) κ)
  (hbound : ∀ S, ∀ c ∈ κ S, ∀ i, K < i → PowerSeries.coeff i c.1 = 0)
  (hstates : ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ n)
    (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
    (∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) →
    (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) →
    ∀ L : List ((withTests W inA hd β).variables ι).Point,
      (∀ x ∈ L, CompositeIndex.block? x.1 = none) →
      ∃ F : List ((boundaryFieldData W).variables ι).Point → StateRing,
        IsSymmetricFunctional F ∧ ∀ U, AgreeUpTo K (collapseField κ (testsState W V L) U) (F U))

include hshape hbound hstates

omit [Fintype ι] in
/-- **The field respects all relations.** -/
theorem listKernelValue_relation_of_testsStates {m : ℕ}
    {r : List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
    (hr : IsRelation (boundaryFieldData W) m r)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) :
    listKernelValue r (fun U => listKernelValue (κ U) g) = 0 := by
  induction m using Nat.strong_induction_on generalizing r g with
  | _ m ihm =>
  obtain ⟨p, hp, hpv⟩ := exists_combination_relation hshape hbound hr
  have hkill : KillsTestsStates W V K p := fun T _ d inA hd β hβ hβ0 L hL j hj => by
    rw [← hpv]
    exact coeff_relation_testsState W hβ (fun k hk r hr g hg => ihm k hk hr hg) hr
      (hstates T d inA hd β hβ hβ0 L hL) hj
  rw [hpv]
  refine listKernelValue_eq_zero_of_coeff (fun c hc => (hp c hc).2) (fun g hg i hi => ?_) hg
  exact coeff_listKernelValue_eq_zero_of_probes p (fun c hc => (hp c hc).1)
    (exists_constantProbe_residualSpace W hkill) (eq_zero_of_wordProbes_residualSpace W hkill)
    g hg.1 hg.2 hi

omit [Fintype ι] in
/-- **Its values are symmetric functionals of its variables.** -/
theorem isSymmetricFunctional_of_testsStates
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) :
    IsSymmetricFunctional fun U => listKernelValue (κ U) g :=
  isSymmetricFunctional_of_relations fun _ _ hr =>
    listKernelValue_relation_of_testsStates W hshape hbound hstates hr hg

end QuantisationTheory.BVBFV

end
