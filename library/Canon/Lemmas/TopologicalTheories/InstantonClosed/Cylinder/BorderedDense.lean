/-
A bordered equation with end operators which can be solved for a dense set of simple data can be
solved for all data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bordered equations which are solvable for a dense set of data

For a bordered equation on bounded paths with end operators the data with a solution form a
closed subspace of finite codimension.  When it contains the products of smooth functions of
compact support with the vectors of a dense set, it contains every continuous path which tends to
zero at both ends, and by the end operators every bounded one.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isClosed_range_of_finiteDimensional`: closed range.
* `FarTopology.InstantonClosed.Cylinder.exists_solution_of_dense_path`,
  `FarTopology.InstantonClosed.Cylinder.exists_solution_of_dense`: solvability for all data.
* `FarTopology.InstantonClosed.Cylinder.existsUnique_of_dense`: unique solvability.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A bounded linear map of Banach spaces whose range has a complement of finite dimension has
closed range. -/
theorem isClosed_range_of_finiteDimensional {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (C : Submodule ℝ F) [FiniteDimensional ℝ C] (hC : LinearMap.range T.toLinearMap ⊔ C = ⊤) :
    IsClosed (LinearMap.range T.toLinearMap : Set F) := by
  obtain ⟨C', hC'⟩ := exists_isCompl (LinearMap.range T.toLinearMap)
  have hfin : FiniteDimensional ℝ (F ⧸ LinearMap.range T.toLinearMap) := by
    refine Module.Finite.of_surjective ((LinearMap.range T.toLinearMap).mkQ ∘ₗ C.subtype)
      fun q => ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨r, hr, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC ▸ Submodule.mem_top (x := w))
    refine ⟨⟨c, hc⟩, ?_⟩
    simp [(Submodule.Quotient.mk_eq_zero _).2 hr]
  have : FiniteDimensional ℝ C' :=
    (Submodule.quotientEquivOfIsCompl _ C' hC').finiteDimensional
  let L : E × C' →L[ℝ] F := T.coprod C'.subtypeL
  have hL : Function.Surjective L := fun w => by
    obtain ⟨_, ⟨v, rfl⟩, c, hc, rfl⟩ :=
      Submodule.mem_sup.1 (hC'.sup_eq_top ▸ Submodule.mem_top (x := w))
    exact ⟨(v, ⟨c, hc⟩), rfl⟩
  have hopen : IsOpen {x : E × C' | x.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have himage : (LinearMap.range T.toLinearMap : Set F)ᶜ = L '' {x | x.2 ≠ 0} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, rfl⟩ := hL w
      exact ⟨x, fun h => hw ⟨x.1, by simp [L, h]⟩, rfl⟩
    · rintro ⟨⟨v, c⟩, hc, rfl⟩ hmem
      refine hc (Subtype.ext ?_)
      have h1 : (c : F) ∈ LinearMap.range T.toLinearMap := by
        have h := Submodule.sub_mem _ hmem (LinearMap.mem_range_self T.toLinearMap v)
        simpa [L] using h
      exact Submodule.disjoint_def.1 hC'.disjoint _ h1 c.2
  exact ⟨himage ▸ (L.isOpenMap hL) _ hopen⟩

variable {S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {i A : S →ₗ[ℝ] H}

/-- A path of compact support is approximated by finite sums of smooth functions of compact
support times vectors of a dense set. -/
theorem mem_closure_span_smul {D : Set H} (hD : Dense D) {g : ℝ →ᵇ H} {a : ℝ}
    (hg : ∀ t, a ≤ |t| → g t = 0) :
    g ∈ closure (Submodule.span ℝ {f : ℝ →ᵇ H | ∃ (φ : ℝ → ℝ) (c : H), c ∈ D ∧ ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧ ∀ t, f t = φ t • c} : Set (ℝ →ᵇ H)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (g.continuous.uniformContinuous_of_tendsto_cocompact (x := 0) (tendsto_const_nhds.congr' <| by
      rw [cocompact_eq_atBot_atTop]
      refine eventually_sup.2 ⟨?_, ?_⟩
      · filter_upwards [eventually_le_atBot (-a)] with t ht
        exact (hg t (by linarith [neg_le_abs t])).symm
      · filter_upwards [eventually_ge_atTop a] with t ht
        exact (hg t (ht.trans (le_abs_self t))).symm)) (ε / 4) (by linarith)
  set h := δ / 4 with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| / h + 2)
  -- a telescoping partition into bumps of width two steps
  set s : ℕ → ℝ → ℝ := fun j t => Real.smoothTransition (t / h + n - j) with hs
  set φ : ℕ → ℝ → ℝ := fun j t => s j t - s (j + 1) t with hφ
  have hsc : ∀ j, ContDiff ℝ ∞ (s j) := fun j =>
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.div_const h).add contDiff_const).sub contDiff_const)
  have hφ0 : ∀ j t, 0 ≤ φ j t := fun j t =>
    sub_nonneg.2 (Real.smoothTransition.monotone (by push_cast; linarith))
  have hsupp : ∀ j t, φ j t ≠ 0 → |t - ((j : ℝ) - n) * h| < 2 * h := fun j t hne => by
    have h1 : (0 : ℝ) < t / h + n - j := lt_of_not_ge fun hle => hne (by
      simp only [φ, s, Real.smoothTransition.zero_of_nonpos hle,
        Real.smoothTransition.zero_of_nonpos (show t / h + n - ((j + 1 : ℕ) : ℝ) ≤ 0 by
          push_cast; linarith), sub_zero])
    have h2 : t / h + n - j < 2 := lt_of_not_ge fun hle => hne (by
      simp only [φ, s, Real.smoothTransition.one_of_one_le (show 1 ≤ t / h + n - j by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t / h + n - ((j + 1 : ℕ) : ℝ) by
          push_cast; linarith), sub_self])
    rw [show t - ((j : ℝ) - n) * h = (t / h + n - j) * h by field_simp; ring, abs_mul,
      abs_of_pos hh0, abs_of_pos h1]
    exact mul_lt_mul_of_pos_right h2 hh0
  have hcs : ∀ j, HasCompactSupport (φ j) := fun j =>
    HasCompactSupport.intro (isCompact_Icc (a := ((j : ℝ) - n) * h - 2 * h)
      (b := ((j : ℝ) - n) * h + 2 * h)) fun t ht => by
        by_contra hne
        obtain ⟨h1, h2⟩ := abs_lt.1 (hsupp j t hne)
        exact ht ⟨by linarith, by linarith⟩
  have hsum : ∀ t, ∑ j ∈ Finset.range (2 * n), φ j t = s 0 t - s (2 * n) t := fun t =>
    Finset.sum_range_sub' (fun j => s j t) _
  have hle1 : ∀ t, ∑ j ∈ Finset.range (2 * n), φ j t ≤ 1 := fun t => by
    rw [hsum]
    simp only [s]
    linarith [Real.smoothTransition.le_one (t / h + n - ((0 : ℕ) : ℝ)),
      Real.smoothTransition.nonneg (t / h + n - ((2 * n : ℕ) : ℝ))]
  have hone : ∀ t, |t| ≤ a → ∑ j ∈ Finset.range (2 * n), φ j t = 1 := fun t ht => by
    have h1 : |t / h| ≤ |a| / h := by
      rw [abs_div, abs_of_pos hh0]
      exact div_le_div_of_nonneg_right (ht.trans (le_abs_self a)) hh0.le
    obtain ⟨hlo, hhi⟩ := abs_le.1 h1
    rw [hsum]
    simp only [s]
    rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith),
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]
  choose c hcD hc using fun j : ℕ =>
    hD.exists_dist_lt (g (((j : ℝ) - n) * h)) (show 0 < ε / 4 by linarith)
  obtain ⟨C, hC⟩ : ∃ C, ∀ j ∈ Finset.range (2 * n), ‖c j‖ ≤ C :=
    ⟨∑ j ∈ Finset.range (2 * n), ‖c j‖,
      fun j hj => Finset.single_le_sum (f := fun j => ‖c j‖) (fun j _ => norm_nonneg _) hj⟩
  have hone' : ∀ j t, |φ j t| ≤ 1 := fun j t => abs_le.2 ⟨by linarith [hφ0 j t], by
    simp only [φ, s]
    linarith [Real.smoothTransition.le_one (t / h + n - j),
      Real.smoothTransition.nonneg (t / h + n - ((j + 1 : ℕ) : ℝ))]⟩
  let F : ℕ → ℝ →ᵇ H := fun j => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => φ j t • c j) (((hsc j).sub (hsc (j + 1))).continuous.smul continuous_const) ‖c j‖
    fun t => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hone' j t)
  refine ⟨∑ j ∈ Finset.range (2 * n), F j, Submodule.sum_mem _ fun j _ => Submodule.subset_span
    ⟨φ j, c j, hcD j, (hsc j).sub (hsc (j + 1)), hcs j, fun t => rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by linarith)).2 fun t => ?_)
    (show ε / 2 < ε by linarith)
  have hw : g t = (∑ j ∈ Finset.range (2 * n), φ j t) • g t := by
    by_cases ht : |t| ≤ a
    · rw [hone t ht, one_smul]
    · rw [hg t (not_le.1 ht).le, smul_zero]
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.coe_sum,
    Finset.sum_apply, F, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [hw, Finset.sum_smul, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ Finset.range (2 * n), (φ j t • g t - φ j t • c j)‖
      ≤ ∑ j ∈ Finset.range (2 * n), φ j t * (ε / 2) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 j t)]
        by_cases hz : φ j t = 0
        · simp [hz]
        · refine mul_le_mul_of_nonneg_left ?_ (hφ0 j t)
          have h1 := hu (show dist t (((j : ℝ) - n) * h) < δ by
            rw [Real.dist_eq]; linarith [hsupp j t hz])
          rw [← dist_eq_norm]
          linarith [dist_triangle (g t) (g (((j : ℝ) - n) * h)) (c j), hc j]
    _ = (∑ j ∈ Finset.range (2 * n), φ j t) * (ε / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ε / 2 := mul_le_of_le_one_left (by linarith) (hle1 t)

variable [CompleteSpace H] [CompleteSpace P] [CompleteSpace Y] [FiniteDimensional ℝ Y]
  {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}

section Moving

variable {A : ℝ → S →ₗ[ℝ] H} {Ap Am : S →ₗ[ℝ] H} {c : ℝ}
  (hp : IsEndOperator i Ap Bp Gp) (hm : IsEndOperator i Am Bm Gm)
  (hAp : ∀ t, c ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -c → A t = Am)
  (hwin : ∀ t₀ ∈ Icc (-c) c, ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H))
    (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
      ∀ t, |t - t₀| < η → A t = A' t)

variable
  (hBp : ∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖B t - Bp‖ ≤ η)
  (hBm : ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖B t - Bm‖ ≤ η)
  (hA : ∀ φ, Continuous fun t => A t φ)

include hp hm hBp hBm hAp hAm hwin hA

/-- **Solvable for all data.**  With end operators, a bordered equation whose principal part rests
early and late is solvable if it is so for the products of smooth functions of compact support
with the vectors of a dense set. -/
theorem exists_solution_of_dense_path {D : Set H} (hD : Dense D)
    (hsolve : ∀ (φ : ℝ → ℝ) (c : H) (f : ℝ →ᵇ H) (y : Y), c ∈ D → ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, f t = φ t • c) →
      ∃ x : (ℝ →ᵇ H) × P, IsWeakPath i A B ⇑(f - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = y)
    (w : (ℝ →ᵇ H) × Y) :
    ∃ x : (ℝ →ᵇ H) × P, IsWeakPath i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2 := by
  -- the pairs of a solution and its data form a Banach space
  let G : Submodule ℝ (((ℝ →ᵇ H) × P) × ((ℝ →ᵇ H) × Y)) :=
    { carrier := {z | IsWeakPath i A B ⇑(z.2.1 - Ψ z.1.2) z.1.1 ∧ Q z.1.1 + M z.1.2 = z.2.2}
      zero_mem' := ⟨fun φ t => by simpa using hasDerivAt_const t (0 : ℝ), by simp⟩
      add_mem' := fun {x y} hx hy => ⟨by
        convert hx.1.add hy.1 using 1 <;> funext t <;> simp
        abel, by
        simp only [Prod.fst_add, Prod.snd_add, map_add, ← hx.2, ← hy.2]
        abel⟩
      smul_mem' := fun c x hx => ⟨by
        convert hx.1.smul c using 1 <;> funext t <;> simp [smul_sub], by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add, hx.2]⟩ }
  have hGc : IsClosed (G : Set (((ℝ →ᵇ H) × P) × ((ℝ →ᵇ H) × Y))) := by
    refine isSeqClosed_iff_isClosed.1 fun z z₀ hz hlim => ⟨?_, ?_⟩
    · exact mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
        ((((by fun_prop : Continuous fun z : ((ℝ →ᵇ H) × P) × ((ℝ →ᵇ H) × Y) =>
          z.2.1 - Ψ z.1.2).tendsto z₀).comp hlim).prodMk_nhds
          ((continuous_fst.fst.tendsto z₀).comp hlim))
        (Eventually.of_forall fun n => mem_weakGraph.2 (hz n).1))
    · refine tendsto_nhds_unique (((by fun_prop : Continuous fun z :
        ((ℝ →ᵇ H) × P) × ((ℝ →ᵇ H) × Y) => Q z.1.1 + M z.1.2).tendsto z₀).comp hlim) ?_
      exact ((continuous_snd.snd.tendsto z₀).comp hlim).congr fun n => ((hz n).2).symm
  have : CompleteSpace G := hGc.completeSpace_coe
  let T : G →L[ℝ] (ℝ →ᵇ H) × Y :=
    (ContinuousLinearMap.snd ℝ ((ℝ →ᵇ H) × P) ((ℝ →ᵇ H) × Y)) ∘L G.subtypeL
  have hrange : ∀ w, w ∈ LinearMap.range T.toLinearMap ↔
      ∃ x : (ℝ →ᵇ H) × P, IsWeakPath i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2 := fun w =>
    ⟨fun ⟨z, hz⟩ => ⟨z.1.1, hz ▸ z.2⟩, fun ⟨x, hx⟩ => ⟨⟨(x, w), hx⟩, rfl⟩⟩
  -- its range is closed, as a finite dimensional space complements it
  obtain ⟨V, hV, hcok⟩ := exists_finiteDimensional_cokernel_moving hp hm hAp hAm hBp hBm hwin
  have hsup : LinearMap.range T.toLinearMap ⊔ V.prod ⊤ = ⊤ := eq_top_iff.2 fun w _ => by
    obtain ⟨v, g, hv, hg⟩ := hcok w.1
    refine Submodule.mem_sup.2 ⟨(g, Q v), (hrange _).2 ⟨(v, 0), by simpa using hv, by simp⟩,
      (w.1 - g, w.2 - Q v), ⟨hg, trivial⟩, by simp⟩
  have : FiniteDimensional ℝ (V.prod (⊤ : Submodule ℝ Y)) :=
    FiniteDimensional.of_injective
      (((LinearMap.fst ℝ (ℝ →ᵇ H) Y ∘ₗ (V.prod ⊤).subtype).codRestrict V fun z => z.2.1).prod
        (LinearMap.snd ℝ (ℝ →ᵇ H) Y ∘ₗ (V.prod ⊤).subtype)) fun a b h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2)
  have hclosed := isClosed_range_of_finiteDimensional T _ hsup
  -- the range holds every path of compact support
  have hy : ∀ y : Y, ((0 : ℝ →ᵇ H), y) ∈ LinearMap.range T.toLinearMap := fun y => by
    obtain ⟨c, hc⟩ : D.Nonempty := hD.nonempty
    exact (hrange _).2 (hsolve 0 c 0 y hc contDiff_const HasCompactSupport.zero fun t => by simp)
  have hcomp : ∀ (g : ℝ →ᵇ H) (a : ℝ), (∀ t, a ≤ |t| → g t = 0) →
      (g, (0 : Y)) ∈ LinearMap.range T.toLinearMap := fun g a hg => by
    have hpre : IsClosed {f : ℝ →ᵇ H | (f, (0 : Y)) ∈ LinearMap.range T.toLinearMap} :=
      hclosed.preimage (continuous_id.prodMk continuous_const)
    refine (hpre.closure_subset_iff.2 fun f hf => ?_) (mem_closure_span_smul hD hg)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, c, hc, hφ, hsupp, hf⟩ := hf
      exact (hrange _).2 (hsolve φ c f 0 hc hφ hsupp hf)
    | zero => exact (LinearMap.range T.toLinearMap).zero_mem
    | add x y _ _ hx hy =>
      show (x + y, (0 : Y)) ∈ LinearMap.range T.toLinearMap
      simpa using (LinearMap.range T.toLinearMap).add_mem hx hy
    | smul r x _ hx =>
      show (r • x, (0 : Y)) ∈ LinearMap.range T.toLinearMap
      simpa using (LinearMap.range T.toLinearMap).smul_mem r hx
  -- and every path which tends to zero at both ends
  have hzero : ∀ g : ℝ →ᵇ H, (∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖g t‖ ≤ η) →
      (g, (0 : Y)) ∈ LinearMap.range T.toLinearMap := fun g hg => by
    refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨a, ha⟩ := hg (ε / 2) (by linarith)
    set θ : ℝ → ℝ := fun t => max 0 (min 1 (a + 1 - |t|)) with hθ
    have hθ1 : ∀ t, |θ t| ≤ 1 := fun t =>
      abs_le.2 ⟨by linarith [le_max_left 0 (min 1 (a + 1 - |t|))],
        max_le zero_le_one (min_le_left _ _)⟩
    set g' := mulOp (scalePath θ (by fun_prop) hθ1
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) g
    refine ⟨(g', 0), hcomp g' (a + 1) fun t ht => ?_, ?_⟩
    · have : θ t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [g', mulOp_apply, this]
    · rw [dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _)]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by linarith)).2 fun t => ?_)
        (show ε / 2 < ε by linarith)
      have hval : (g - g') t = (1 - θ t) • g t := by simp [g', mulOp_apply, sub_smul]
      rw [hval]
      by_cases ht : a ≤ |t|
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (ha t ht)
        · linarith [le_abs_self (θ t), hθ1 t]
        · linarith [le_max_left 0 (min 1 (a + 1 - |t|))]
      · have h1 : θ t = 1 := by
          simp only [θ]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simp [h1]
        linarith
  -- the end operators solve up to such a path
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep |c|
  obtain ⟨ξ, e, hξ, he, hξ01, hξ0, hξ1, heC, he0⟩ := hstep (-|c| - 1)
  have h1χ : ∀ t, |χ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩
  have h1ξ : ∀ t, |1 - ξ t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hξ01 t).2], by linarith [(hξ01 t).1]⟩
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hξc : Continuous fun t => 1 - ξ t :=
    continuous_const.sub (continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt)
  set one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H) with hone
  set u := Gp w.1 with hu
  set u' := Gm w.1 with hu'
  set v : ℝ →ᵇ H := mulOp (scalePath χ hχc h1χ one) u +
    mulOp (scalePath _ hξc h1ξ one) u' with hv
  set r : ℝ →ᵇ H := mulOp (scalePath χ hχc h1χ one) w.1 + mulOp (scalePath d hd hdC one) u +
      mulOp (B - BoundedContinuousFunction.const ℝ Bp) (mulOp (scalePath χ hχc h1χ one) u) +
    (mulOp (scalePath _ hξc h1ξ one) w.1 - mulOp (scalePath e he heC one) u' +
      mulOp (B - BoundedContinuousFunction.const ℝ Bm) (mulOp (scalePath _ hξc h1ξ one) u'))
    with hr
  have hweak : IsWeakPath i A B r v := by
    have h1 := IsWeakPath.congr_operator (A' := fun _ => Ap)
      (((hp.isWeak w.1).timeSmul hχ).change (⇑B)) fun t => (le_total t |c|).imp
        (fun h => show χ t • Gp w.1 t = 0 by rw [hχ0 t h, zero_smul])
        fun h => hAp t ((le_abs_self c).trans h)
    have h2 := IsWeakPath.congr_operator (A' := fun _ => Am)
      (((hm.isWeak w.1).timeSmul (χ := fun t => 1 - ξ t) (d := fun t => -e t)
      fun t => (hξ t).const_sub 1).change (⇑B)) fun t => (le_total (-|c|) t).imp
        (fun h => show (1 - ξ t) • Gm w.1 t = 0 by rw [hξ1 t (by linarith), sub_self, zero_smul])
        fun h => hAm t (h.trans (neg_le_neg (le_abs_self c)))
    convert h1.add h2 using 1
    · funext t
      simp [r, hone, mulOp_apply, u, u', sub_eq_add_neg]
    · funext t
      simp [v, hone, mulOp_apply, u, u']
  have hdiff : ((w.1 - r, (0 : Y))) ∈ LinearMap.range T.toLinearMap := hzero _ fun η hη => by
    obtain ⟨ap, hap⟩ := hBp (η / (‖u‖ + ‖u'‖ + 1)) (by positivity)
    obtain ⟨am, ham⟩ := hBm (η / (‖u‖ + ‖u'‖ + 1)) (by positivity)
    refine ⟨max (max ap am) (|c| + 2), fun t ht => ?_⟩
    have hmax := le_max_left (max ap am) (|c| + 2)
    have hb : ∀ (X : H →L[ℝ] H) (z : ℝ →ᵇ H), ‖X‖ ≤ η / (‖u‖ + ‖u'‖ + 1) →
        ‖z‖ ≤ ‖u‖ + ‖u'‖ → ‖X (z t)‖ ≤ η := fun X z hX hz =>
      (X.le_of_opNorm_le_of_le hX ((z.norm_coe_le_norm t).trans hz)).trans (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith)
    rcases le_abs'.1 ht with hlo | hhi
    · have e1 : χ t = 0 := hχ0 t (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c])
      have e2 : ξ t = 0 := hξ0 t (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c])
      have e3 : d t = 0 := hd0 t (Or.inl (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c]))
      have e4 : e t = 0 := he0 t (Or.inl (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c]))
      have hval : (w.1 - r) t = -((B t - Bm) (u' t)) := by
        simp [r, hone, mulOp_apply, e1, e2, e3, e4]
      rw [hval, norm_neg]
      exact hb _ u' (ham t (by linarith [le_max_right ap am])) (by linarith [norm_nonneg u])
    · have e1 : χ t = 1 := hχ1 t (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c])
      have e2 : ξ t = 1 := hξ1 t (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c])
      have e3 : d t = 0 := hd0 t (Or.inr (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c]))
      have e4 : e t = 0 := he0 t (Or.inr (by linarith [le_max_right (max ap am) (|c| + 2), abs_nonneg c]))
      have hval : (w.1 - r) t = -((B t - Bp) (u t)) := by
        simp [r, hone, mulOp_apply, e1, e2, e3, e4]
      rw [hval, norm_neg]
      exact hb _ u (hap t (by linarith [le_max_left ap am])) (by linarith [norm_nonneg u'])
  have hvr : (r, Q v) ∈ LinearMap.range T.toLinearMap :=
    (hrange _).2 ⟨(v, 0), by simpa using hweak, by simp⟩
  refine (hrange w).1 ?_
  have h := Submodule.add_mem _ (Submodule.add_mem _ hvr hdiff) (hy (w.2 - Q v))
  simpa using h

end Moving

variable (hp : IsEndOperator i A Bp Gp) (hm : IsEndOperator i A Bm Gm)
  (hBp : ∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖B t - Bp‖ ≤ η)
  (hBm : ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖B t - Bm‖ ≤ η)

include hp

omit [CompleteSpace H] [CompleteSpace P] [CompleteSpace Y] [FiniteDimensional ℝ Y] in
/-- The windows of a principal part at rest. -/
theorem exists_window_const (t₀ : ℝ) : ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H))
    (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
      ∀ t, |t - t₀| < η → (fun _ => A) t = A' t :=
  ⟨1, one_pos, fun _ => A, BoundedContinuousFunction.const ℝ Bp, Gp, hp.isPathOperator,
    fun _ _ => rfl⟩

include hm hBp hBm

/-- **Solvable for all data, at rest.** -/
theorem exists_solution_of_dense {D : Set H} (hD : Dense D)
    (hsolve : ∀ (φ : ℝ → ℝ) (c : H) (f : ℝ →ᵇ H) (y : Y), c ∈ D → ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, f t = φ t • c) →
      ∃ x : (ℝ →ᵇ H) × P, IsWeak i A B ⇑(f - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = y)
    (w : (ℝ →ᵇ H) × Y) :
    ∃ x : (ℝ →ᵇ H) × P, IsWeak i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2 :=
  exists_solution_of_dense_path (c := 0) hp hm (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t₀ _ => exists_window_const hp t₀) hBp hBm (fun _ => continuous_const) hD hsolve w

/-- **Unique solvability from a dense set and injectivity.** -/
theorem existsUnique_of_dense {D : Set H} (hD : Dense D)
    (hsolve : ∀ (φ : ℝ → ℝ) (c : H) (f : ℝ →ᵇ H) (y : Y), c ∈ D → ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, f t = φ t • c) →
      ∃ x : (ℝ →ᵇ H) × P, IsWeak i A B ⇑(f - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = y)
    (hinj : ∀ x : (ℝ →ᵇ H) × P, IsWeak i A B ⇑(-Ψ x.2) x.1 → Q x.1 + M x.2 = 0 → x = 0)
    (w : (ℝ →ᵇ H) × Y) :
    ∃! x : (ℝ →ᵇ H) × P, IsWeak i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2 := by
  obtain ⟨x, hx⟩ := exists_solution_of_dense hp hm hBp hBm hD hsolve w
  refine ⟨x, hx, fun x' hx' => sub_eq_zero.1 (hinj _ ?_ ?_)⟩
  · convert hx'.1.sub hx.1 using 1 <;> funext t <;> simp
  · simp only [Prod.fst_sub, Prod.snd_sub, map_sub]
    rw [sub_add_sub_comm, hx'.2, hx.2, sub_self]

end FarTopology.InstantonClosed.Cylinder

end
