/-
Every family of surfaces with regular ends is replaced by one in general position.
-/
import Canon.Lemmas.SurfaceKnot.Perturb.ChartChange
import Canon.Lemmas.SurfaceKnot.Perturb.Shift
import Canon.Lemmas.SurfaceKnot.Perturb.Systems
import Canon.Lemmas.SurfaceKnot.Fibres
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# General position of a family of surfaces

A family with an ambient isotopy and regular ends can be replaced by one with the same ends that is
in general position at every time and regular at a dense set of times: slow it down near the ends
and move it by a small generic polynomial map in between.

* `SurfaceKnot.Family.IsRegularAt.isGenericAt`: a regular time is in general position.
* `SurfaceKnot.Family.exists_generic`: the replacement.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace SurfaceKnot

/-! ### Sheets given by their differentials -/

/-- A vector orthogonal to the normal of an injective differential is in its image. -/
theorem exists_eq_of_inner_cross₃_eq_zero {D : E2 →L[ℝ] E3} (hD : Function.Injective D) {d : E3}
    (hd : ⟪cross₃ (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)), d⟫_ℝ = 0) :
    ∃ w, D w = d := by
  set n := cross₃ (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)) with hn
  have hn0 : n ≠ 0 := (injective_iff_cross₃_ne_zero D).1 hD
  have hle : LinearMap.range (D : E2 →ₗ[ℝ] E3) ≤ (ℝ ∙ n)ᗮ := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ContinuousLinearMap.coe_coe,
      E2.eq_sum_single w, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hn, inner_cross₃_left, inner_cross₃_right]
    simp
  have hfin : Module.finrank ℝ (LinearMap.range (D : E2 →ₗ[ℝ] E3)) =
      Module.finrank ℝ (ℝ ∙ n)ᗮ := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    rw [LinearMap.finrank_range_of_inj hD,
      Submodule.finrank_orthogonal_span_singleton (E := E3) (n := 2) hn0]
    simp
  have : d ∈ LinearMap.range (D : E2 →ₗ[ℝ] E3) := by
    rw [Submodule.eq_of_le_of_finrank_eq hle hfin,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hd
  exact this

/-- The inner product of two vectors of three-space in coordinates. -/
theorem inner_eq_sum_three (u v : E3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Vectors orthogonal to three vectors with non-zero determinant are zero. -/
theorem eq_zero_of_det₃_ne_zero {a b c d : E3} (h : det₃ a b c ≠ 0) (ha : ⟪a, d⟫_ℝ = 0)
    (hb : ⟪b, d⟫_ℝ = 0) (hc : ⟪c, d⟫_ℝ = 0) : d = 0 := by
  by_contra hd
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨⇑d, fun h0 => hd (WithLp.ofLp_injective 2 h0), ?_⟩)
  funext i
  rw [inner_eq_sum_three] at ha hb hc
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- A vanishing determinant gives a non-zero vector orthogonal to the three vectors. -/
theorem exists_orthogonal_of_det₃_eq_zero {a b c : E3} (h : det₃ a b c = 0) :
    ∃ d : E3, d ≠ 0 ∧ ⟪a, d⟫_ℝ = 0 ∧ ⟪b, d⟫_ℝ = 0 ∧ ⟪c, d⟫_ℝ = 0 := by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm v, by simpa using hv, ?_, ?_, ?_⟩ <;>
    rw [inner_eq_sum_three]
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv0 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv0 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv0 2

/-- If the cross product vanishes, what is orthogonal to the second vector is orthogonal to the
first. -/
theorem inner_eq_zero_of_cross₃_eq_zero {a b d : E3} (h : cross₃ a b = 0) (hb : b ≠ 0)
    (hd : ⟪b, d⟫_ℝ = 0) : ⟪a, d⟫_ℝ = 0 := by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two, PiLp.zero_apply] at h0 h1 h2
  have key : ⟪a, d⟫_ℝ * ⟪b, b⟫_ℝ = ⟪a, b⟫_ℝ * ⟪b, d⟫_ℝ := by
    simp only [inner_eq_sum_three]
    linear_combination (d 1 * b 2 - d 2 * b 1) * h0 + (d 2 * b 0 - d 0 * b 2) * h1 +
      (d 0 * b 1 - d 1 * b 0) * h2
  rw [hd, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_right (inner_self_ne_zero.2 hb)

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable {e : Family A} {t : ℝ}

/-- Immersed sheets with dependent normals contain a common non-zero vector. -/
theorem exists_dependent_of_det₃_eq_zero {p : Fin 3 → M} (hp : ∀ i, e.IsImmersedAt t (p i))
    (h : det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) = 0) :
    ∃ w : Fin 3 → E2, (∀ i, w i ≠ 0) ∧
      ∀ i j, e.shadowDeriv t (p i) (w i) = e.shadowDeriv t (p j) (w j) := by
  obtain ⟨d, hd, h0, h1, h2⟩ := exists_orthogonal_of_det₃_eq_zero h
  have hall : ∀ i, ⟪e.normal t (p i), d⟫_ℝ = 0 := by
    intro i; fin_cases i <;> assumption
  choose w hw using fun i => exists_eq_of_inner_cross₃_eq_zero (hp i) (by
    have := hall i
    rwa [normal, shadowTangent_eq, shadowTangent_eq] at this)
  exact ⟨w, fun i hi => hd (by rw [← hw i, hi, map_zero]), fun i j => (hw i).trans (hw j).symm⟩

/-- Immersed sheets with independent normals contain no common non-zero vector. -/
theorem eq_zero_of_det₃_normal_ne_zero {p : Fin 3 → M}
    (h : det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) ≠ 0)
    (hp : ∀ i, e.IsImmersedAt t (p i)) {w : Fin 3 → E2}
    (hw : ∀ i j, e.shadowDeriv t (p i) (w i) = e.shadowDeriv t (p j) (w j)) : w = 0 := by
  have hd : ∀ i, ⟪e.normal t (p i), e.shadowDeriv t (p 0) (w 0)⟫_ℝ = 0 := fun i => by
    rw [hw 0 i]
    exact e.inner_normal_shadowDeriv t _ _
  have h0 := eq_zero_of_det₃_ne_zero h (hd 0) (hd 1) (hd 2)
  funext i
  exact hp i (by rw [hw i 0, h0, Pi.zero_apply, map_zero])

/-- Regularity at a time depends only on the member at that time. -/
theorem IsRegularAt.of_toFun_eq {e' : Family A} {t' : ℝ} (h : e.IsRegularAt t)
    (heq : e'.toFun t' = e.toFun t) : e'.IsRegularAt t' := by
  have hs : e'.shadow t' = e.shadow t := funext fun a => by simp [shadow, heq]
  have hn : e'.normal t' = e.normal t := funext fun a => by simp [normal, shadowTangent, heq]
  have hd : e'.shadowDeriv t' = e.shadowDeriv t := funext fun a => by simp [shadowDeriv, hs]
  have hi : e'.IsImmersedAt t' = e.IsImmersedAt t := funext fun a => by simp [IsImmersedAt, hd]
  have hm : ∀ {n} (p : Fin n → M), e'.IsMultiple t' p ↔ e.IsMultiple t p := fun p => by
    simp [IsMultiple, hs]
  refine ⟨fun a ha => ?_, fun a b ha hb => h.branch_alone a b (by rwa [hi] at ha)
    (by rwa [hs] at hb), fun p hp => ?_, fun p hp => ?_, fun p hp => h.no_quadruple p ((hm p).1 hp)⟩
  · rw [hi] at ha
    simpa [hd, shadowSecond, hs] using h.branch a ha
  · rw [hn]; exact h.double p ((hm p).1 hp)
  · rw [hn]; exact h.triple p ((hm p).1 hp)

theorem IsMultiple.comp {n m : ℕ} {p : Fin n → M} (h : e.IsMultiple t p) {f : Fin m → Fin n}
    (hf : Function.Injective f) : e.IsMultiple t (p ∘ f) :=
  ⟨h.1.comp hf, fun _ _ => h.2 _ _⟩

/-- At a regular time the sheets of a multiple point are immersed. -/
theorem IsRegularAt.immersed (h : e.IsRegularAt t) {n : ℕ} {p : Fin n → M}
    (hp : e.IsMultiple t p) (hn : 2 ≤ n) (i : Fin n) : e.IsImmersedAt t (p i) := by
  by_contra hi
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i
  exact hj (hp.1 (h.branch_alone _ _ hi (hp.2 j i)))

/-- A regular time is in general position. -/
theorem IsRegularAt.isGenericAt (h : e.IsRegularAt t) : e.IsGenericAt t where
  branch := h.branch
  branch_two a b _ ha hb _ hba _ := absurd (h.branch_alone a b ha hb) hba
  branch_immersed a b ha hb hba := absurd (h.branch_alone a b ha hb) hba
  pairwise p hp := h.double (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective 2))
  turn_curve p hp h0 := absurd h0 (h.triple p hp)
  turn_nondegenerate p hp w hw0 hw := absurd
    (eq_zero_of_det₃_normal_ne_zero (h.triple p hp) (h.immersed hp (by norm_num)) hw) hw0
  quadruple_triple p hp := absurd hp (h.no_quadruple p)
  quadruple_speed p hp := absurd hp (h.no_quadruple p)
  no_quintuple := h.no_quintuple

end Family

/-! ### The data in finitely many charts -/

namespace Family

variable (e : Family A) (S : Finset M)

/-- The slowed family in the charts around finitely many points. -/
def chartData : ChartData {a // a ∈ S} where
  domain a := univ ×ˢ (A.chart a.1).target
  isOpen_domain a := isOpen_univ.prod (A.chart a.1).open_target
  base a := e.slowed.chartShadow a.1
  contDiffOn_base a := proj.contDiff.comp_contDiffOn (e.slowed.contDiffOn a.1)
  pos a z := timeSpace (z.1, e.slowed.chartMap a.1 z)
  contDiffOn_pos a :=
    timeSpace.contDiff.comp_contDiffOn (contDiffOn_fst.prodMk (e.slowed.contDiffOn a.1))
  immersive a z hz := by
    have hd : HasFDerivAt (fun z => timeSpace (z.1, e.slowed.chartMap a.1 z))
        (timeSpace.comp ((ContinuousLinearMap.fst ℝ ℝ E2).prod
          (fderiv ℝ (e.slowed.chartMap a.1) z))) z :=
      timeSpace.hasFDerivAt.comp z (hasFDerivAt_fst.prodMk
        ((e.slowed.contDiffAt_chartMap hz.2).differentiableAt (by simp)).hasFDerivAt)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨s, w⟩ := v
    have h0 := injective_timeSpace (hv.trans (map_zero timeSpace).symm)
    obtain ⟨h1, h2⟩ : s = 0 ∧ fderiv ℝ (e.slowed.chartMap a.1) z (s, w) = 0 := by
      simpa [Prod.ext_iff] using h0
    subst h1
    rw [e.slowed.injective_fderiv_chartMap hz.2 w h2]
    rfl
  weight := pertWeight
  contDiff_weight := contDiff_pertWeight

variable {e S} {ρ : ContDiffBump (0 : E4)} {c : Coeff}

/-- A configuration of points of the perturbed family, with the jets that give its data. -/
theorem exists_config (h : IsSmall ρ c) (hS : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source)
    (hρ : ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn) {t : ℝ}
    (ht : pertWeight t ≠ 0) {n : ℕ} (p : Fin n → M) (hp : Function.Injective p) :
    ∃ k, ∃ x ∈ (e.chartData S).good k, x.1 = t ∧
      ((∀ i j, (e.perturbed h).shadow t (p i) = (e.perturbed h).shadow t (p j)) →
        (e.chartData S).Meets c k x) ∧
      ∀ i, ∃ T : E2 →L[ℝ] E2, Function.Bijective T ∧
        (∀ w, (e.perturbed h).shadowDeriv t (p i) w =
          jetDir (T w) ((e.chartData S).jets c k x i)) ∧
        (e.perturbed h).shadowVelocity t (p i) = jetVel ((e.chartData S).jets c k x i) ∧
        ∀ w, ∃ u, (e.perturbed h).shadowSecond t (p i) w =
          jetSec (T w) ((e.chartData S).jets c k x i) +
            jetDir u ((e.chartData S).jets c k x i) := by
  choose a haS ha using fun i => hS (p i)
  let k : Fin n → {a // a ∈ S} := fun i => ⟨a i, haS i⟩
  let x : ℝ × (Fin n → E2) := (t, fun i => A.chart (a i) (p i))
  have hx : x ∈ (e.chartData S).good k := by
    refine ⟨fun i => ⟨trivial, (A.chart (a i)).map_source (ha i)⟩, ht, fun i j hij => hp ?_⟩
    have h1 := congrArg Prod.snd (injective_timeSpace hij)
    simp only [ChartData.pt, chartMap, x, k, (A.chart (a i)).left_inv (ha i),
      (A.chart (a j)).left_inv (ha j)] at h1
    exact e.slowed.injective t h1
  have hjet : ∀ i, (e.chartData S).jets c k x i =
      jet2 ((e.perturbed h).chartShadow (a i)) (t, A.chart (a i) (p i)) := by
    intro i
    have hev : (e.chartData S).map (k i) c =ᶠ[𝓝 (t, A.chart (a i) (p i))]
        (e.perturbed h).chartShadow (a i) := by
      filter_upwards [(((e.chartData S).isOpen_domain (k i)).mem_nhds
        (x := (t, A.chart (a i) (p i)))
        ⟨trivial, (A.chart (a i)).map_source (ha i)⟩)] with z _
      exact (e.shadow_perturbed h z.1 _ (hρ _ _)).symm
    simp only [ChartData.jets, jet2, ChartData.pt, x, hev.eq_of_nhds, hev.fderiv_eq,
      (hev.fderiv (𝕜 := ℝ)).fderiv_eq]
  refine ⟨k, x, hx, rfl, fun hm i j => ?_, fun i => ?_⟩
  · obtain ⟨-, -, hi, -⟩ := (e.perturbed h).exists_jet_eq (ha i) t
    obtain ⟨-, -, hj, -⟩ := (e.perturbed h).exists_jet_eq (ha j) t
    rw [hjet, hjet, ← hi, ← hj, hm i j]
  · obtain ⟨T, hT, -, h1, h2, h3⟩ := (e.perturbed h).exists_jet_eq (ha i) t
    rw [hjet]
    exact ⟨T, hT, h1, h2, h3⟩

/-- The properties that almost every perturbation has. -/
structure IsGoodCoeff {ι : Type*} (C : ChartData ι) (c : Coeff) : Prop where
  rank : ∀ k : Fin 1 → ι, ∀ x ∈ C.good k, ¬ ∀ v, jetDir v (C.jets c k x 0) = 0
  branch : ∀ k : Fin 1 → ι, ∀ x ∈ C.good k, ∀ v : E2, v ≠ 0 →
    jetDir v (C.jets c k x 0) = 0 → ∀ z, jetDir z (C.jets c k x 0) ≠ jetSec v (C.jets c k x 0)
  branch_two : ∀ k : Fin 3 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ v : E2, v ≠ 0 →
    jetDir v (C.jets c k x 0) ≠ 0
  branch_immersed : ∀ k : Fin 2 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ v : Fin 2 → E2,
    (∀ i, v i ≠ 0) → ¬ ∀ i, jetDir (v i) (C.jets c k x i) = 0
  tangency : ∀ k : Fin 3 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ a : E3, a ≠ 0 →
    ¬ ((∀ v, ⟪a, jetDir v (C.jets c k x 0)⟫_ℝ = 0) ∧
      ∀ v, ⟪a, jetDir v (C.jets c k x 1)⟫_ℝ = 0)
  turn : ∀ k : Fin 3 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ w : Fin 3 → E2,
    (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) →
    (∀ p q, jetDir (w p) (C.jets c k x p) = jetDir (w q) (C.jets c k x q)) →
    (∀ z : Fin 3 → E2, ¬ ∀ p q,
      jetDir (z p) (C.jets c k x p) + jetVel (C.jets c k x p) =
        jetDir (z q) (C.jets c k x q) + jetVel (C.jets c k x q)) ∧
    ∀ z : Fin 3 → E2, ¬ ∀ p q,
      jetDir (z p) (C.jets c k x p) + jetSec (w p) (C.jets c k x p) =
        jetDir (z q) (C.jets c k x q) + jetSec (w q) (C.jets c k x q)
  quadruple : ∀ k : Fin 4 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ w : Fin 3 → E2,
    (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) → ¬ ∀ p q : Fin 3,
      jetDir (w p) (C.jets c k x p.castSucc) = jetDir (w q) (C.jets c k x q.castSucc)
  speed : ∀ k : Fin 4 → ι, ∀ x ∈ C.good k, C.Meets c k x → ∀ z : Fin 4 → E2, ¬ ∀ p q,
    jetDir (z p) (C.jets c k x p) + jetVel (C.jets c k x p) =
      jetDir (z q) (C.jets c k x q) + jetVel (C.jets c k x q)
  quintuple : ∀ k : Fin 5 → ι, ∀ x ∈ C.good k, ¬ C.Meets c k x
  alone_countable : ∀ k : Fin 2 → ι, {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
    ∃ v : E2, v ≠ 0 ∧ jetDir v (C.jets c k x 0) = 0}.Countable
  double_countable : ∀ k : Fin 2 → ι, {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
    ∃ a : E3, a ≠ 0 ∧ ∀ q v, ⟪a, jetDir v (C.jets c k x q)⟫_ℝ = 0}.Countable
  triple_countable : ∀ k : Fin 3 → ι, {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
    ∃ w : Fin 3 → E2, (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) ∧
      ∀ p q, jetDir (w p) (C.jets c k x p) = jetDir (w q) (C.jets c k x q)}.Countable
  quadruple_countable : ∀ k : Fin 4 → ι,
    {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x}.Countable

/-- Almost every perturbation has these properties. -/
theorem ae_isGoodCoeff {ι : Type*} [Countable ι] (C : ChartData ι) :
    ∀ᵐ c : Coeff, IsGoodCoeff C c := by
  filter_upwards [C.ae_rank_ne_zero, C.ae_branch_nondegenerate, C.ae_branch_two,
    C.ae_branch_immersed, C.ae_tangency_triple, C.ae_turn, C.ae_singular_quadruple,
    C.ae_quadruple_speed, C.ae_no_quintuple, C.ae_branch_alone, C.ae_tangency_double,
    C.ae_singular_triple, C.ae_quadruple_countable]
    with c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

variable (h : IsSmall ρ c) (hS : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source)
  (hρ : ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn)
  (hc : IsGoodCoeff (e.chartData S) c) {t : ℝ} (ht : pertWeight t ≠ 0)

include hS hρ hc ht

/-- No three points lie over one point if one of them is singular. -/
theorem immersed_of_triple {p : Fin 3 → M} (hp : (e.perturbed h).IsMultiple t p) (i : Fin 3) :
    (e.perturbed h).IsImmersedAt t (p i) := by
  have hq := hp.comp (Equiv.swap 0 i).injective
  obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht _ hq.1
  obtain ⟨T, hT, hd, -⟩ := hT 0
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  refine hc.branch_two k x hx (hm hq.2) (T v) (fun h0 => hv0 (hT.1 (h0.trans (map_zero T).symm))) ?_
  rw [← hd]
  simpa using hv

/-- Immersed sheets containing a common vector contain it with all preimages non-zero. -/
theorem forall_ne_zero {p : Fin 3 → M} (hp : (e.perturbed h).IsMultiple t p) {w : Fin 3 → E2}
    (hw0 : w ≠ 0)
    (hw : ∀ i j, (e.perturbed h).shadowDeriv t (p i) (w i) =
      (e.perturbed h).shadowDeriv t (p j) (w j)) (i : Fin 3) : w i ≠ 0 := fun h0 =>
  hw0 (funext fun j => immersed_of_triple h hS hρ hc ht hp j (by
    rw [hw j i, h0, Pi.zero_apply, map_zero, map_zero]))

/-- The singular points are non-degenerate. -/
theorem branches_perturbed : (e.perturbed h).HasNondegenerateBranches t := by
  intro a _
  obtain ⟨k, x, hx, -, -, hT⟩ := exists_config h hS hρ ht ![a]
    (Function.injective_of_subsingleton _)
  obtain ⟨T, hT, hd, -, hs⟩ := hT 0
  refine ⟨fun h0 => hc.rank k x hx fun v => ?_, fun v hv hv0 z hz => ?_⟩
  · obtain ⟨w, rfl⟩ := hT.2 v
    rw [← hd]
    simp [h0]
  · obtain ⟨u, hu⟩ := hs v
    refine hc.branch k x hx (T v) (fun h0 => hv (hT.1 (h0.trans (map_zero T).symm))) ?_ (T z - u) ?_
    · rw [← hd]; simpa using hv0
    · have hz' : (e.perturbed h).shadowDeriv t (![a] 0) z =
          (e.perturbed h).shadowSecond t (![a] 0) v := by simpa using hz
      rw [hd, hu] at hz'
      rw [show jetDir (T z - u) ((e.chartData S).jets c k x 0) =
        jetDir (T z) ((e.chartData S).jets c k x 0) - jetDir u ((e.chartData S).jets c k x 0) by
          simp [← map_sub], hz', add_sub_cancel_right]

/-- The perturbed family is in general position where the weight is not zero. -/
theorem isGenericAt_perturbed : (e.perturbed h).IsGenericAt t where
  branch := branches_perturbed h hS hρ hc ht
  branch_two a b d ha hb hd hba hda := by
    by_contra hbd
    refine ha (immersed_of_triple h hS hρ hc ht (p := ![a, b, d]) ⟨?_, ?_⟩ 0)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hb, hd]
  branch_immersed a b ha hb hba := by
    by_contra hb'
    have hinj : Function.Injective ![a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht ![a, b] hinj
    choose T hT hd _ _ using hT
    have hker : ∀ i, ∃ v, v ≠ 0 ∧ jetDir v ((e.chartData S).jets c k x i) = 0 := by
      intro i
      have : ¬ (e.perturbed h).IsImmersedAt t (![a, b] i) := by fin_cases i <;> assumption
      obtain ⟨v, hv, hv0⟩ : ∃ v, (e.perturbed h).shadowDeriv t (![a, b] i) v = 0 ∧ v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact this ((injective_iff_map_eq_zero _).2 hcon)
      exact ⟨T i v, fun h0 => hv0 ((hT i).1 (h0.trans (map_zero _).symm)), by rw [← hd]; exact hv⟩
    choose v hv hv0 using hker
    refine hc.branch_immersed k x hx (hm fun i j => ?_) v hv hv0
    fin_cases i <;> fin_cases j <;> simp [hb]
  pairwise p hp := by
    intro h0
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    have hn : ∀ i, (e.perturbed h).normal t (p i) ≠ 0 := fun i =>
      ((e.perturbed h).isImmersedAt_iff t _).1 (immersed_of_triple h hS hρ hc ht hp i)
    refine hc.tangency k x hx (hm hp.2) _ (hn 0) ⟨fun v => ?_, fun v => ?_⟩
    · obtain ⟨w, rfl⟩ := (hT 0).2 v
      rw [← hd]
      exact (e.perturbed h).inner_normal_shadowDeriv t _ _
    · obtain ⟨w, rfl⟩ := (hT 1).2 v
      rw [← hd]
      exact inner_eq_zero_of_cross₃_eq_zero h0 (hn 1)
        ((e.perturbed h).inner_normal_shadowDeriv t _ _)
  turn_curve p hp h0 z hz := by
    obtain ⟨w, hw0, hw⟩ :=
      exists_dependent_of_det₃_eq_zero (immersed_of_triple h hS hρ hc ht hp) h0
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd hv _ using hT
    refine (hc.turn k x hx (hm hp.2) (fun i => T i (w i))
      ⟨0, 1, by decide, fun h' => hw0 0 ((hT 0).1 (h'.trans (map_zero _).symm)),
        fun h' => hw0 1 ((hT 1).1 (h'.trans (map_zero _).symm))⟩
      (fun i j => by rw [← hd, ← hd]; exact hw i j)).1 (fun i => T i (z i)) fun i j => ?_
    rw [← hd, ← hd, ← hv, ← hv]
    exact hz i j
  turn_nondegenerate p hp w hw0 hw z hz := by
    have hall := forall_ne_zero h hS hρ hc ht hp hw0 hw
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ hs using hT
    choose u hu using fun i => hs i (w i)
    refine (hc.turn k x hx (hm hp.2) (fun i => T i (w i))
      ⟨0, 1, by decide, fun h' => hall 0 ((hT 0).1 (h'.trans (map_zero _).symm)),
        fun h' => hall 1 ((hT 1).1 (h'.trans (map_zero _).symm))⟩
      (fun i j => by rw [← hd, ← hd]; exact hw i j)).2 (fun i => T i (z i) + u i) fun i j => ?_
    have h1 : ∀ i, jetDir (T i (z i) + u i) ((e.chartData S).jets c k x i) +
        jetSec (T i (w i)) ((e.chartData S).jets c k x i) =
          (e.perturbed h).shadowDeriv t (p i) (z i) +
            (e.perturbed h).shadowSecond t (p i) (w i) := fun i => by
      rw [hd, hu, show jetDir (T i (z i) + u i) ((e.chartData S).jets c k x i) =
        jetDir (T i (z i)) ((e.chartData S).jets c k x i) +
          jetDir (u i) ((e.chartData S).jets c k x i) by simp [← map_add]]
      abel
    rw [h1, h1]
    exact hz i j
  quadruple_triple p hp := by
    intro h0
    have hp3 := hp.comp (Fin.castSucc_injective 3)
    obtain ⟨w, hw0, hw⟩ := exists_dependent_of_det₃_eq_zero
      (p := p ∘ Fin.castSucc) (immersed_of_triple h hS hρ hc ht hp3) h0
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    refine hc.quadruple k x hx (hm hp.2) (fun i => T i.castSucc (w i))
      ⟨0, 1, by decide, fun h' => hw0 0 ((hT _).1 (h'.trans (map_zero _).symm)),
        fun h' => hw0 1 ((hT _).1 (h'.trans (map_zero _).symm))⟩ fun i j => ?_
    rw [← hd, ← hd]
    exact hw i j
  quadruple_speed p hp z hz := by
    obtain ⟨k, x, hx, -, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd hv _ using hT
    refine hc.speed k x hx (hm hp.2) (fun i => T i (z i)) fun i j => ?_
    rw [← hd, ← hd, ← hv, ← hv]
    exact hz i j
  no_quintuple p hp := by
    obtain ⟨k, x, hx, -, hm, -⟩ := exists_config h hS hρ ht p hp.1
    exact hc.quintuple k x hx (hm hp.2)

omit hS hρ hc ht in
/-- The times at which the perturbed family is not regular are countably many. -/
theorem dense_setOf_isRegularAt (hS : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source)
    (hρ : ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn)
    (hc : IsGoodCoeff (e.chartData S) c) (h0 : e.IsRegularAt 0) (h1 : e.IsRegularAt 1) :
    Dense {t | (e.perturbed h).IsRegularAt t} := by
  set bad := (⋃ k, {t | ∃ x ∈ (e.chartData S).good k, x.1 = t ∧ (e.chartData S).Meets c k x ∧
      ∃ v : E2, v ≠ 0 ∧ jetDir v ((e.chartData S).jets c k (n := 2) x 0) = 0}) ∪
    ((⋃ k, {t | ∃ x ∈ (e.chartData S).good k, x.1 = t ∧ (e.chartData S).Meets c k x ∧
      ∃ a : E3, a ≠ 0 ∧ ∀ q v, ⟪a, jetDir v ((e.chartData S).jets c k (n := 2) x q)⟫_ℝ = 0}) ∪
    ((⋃ k, {t | ∃ x ∈ (e.chartData S).good k, x.1 = t ∧ (e.chartData S).Meets c k x ∧
      ∃ w : Fin 3 → E2, (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) ∧
        ∀ p q, jetDir (w p) ((e.chartData S).jets c k x p) =
          jetDir (w q) ((e.chartData S).jets c k x q)}) ∪
    ⋃ k : Fin 4 → {a // a ∈ S},
      {t | ∃ x ∈ (e.chartData S).good k, x.1 = t ∧ (e.chartData S).Meets c k x}))
  have hbad : bad.Countable :=
    (countable_iUnion hc.alone_countable).union ((countable_iUnion hc.double_countable).union
      ((countable_iUnion hc.triple_countable).union (countable_iUnion hc.quadruple_countable)))
  refine (hbad.dense_compl ℝ).mono fun t ht' => ?_
  rcases eq_or_ne (pertWeight t) 0 with ht | ht
  · rcases e.toFun_perturbed_of_weight_eq_zero h ht with heq | heq
    · exact h0.of_toFun_eq heq
    · exact h1.of_toFun_eq heq
  simp only [bad, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at ht'
  obtain ⟨hA, hD, hT3, hQ⟩ := ht'
  have halone : ∀ a b, ¬ (e.perturbed h).IsImmersedAt t a →
      (e.perturbed h).shadow t b = (e.perturbed h).shadow t a → b = a := by
    intro a b ha hb
    by_contra hne
    have hinj : Function.Injective ![a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht ![a, b] hinj
    obtain ⟨T, hT, hd, -⟩ := hT 0
    obtain ⟨v, hv, hv0⟩ : ∃ v, (e.perturbed h).shadowDeriv t a v = 0 ∧ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha ((injective_iff_map_eq_zero _).2 hcon)
    refine hA k ⟨x, hx, hxt, hm (fun i j => ?_), T v,
      fun h' => hv0 (hT.1 (h'.trans (map_zero _).symm)), by rw [← hd]; simpa using hv⟩
    fin_cases i <;> fin_cases j <;> simp [hb]
  have himm : ∀ {n : ℕ} (p : Fin n → M), 2 ≤ n → (e.perturbed h).IsMultiple t p →
      ∀ i, (e.perturbed h).IsImmersedAt t (p i) := by
    intro n p hn hp i
    by_contra hi
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    exact hj (hp.1 (halone _ _ hi (hp.2 j i)))
  refine ⟨branches_perturbed h hS hρ hc ht, halone, fun p hp h0' => ?_, fun p hp h0' => ?_,
    fun p hp => ?_⟩
  · obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    have hn : ∀ i, (e.perturbed h).normal t (p i) ≠ 0 := fun i =>
      ((e.perturbed h).isImmersedAt_iff t _).1 (himm p le_rfl hp i)
    refine hD k ⟨x, hx, hxt, hm hp.2, _, hn 0, fun q v => ?_⟩
    obtain ⟨w, rfl⟩ := (hT q).2 v
    rw [← hd]
    fin_cases q
    · exact (e.perturbed h).inner_normal_shadowDeriv t _ _
    · exact inner_eq_zero_of_cross₃_eq_zero h0' (hn 1)
        ((e.perturbed h).inner_normal_shadowDeriv t _ _)
  · obtain ⟨w, hw0, hw⟩ := exists_dependent_of_det₃_eq_zero (himm p (by norm_num) hp) h0'
    obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    refine hT3 k ⟨x, hx, hxt, hm hp.2, fun i => T i (w i),
      ⟨0, 1, by decide, fun h' => hw0 0 ((hT 0).1 (h'.trans (map_zero _).symm)),
        fun h' => hw0 1 ((hT 1).1 (h'.trans (map_zero _).symm))⟩, fun i j => ?_⟩
    rw [← hd, ← hd]
    exact hw i j
  · obtain ⟨k, x, hx, hxt, hm, -⟩ := exists_config h hS hρ ht p hp.1
    exact hQ k ⟨x, hx, hxt, hm hp.2⟩

omit hS hρ hc ht in
/-- **General position.**  A family with an ambient isotopy and regular ends has a replacement with
the same ends and an ambient isotopy that is in general position at every time and regular at a
dense set of times. -/
theorem exists_generic [CompactSpace M] (e : Family A) (H : e.Ambient) (h0 : e.IsRegularAt 0)
    (h1 : e.IsRegularAt 1) :
    ∃ e' : Family A, Nonempty e'.Ambient ∧ e'.toFun 0 = e.toFun 0 ∧ e'.toFun 1 = e.toFun 1 ∧
      (∀ t, e'.IsGenericAt t) ∧ Dense {t | e'.IsRegularAt t} := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (A.chart a).source)
    (fun a => (A.chart a).open_source) fun b _ => mem_iUnion.2 ⟨b, A.mem_source b⟩
  have hS' : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source := fun b => by
    simpa using hS (mem_univ b)
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) R := by
    obtain ⟨R, hR⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      e.continuous_uncurry).isBounded.subset_closedBall (0 : E4)
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun s b => Metric.closedBall_subset_closedBall
      (le_max_left R 1) (hR ⟨(timeTrack s, b), ⟨timeTrack_mem s, mem_univ b⟩, rfl⟩)⟩
  let ρ : ContDiffBump (0 : E4) := ⟨R, R + 1, hR0, by linarith⟩
  obtain ⟨U, hUsub, hUo, hU0⟩ := eventually_nhds_iff.1 (eventually_isSmall ρ)
  obtain ⟨c, hc, hcU⟩ := (Measure.dense_of_ae (ae_isGoodCoeff (e.chartData S))).exists_mem_open
    hUo ⟨0, hU0⟩
  have h := hUsub c hcU
  refine ⟨e.perturbed h, ⟨H.perturbed h⟩, e.toFun_perturbed_zero h, e.toFun_perturbed_one h,
    fun t => ?_, dense_setOf_isRegularAt h hS' hR hc h0 h1⟩
  rcases eq_or_ne (pertWeight t) 0 with ht | ht
  · rcases e.toFun_perturbed_of_weight_eq_zero h ht with heq | heq
    · exact (h0.of_toFun_eq heq).isGenericAt
    · exact (h1.of_toFun_eq heq).isGenericAt
  · exact isGenericAt_perturbed h hS' hR hc ht

end Family

end SurfaceKnot
