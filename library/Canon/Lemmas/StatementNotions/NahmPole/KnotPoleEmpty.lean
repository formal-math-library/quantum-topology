/-
The boundary condition along the empty link is the Nahm pole condition.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.Analysis.NahmPole.CasimirLadder
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# The boundary condition along the empty link

For a principal triple spin `1/2` does not occur in the Lie algebra and the triple has no
centraliser there, as its Casimir is at least two.  So the clauses of the Nahm pole condition on
the exponent and on the centraliser hold by themselves, and the condition modified along the
empty link is the Nahm pole condition.

## Main results

* `KapustinWitten.KnotPoleEmpty.isKnotPole_iff_isNahmPole`: that equivalence.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.KnotPoleEmpty

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

/-- The derivative at `0` of a curve in a compact group through `1` is in its Lie algebra. -/
theorem deriv_mem_lieAlgebra (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {γ : ℝ → Matrix n n ℂ} {X : Matrix n n ℂ} (hγ : HasDerivAt γ X 0) (h0 : γ 0 = 1)
    (hmem : ∀ᶠ s in 𝓝 0, γ s ∈ G) :
    X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hc : IsCompact (G : Set (Matrix n n ℂ)) :=
    Gauge.isCompact_unitaryGroup.of_isClosed_subset hG.isClosed hG.mem_unitaryGroup
  have hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1 := fun g hg => by
    obtain ⟨h, hh, -, hgh⟩ := Gauge.exists_inv_mem_of_isCompact
      (fun g hg =>
        IsUnit.of_mul_eq_one _ (Matrix.mem_unitaryGroup_iff.1 (hG.mem_unitaryGroup g hg)))
      hc hg
    exact ⟨h, hh, hgh⟩
  set L := Submodule.span ℝ (Gauge.lieAlgebra G)
  obtain ⟨log, hlog, hlog1, -, hexp, hdiff⟩ :=
    Gauge.exists_log hG.isClosed hinv L fun Y => Gauge.mem_span_lieAlgebra_iff hG.isClosed
  have ht : Tendsto γ (𝓝 0) (𝓝 1) := h0 ▸ hγ.continuousAt
  have hd : HasDerivAt (fun s => log (γ s)) (fderiv ℝ log 1 X) 0 :=
    hdiff.self_of_nhds.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  have hwmem : fderiv ℝ log 1 X ∈ L := by
    refine L.closed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope.1 hd) (Eventually.of_forall fun s => ?_)
    rw [slope, vsub_eq_sub]
    exact L.smul_mem _ (L.sub_mem (hlog _) (hlog _))
  have he : HasDerivAt (fun s => NormedSpace.exp (log (γ s))) (fderiv ℝ log 1 X) 0 := by
    have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)).hasFDerivAt
    exact h.comp_hasDerivAt_of_eq 0 hd (by rw [h0, hlog1])
  have hev : γ =ᶠ[𝓝 0] fun s => NormedSpace.exp (log (γ s)) := by
    filter_upwards [hmem, ht.eventually hexp] with s hs hs'
    exact (hs' hs).symm
  rwa [hγ.unique (he.congr_of_eventuallyEq hev)]

variable {t : Fin 3 → Matrix n n ℂ}

/-- Spin `1/2` does not occur in the Lie algebra under a principal triple. -/
theorem eq_zero_of_spinHalf (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h : ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) :
    X = 0 := by
  have h2 := Gauge.two_mul_re_trace_le_casimir hG ht hX
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, h] at h2
  simp only [neg_smul, mul_neg, mul_smul_comm, Matrix.trace_neg, Matrix.trace_smul,
    Complex.neg_re, Complex.smul_re, smul_eq_mul, neg_neg] at h2
  open ComplexOrder in
  have h0 : (0 : ℂ) ≤ (Xᴴ * X).trace := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  obtain ⟨hre, him⟩ := Complex.le_def.1 h0
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ?_ him.symm)
  simp only [Complex.zero_re] at hre ⊢
  linarith

/-- A functional that kills the brackets with a principal triple kills the Lie algebra. -/
theorem apply_eq_zero_of_centraliser (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (ℓ : Matrix n n ℂ →L[ℝ] ℝ)
    (hℓ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0)
    {Y : Matrix n n ℂ} (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : ℓ Y = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨-, -, cl, -, hcl, -, -, hcas⟩ := exists_poleModel hG ht
  have hinj : Function.Injective (NahmPole.casimirMap cl) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := hcas p
    rw [← NahmPole.casimirMap_apply, hp, inner_zero_right] at h
    exact inner_self_eq_zero.1 (le_antisymm (by linarith) real_inner_self_nonneg)
  obtain ⟨p, hp⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨Y, hY⟩
  rw [show Y = ((⟨Y, hY⟩ : Submodule.span ℝ (Gauge.lieAlgebra G)) : Matrix n n ℂ) from rfl, ← hp,
    NahmPole.casimirMap_apply]
  simp only [NahmPole.casimir, Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum, map_neg,
    map_sum]
  rw [Finset.sum_eq_zero fun a _ => ?_, neg_zero]
  have hc := hcl a (cl a p)
  simp only [Submodule.subtype_apply] at hc
  rw [hc]
  exact hℓ a _ (cl a p).2

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **Along the empty link the modified condition is the Nahm pole condition.** -/
theorem isKnotPole_iff_isNahmPole (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (K : Fin 0 → Set W)
    (d : Fin 0 → (x : W) → TangentSpace (𝓡∂ 4) x) (H : Fin 0 → Matrix n n ℂ)
    (F : Fields P) : IsKnotPole g o t K d H F ↔ IsNahmPole g o t F := by
  have hval : ∀ (e : Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ) (μ : Fin 4),
      (Fin.snoc (fun b => ∑ a, e a b • y⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) a.castSucc)
          (y⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) 3) : Fin 4 → Matrix n n ℂ) μ =
        y⁻¹ • (Fin.snoc (fun b => ∑ a, e a b • t a) 0 : Fin 4 → Matrix n n ℂ) μ := by
    intro e y μ
    induction μ using Fin.lastCases with
    | last => simp only [Fin.snoc_last, show (3 : Fin 4) = Fin.last 3 from rfl, smul_zero]
    | cast b => simp only [Fin.snoc_castSucc, Finset.smul_sum, smul_comm y⁻¹]
  constructor
  · rintro ⟨-, ε, hε, hoff, -⟩
    refine ⟨⟨fun a => Submodule.subset_span (ht.1 a), ht.2.1⟩, ε, hε,
      fun ⟨X, hX, hX0, hs⟩ => absurd (eq_zero_of_spinHalf hG ht hX hs) hX0, fun x hx => ?_⟩
    obtain ⟨φ, i, e, hxφ, ⟨hφ, hp, hi⟩, he, u, v, C, hu, hb⟩ := hoff x hx (by simp)
    refine ⟨φ, i, u, v, e, C, ⟨hxφ, hφ, hp, hi⟩, hu, he, fun z hz hy μ => ?_,
      fun ℓ hℓ z₀ _ _ => ?_⟩
    · have h := hb z hz hy μ
      simp only [sub_zero, hval] at h
      exact h
    have hmem : ∀ z ∈ domain φ ∩ {z : Coord | 0 < z 3}, ∀ μ : Fin 4,
        ℓ (v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)) = 0 ∧
          ℓ (v z * F.higgsIn φ i z μ * u z) = 0 := by
      intro z hz μ
      obtain ⟨huG, hvG, huv, hvu⟩ := hu.2.2 z hz.1
      have hconj : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
          v z * X * u z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX =>
        Gauge.units_conj_mem_span_lieAlgebra ⟨v z, u z, hvu, huv⟩ hvG huG hX
      obtain ⟨hA, hΦ⟩ := connectionIn_higgsIn_mem F φ i z μ
      have hd : v z * fderiv ℝ u z (Pi.single μ 1) ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
        have hO := (isOpen_domain_inter_pos φ).mem_nhds hz
        have hdiff : DifferentiableAt ℝ u z := ((hu.1.mono inter_subset_left).contDiffAt
          hO).differentiableAt (by simp)
        have hline : HasDerivAt (fun s : ℝ => z + s • (Pi.single μ 1 : Coord))
            (Pi.single μ 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord)).const_add z
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        refine deriv_mem_lieAlgebra hG (γ := fun s => v z * u (z + s • Pi.single μ 1))
          (hcomp.const_mul (v z)) (by simp [hvu]) ?_
        filter_upwards [hline.continuousAt.preimage_mem_nhds
          (show domain φ ∩ {z : Coord | 0 < z 3} ∈ 𝓝 (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) by
            rw [zero_smul, add_zero]; exact hO)] with s hs
        exact mul_mem hvG (hu.2.2 _ hs.1).1
      exact ⟨apply_eq_zero_of_centraliser hG ht ℓ hℓ (add_mem (hconj _ hA) hd),
        apply_eq_zero_of_centraliser hG ht ℓ hℓ (hconj _ hΦ)⟩
    refine ⟨fun a => ?_, ?_⟩ <;> refine tendsto_const_nhds.congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hmem z hz a.castSucc).1.symm
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hmem z hz 3).2.symm
  · rintro ⟨-, ε, hε, -, hb⟩
    refine ⟨⟨ht, fun j => j.elim0⟩, ε, hε, fun x hx _ => ?_, fun j => j.elim0⟩
    obtain ⟨φ, i, u, v, e, C, ⟨hxφ, hφ, hp, hi⟩, hu, he, hbound, -⟩ := hb x hx
    refine ⟨φ, i, e, hxφ, ⟨hφ, hp, hi⟩, he, u, v, C, hu, fun z hz hy μ => ?_⟩
    have h := hbound z hz hy μ
    simp only [sub_zero, hval]
    exact h

end KapustinWitten.KnotPoleEmpty

end
