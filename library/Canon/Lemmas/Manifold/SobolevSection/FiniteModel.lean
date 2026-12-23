/-
Banach models of the Sobolev spaces of sections.
-/
import Canon.Lemmas.Manifold.SobolevSection.Extension
import Canon.Lemmas.Analysis.EllipticFredholm.Model

/-!
# Banach models of Sobolev spaces

A finite family of test operators that dominates all others carries the topology of the Sobolev
space: it is the closure of the smooth sections in the product of finitely many `L²` spaces, a
Banach space, and every element is the limit of a sequence of smooth sections.

## Main results

* `Manifold.exists_sobolevModel`: a Banach space with an equivalent norm on smooth sections is
  equivalent to the Sobolev space.
* `Manifold.exists_finiteSobolevModel`: the model given by a dominating finite family.
* `Manifold.exists_seq_tendsto_toSobolevSections`: sequential density.
-/

open Bundle MeasureTheory Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {k : ℕ}

/-- The values under a finite family of test operators. -/
def finiteSobolevJet {N : ℕ} (Q : Fin N → SobolevTestOperator n 𝕜 F V k) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] Fin N → Lp 𝕜 2 (Riemannian.volumeMeasure g) :=
  LinearMap.pi fun i => smoothFunToL2 g ∘ₗ (Q i).1

/-- The completion of the smooth sections in finitely many test operators, a Banach space. -/
abbrev finiteSobolevModel {N : ℕ} (Q : Fin N → SobolevTestOperator n 𝕜 F V k) :
    Submodule 𝕜 (Fin N → Lp 𝕜 2 (Riemannian.volumeMeasure g)) :=
  (LinearMap.range (finiteSobolevJet g Q)).topologicalClosure

/-- A smooth section in the finite model. -/
def toFiniteSobolevModel {N : ℕ} (Q : Fin N → SobolevTestOperator n 𝕜 F V k) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] finiteSobolevModel g Q :=
  (finiteSobolevJet g Q).codRestrict _ fun s =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ s)

/-- The smooth sections are dense in the finite model. -/
theorem denseRange_toFiniteSobolevModel {N : ℕ}
    (Q : Fin N → SobolevTestOperator n 𝕜 F V k) :
    DenseRange (toFiniteSobolevModel g Q) := fun u => by
  rw [closure_subtype, ← Set.range_comp]
  exact u.2

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A Banach space in which the smooth sections are dense, with a norm that dominates every test
operator and is dominated by finitely many, is equivalent to the Sobolev space. -/
theorem exists_sobolevModel {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    (j₀ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] H) (hd : DenseRange j₀)
    (hle : ∀ P : SobolevTestOperator n 𝕜 F V k,
      ∃ c : ℝ, ∀ s, ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ‖j₀ s‖)
    (hge : ∃ (S : Finset (SobolevTestOperator n 𝕜 F V k)) (c : ℝ),
      ∀ s, ‖j₀ s‖ ≤ c * ∑ P ∈ S, ‖smoothFunToL2 g (P.1 s)‖) :
    ∃ e : H ≃L[𝕜] sobolevSections g 𝕜 F V k, ∀ s, e (j₀ s) = toSobolevSections g k s := by
  obtain ⟨e, he⟩ := EllipticFredholm.exists_model_equiv j₀ (sobolevJet g 𝕜 F V k) hd hle hge
  exact ⟨e, fun s => Subtype.ext (he s)⟩

/-- A dominating finite family of test operators gives a Banach model of the Sobolev space. -/
theorem exists_finiteSobolevModel {N : ℕ} (Q : Fin N → SobolevTestOperator n 𝕜 F V k)
    (hQ : ∀ P : SobolevTestOperator n 𝕜 F V k, ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖) :
    ∃ e : finiteSobolevModel g Q ≃L[𝕜] sobolevSections g 𝕜 F V k,
      ∀ s, e (toFiniteSobolevModel g Q s) = toSobolevSections g k s := by
  classical
  have : CompleteSpace (finiteSobolevModel g Q) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine exists_sobolevModel g _ (denseRange_toFiniteSobolevModel g Q) (fun P => ?_)
    ⟨Finset.univ.image Q, 1, fun s => ?_⟩
  · obtain ⟨c, hc⟩ := hQ P
    refine ⟨|c| * N, fun s => (hc s).trans ?_⟩
    have h1 : ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖ ≤ N * ‖toFiniteSobolevModel g Q s‖ := by
      refine (Finset.sum_le_card_nsmul _ _ ‖toFiniteSobolevModel g Q s‖ fun i _ => ?_).trans_eq
        (by simp)
      exact norm_le_pi_norm (finiteSobolevJet g Q s) i
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self c)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg c))
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i => ?_
    exact Finset.single_le_sum (f := fun P : SobolevTestOperator n 𝕜 F V k =>
      ‖smoothFunToL2 g (P.1 s)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_image_of_mem Q (Finset.mem_univ i))

/-- With a dominating finite family, every element of the Sobolev space is the limit of a
sequence of smooth sections. -/
theorem exists_seq_tendsto_toSobolevSections {N : ℕ}
    (Q : Fin N → SobolevTestOperator n 𝕜 F V k)
    (hQ : ∀ P : SobolevTestOperator n 𝕜 F V k, ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖)
    (u : sobolevSections g 𝕜 F V k) :
    ∃ s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      Tendsto (fun j => toSobolevSections g k (s j)) atTop (𝓝 u) := by
  obtain ⟨e, he⟩ := exists_finiteSobolevModel g Q hQ
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1
    (denseRange_toFiniteSobolevModel g Q (e.symm u))
  choose s hs using hx
  refine ⟨s, ?_⟩
  have := (e.continuous.tendsto _).comp hlim
  rw [e.apply_symm_apply] at this
  exact this.congr fun j => by rw [Function.comp_apply, ← hs, he]

end Manifold
