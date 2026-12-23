/-
The transport along the loops of the boundary tori of Seifert blocks as powers of that along the
cores.
-/
import Canon.Lemmas.Covering.PullbackPotential
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FibreData
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The core of a solid torus of Seifert blocks

Every flat transport is a power of the transport of the core on the boundary torus of each solid
torus: for `x` the circle around the `i`-th end, `h` the fibre and `k` the parallel of the core,
`x = k ^ α i`, `h = k ^ (-β i)` and so `k = x ^ b i * h ^ a i`.

* `Manifold3.SeifertBlocks.coreLoop`: the parallel of the core.
* `Manifold3.SeifertBlocks.toFun_ringLoop_and_fibreLoop`,
  `Manifold3.SeifertBlocks.toFun_coreLoop`: the three relations.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The boundary of a solid torus in the coordinates of the pants. -/
theorem torus_circle (i : Fin 3) (t θ : ℝ) :
    B.torus i (t, Complex.exp ((θ : ℂ) * Complex.I)) =
      B.pants ((α i : ℝ) * θ + (a i : ℝ) * t, ring i 0 ((β i : ℝ) * θ + (b i : ℝ) * t)) := by
  simpa using B.torus_exp i t 0 θ

/-- The solid tori are periodic in the real coordinate. -/
theorem torus_add_int (i : Fin 3) (t : ℝ) (w : ℂ) (k : ℤ) :
    B.torus i (t + k * (2 * π), w) = B.torus i (t, w) :=
  (B.torus_eq_iff i i _ t w w).2 ⟨rfl, rfl, k, by ring⟩

/-- The parallel of the core of the `i`-th solid torus on its boundary. -/
def coreLoop (i : Fin 3) : Path (B.pants (0, ring i 0 0)) (B.pants (0, ring i 0 0)) where
  toFun s := B.torus i ((s : ℝ) * (2 * π), 1)
  continuous_toFun := (B.contMDiff_torus i).continuous.comp (by fun_prop)
  source' := by simpa using B.torus_circle i 0 0
  target' := by
    refine Eq.trans ?_ (by simpa using B.torus_circle i 0 0)
    simpa using B.torus_add_int i 0 1 1

variable {G : Type*} [Group G] (τ : PathTransport M G)

/-- The transports of the loops around the end and along the fibre are powers of one element,
the transport of the parallel of the core. -/
theorem toFun_ringLoop_and_fibreLoop (i : Fin 3) :
    τ.toFun (B.ringLoop i) = τ.toFun (B.coreLoop i) ^ α i ∧
      τ.toFun (B.fibreLoop (ring_mem_domain i 0 0)) = τ.toFun (B.coreLoop i) ^ (-β i) := by
  obtain ⟨u, hu⟩ := τ.exists_potential_map (⟨B.torus i, (B.contMDiff_torus i).continuous⟩ :
    C(ℝ × ℂ, M))
  obtain ⟨K, hK⟩ := τ.exists_forall_eq_const_mul hu
    ⟨fun x : ℝ × ℂ => (x.1 + ((1 : ℤ) : ℝ) * (2 * π), x.2), by fun_prop⟩
    fun x => B.torus_add_int i x.1 x.2 1
  have hzpow : ∀ (n : ℤ) (t : ℝ) (w : ℂ), u (t + n * (2 * π), w) = K ^ n * u (t, w) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro t w
      have h := hK (t + ((k : ℤ) : ℝ) * (2 * π), w)
      simp only [ContinuousMap.coe_mk, ih t w] at h
      rw [show t + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * π) =
        t + ((k : ℤ) : ℝ) * (2 * π) + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, h,
        zpow_add_one, ← mul_assoc, ((Commute.refl K).zpow_left _).eq]
    | pred k ih =>
      intro t w
      have h := hK (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π), w)
      simp only [ContinuousMap.coe_mk] at h
      rw [show t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + ((1 : ℤ) : ℝ) * (2 * π) =
        t + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, ih t w] at h
      rw [← mul_right_inj K, ← h, ← mul_assoc, ← zpow_one_add]
      congr 2
      ring
  set c := (u (0, 1))⁻¹ * K * u (0, 1) with hc
  have hpath : ∀ (n : ℤ) (p : ℝ → ℝ × ℂ) (hp : Continuous p)
      (_ : p 0 = (0, 1)) (_ : p 1 = ((n : ℝ) * (2 * π), 1))
      (q : Path (B.pants (0, ring i 0 0)) (B.pants (0, ring i 0 0)))
      (_ : ∀ s : unitInterval, q s = B.torus i (p s)), τ.toFun q = c ^ n := by
    intro n p hp h0 h1 q hq
    let P : Path ((0, 1) : ℝ × ℂ) ((n : ℝ) * (2 * π), 1) :=
      ⟨⟨fun s => p s, hp.comp continuous_subtype_val⟩, h0, h1⟩
    have hn := hzpow n 0 1
    rw [zero_add] at hn
    rw [τ.toFun_congr q (P.map (B.contMDiff_torus i).continuous) hq, hu P, hn, ← mul_assoc, hc]
    simpa using (conj_zpow (i := n) (a := (u (0, 1))⁻¹) (b := K)).symm
  have hcore : τ.toFun (B.coreLoop i) = c := by
    refine (hpath 1 (fun s => (s * (2 * π), 1)) (by fun_prop) (by simp) (by simp) _
      fun s => rfl).trans (zpow_one c)
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  rw [hcore]
  refine ⟨hpath (α i) (fun s => (α i * (s * (2 * π)),
      Complex.exp (((-(a i) * (s * (2 * π)) : ℝ) : ℂ) * Complex.I))) (by fun_prop) (by simp) ?_ _
      fun s => ?_, hpath (-β i) (fun s => (-(β i) * (s * (2 * π)),
      Complex.exp ((((b i) * (s * (2 * π)) : ℝ) : ℂ) * Complex.I))) (by fun_prop) (by simp) ?_ _
      fun s => ?_⟩
  · refine Prod.ext (by simp) ?_
    refine (congrArg Complex.exp ?_).trans (Complex.exp_int_mul_two_pi_mul_I (-a i))
    push_cast
    ring
  · refine (?_ : _ = B.torus i (_, _))
    rw [B.torus_circle]
    refine congrArg B.pants (Prod.ext ?_ (congrArg (ring i 0) ?_))
    · ring
    · linear_combination (-((s : ℝ) * (2 * π))) * hdet
  · refine Prod.ext (by push_cast; ring) ?_
    refine (congrArg Complex.exp ?_).trans (Complex.exp_int_mul_two_pi_mul_I (b i))
    push_cast
    ring
  · refine (?_ : _ = B.torus i (_, _))
    rw [B.torus_circle]
    refine congrArg B.pants (Prod.ext ?_ (congrArg (ring i 0) ?_))
    · linear_combination (-((s : ℝ) * (2 * π))) * hdet
    · ring

/-- The transport of the parallel of the core is `x ^ b * h ^ a`. -/
theorem toFun_coreLoop (i : Fin 3) :
    τ.toFun (B.coreLoop i) = τ.toFun (B.ringLoop i) ^ b i *
      τ.toFun (B.fibreLoop (ring_mem_domain i 0 0)) ^ a i := by
  obtain ⟨h1, h2⟩ := B.toFun_ringLoop_and_fibreLoop τ i
  rw [h1, h2, ← zpow_mul, ← zpow_mul, ← zpow_add,
    show α i * b i + -β i * a i = 1 by linarith [B.det i], zpow_one]

end Manifold3.SeifertBlocks
