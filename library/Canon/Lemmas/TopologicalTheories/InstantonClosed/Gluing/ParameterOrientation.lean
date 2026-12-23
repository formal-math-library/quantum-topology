/-
The orientation of the line of the kernel by the signs along its vectors.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# The orientation of the kernel of a parametrised solution

Two borders of the parameter with one equation each compare by the quotient of the values of their
equations on a vector of the kernel.  So the sign along a multiple of a vector is the sign of the
factor times the sign along the vector, and the vectors of sign one are one ray of the line.

* `FarTopology.InstantonClosed.relSign_parameterBorder`: the comparison.
* `FarTopology.InstantonClosed.IsParameterSign.eq_sign_mul`: signs along multiples.
* `FarTopology.InstantonClosed.IsParameterSign.exists_pos_eq_smul`: the ray of sign one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- **The comparison of two borders of the parameter**: the sign of the quotient of their values
on a vector of the kernel. -/
theorem relSign_parameterBorder {D : PairPath M → PairPath M} {U T : Submodule ℝ (PairPath M)}
    {Q₀ : Set (PairPath M → ℝ)} (hD : IsLinearMap ℝ fun u : U => D u) {col : PairPath M}
    {Q Q' : PairPath M → Fin 1 → ℝ} {m m' : Fin 1 → ℝ} {τ : ℝ} {v : PairPath M} (hv : v ∈ U)
    (hk : D v + τ • col = 0) (hf : (parameterBorder col Q m).IsFraming D U T Q₀)
    (hg : (parameterBorder col Q' m').IsFraming D U T Q₀) (hne : Q' v 0 + m' 0 * τ ≠ 0) :
    relSign D (U : Set (PairPath M)) T Q₀ (parameterBorder col Q m) (parameterBorder col Q' m') =
      (SignType.sign ((Q v 0 + m 0 * τ) / (Q' v 0 + m' 0 * τ)) : ℤ) := by
  unfold parameterBorder at hf hg ⊢
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD hf hg]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  set ψ : Fin 2 → PairPath M := ![0, col]
  set R : PairPath M → Fin 2 → ℝ := fun u => Fin.cons 0 (Q u) with hR
  set R' : PairPath M → Fin 2 → ℝ := fun u => Fin.cons 0 (Q' u) with hR'
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (Fin.cons ![1, 0] fun i => ![0, m i]) with hA
  set A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (Fin.cons ![1, 0] fun i => ![0, m' i]) with hA'
  set a := (Q' v 0 + m' 0 * τ)⁻¹ with ha
  have hext : ∀ u p, Border.extend D ψ R' A' (u, p) =
      (D u + p 1 • col, Fin.cons (p 0) fun i => Q' u i + m' i * p 1) :=
    extend_parameterBorder_apply D col Q' m'
  have hD0 : D 0 = 0 := hD.map_zero
  have hR0 : R 0 = 0 := hf.Q_zero U.zero_mem
  have hR0' : R' 0 = 0 := hg.Q_zero U.zero_mem
  have hQ0 : Q' 0 0 = 0 := congrFun hR0' 1
  have hQa : Q (a • v) 0 = a * Q v 0 := congrFun (hf.2.2.2.1 a v hv) (1 : Fin 2)
  have hQa' : Q' (a • v) 0 = a * Q' v 0 := congrFun (hg.2.2.2.1 a v hv) (1 : Fin 2)
  have hDa : D (a • v) = a • D v := hD.map_smul a ⟨v, hv⟩
  have hval : a * (Q' v 0 + m' 0 * τ) = 1 := inv_mul_cancel₀ hne
  have hsol0 : Border.solve D (U : Set (PairPath M)) ψ R' A' (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T.zero_mem 0) ⟨U.zero_mem, ?_⟩
    refine (hext 0 0).trans (Prod.ext (by simp [hD0]) (funext fun j => ?_))
    fin_cases j
    exacts [rfl, by simp [hQ0]]
  have hsolE : ∀ i, Border.solve D (U : Set (PairPath M)) ψ R' A' (0, Pi.single i 1) =
      ![((0 : PairPath M), ![1, 0]), (a • v, ![0, a * τ])] i := fun i => by
    refine Border.solve_eq (hg.2.2.2.2 0 T.zero_mem _) ?_
    fin_cases i
    · refine ⟨U.zero_mem, (hext 0 ![1, 0]).trans (Prod.ext ?_ (funext fun j => ?_))⟩
      · simp [hD0]
      · fin_cases j <;> simp [hQ0]
    · refine ⟨U.smul_mem a hv,
        (hext (a • v) ![0, a * τ]).trans (Prod.ext ?_ (funext fun j => ?_))⟩
      · simp [hDa, ← smul_smul, ← smul_add, hk]
      · fin_cases j
        · simp
        · simp [hQa']
          linear_combination hval
  have hblock : Border.compMatrix D (U : Set (PairPath M)) ψ ψ R R' A A' =
      Matrix.fromBlocks 1
        (Matrix.of fun l i => (![((0 : PairPath M), ![1, 0]), (a • v, ![0, a * τ])] i).2 l) 0
        !![1, 0; 0, a * (Q v 0 + m 0 * τ)] := by
    ext l k
    rcases k with j | i
    · rcases l with j' | i'
      · simp [Border.compMatrix, hsol0, Matrix.one_apply]
      · fin_cases i' <;> simp [Border.compMatrix, hsol0, hR0, hR0']
    · rcases l with j' | i'
      · simp [Border.compMatrix, hsolE]
      · simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
          hsolE, Matrix.one_apply, Sum.inr.injEq]
        fin_cases i <;> fin_cases i' <;>
          simp [hA, hA', hR0, hR0', Matrix.vecHead, Matrix.vecTail]
        · simp [hR, hR']
        · simp [hR, hR', hQa, hQa']
          linear_combination -hval
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_fin_two_of]
  simp [ha, div_eq_inv_mul]

variable {L : ℝ → Pair M → Pair M} {col : PairPath M}
  {fα fβ : Border (PairPath M) (PairPath M)} {τ r : ℝ} {v : PairPath M} {σ σ' : ℤ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Signs along multiples**: the sign of the factor times the sign along the vector. -/
theorem IsParameterSign.eq_sign_mul (hs : IsParameterSign e L col fα fβ τ v σ)
    (hs' : IsParameterSign e L col fα fβ (r * τ) (r • v) σ') (h : IsSwitchable e L fα fβ)
    (hv : v ∈ orientationSubmodule e) (hk : pathOperator L (fun _ => 0) v + τ • col = 0) :
    σ' = (SignType.sign r : ℤ) * σ := by
  obtain ⟨Q, m, hb, hpos, hp⟩ := hs
  obtain ⟨Q', m', hb', hpos', hp'⟩ := hs'
  have hr' : Q' (r • v) 0 + m' 0 * (r * τ) = r * (Q' v 0 + m' 0 * τ) := by
    have h1 := congrFun (hb'.2.2.2.2.1 r v hv) (1 : Fin 2)
    simp only [parameterBorder] at h1
    rw [show Q' (r • v) 0 = r * Q' v 0 from h1]
    ring
  rw [hr'] at hpos'
  rw [h.eq_relSign_mul hb hb' hp hp',
    relSign_parameterBorder h.linear hv hk hb'.2 hb.2 hpos.ne']
  congr 1
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [sign_neg hr, sign_neg (div_neg_of_neg_of_pos (by nlinarith) hpos)]
  · rw [hr, zero_mul] at hpos'
    exact absurd hpos' (lt_irrefl 0)
  · rw [sign_pos hr, sign_pos (div_pos (by nlinarith) hpos)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- There is one sign along a vector of the kernel. -/
theorem IsParameterSign.unique (hs : IsParameterSign e L col fα fβ τ v σ)
    (hs' : IsParameterSign e L col fα fβ τ v σ') (h : IsSwitchable e L fα fβ)
    (hv : v ∈ orientationSubmodule e) (hk : pathOperator L (fun _ => 0) v + τ • col = 0) :
    σ' = σ := by
  simpa using hs.eq_sign_mul (r := 1) (by simpa using hs') h hv hk

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The vectors of sign one on a line** are one ray. -/
theorem IsParameterSign.exists_pos_eq_smul {τ' : ℝ} {v' : PairPath M}
    (hs : IsParameterSign e L col fα fβ τ v 1) (hs' : IsParameterSign e L col fα fβ τ' v' 1)
    (h : IsSwitchable e L fα fβ) (hv : v ∈ orientationSubmodule e)
    (hk : pathOperator L (fun _ => 0) v + τ • col = 0)
    (hline : ∃ r : ℝ, τ' = r * τ ∧ v' = r • v) : ∃ r : ℝ, 0 < r ∧ τ' = r * τ ∧ v' = r • v := by
  obtain ⟨r, rfl, rfl⟩ := hline
  refine ⟨r, ?_, rfl, rfl⟩
  have h1 := hs.eq_sign_mul hs' h hv hk
  by_contra hr
  rcases (not_lt.1 hr).lt_or_eq with hr | hr
  · rw [sign_neg hr] at h1
    norm_num at h1
  · rw [hr, sign_zero] at h1
    norm_num at h1

end FarTopology.InstantonClosed

end
