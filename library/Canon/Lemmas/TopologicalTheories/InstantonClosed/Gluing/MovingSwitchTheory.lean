/-
What signs of paths of moving data need of the linear theory.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchTheory

/-!
# The switch theory of moving data

Moving data give at each time and connection an operator on pairs: interpolating data, their
composites and contractions.  Their signs are defined, are constant along curves of solutions and
multiply at broken ends when their operators have a switchable square along every path between
irreducible critical points of the two ends, uniformly along curves of paths which converge
uniformly with an exponential weight, and those along spliced paths are glued.

## Main definitions

* `FarTopology.InstantonClosed.IsEndCurve`: curves of paths with ends.
* `FarTopology.InstantonClosed.HasMovingSwitchTheory`: the squares of moving data.
* `FarTopology.InstantonClosed.HasSplicedSwitchTheory`: those of spliced paths.

## Main results

* `FarTopology.InstantonClosed.IsSwitchable.existsUnique_isSolutionSign`,
  `FarTopology.InstantonClosed.IsSwitchable.existsUnique_isIndexOneSign`: the signs of solutions.
* `FarTopology.InstantonClosed.IsSwitchableFamily.eventually_isIndexOneSign`: constancy.
* `FarTopology.InstantonClosed.isEndCurve_segment`: segments are curves of paths with ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' e'' : OrientedFrame o}

/-- The paths `B σ`, `σ` in the unit interval, have the ends `α` and `β` and depend continuously
on `σ`, uniformly in time with one exponential weight and with all derivatives in space. -/
def IsEndCurve (e : OrientedFrame o) (α β : Form M) (B : ℝ → ℝ → Form M) : Prop :=
  (∀ σ ∈ Icc (0 : ℝ) 1, IsEndPath e α β (B σ)) ∧
    ∃ δ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ (w : List (Fin 3)), ∀ ε > (0 : ℝ),
      ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, ∀ t a x,
        ‖e.iteratedDeriv w (B τ t a - B σ t a) x‖ ≤ ε * Real.exp (-δ * |t|)

variable [MeasurableSpace M] [BorelSpace M]

/-- For each parameter `x` the squares of the operators `Φ x` along paths between irreducible
critical points of the two ends are switchable, uniformly along curves of parameters and paths. -/
structure HasMovingSwitchTheory {X : Type*} [TopologicalSpace X] (P : PerturbationFamily e)
    (π : P.Element) (P' : PerturbationFamily e') (π' : P'.Element)
    (Φ : X → ℝ → Form M → Pair M → Pair M) : Prop where
  switchable : ∀ x α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
    IsEndPath e α β A → IsSwitchable e (fun t => Φ x t (A t)) fα fβ
  family : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
    IsEndFraming P' π' β fβ → IsEndCurve e α β B →
      IsSwitchableFamily e (fun σ t => Φ (r σ) t (B σ t)) fα fβ

/-- The operators `Φ T` along paths spliced at the half length `T` and centred at `c * T` are
glued from those of `Φ₁` along the first path and those of `Φ₂` along the second.  So `c = 1`
is a trajectory before a solution, `c = -1` one after it and `c = 0` two solutions. -/
def HasSplicedSwitchTheory (P : PerturbationFamily e) (π : P.Element)
    (P' : PerturbationFamily e') (π' : P'.Element) (P'' : PerturbationFamily e'')
    (π'' : P''.Element) (Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M)
    (Φ : ℝ → ℝ → Form M → Pair M → Pair M) (c : ℝ) : Prop :=
  ∀ α β γ A B fα fβ fγ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
    IsEndFraming P'' π'' γ fγ → IsEndPath e α β A → IsEndPath e β γ B →
      IsGluedPath e atTop (fun t => Φ₁ t (A t)) (fun t => Φ₂ t (B t))
        (fun T t => Φ T t (preglue β A B T (t + c * T))) (fun T => -T - c * T)
        (fun T => T - c * T) fα fβ fγ

omit [MeasurableSpace M] [BorelSpace M] in
/-- A switchable path is switchable in every frame. -/
theorem IsSwitchable.frame [CompactSpace M] {L : ℝ → Pair M → Pair M}
    {fα fβ : Border (PairPath M) (PairPath M)} (h : IsSwitchable e L fα fβ)
    (e' : OrientedFrame o) : IsSwitchable e' L fα fβ := by
  have he := orientationSubmodule_frame_eq e e'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  unfold IsLocallyFramed at h₂
  unfold IsPathFraming at h₃ h₅ h₆
  unfold IsPathComplexFraming at h₄ h₅ h₇
  unfold IsGluedFraming at h₅
  rw [he] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Two framings without unknowns and equations give one orientation. -/
theorem relSign_eq_one_of_level_zero {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : U → T} {E : Submodule ℝ U} {V : Submodule ℝ T}
    {Q : Set (U → ℝ)} (hD : IsLinearMap ℝ fun u : E => D u) {f g : Border U T} (hfm : f.m = 0)
    (hfn : f.n = 0) (hgm : g.m = 0) (hgn : g.n = 0) (hf : f.IsFraming D E V Q)
    (hg : g.IsFraming D E V Q) : relSign D (E : Set U) V Q f g = 1 := by
  rw [SingularInstanton.relSign_eq hD hf hg (μ := 0) (ν := 0) (a := 0) (b := 0) (by simp [hfm])
      (by simp [hfn]) (by simp [hgm]) (by simp [hgn]), Matrix.det_isEmpty]
  simp

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} {H : Homotopy P π P' π'} {A : ℝ → Form M}
  {bA c bA' c' fα fβ : Border (PairPath M) (PairPath M)}

/-- The borders of a solution of index zero frame the two operators of its path. -/
theorem IsSolutionPair.isPathFraming (h : IsSolutionPair H bA c A) :
    IsPathFraming e (fun t => H.operatorAt t (A t)) bA ∧
      IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c := by
  obtain ⟨hm, -, hb, hc⟩ := h
  refine ⟨⟨by simp [hm], ?_⟩, ?_⟩
  · rw [pathOperator_operatorAt_zero, coe_orientationSubmodule]
    exact hb
  · rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hc

/-- The borders of a solution of index one frame the two operators of its path. -/
theorem IsIndexOnePair.isPathFraming {v : PairPath M} (h : IsIndexOnePair H bA c A v) :
    IsPathFraming e (fun t => H.operatorAt t (A t)) bA ∧
      IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c := by
  obtain ⟨hm, -, hb, -, hc⟩ := h
  refine ⟨⟨by simp [hm], ?_⟩, ?_⟩
  · rw [pathOperator_operatorAt_zero, coe_orientationSubmodule]
    exact hb
  · rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hc

variable [CompactSpace M]

/-- **A solution of index zero with a switchable path has one sign.** -/
theorem IsSwitchable.existsUnique_isSolutionSign {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {g : M → ℍ[ℝ]}
    (h : IsSwitchable e (fun t => H.operatorAt t (A t)) (d.framing a)
      ((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)))
    (hA : (A, g) ∈ H.indexZeroSolutions d d' a b) (haux : ∃ bA c, IsSolutionPair H bA c A) :
    ∃! σ, H.IsSolutionSign d d' a b A σ :=
  FarTopology.InstantonClosed.existsUnique_isSolutionSign H d d' hA h.framed haux
    (fun bA c hp => h.exists_glued bA c hp.isPathFraming.1 hp.isPathFraming.2)
    fun bA c bA' c' hp hp' =>
      ((h.relSign_early bA bA' hp.isPathFraming.1 hp'.isPathFraming.1).and
        (h.relSign_late c c' hp.isPathFraming.2 hp'.isPathFraming.2)).mono fun _ hT =>
          ⟨hT.1.trans (relSign_eq_one_of_level_zero h.linear hp'.1 hp'.2.1 hp.1 hp.2.1
            hp'.isPathFraming.1.2 hp.isPathFraming.1.2), hT.2⟩

/-- **A solution of index one with a switchable path has one sign along a vector of the kernel.** -/
theorem IsSwitchable.existsUnique_isIndexOneSign {v : PairPath M}
    (h : IsSwitchable e (fun t => H.operatorAt t (A t)) fα fβ)
    (hv : v ∈ orientationSubmodule e) (hker : H.linearizedOperator A v = 0)
    (haux : ∃ bA c, IsIndexOnePair H bA c A v) :
    ∃! σ, IsIndexOneSign H fα fβ A v σ ∧ IsUnit σ :=
  FarTopology.InstantonClosed.existsUnique_isIndexOneSign h.framed haux
    (fun bA c hp => h.exists_glued bA c hp.isPathFraming.1 hp.isPathFraming.2)
    fun bA c bA' c' hp hp' =>
      ((h.relSign_early bA bA' hp.isPathFraming.1 hp'.isPathFraming.1).and
        (h.relSign_late c c' hp.isPathFraming.2 hp'.isPathFraming.2)).mono fun _ hT =>
          ⟨hT.1.trans (relSign_eq_one_of_pos_of_mem_ker h.linear hv
            (by rw [pathOperator_operatorAt_zero]; exact hker) hp'.1 hp'.2.1 hp.1 hp.2.1
            hp'.isPathFraming.1.2 hp.isPathFraming.1.2 hp'.2.2.2.1 hp.2.2.2.1), hT.2⟩

/-- **The sign along a kernel vector is constant along a switchable family**, as long as one
auxiliary border stays positive on the vectors. -/
theorem IsSwitchableFamily.eventually_isIndexOneSign {B : ℝ → ℝ → Form M} {k : ℝ → PairPath M}
    (h : IsSwitchableFamily e (fun σ t => H.operatorAt t (B σ t)) fα fβ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1) (hk : k σ₀ ∈ orientationSubmodule e)
    (hker : H.linearizedOperator (B σ₀) (k σ₀) = 0)
    (hpair : IsIndexOnePair H bA c (B σ₀) (k σ₀))
    (hpos : ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] σ₀, IsPositiveOn bA (k σ)) {s : ℤ}
    (hs : IsIndexOneSign H fα fβ (B σ₀) (k σ₀) s) (hsu : IsUnit s) :
    ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] σ₀, IsIndexOneSign H fα fβ (B σ) (k σ) s := by
  have h₀ := h.switchable σ₀ hσ₀
  obtain ⟨hb, hc⟩ := hpair.isPathFraming
  obtain ⟨R, hR⟩ := h.uniform σ₀ hσ₀ bA c hb hc
  obtain ⟨s₀, hu₀, hs₀⟩ := h₀.exists_isPathSign hb
  have hone : ∀ {σ} {c' : Border (PairPath M) (PairPath M)},
      IsPathFraming e (fun t => H.operatorAt t (B σ t)) bA →
      IsPathComplexFraming e (fun t => H.operatorAt t (B σ t)) c' → IsPositiveOn bA (k σ) →
        IsIndexOnePair H bA c' (B σ) (k σ) := fun {σ c'} hb' hc' hp => by
    refine ⟨hpair.1, hpair.2.1, ?_, hp, ?_⟩
    · rw [← pathOperator_operatorAt_zero, ← coe_orientationSubmodule]
      exact hb'.2
    · rw [← coe_orientationSubmodule]
      exact hc'
  obtain rfl : s = s₀ := by
    obtain ⟨c₀, hc₀, R₀, hR₀⟩ := hs₀
    exact (h₀.existsUnique_isIndexOneSign hk hker ⟨bA, c, hpair⟩).unique ⟨hs, hsu⟩
      ⟨isIndexOneSign_of_segments (hone hb hc₀ hpair.2.2.2.1) hR₀, hu₀⟩
  filter_upwards [h.eventually_isPathSign hσ₀ hb hs₀, hpos] with σ hσ hp
  obtain ⟨hb', c', hc', R', hR'⟩ := hσ
  exact isIndexOneSign_of_segments (hone hb' hc' hp) hR'

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- **Segments between paths with the same ends are curves of paths with ends.** -/
theorem isEndCurve_segment {α β : Form M} {A B : ℝ → Form M} (hA : IsEndPath e α β A)
    (hB : IsEndPath e α β B) (hα : IsConnection α) (hβ : IsConnection β) :
    IsEndCurve e α β fun σ t => (1 - σ) • A t + σ • B t := by
  refine ⟨fun σ _ => hA.segment hB hα hβ σ, ?_⟩
  obtain ⟨-, a₂, a₃, a₄⟩ := hA
  obtain ⟨-, b₂, b₃, b₄⟩ := hB
  have key : ∀ {η : Form M} {S : Set ℝ}, IsConnection η →
      IsExpSmall e S (fun t => (0, A t - η)) → IsExpSmall e S (fun t => (0, B t - η)) →
      IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), B t - A t) := fun {η S} hη ha hb => by
    obtain ⟨δ, hδ, ha⟩ := ha
    have hu := isSmoothPairPath_sub a₂ hη
    have hv := isSmoothPairPath_sub b₂ hη
    have hw : IsSmoothPairPath ((-1 : ℝ) • fun t => ((0 : M → ℍ[ℝ]), A t - η)) :=
      ⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hu.1,
        fun i => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul (hu.2 i)⟩
    have h := isExpSmall_add hv hw hb
      ⟨δ, hδ, IsBoundedBy.smul (φ := fun t => Real.exp (-δ * |t|)) hu ha (-1)⟩
    convert h using 1
    funext t
    refine Prod.ext (by simp) ?_
    simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk]
    module
  obtain ⟨δ, hδ, h₁⟩ := key hα a₃ b₃
  obtain ⟨δ', hδ', h₂⟩ := key hβ a₄ b₄
  refine ⟨min δ δ', lt_min hδ hδ', fun σ _ w ε hε => ?_⟩
  obtain ⟨C, hC⟩ := h₁ 0 w
  obtain ⟨C', hC'⟩ := h₂ 0 w
  set K := |C| + |C'| + 1 with hK
  have hbd : ∀ t a x, ‖e.iteratedDeriv w (B t a - A t a) x‖ ≤
      K * Real.exp (-(min δ δ') * |t|) := fun t a x => by
    have hC0 := abs_nonneg C
    have hC0' := abs_nonneg C'
    rcases le_total t 0 with ht | ht
    · refine ((hC t ht x).2 a).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le).trans ?_)
      exact mul_le_mul (by linarith) (Real.exp_le_exp.2
        (by nlinarith [min_le_left δ δ', abs_nonneg t])) (Real.exp_pos _).le (by linarith)
    · refine ((hC' t ht x).2 a).trans ((mul_le_mul_of_nonneg_right (le_abs_self C')
        (Real.exp_pos _).le).trans ?_)
      exact mul_le_mul (by linarith) (Real.exp_le_exp.2
        (by nlinarith [min_le_right δ δ', abs_nonneg t])) (Real.exp_pos _).le (by linarith)
  have hlim : Tendsto (fun τ : ℝ => |τ - σ| * K) (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 0) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const).tendsto'
      σ 0 (by simp) |>.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_le_const hε] with τ hτ t a x
  have heq : (((1 - τ) • A t + τ • B t) a - ((1 - σ) • A t + σ • B t) a) =
      (τ - σ) • (B t a - A t a) := by
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  rw [heq, iteratedDeriv_smul e w _ (f := B t a - A t a)
    ((contMDiff_slice (F := fun t => B t a) (b₂ a) t).sub
      (contMDiff_slice (F := fun t => A t a) (a₂ a) t)), Pi.smul_apply, norm_smul,
    Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hbd t a x) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le

end FarTopology.InstantonClosed

end
