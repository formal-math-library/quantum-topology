/-
The relative twist of two families of bands from an angle along one period of the cores.
-/
import Canon.Lemmas.Diagram.MarkedRealization.BandType
import Canon.Lemmas.Skein.RelTwist.Basic
import Canon.Lemmas.Skein.RelTwist.Tangent
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The relative twist from one period of the cores

The relation `Skein.HasRelTwist o b g k` asks for a continuous angle along the whole line of
parameters of each core.  The bands are periodic, up to the sign of the transverse coordinate,
so the angle is needed on one period only: an angle on the interval `[0, 2π]` whose values at
the two ends differ by `2π k i`, which is read at every parameter of the interval as in
`Skein.HasRelTwist`, extends to the line (`Skein.hasRelTwist_of_period`).

* `Skein.RelTwist.exists_continuous_of_continuousOn_Icc`: the extension of a continuous function
  on a period to a continuous function on the line which increases by a constant over a period.
* `Skein.IsThickeningAt.add`: a thickening of a band at a parameter of its core gives one at the
  parameter one turn further.
* `Skein.hasRelTwist_of_period`: the relative twist from an angle on one period.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace RelTwist

/-! ### Angles on one period -/

/-- A continuous function on the interval `[0, T]` whose value at `T` exceeds its value at `0`
by `C` extends to a continuous function on the line which increases by `C` over every interval
of length `T`. -/
theorem exists_continuous_of_continuousOn_Icc {θ : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hθ : ContinuousOn θ (Icc 0 T)) (hC : θ T = θ 0 + C) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ s, ψ (s + T) = ψ s + C) ∧ ∀ s ∈ Icc 0 T, ψ s = θ s := by
  have : Fact (0 < T) := ⟨hT⟩
  set f : ℝ → ℝ := fun s => θ s - C / T * s with hf
  have hf0 : f 0 = f T := by
    simp only [hf]
    rw [hC]
    field_simp
    ring
  have hfc : ContinuousOn f (Icc 0 T) := hθ.sub (continuousOn_const.mul continuousOn_id)
  have hF : Continuous (AddCircle.liftIco T 0 f) := AddCircle.liftIco_zero_continuous hf0 hfc
  refine ⟨fun s => AddCircle.liftIco T 0 f (s : AddCircle T) + C / T * s, ?_, fun s => ?_,
    fun s hs => ?_⟩
  · exact (hF.comp (AddCircle.continuous_mk' T)).add (continuous_const.mul continuous_id)
  · simp only
    rw [AddCircle.coe_add_period]
    field_simp
    ring
  · simp only
    rcases eq_or_lt_of_le hs.2 with h | h
    · have h0 : ((s : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) := by
        rw [h, AddCircle.coe_period]
        rfl
      rw [h0, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hT⟩, h, hC]
      simp only [hf]
      field_simp
      ring
    · rw [AddCircle.liftIco_zero_coe_apply ⟨hs.1, h⟩]
      simp only [hf]
      ring

/-! ### Differentials one turn further -/

omit [IsManifold I ∞ M] in
/-- The differential of the composite of a map of a normed space into a manifold with a
differentiable map of the normed space, at a point with a given image. -/
theorem mfderiv_comp_apply_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → M} {Φ : F → F} {R : F →L[ℝ] F} {p p' : F} (hΦ : HasFDerivAt Φ R p)
    (hp : Φ p = p') (hf : MDifferentiableAt 𝓘(ℝ, F) I f p') (v : F) :
    (mfderiv 𝓘(ℝ, F) I (fun q => f (Φ q)) p v : E) = mfderiv 𝓘(ℝ, F) I f p' (R v) := by
  subst hp
  have h := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F)) (I'' := I) p (g := f) (f := Φ) hf
    hΦ.differentiableAt.mdifferentiableAt
  have h2 : (fun q => f (Φ q)) = f ∘ Φ := rfl
  rw [h2, h, mfderiv_eq_fderiv, hΦ.fderiv]
  rfl

omit [IsManifold I ∞ M] in
/-- The differential of a band one turn further, on a vector: if adding `c` to the first
variable of a smooth map `f` of the plane multiplies the second variable by `ε`, then the
differential of `f` at the point `(s + c, 0)` maps `(x, y)` to the image of `(x, ε y)` under its
differential at the point `(s, 0)`. -/
theorem mfderiv_add_apply {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {ε c : ℝ}
    (h : ∀ s u, f (s + c, u) = f (s, ε * u)) (s : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s + c, 0) v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (v.1, ε * v.2) :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] E => L v)
    (Diagram.MarkedRealization.mfderiv_add_of_apply_add hf h s)

/-- The linear map `(s, u, v) ↦ (s, ε u, ε v)` of `ℝ³`: the linear part of the turn, as a
continuous linear map. -/
def turnCLM (ε : ℝ) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (ε • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (ε • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The continuous linear map of the linear part of the turn is the linear part of the turn. -/
theorem turnCLM_apply (ε : ℝ) (q : E3) : turnCLM ε q = turnL ε q := by
  ext j
  fin_cases j <;> simp [turnCLM, turnL]

/-- For `ε = ±1` the linear part of the turn, followed by a translation, preserves the
orientation of `ℝ³`. -/
theorem preservesAt_turnCLM_add {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (w x : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q => turnCLM ε q + w) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hfd : fderiv ℝ (fun q => turnCLM ε q + w) x = turnCLM ε :=
    ((turnCLM ε).hasFDerivAt.add_const w).fderiv
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (fun q => turnCLM ε q + w) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![1, ε, ε] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hfd, turnCLM_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [turnL]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  rcases hε with rfl | rfl <;> simp [Fin.prod_univ_three]

/-- The point `(s + c, 0, 0)` goes to the point `(s, 0, 0)` under the linear part of the turn
followed by the translation by `(-c, 0, 0)`. -/
theorem turnCLM_add_axis (ε s c : ℝ) :
    turnCLM ε !₂[s + c, 0, 0] + !₂[-c, 0, 0] = (!₂[s, 0, 0] : E3) := by
  ext j
  fin_cases j <;> simp [turnCLM_apply, turnL]

end RelTwist

open RelTwist

/-- **A thickening one turn further.**  Let adding `c` to the first variable of the band `b`
multiply the second variable by `ε = ±1`.  If `N` is a thickening of `b` at the parameter `s`,
then `N` after the map `(x, y, z) ↦ (x - c, ε y, ε z)` is a thickening of `b` at the parameter
`s + c`. -/
theorem IsThickeningAt.add {o : Manifold.Orientation I M} {b : ℝ × ℝ → M} {N : E3 → M} {s : ℝ}
    (hN : IsThickeningAt o b N s) {ε c : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ s u, b (s + c, u) = b (s, ε * u)) :
    IsThickeningAt o b (fun q => N (turnCLM ε q + !₂[-c, 0, 0])) (s + c) := by
  have hpt := turnCLM_add_axis ε s c
  have hA : ContDiff ℝ ∞ fun q : E3 => turnCLM ε q + !₂[-c, 0, 0] :=
    (turnCLM ε).contDiff.add contDiff_const
  have hNd : MDifferentiableAt (𝓡 3) I N (turnCLM ε !₂[s + c, 0, 0] + !₂[-c, 0, 0]) := by
    rw [hpt]
    exact hN.1.mdifferentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContMDiffAt (𝓡 3) I ∞ N (turnCLM ε !₂[s + c, 0, 0] + !₂[-c, 0, 0]) := by
      rw [hpt]
      exact hN.1
    exact h1.comp (!₂[s + c, 0, 0] : E3) hA.contMDiff.contMDiffAt
  · have hφ : Continuous fun q : ℝ × ℝ => ((q.1 - c, ε * q.2) : ℝ × ℝ) :=
      (continuous_fst.sub continuous_const).prodMk (continuous_const.mul continuous_snd)
    have ht : Tendsto (fun q : ℝ × ℝ => ((q.1 - c, ε * q.2) : ℝ × ℝ)) (𝓝 (s + c, 0))
        (𝓝 (s, 0)) := by
      have := hφ.tendsto (s + c, 0)
      simpa using this
    filter_upwards [ht.eventually hN.2.1] with q hq
    have e : turnCLM ε !₂[q.1, q.2, 0] + !₂[-c, 0, 0] = (!₂[q.1 - c, ε * q.2, 0] : E3) := by
      ext j
      fin_cases j <;> simp [turnCLM_apply, turnL]
      ring
    have h2 := hb (q.1 - c) q.2
    rw [sub_add_cancel] at h2
    rw [e, hq, ← h2]
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o N
        (turnCLM ε !₂[s + c, 0, 0] + !₂[-c, 0, 0]) := by
      rw [hpt]
      exact hN.2.2
    exact Manifold.Orientation.PreservesAt.comp h1 (preservesAt_turnCLM_add hε _ _) hNd
      ((turnCLM ε).differentiableAt.add_const _).mdifferentiableAt

/-- The differential of the thickening one turn further, at the point of the first axis. -/
theorem IsThickeningAt.mfderiv_add {o : Manifold.Orientation I M} {b : ℝ × ℝ → M} {N : E3 → M}
    {s : ℝ} (hN : IsThickeningAt o b N s) (ε c : ℝ) (w : E3) :
    (mfderiv (𝓡 3) I (fun q => N (turnCLM ε q + !₂[-c, 0, 0])) !₂[s + c, 0, 0] w : E) =
      mfderiv (𝓡 3) I N !₂[s, 0, 0] (turnCLM ε w) :=
  mfderiv_comp_apply_of_hasFDerivAt ((turnCLM ε).hasFDerivAt.add_const _)
    (turnCLM_add_axis ε s c) (hN.1.mdifferentiableAt (by simp)) w

/-- **A direction read in a thickening, one turn further.**  Let adding `c` to the first
variable of the bands `b` and `g` multiply the second variable by `ε = ±1`.  If the direction in
which `g` leaves its core at the parameter `s` is the direction of angle `φ` in a thickening of
`b` at `s`, then the same holds at the parameter `s + c`, for the thickening one turn
further. -/
theorem RelTwist.exists_isThickeningAt_add {o : Manifold.Orientation I M} {b g : ℝ × ℝ → M}
    {ε c : ℝ} (hε : ε = 1 ∨ ε = -1) (hb : ∀ s u, b (s + c, u) = b (s, ε * u))
    (hg : ∀ s u, g (s + c, u) = g (s, ε * u)) (hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {s φ : ℝ}
    (h : ∃ N, IsThickeningAt o b N s ∧ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I N !₂[s, 0, 0]
          (!₂[a, r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 3))) :
    ∃ N, IsThickeningAt o b N (s + c) ∧ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s + c, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I N !₂[s + c, 0, 0]
          (!₂[a, r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨N, hN, a, r, hr, h⟩ := h
  refine ⟨_, hN.add hε hb, ε * a, r, hr, ?_⟩
  rw [mfderiv_add_apply hgs hg, hN.mfderiv_add]
  have e1 : (((0 : ℝ), ε * 1) : ℝ × ℝ) = ε • ((0 : ℝ), (1 : ℝ)) := by simp
  have e2 : turnCLM ε (!₂[ε * a, r * Real.cos φ, r * Real.sin φ] : E3) =
      ε • (!₂[a, r * Real.cos φ, r * Real.sin φ] : E3) := by
    ext j
    fin_cases j <;> simp [turnCLM_apply, turnL]
  obtain ⟨Lg, hLg⟩ : ∃ L : ℝ × ℝ →L[ℝ] E, L = mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) := ⟨_, rfl⟩
  obtain ⟨LN, hLN⟩ : ∃ L : E3 →L[ℝ] E, L = mfderiv (𝓡 3) I N !₂[s, 0, 0] := ⟨_, rfl⟩
  rw [← hLg, ← hLN] at h ⊢
  show Lg ((0 : ℝ), ε * 1) = LN (turnCLM ε !₂[ε * a, r * Real.cos φ, r * Real.sin φ])
  rw [e1, e2, map_smul, map_smul]
  exact congrArg (ε • ·) h

omit [IsManifold I ∞ M] in
/-- **Opposite directions, one turn further.**  Let adding `c` to the first variable of the
bands `b` and `g` multiply the second variable by `ε = ±1`.  If at the parameter `s` the band
`g` does not leave its core in the direction opposite to the band `b`, up to a multiple of the
direction of the core, then neither does it at the parameter `s + c`. -/
theorem RelTwist.not_exists_mfderiv_add {b g : ℝ × ℝ → M} {ε c : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ s u, b (s + c, u) = b (s, ε * u)) (hg : ∀ s u, g (s + c, u) = g (s, ε * u))
    (hbs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {s : ℝ}
    (h : ¬ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) ((1, 0) : ℝ × ℝ) : E) -
          r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) ((0, 1) : ℝ × ℝ) : E)) :
    ¬ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s + c, 0) ((0, 1) : ℝ × ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s + c, 0) ((1, 0) : ℝ × ℝ) : E) -
          r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s + c, 0) ((0, 1) : ℝ × ℝ) : E) := by
  rintro ⟨a, r, hr, h'⟩
  refine h ⟨ε * a, r, hr, ?_⟩
  rw [mfderiv_add_apply hgs hg, mfderiv_add_apply hbs hb, mfderiv_add_apply hbs hb] at h'
  set Lg : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) with hLg
  set Lb : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) with hLb
  have e1 : (((0 : ℝ), ε * 1) : ℝ × ℝ) = ε • ((0 : ℝ), (1 : ℝ)) := by simp
  have e2 : (((1 : ℝ), ε * 0) : ℝ × ℝ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have h'' : ε • Lg ((0 : ℝ), (1 : ℝ)) =
      a • Lb ((1 : ℝ), (0 : ℝ)) - r • ε • Lb ((0 : ℝ), (1 : ℝ)) := by
    have h3 : Lg ((0 : ℝ), ε * 1) = a • Lb ((1 : ℝ), ε * 0) - r • Lb ((0 : ℝ), ε * 1) := h'
    rw [e1, e2, map_smul, map_smul] at h3
    exact h3
  show Lg ((0 : ℝ), (1 : ℝ)) = (ε * a) • Lb ((1 : ℝ), (0 : ℝ)) - r • Lb ((0 : ℝ), (1 : ℝ))
  rcases hε with rfl | rfl
  · linear_combination (norm := module) h''
  · linear_combination (norm := module) (-1 : ℝ) • h''

/-- **The relative twist from one period.**  Let `b` and `g` be germs of families of annuli and
Möbius bands of the same types in an oriented three-manifold.  Suppose that for every `i` there
is an angle `θ`, continuous on the interval `[0, 2π]`, whose value at `2π` exceeds its value at
`0` by `2π k i`, such that at every parameter `s` of the interval either the direction in which
the band `g i` leaves the core is, read in some thickening of `b i` at `s`, the direction of
angle `θ s`, or `θ s` is a multiple of `2π` and the band `g i` does not leave the core in the
direction opposite to the band `b i`, always up to a multiple of the direction of the core.
Then the bands of `g` make `k i` full turns about the `i`-th core relative to the bands of
`b`: the angle extends to the whole line of parameters. -/
theorem hasRelTwist_of_period (o : Manifold.Orientation I M) {b g : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) (hg : IsTwistedBandGerm I g)
    (htype : Diagram.MarkedDiagram.SameType g b) {k : Fin n → ℤ}
    (h : ∀ i, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (2 * Real.pi)) ∧
      θ (2 * Real.pi) = θ 0 + 2 * Real.pi * k i ∧
      ∀ s ∈ Icc 0 (2 * Real.pi), (∃ N, IsThickeningAt o (b i) N s ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            mfderiv (𝓡 3) I N !₂[s, 0, 0]
              (!₂[a, r * Real.cos (θ s), r * Real.sin (θ s)] : EuclideanSpace ℝ (Fin 3))) ∨
        ((∃ m : ℤ, θ s = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
              r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E))) :
    HasRelTwist o b g k := by
  intro i
  obtain ⟨θ, hθc, hθ2, hθ⟩ := h i
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨ψ, hψc, hψper, hψeq⟩ := exists_continuous_of_continuousOn_Icc hpi hθc hθ2
  -- the sign of the two bands
  obtain ⟨ε, hε, hbper⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, ε * u) := by
    rcases hb.2.1 i with h | h
    · exact ⟨1, Or.inl rfl, fun s u => by rw [one_mul, h]⟩
    · exact ⟨-1, Or.inr rfl, fun s u => by rw [neg_one_mul, h]⟩
  have hgper : ∀ s u, g i (s + 2 * Real.pi, u) = g i (s, ε * u) :=
    hb.apply_add_of_sameType hg htype hε hbper
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hneg : ∀ {f : ℝ × ℝ → M}, (∀ s u, f (s + 2 * Real.pi, u) = f (s, ε * u)) →
      ∀ s u, f (s + -(2 * Real.pi), u) = f (s, ε * u) := by
    intro f hf s u
    have h1 := hf (s + -(2 * Real.pi)) (ε * u)
    rw [neg_add_cancel_right, ← mul_assoc, hε2, one_mul] at h1
    exact h1.symm
  refine ⟨ψ, hψc, hψper, ?_⟩
  -- the step by a shift `c` of the parameter along which the angle increases by `2π j`
  have hstep : ∀ (c : ℝ) (j : ℤ), (∀ s u, b i (s + c, u) = b i (s, ε * u)) →
      (∀ s u, g i (s + c, u) = g i (s, ε * u)) → (∀ s, ψ (s + c) = ψ s + j * (2 * Real.pi)) →
      ∀ s, ((∃ N, IsThickeningAt o (b i) N s ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            mfderiv (𝓡 3) I N !₂[s, 0, 0]
              (!₂[a, r * Real.cos (ψ s), r * Real.sin (ψ s)] : EuclideanSpace ℝ (Fin 3))) ∨
        ((∃ m : ℤ, ψ s = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
            a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
              r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E))) →
        ((∃ N, IsThickeningAt o (b i) N (s + c) ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s + c, 0) ((0, 1) : ℝ × ℝ) : E) =
            mfderiv (𝓡 3) I N !₂[s + c, 0, 0]
              (!₂[a, r * Real.cos (ψ (s + c)), r * Real.sin (ψ (s + c))] :
                EuclideanSpace ℝ (Fin 3))) ∨
        ((∃ m : ℤ, ψ (s + c) = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s + c, 0) ((0, 1) : ℝ × ℝ) : E) =
            a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s + c, 0) ((1, 0) : ℝ × ℝ) : E) -
              r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s + c, 0) ((0, 1) : ℝ × ℝ) : E))) := by
    intro c j hbc hgc hψc' s hs
    rcases hs with hW | ⟨⟨m, hm⟩, hG⟩
    · left
      have key := exists_isThickeningAt_add hε hbc hgc (hg.1 i) hW
      rw [hψc' s, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact key
    · right
      refine ⟨⟨m + j, ?_⟩, not_exists_mfderiv_add hε hbc hgc (hb.1 i) (hg.1 i) hG⟩
      rw [hψc' s, hm]
      push_cast
      ring
  refine forall_of_forall_mem_Icc hpi (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · rw [hψeq s hs]
    exact hθ s hs
  · refine hstep (2 * Real.pi) (k i) hbper hgper (fun s => ?_) s hs
    rw [hψper s]
    ring
  · rw [sub_eq_add_neg]
    refine hstep (-(2 * Real.pi)) (-k i) (hneg hbper) (hneg hgper) (fun s => ?_) s hs
    have h1 := hψper (s + -(2 * Real.pi))
    rw [neg_add_cancel_right] at h1
    rw [h1]
    push_cast
    ring

end Skein
