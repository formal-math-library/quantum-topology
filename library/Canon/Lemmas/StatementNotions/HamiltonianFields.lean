/-
Hamiltonian fields of coordinates on a Kähler manifold, and the divergence of vector fields.
-/
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Divergence
import Canon.Lemmas.StatementNotions.PrequantumOperator

/-!
# Hamiltonian fields of coordinates

Near every point of a Kähler manifold the Hamiltonian fields of the coordinates are a frame.  They
have no divergence, the divergence being the trace of the covariant derivative, so the divergence of
a combination of them is the sum of the derivatives of the coefficients.

## Main results

* `StatementNotions.exists_hamiltonianFields`: the frame.
* `StatementNotions.trace_cov_sum_smul`: the divergence of a combination of vector fields.
* `StatementNotions.trace_cov_eq_zero`: the divergence of a Hamiltonian field.
-/

open Bundle FurtherTheory.Faithful Manifold FurtherNotions.ExplicitFormula Disproofs
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions

/-- Vectors with a dual family for a bilinear form are a basis. -/
theorem sum_apply_smul_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (hι : Module.finrank ℝ E = Fintype.card ι) {B : E →L[ℝ] E →L[ℝ] ℝ} {u z : ι → E}
    (h : ∀ i j, B (u i) (z j) = if i = j then 1 else 0) (v : E) :
    ∑ i, B v (z i) • u i = v := by
  let f : E →ₗ[ℝ] ι → ℝ := LinearMap.pi fun i => (B.flip (z i)).toLinearMap
  have h1 : ∀ c : ι → ℝ, f (∑ i, c i • u i) = c := fun c => by
    ext j
    simp [f, h]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hι])).2
    (fun c => ⟨_, h1 c⟩) (?_ : f _ = f v)
  exact h1 (f v)

section Base

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]

/-- Coordinates near a point, as smooth functions on the whole manifold, and smooth vector fields
which near the point are the coordinate fields. -/
theorem exists_coordinateFields (x₀ : M) :
    ∃ (ξ : Fin m → M → ℝ) (Z : Fin m → Π x : M, TangentSpace (𝓡 m) x),
      (∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (ξ i)) ∧
      (∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z i x⟩ : TangentBundle (𝓡 m) M)) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ i j, mvfderiv (𝓡 m) (ξ i) x (Z j x) = if i = j then 1 else 0 := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m) : M → Type _) x₀
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hbase : e.baseSet = (chartAt (EuclideanSpace ℝ (Fin m)) x₀).source :=
    TangentBundle.trivializationAt_baseSet x₀
  have hx : x₀ ∈ e.baseSet := hbase ▸ mem_chart_source _ _
  obtain ⟨ζ, hζ, hζc⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓡 m)
    (f := extChartAt (𝓡 m) x₀) (x := x₀) (by
      filter_upwards [(chartAt (EuclideanSpace ℝ (Fin m)) x₀).open_source.mem_nhds
        (mem_chart_source _ _)] with x hx
      exact contMDiffAt_extChartAt' hx)
  choose Z hZ hZe using fun i => FiberBundle.exists_contMDiff_section_eventuallyEq (𝓡 m)
    (EuclideanSpace ℝ (Fin m)) e.open_baseSet (e.contMDiffOn_localFrame_baseSet (I := 𝓡 m) ∞ b i) hx
  refine ⟨fun i x => ζ x i, Z, fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hζ, hZ, ?_⟩
  filter_upwards [hζc.eventuallyEq_nhds, Filter.eventually_all.2 hZe,
    e.open_baseSet.mem_nhds hx] with x h1 h2 h3 i j
  have h4 : mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ζ x (Z j x) = b j := by
    rw [h1.mfderiv_eq, ← TangentBundle.continuousLinearMapAt_trivializationAt (hbase ▸ h3), h2,
      e.localFrame_apply_of_mem_baseSet b h3]
    refine (e.continuousLinearMapAt_apply_of_mem ℝ h3 _).trans ?_
    exact (e.linearEquivAt ℝ x h3).apply_symm_apply (b j)
  have h5 : mvfderiv (𝓡 m) (fun x => ζ x i) x (Z j x) = b j i :=
    (congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T (Z j x))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt.comp x
        (hζ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).trans
      (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) h4)
  rw [h5]
  simp [b]

variable {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : KahlerStructure (𝓡 m) Ω}

/-- Near every point of a Kähler manifold the Hamiltonian fields of the coordinates are a frame. -/
theorem exists_hamiltonianFields (K : KahlerStructure (𝓡 m) Ω) (x₀ : M) :
    ∃ (ξ : Fin m → M → ℝ) (X Z : Fin m → Π x : M, TangentSpace (𝓡 m) x),
      (∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (ξ i)) ∧
      (∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)) ∧
      (∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z i x⟩ : TangentBundle (𝓡 m) M)) ∧
      (∀ i x v, Ω x (X i x) v = mfderiv (𝓡 m) 𝓘(ℝ) (ξ i) x v) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v, ∑ i, Ω x v (Z i x) • X i x = v := by
  obtain ⟨ξ, Z, hξ, hZ, hξZ⟩ := exists_coordinateFields (m := m) x₀
  have hΩ : ∀ Z Z' : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Z x) (Z' x) := fun Z Z' hZ hZ' x =>
    (K.symplecticForm.contMDiffAt_apply (hZ x) (hZ' x)).congr_of_eventuallyEq
      (.of_forall fun x => (K.symplecticForm_apply x _ _).symm)
  have hnd := eq_zero_of_form_eq_zero K
  choose X hX hXξ using fun i => exists_representingField (I := 𝓡 m) (B := Ω) hΩ hnd
    (α := fun x => mfderiv (𝓡 m) 𝓘(ℝ) (ξ i) x) fun Z hZ => contMDiff_mfderiv_apply (hξ i) hZ
  refine ⟨ξ, X, Z, hξ, hX, hZ, hXξ, ?_⟩
  filter_upwards [hξZ] with x hx
  exact sum_apply_smul_eq (E := EuclideanSpace ℝ (Fin m)) (B := Ω x) (by simp) fun i j =>
    (hXξ i x _).trans (hx i j)

/-- The divergence of a combination of vector fields. -/
theorem trace_cov_sum_smul (D : KahlerConnection K) {ι : Type*} [Fintype ι] {y : ι → M → ℝ}
    {X : ι → Π x : M, TangentSpace (𝓡 m) x} {Y : Π x : M, TangentSpace (𝓡 m) x} {x : M}
    (hy : ∀ i, MDifferentiableAt (𝓡 m) 𝓘(ℝ) (y i) x)
    (hX : ∀ i, MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)) x)
    (hYd : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) x)
    (hY : ∀ᶠ z in 𝓝 x, Y z = ∑ i, y i z • X i z) :
    LinearMap.trace ℝ (TangentSpace (𝓡 m) x) (D.cov Y x).toLinearMap =
      ∑ i, (mvfderiv (𝓡 m) (y i) x (X i x) +
        y i x * LinearMap.trace ℝ (TangentSpace (𝓡 m) x) (D.cov (X i) x).toLinearMap) := by
  have h0 : ∀ i, MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, (y i • X i) x⟩ : TangentBundle (𝓡 m) M)) x := fun i =>
    (hy i).smul_section (hX i)
  have h1 : ∀ s : Finset ι, MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, (∑ i ∈ s, y i • X i) x⟩ : TangentBundle (𝓡 m) M)) x ∧
      D.cov (∑ i ∈ s, y i • X i) x =
        ∑ i ∈ s, (y i x • D.cov (X i) x + (mvfderiv (𝓡 m) (y i) x).smulRight (X i x)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, D.cov.zero]
      exact ⟨(contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero, rfl⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨mdifferentiableAt_add_section (h0 i) ih.1, ?_⟩
      rw [D.cov.isCovariantDerivativeOnUniv.add (h0 i) ih.1, ih.2,
        D.cov.isCovariantDerivativeOnUniv.leibniz (hX i) (hy i)]
  have h2 : D.cov Y x = D.cov (∑ i, y i • X i) x :=
    D.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYd (h1 _).1 Filter.univ_mem (by
      filter_upwards [hY] with z hz
      rw [hz, Finset.sum_apply]
      rfl)
  have h3 : (D.cov Y x).toLinearMap = ∑ i, (y i x • (D.cov (X i) x).toLinearMap +
      (mvfderiv (𝓡 m) (y i) x).toLinearMap.smulRight (X i x)) := by
    rw [h2, (h1 _).2]
    ext v
    simp
  have : Module.Finite ℝ (TangentSpace (𝓡 m) x) :=
    inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin m)))
  rw [h3, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, LinearMap.trace_smulRight, add_comm]
  rfl

/-- A Hamiltonian field has no divergence. -/
theorem trace_cov_eq_zero (D : KahlerConnection K) {H : M → ℝ} (hH : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ H)
    {X : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hXH : ∀ x v, Ω x (X x) v = mfderiv (𝓡 m) 𝓘(ℝ) H x v) (x : M) :
    LinearMap.trace ℝ (TangentSpace (𝓡 m) x) (D.cov X x).toLinearMap = 0 :=
  trace_eq_zero_of_symm (V := EuclideanSpace ℝ (Fin m))
    (B := (show EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ from
      Ω x).toLinearMap₁₂) (eq_zero_of_form_eq_zero K x) (K.form_swap x)
    (form_cov_symm D hH hX (.of_forall hXH))

end Base

end StatementNotions

end
