/-
The L² pairing of smooth sections and Sobolev spaces.
-/
import Canon.Lemmas.Manifold.SobolevSection.Extension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The pairing with smooth sections

`sobolevPairing g k t` is the `L²` product with `t` on smooth sections, so the smooth sections
inject into every Sobolev space, a formal adjoint is the transpose of an extension, and the
elements annihilated by a finite dimensional space `N` of smooth sections have codimension
`dim N`.

## Main results

* `Manifold.sobolevPairing_extension`: the formal adjoint is the transpose.
* `Manifold.finrank_quotient_sobolevAnnihilator`: the codimension of the annihilator.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]

/-- The element of `L²` of a smooth function is that function almost everywhere. -/
theorem coeFn_smoothFunToL2 (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    smoothFunToL2 g u =ᵐ[Riemannian.volumeMeasure g] u.1 := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  exact ContinuousMap.coeFn_toLp _ ⟨u.1, continuous_contMDiffSections_trivial u⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pointwise inner product of two smooth sections is continuous. -/
theorem continuous_inner_section (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    Continuous fun x => ⟪s.1 x, t.1 x⟫_𝕜 :=
  continuous_contMDiffSections_trivial (innerWith s t)

/-- The pointwise inner product of two smooth sections is integrable. -/
theorem integrable_inner_section (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    Integrable (fun x => ⟪s.1 x, t.1 x⟫_𝕜) (Riemannian.volumeMeasure g) := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  exact (continuous_inner_section s t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `L²` product is conjugate symmetric. -/
theorem sectionInner_conj_symm (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    conj (sectionInner g s t) = sectionInner g t s := by
  simp [sectionInner, ← integral_conj, inner_conj_symm]

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [FiniteDimensional 𝕜 F'] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- A formal adjoint transposes the extension. -/
theorem sobolevPairing_extension {k m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}
    (hD : IsDifferentialOperator m D) (h : IsFormalAdjoint g D D')
    (t : contMDiffSections (𝓡 n) 𝕜 F' W) (u : sobolevSections g 𝕜 F V (k + m)) :
    sobolevPairing g k t (sobolevExtension g k hD u) = sobolevPairing g (k + m) (D' t) u :=
  congrFun (sobolevSections_ext g
    (A := fun u => sobolevPairing g k t (sobolevExtension g k hD u))
    (B := fun u => sobolevPairing g (k + m) (D' t) u) (by fun_prop) (by fun_prop) fun s => by
      rw [sobolevExtension_toSobolevSections, sobolevPairing_toSobolevSections,
        sobolevPairing_toSobolevSections, ← sectionInner_conj_symm, h,
        sectionInner_conj_symm]) u

/-- The pairing commutes with the inclusions. -/
theorem sobolevPairing_inclusion {k l : ℕ} (hkl : k ≤ l) (t : contMDiffSections (𝓡 n) 𝕜 F V)
    (u : sobolevSections g 𝕜 F V l) :
    sobolevPairing g k t (sobolevInclusion g hkl u) = sobolevPairing g l t u :=
  congrFun (sobolevSections_ext g (A := fun u => sobolevPairing g k t (sobolevInclusion g hkl u))
    (B := fun u => sobolevPairing g l t u) (by fun_prop) (by fun_prop) fun s => by
      rw [sobolevInclusion_toSobolevSections, sobolevPairing_toSobolevSections,
        sobolevPairing_toSobolevSections]) u

/-- The elements of `Hᵏ` that are `L²`-orthogonal to a space of smooth sections. -/
def sobolevAnnihilator (k : ℕ) (N : Submodule 𝕜 (contMDiffSections (𝓡 n) 𝕜 F V)) :
    Submodule 𝕜 (sobolevSections g 𝕜 F V k) :=
  ⨅ t : N, (sobolevPairing g k t.1).ker

/-- Membership in the annihilator. -/
theorem mem_sobolevAnnihilator {k : ℕ} {N : Submodule 𝕜 (contMDiffSections (𝓡 n) 𝕜 F V)}
    {u : sobolevSections g 𝕜 F V k} :
    u ∈ sobolevAnnihilator g k N ↔ ∀ t ∈ N, sobolevPairing g k t u = 0 := by
  simp [sobolevAnnihilator]

/-- The range of an extension annihilates the kernel of a formal adjoint. -/
theorem range_sobolevExtension_le {k m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}
    (hD : IsDifferentialOperator m D) (h : IsFormalAdjoint g D D') :
    (sobolevExtension g k hD).range ≤ sobolevAnnihilator g k (LinearMap.ker D') := by
  rintro _ ⟨u, rfl⟩
  refine (mem_sobolevAnnihilator g).2 fun t ht => ?_
  show sobolevPairing g k t (sobolevExtension g k hD u) = 0
  rw [sobolevPairing_extension g hD h, show D' t = 0 from ht]
  exact congrFun (sobolevSections_ext g (A := fun u => sobolevPairing g (k + m) 0 u)
    (B := fun _ => 0) (by fun_prop) continuous_const fun s => by
      rw [sobolevPairing_toSobolevSections]; simp [sectionInner]) u

/-- The pairing is additive in the smooth section. -/
theorem sobolevPairing_add (k : ℕ) (t t' : contMDiffSections (𝓡 n) 𝕜 F V)
    (u : sobolevSections g 𝕜 F V k) :
    sobolevPairing g k (t + t') u = sobolevPairing g k t u + sobolevPairing g k t' u :=
  congrFun (sobolevSections_ext g (A := fun u => sobolevPairing g k (t + t') u)
    (B := fun u => sobolevPairing g k t u + sobolevPairing g k t' u) (by fun_prop) (by fun_prop)
    fun s => by
      simp only [sobolevPairing_toSobolevSections, sectionInner, Submodule.coe_add, Pi.add_apply,
        inner_add_left]
      exact integral_add (integrable_inner_section g t s) (integrable_inner_section g t' s)) u

/-- The pairing is conjugate homogeneous in the smooth section. -/
theorem sobolevPairing_smul (k : ℕ) (c : 𝕜) (t : contMDiffSections (𝓡 n) 𝕜 F V)
    (u : sobolevSections g 𝕜 F V k) :
    sobolevPairing g k (c • t) u = conj c * sobolevPairing g k t u :=
  congrFun (sobolevSections_ext g (A := fun u => sobolevPairing g k (c • t) u)
    (B := fun u => conj c * sobolevPairing g k t u) (by fun_prop) (by fun_prop) fun s => by
      simp only [sobolevPairing_toSobolevSections, sectionInner, Submodule.coe_smul, Pi.smul_apply,
        inner_smul_left]
      exact integral_const_mul _ _) u

/-- The pairing as a conjugate linear map in the smooth section. -/
def sobolevPairingₛₗ (k : ℕ) : contMDiffSections (𝓡 n) 𝕜 F V →ₛₗ[starRingEnd 𝕜]
    sobolevSections g 𝕜 F V k →ₗ[𝕜] 𝕜 where
  toFun t := (sobolevPairing g k t).toLinearMap
  map_add' t t' := LinearMap.ext (sobolevPairing_add g k t t')
  map_smul' c t := LinearMap.ext (sobolevPairing_smul g k c t)

omit [IsScalarTower ℝ 𝕜 F] in
/-- A conjugate linear family of forms, definite against vectors indexed by the same finite
dimensional space, cuts out a subspace of that codimension. -/
theorem finrank_quotient_iInf_ker {N X : Type*} [AddCommGroup N] [Module 𝕜 N]
    [FiniteDimensional 𝕜 N] [AddCommGroup X] [Module 𝕜 X]
    (B : N →ₛₗ[starRingEnd 𝕜] X →ₗ[𝕜] 𝕜) (j : N →ₗ[𝕜] X)
    (h : ∀ v, B v (j v) = 0 → v = 0) :
    FiniteDimensional 𝕜 (X ⧸ ⨅ v, LinearMap.ker (B v)) ∧
      Module.finrank 𝕜 (X ⧸ ⨅ v, LinearMap.ker (B v)) = Module.finrank 𝕜 N := by
  set b := Module.finBasis 𝕜 N
  set Φ : X →ₗ[𝕜] Fin (Module.finrank 𝕜 N) → 𝕜 := LinearMap.pi fun i => B (b i)
  have key : ∀ v u, B v u = ∑ i, conj (b.repr v i) * Φ u i := fun v u => by
    have e := congrArg (fun w => B w u) (b.sum_repr v)
    simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at e
    exact e.symm
  have hinj : Function.Injective (Φ ∘ₗ j) := (injective_iff_map_eq_zero _).2 fun v hv => h v (by
    rw [key]
    exact Finset.sum_eq_zero fun i _ => by rw [show Φ (j v) i = 0 from congrFun hv i, mul_zero])
  have hsurj : Function.Surjective Φ := fun c => by
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_fin_fun 𝕜).symm).1 hinj c
    exact ⟨_, rfl⟩
  have hker : (⨅ v, LinearMap.ker (B v)) = LinearMap.ker Φ := by
    ext u
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun hu => funext fun i => hu (b i), fun hu v => ?_⟩
    rw [key, hu]
    simp
  let q := (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hsurj)
  exact ⟨q.symm.finiteDimensional, q.finrank_eq.trans (Module.finrank_fin_fun 𝕜)⟩

/-- The annihilator of a finite dimensional space of smooth sections has that codimension. -/
theorem finrank_quotient_sobolevAnnihilator (k : ℕ)
    (N : Submodule 𝕜 (contMDiffSections (𝓡 n) 𝕜 F V)) [FiniteDimensional 𝕜 N] :
    FiniteDimensional 𝕜 (sobolevSections g 𝕜 F V k ⧸ sobolevAnnihilator g k N) ∧
      Module.finrank 𝕜 (sobolevSections g 𝕜 F V k ⧸ sobolevAnnihilator g k N) =
        Module.finrank 𝕜 N := by
  let B : N →ₛₗ[starRingEnd 𝕜] sobolevSections g 𝕜 F V k →ₗ[𝕜] 𝕜 :=
    { toFun := fun v => sobolevPairingₛₗ g k v.1
      map_add' := fun v w => map_add (sobolevPairingₛₗ g k) v.1 w.1
      map_smul' := fun c v => (sobolevPairingₛₗ g k).map_smulₛₗ c v.1 }
  let j : N →ₗ[𝕜] sobolevSections g 𝕜 F V k :=
    { toFun := fun v => toSobolevSections g k v.1
      map_add' := fun v w => map_add (toSobolevSections g k) v.1 w.1
      map_smul' := fun c v => map_smul (toSobolevSections g k) c v.1 }
  have hB : ∀ v u, B v u = sobolevPairing g k v.1 u := fun _ _ => rfl
  have e : sobolevAnnihilator g k N = ⨅ v, LinearMap.ker (B v) := by
    ext u
    rw [mem_sobolevAnnihilator, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, hB]
    exact ⟨fun h v => h v.1 v.2, fun h t ht => h ⟨t, ht⟩⟩
  have hdef : ∀ v, B v (j v) = 0 → v = 0 := fun v hv => Subtype.ext
    (eq_zero_of_sectionInner_self g v.1
      ((sobolevPairing_toSobolevSections g k v.1 v.1).symm.trans hv))
  obtain ⟨h1, h2⟩ :=
    @finrank_quotient_iInf_ker _ _ N (sobolevSections g 𝕜 F V k) _ _ _ _ _ B j hdef
  let q := Submodule.quotEquivOfEq _ _ e
  exact ⟨q.symm.finiteDimensional, q.finrank_eq.trans h2⟩

end Manifold
