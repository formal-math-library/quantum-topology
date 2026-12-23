/-
The index of the Seiberg-Witten equations on the slice.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.HalfDeRham
import Canon.Lemmas.SeibergWitten.Four.Slice.Equation
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The index of the equations on the slice

The kernel of the symmetric operator of a connection `A` is, on the unknowns, the kernel of the
Dirac operator `D` times the harmonic one-forms and, on the equations, the cokernel of `D` times
the closed self-dual forms.  So the linearised equations have the index
`2 · index D + dim ℋ¹ - dim ℋ⁺`, the index of `D` taken over `ℂ`.

## Main definitions

* `Manifold.SpincStructureFour.equationSpinor`, `equationForm`, `equationFunction`: the three
  components of a section on the side of the equations.

## Main results

* `DeterminantConnection.finrank_ker_unknowns`: the kernel on the unknowns.
* `DeterminantConnection.finrank_ker_equations`: the kernel on the equations.
* `DeterminantConnection.index_sliceEquation`: the index.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : End ℝ V}
  {G : End ℝ V} {e : V}

/-- The image of the projection to the equations is the complement of the grading, orthogonal to
the removed vector. -/
theorem mem_range_one_sub_sub_iff (hGG : ∀ u, G (G u) = G u) (hG : LinearMap.IsSymmetric G)
    (hGe : G e = 0) (p : V) :
    p ∈ LinearMap.range (1 - G - lineProjection e) ↔ G p = 0 ∧ ⟪e, p⟫ = 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨p, by simp [h1, h2, lineProjection_apply]⟩⟩
  rintro ⟨u, rfl⟩
  simp only [LinearMap.sub_apply, Module.End.one_apply, lineProjection_apply, map_sub, map_smul,
    hGG, hGe, smul_zero, sub_zero, sub_self, true_and, inner_sub_right, real_inner_smul_right,
    ← hG e u, inner_zero_left]
  rcases eq_or_ne e 0 with h | h
  · simp [h]
  · field_simp [inner_self_ne_zero.2 h]
    ring

/-- The kernel part of a vector of the equations lies in the equations. -/
theorem fst_eq_zero_of_add_apply (hT : SolvableOperator T) (hGG : ∀ u, G (G u) = G u)
    (hG : LinearMap.IsSymmetric G) (hGT : ∀ u, G (T u) = T (u - G u)) (he : T e = 0)
    {k u : V} (hk : T k = 0) (hv : G (k + T u) = 0) (hev : ⟪e, k + T u⟫ = 0) :
    G k = 0 ∧ ⟪e, k⟫ = 0 := by
  have hTG : T (G k) = 0 := by
    have h := hGT k
    rw [hk, map_zero, map_sub, hk, zero_sub, eq_comm, neg_eq_zero] at h
    exact h
  refine ⟨inner_self_eq_zero.1 (?_ : ⟪G k, G k⟫ = 0), ?_⟩
  · rw [map_add, add_eq_zero_iff_eq_neg] at hv
    calc ⟪G k, G k⟫ = -⟪G k, G (T u)⟫ := by rw [← inner_neg_right, ← hv]
      _ = -⟪T (G k), u⟫ := by rw [← hG, hGG, ← hT.isSymmetric]
      _ = 0 := by rw [hTG, inner_zero_left, neg_zero]
  · rwa [inner_add_right, ← hT.isSymmetric, he, inner_zero_left, add_zero] at hev

end SpectralFlow.SolvableOperator

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The negative spinor of a section on the side of the equations. -/
def equationSpinor : S.sliceCharts.sections →ₗ[ℝ] S.minusSections where
  toFun p := ⟨fun x => (p.1 (Refined.toBase.symm x)).2.1,
    (S.mem_minusCharts_sections_iff _).1 (S.minusCharts.fstSection S.selfDualCharts
      (S.domainCharts.sndSection S.codomainCharts p)).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-form of a section on the side of the equations. -/
def equationForm :
    S.sliceCharts.sections →ₗ[ℝ] (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ where
  toFun p x := (p.1 (Refined.toBase.symm x)).2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The function of a section on the side of the equations. -/
def equationFunction : S.sliceCharts.sections →ₗ[ℝ] M → ℝ where
  toFun p x := (p.1 (Refined.toBase.symm x)).2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-form is smooth and self-dual and the function is smooth. -/
theorem equationForm_spec (p : S.sliceCharts.sections) :
    IsSmoothForm (𝓡 4) (S.equationForm p) ∧ IsSelfDual g o (S.equationForm p) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (S.equationFunction p) :=
  (S.mem_selfDualCharts_sections_iff (S.equationForm p) (S.equationFunction p)).1
    (S.minusCharts.sndSection S.selfDualCharts (S.domainCharts.sndSection S.codomainCharts p)).2

/-- A section is determined by its five components. -/
theorem slice_ext {p q : S.sliceCharts.sections} (hφ : S.sliceSpinor p = S.sliceSpinor q)
    (ha : S.sliceForm p = S.sliceForm q) (hχ : S.equationSpinor p = S.equationSpinor q)
    (hβ : S.equationForm p = S.equationForm q)
    (hf : S.equationFunction p = S.equationFunction q) : p = q :=
  Subtype.ext <| funext fun x => Prod.ext
    (Prod.ext (congrFun (congrArg Subtype.val hφ) x.base) (congrFun ha x.base))
    (Prod.ext (congrFun (congrArg Subtype.val hχ) x.base)
      (Prod.ext (congrFun hβ x.base) (congrFun hf x.base)))

/-- The grading keeps exactly the unknowns. -/
theorem fstGrading_eq_self_iff (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts p = p ↔
      S.equationSpinor p = 0 ∧ S.equationForm p = 0 ∧ S.equationFunction p = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => S.slice_ext rfl rfl h1.symm h2.symm h3.symm⟩
  rw [← h]
  exact ⟨rfl, rfl, rfl⟩

/-- The grading kills exactly the equations. -/
theorem fstGrading_eq_zero_iff (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts p = 0 ↔
      S.sliceSpinor p = 0 ∧ S.sliceForm p = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => S.slice_ext h1 h2 rfl rfl rfl⟩
  exact ⟨congrArg S.sliceSpinor h, congrArg S.sliceForm h⟩

variable [T2Space M] [CompactSpace M]

/-- The inner product of two sections in their parts on the side of the equations. -/
theorem sectionInner_equation (u p : S.sliceCharts.sections) :
    S.codomainCharts.sectionInner volume (S.domainCharts.sndSection S.codomainCharts u).1
        (S.domainCharts.sndSection S.codomainCharts p).1 =
      S.minusCharts.sectionInner volume (fun x : S.Cover => (S.equationSpinor u).1 x.base)
          (fun x : S.Cover => (S.equationSpinor p).1 x.base) +
        (2 * formInner g o (S.equationForm u) (S.equationForm p) +
          formInner g o (fun x => zeroFormOf (S.equationFunction u x))
            (fun x => zeroFormOf (S.equationFunction p x))) := by
  obtain ⟨hu, hus, huf⟩ := S.equationForm_spec u
  obtain ⟨hp2, hps, hpf⟩ := S.equationForm_spec p
  have hs : ∀ w : S.sliceCharts.sections,
      (S.minusCharts.sndSection S.selfDualCharts (S.domainCharts.sndSection S.codomainCharts w)).1 =
        fun x : S.Cover => (S.equationForm w x.base, S.equationFunction w x.base) :=
    fun w => funext fun x => rfl
  have hm : ∀ w : S.sliceCharts.sections,
      (S.minusCharts.fstSection S.selfDualCharts (S.domainCharts.sndSection S.codomainCharts w)).1 =
        fun x : S.Cover => (S.equationSpinor w).1 x.base :=
    fun w => funext fun x => rfl
  refine (S.minusCharts.sectionInner_prod S.selfDualCharts volume rfl _ _).trans ?_
  exact congrArg₂ (· + ·)
    (congrArg₂ (S.minusCharts.sectionInner volume) (hm u) (hm p))
    ((congrArg₂ (S.selfDualCharts.sectionInner volume) (hs u) (hs p)).trans
      (S.sectionInner_selfDualCharts hu hus hp2 hps huf hpf))

/-- The inner product with a section on the side of the equations. -/
theorem inner_eq_of_fstGrading_eq_zero (u : S.sliceCharts.sections) {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = 0) :
    ⟪u, p⟫ = S.minusCharts.sectionInner volume (fun x : S.Cover => (S.equationSpinor u).1 x.base)
        (fun x : S.Cover => (S.equationSpinor p).1 x.base) +
      (2 * formInner g o (S.equationForm u) (S.equationForm p) +
        formInner g o (fun x => zeroFormOf (S.equationFunction u x))
          (fun x => zeroFormOf (S.equationFunction p x))) := by
  let _ := S.domainCharts.normedAddCommGroup volume
  let _ := S.domainCharts.innerProductSpace volume
  have h0 : S.domainCharts.fstSection S.codomainCharts p = 0 :=
    congrArg (S.domainCharts.fstSection S.codomainCharts) hp
  have hzero : S.domainCharts.sectionInner volume (S.domainCharts.fstSection S.codomainCharts u).1
      (S.domainCharts.fstSection S.codomainCharts p).1 = 0 := by
    rw [h0]
    exact inner_zero_right (𝕜 := ℝ) (S.domainCharts.fstSection S.codomainCharts u)
  exact (S.domainCharts.sectionInner_prod S.codomainCharts volume rfl u p).trans
    ((congrArg₂ (· + ·) hzero (S.sectionInner_equation u p)).trans (zero_add _))

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- The equations of the operator at a section. -/
theorem equation_sliceOperator (p : S.sliceCharts.sections) :
    S.equationSpinor (A.sliceOperator p) = A.diracPlus (S.sliceSpinor p) ∧
      S.equationForm (A.sliceOperator p) = selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm p)) ∧
      S.equationFunction (A.sliceOperator p) = codifferentialOne g o (S.sliceForm p) :=
  ⟨rfl, rfl, rfl⟩

/-- A section of the unknowns is killed by the operator when its spinor is in the kernel of the
Dirac operator and its form is harmonic. -/
theorem sliceOperator_eq_zero_iff {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) :
    A.sliceOperator p = 0 ↔
      A.diracPlus (S.sliceSpinor p) = 0 ∧ S.sliceForm p ∈ harmonicForms g o 1 := by
  have ha := S.isSmoothForm_sliceForm p
  obtain ⟨e1, e2, e3⟩ := A.equation_sliceOperator p
  have hfst : S.domainCharts.fstGrading S.codomainCharts (A.sliceOperator p) = 0 := by
    rw [A.fstGrading_sliceOperator, hp, sub_self, map_zero]
  rw [← selfDualPart_extDeriv_eq_zero_and_codiff_eq_zero_iff ha]
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rw [h] at e1 e2 e3
    refine ⟨e1.symm.trans (map_zero _), e2.symm.trans (map_zero _), ?_⟩
    rw [← zeroFormOf_codifferentialOne, ← e3, map_zero]
    exact funext fun x => map_zero zeroFormOf
  · obtain ⟨f1, f2⟩ := (S.fstGrading_eq_zero_iff _).1 hfst
    refine S.slice_ext (f1.trans (map_zero _).symm) (f2.trans (map_zero _).symm)
      (e1.trans (h1.trans (map_zero _).symm)) (e2.trans (h2.trans (map_zero _).symm)) ?_
    rw [e3, map_zero]
    funext x
    show scalarPart (codiff g o 0 (S.sliceForm p) x) = 0
    rw [h3, Pi.zero_apply, map_zero]

/-- The kernel on the equations is orthogonal to the values of the operator. -/
theorem orthogonal_of_sliceOperator_eq_zero {p : S.sliceCharts.sections}
    (hT : A.sliceOperator p = 0) (hG : S.domainCharts.fstGrading S.codomainCharts p = 0)
    (φ : S.plusSections) {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) :
    S.minusCharts.sectionInner volume (fun x : S.Cover => (A.diracPlus φ).1 x.base)
        (fun x : S.Cover => (S.equationSpinor p).1 x.base) +
      (2 * formInner g o (selfDualPart g o (extDeriv (𝓡 4) a)) (S.equationForm p) +
        formInner g o (codiff g o 0 a) (fun x => zeroFormOf (S.equationFunction p x))) = 0 := by
  rw [← zeroFormOf_codifferentialOne (g := g) (o := o) a]
  exact (S.inner_eq_of_fstGrading_eq_zero (A.sliceOperator (S.slicePoint φ ha)) hG).symm.trans
    ((A.solvable_sliceOperator.isSymmetric (S.slicePoint φ ha) p).trans
      ((congrArg (⟪S.slicePoint φ ha, ·⟫) hT).trans (inner_zero_right _)))

/-- **The kernel on the equations**: the spinor is orthogonal to the image of the Dirac operator,
the two-form is closed and the function is constant. -/
theorem equation_of_sliceOperator_eq_zero [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hT : A.sliceOperator p = 0) (hG : S.domainCharts.fstGrading S.codomainCharts p = 0) :
    (∀ φ, S.minusCharts.sectionInner volume (fun x : S.Cover => (A.diracPlus φ).1 x.base)
        (fun x : S.Cover => (S.equationSpinor p).1 x.base) = 0) ∧
      S.equationForm p ∈ closedSelfDualForms g o ∧
      ∀ x y, S.equationFunction p x = S.equationFunction p y := by
  obtain ⟨hβ, hβs, hf⟩ := S.equationForm_spec p
  have hη : IsSmoothForm (𝓡 4) fun x : M => zeroFormOf (S.equationFunction p x) :=
    (isSmoothForm_constOfIsEmpty_iff _).2 hf
  have key := A.orthogonal_of_sliceOperator_eq_zero hT hG
  let _ := S.minusCharts.normedAddCommGroup volume
  let _ := S.minusCharts.innerProductSpace volume
  have hz : S.minusCharts.sectionInner volume (fun x : S.Cover => (A.diracPlus 0).1 x.base)
      (fun x : S.Cover => (S.equationSpinor p).1 x.base) = 0 := by
    rw [map_zero]
    exact inner_zero_left (𝕜 := ℝ)
      (⟨_, (S.mem_minusCharts_sections_iff _).2 (S.equationSpinor p).2⟩ :
        S.minusCharts.SmoothSection)
  have hd : extDeriv (𝓡 4) (fun x : M => zeroFormOf (S.equationFunction p x)) = 0 := by
    have h := key 0 hη.extDeriv
    rw [hz, extDeriv_extDeriv hη, map_zero, formInner_zero_left, mul_zero, zero_add, zero_add,
      formInner_comm hη.extDeriv.codiff hη, ← formInner_extDeriv_left hη hη.extDeriv] at h
    exact eq_zero_of_formInner_self hη.extDeriv h
  have hconst : ∀ x y, S.equationFunction p x = S.equationFunction p y := fun x y => by
    have h := eq_of_extDeriv_eq_zero hη hd x y
    simpa [zeroFormOf] using h
  have hcod : ∀ a, IsSmoothForm (𝓡 4) a →
      formInner g o (codiff g o 0 a) (fun x => zeroFormOf (S.equationFunction p x)) = 0 :=
    fun a ha => by
      rw [formInner_comm ha.codiff hη, ← formInner_extDeriv_left hη ha, hd, formInner_zero_left]
  refine ⟨fun φ => ?_, (forall_formInner_selfDualPart_extDeriv_eq_zero_iff hβ hβs).1 ?_, hconst⟩
  · have h0 : IsSmoothForm (𝓡 4) (0 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :=
      isSmoothForm_zero
    have h := key φ h0
    rw [hcod 0 h0, show extDeriv (𝓡 4) (0 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) = 0 by
      simpa using extDeriv_smul (I := 𝓡 4) (k := 1) (V := ℝ) 0
        (0 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ),
      map_zero, formInner_zero_left, mul_zero, add_zero, add_zero] at h
    exact h
  · intro a ha
    have h := key 0 ha
    rw [hz, hcod a ha, zero_add, add_zero,
      formInner_comm ha.extDeriv.selfDualPart hβ] at h
    linarith

/-- The kernel of the operator on the unknowns has finite dimension, that of the kernel of the
Dirac operator and the harmonic one-forms. -/
theorem finrank_ker_unknowns :
    Module.Finite ℂ (LinearMap.ker A.diracPlus) ∧
      finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (S.domainCharts.fstGrading S.codomainCharts)) =
        2 * finrank ℂ (LinearMap.ker A.diracPlus) + finrank ℝ (harmonicForms g o 1) := by
  set K := LinearMap.ker A.sliceOperator ⊓
    LinearMap.range (S.domainCharts.fstGrading S.codomainCharts)
  have hG : ∀ p ∈ K, S.domainCharts.fstGrading S.codomainCharts p = p := by
    rintro _ ⟨-, u, rfl⟩
    exact rfl
  have hK : ∀ p ∈ K,
      A.diracPlus (S.sliceSpinor p) = 0 ∧ S.sliceForm p ∈ harmonicForms g o 1 := fun p hp =>
    (A.sliceOperator_eq_zero_iff (hG p hp)).1 (LinearMap.mem_ker.1 hp.1)
  let f : K →ₗ[ℝ] (LinearMap.ker A.diracPlus) × harmonicForms g o 1 :=
    { toFun := fun p => (⟨S.sliceSpinor p.1, LinearMap.mem_ker.2 (hK p.1 p.2).1⟩,
        ⟨S.sliceForm p.1, (hK p.1 p.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun p hp => Subtype.ext ?_, fun ⟨φ, a⟩ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := (S.fstGrading_eq_self_iff _).1 (hG p.1 p.2)
      exact S.slice_ext ((congrArg (fun q => (q.1 : S.plusSections)) hp).trans (map_zero _).symm)
        ((congrArg (fun q => (q.2 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)) hp).trans
          (map_zero _).symm) (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)
        (h3.trans (map_zero _).symm)
    · have ha : IsSmoothForm (𝓡 4) a.1 := a.2.1
      have hq : S.domainCharts.fstGrading S.codomainCharts (S.slicePoint φ.1 ha) =
          S.slicePoint φ.1 ha := (S.fstGrading_eq_self_iff _).2 ⟨rfl, rfl, rfl⟩
      exact ⟨⟨_, LinearMap.mem_ker.2 ((A.sliceOperator_eq_zero_iff hq).2
        ⟨LinearMap.mem_ker.1 φ.2, a.2⟩), _, hq⟩, rfl⟩
  have : FiniteDimensional ℝ (LinearMap.ker A.sliceOperator) :=
    A.isDirac_sliceOperator.finiteDimensional_ker
  have : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le inf_le_left
  have := Module.Finite.of_surjective (LinearMap.fst ℝ _ _ ∘ₗ f)
    (by rw [LinearMap.coe_comp]; exact LinearMap.fst_surjective.comp hf.2)
  have : Module.Finite ℂ (LinearMap.ker A.diracPlus) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have := finiteDimensional_harmonicForms g o 1
  exact ⟨inferInstance, by
    rw [(LinearEquiv.ofBijective f hf).finrank_eq, finrank_prod, finrank_real_of_complex]⟩

/-- A section of the kernel on the equations with spinor in the image of the Dirac operator and
no two-form vanishes. -/
theorem eq_zero_of_mem_range [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hT : A.sliceOperator p = 0) (hG : S.domainCharts.fstGrading S.codomainCharts p = 0)
    (he : ⟪S.constSection, p⟫ = 0) (hχ : S.equationSpinor p ∈ LinearMap.range A.diracPlus)
    (hβ : S.equationForm p = 0) : p = 0 := by
  obtain ⟨hperp, -, hconst⟩ := A.equation_of_sliceOperator_eq_zero hT hG
  obtain ⟨φ, hφ⟩ := hχ
  let _ := S.minusCharts.normedAddCommGroup volume
  let _ := S.minusCharts.innerProductSpace volume
  have hχ0 : S.equationSpinor p = 0 := by
    have h := hperp φ
    rw [hφ] at h
    have h0 := S.minusCharts.eq_zero_of_sectionInner_self volume
      ⟨_, (S.mem_minusCharts_sections_iff _).2 (S.equationSpinor p).2⟩ h
    exact Subtype.ext (funext fun x => congrFun (congrArg Subtype.val h0) (Refined.toBase.symm x))
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Subtype.ext (funext fun x => isEmptyElim (x.base : M))
  have hpe : p = S.equationFunction p x₀ • S.constSection := by
    obtain ⟨h1, h2⟩ := (S.fstGrading_eq_zero_iff p).1 hG
    obtain ⟨g1, g2⟩ := (S.fstGrading_eq_zero_iff _).1 S.fstGrading_constSection
    refine S.slice_ext ?_ ?_ ?_ ?_ (funext fun x => ?_)
    · rw [map_smul, g1, smul_zero, h1]
    · rw [map_smul, g2, smul_zero, h2]
    · rw [map_smul, hχ0, show S.equationSpinor S.constSection = 0 from rfl, smul_zero]
    · rw [map_smul, hβ, show S.equationForm S.constSection = 0 from rfl, smul_zero]
    · rw [map_smul, Pi.smul_apply, show S.equationFunction S.constSection x = 1 from rfl,
        smul_eq_mul, mul_one]
      exact hconst x x₀
  refine inner_self_eq_zero.1 (?_ : ⟪p, p⟫ = 0)
  nth_rewrite 1 [hpe]
  rw [real_inner_smul_left, he, mul_zero]

/-- Every negative spinor and closed self-dual form come, modulo the image of the Dirac operator,
from the kernel on the equations. -/
theorem exists_ker_equations [PreconnectedSpace M] (χ : S.minusSections)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : β ∈ closedSelfDualForms g o) :
    ∃ p, A.sliceOperator p = 0 ∧ S.domainCharts.fstGrading S.codomainCharts p = 0 ∧
      ⟪S.constSection, p⟫ = 0 ∧ χ - S.equationSpinor p ∈ LinearMap.range A.diracPlus ∧
      S.equationForm p = β := by
  obtain ⟨hβ1, hβs, -⟩ := (mem_closedSelfDualForms_iff g o).1 hβ
  obtain ⟨k, hk, u, hku⟩ :=
    A.isDirac_sliceOperator.exists_mem_ker_add_apply (S.sliceValue χ hβ1 hβs)
  rw [LinearMap.mem_ker] at hk
  obtain ⟨hG, he⟩ := A.solvable_sliceOperator.fst_eq_zero_of_add_apply (k := k) (u := u)
    (fun _ => rfl) (S.domainCharts.isSymmetric_fstGrading S.codomainCharts volume rfl)
    A.fstGrading_sliceOperator A.sliceOperator_constSection hk
    ((congrArg _ hku.symm).trans (S.fstGrading_sliceValue χ hβ1 hβs))
    ((congrArg (⟪S.constSection, ·⟫) hku.symm).trans
      (S.inner_constSection_sliceValue χ hβ1 hβs))
  obtain ⟨-, hk2, -⟩ := A.equation_of_sliceOperator_eq_zero hk hG
  obtain ⟨e1, e2, -⟩ := A.equation_sliceOperator u
  have ha : IsSmoothForm (𝓡 4) (S.sliceForm u) := S.isSmoothForm_sliceForm u
  have h1 : χ = S.equationSpinor k + A.diracPlus (S.sliceSpinor u) :=
    (congrArg S.equationSpinor hku).trans ((map_add _ k _).trans (congrArg _ e1))
  have h2 : β = S.equationForm k + selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm u)) :=
    (congrArg S.equationForm hku).trans ((map_add _ k _).trans (congrArg _ e2))
  have hd : selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm u)) = 0 := by
    have hm : selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm u)) ∈ closedSelfDualForms g o := by
      rw [eq_sub_of_add_eq' h2.symm]
      exact sub_mem hβ hk2
    exact eq_zero_of_formInner_self ha.extDeriv.selfDualPart
      ((forall_formInner_selfDualPart_extDeriv_eq_zero_iff ha.extDeriv.selfDualPart
        (isSelfDual_selfDualPart _)).2 hm _ ha)
  refine ⟨k, hk, hG, he, ⟨S.sliceSpinor u, ?_⟩, ?_⟩
  · rw [h1, add_sub_cancel_left]
  · rw [h2, hd, add_zero]

/-- The kernel on the equations is the cokernel of the Dirac operator times the closed self-dual
forms. -/
theorem nonempty_kerEquationsEquiv [PreconnectedSpace M] :
    Nonempty (↥(LinearMap.ker A.sliceOperator ⊓
        LinearMap.range (1 - S.domainCharts.fstGrading S.codomainCharts -
          SpectralFlow.SolvableOperator.lineProjection S.constSection)) ≃ₗ[ℝ]
      (S.minusSections ⧸ LinearMap.range A.diracPlus) × closedSelfDualForms g o) := by
  set K := LinearMap.ker A.sliceOperator ⊓
    LinearMap.range (1 - S.domainCharts.fstGrading S.codomainCharts -
      SpectralFlow.SolvableOperator.lineProjection S.constSection)
  have hmem : ∀ p, p ∈ K ↔ A.sliceOperator p = 0 ∧
      S.domainCharts.fstGrading S.codomainCharts p = 0 ∧ ⟪S.constSection, p⟫ = 0 := fun p =>
    and_congr LinearMap.mem_ker (SpectralFlow.SolvableOperator.mem_range_one_sub_sub_iff
      (fun _ => rfl) (S.domainCharts.isSymmetric_fstGrading S.codomainCharts volume rfl)
      S.fstGrading_constSection p)
  let f : K →ₗ[ℝ] (S.minusSections ⧸ LinearMap.range A.diracPlus) × closedSelfDualForms g o :=
    { toFun := fun p => (Submodule.Quotient.mk (S.equationSpinor p.1), ⟨S.equationForm p.1,
        (A.equation_of_sliceOperator_eq_zero ((hmem p.1).1 p.2).1 ((hmem p.1).1 p.2).2.1).2.1⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun p hp => Subtype.ext ?_, fun ⟨c, β⟩ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := (hmem p.1).1 p.2
      exact A.eq_zero_of_mem_range h1 h2 h3
        ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hp))
        (congrArg (fun q => (q.2 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)) hp)
    · obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨p, h1, h2, h3, h4, h5⟩ := A.exists_ker_equations χ β.2
      exact ⟨⟨p, (hmem p).2 ⟨h1, h2, h3⟩⟩,
        Prod.ext ((Submodule.Quotient.eq _).2 (neg_sub χ _ ▸ neg_mem h4)) (Subtype.ext h5)⟩
  exact ⟨LinearEquiv.ofBijective f hf⟩

/-- The kernel of the operator on the equations has finite dimension, that of the cokernel of the
Dirac operator and the closed self-dual forms. -/
theorem finrank_ker_equations [PreconnectedSpace M] :
    Module.Finite ℂ (S.minusSections ⧸ LinearMap.range A.diracPlus) ∧
      finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (1 - S.domainCharts.fstGrading S.codomainCharts -
            SpectralFlow.SolvableOperator.lineProjection S.constSection)) =
        2 * finrank ℂ (S.minusSections ⧸ LinearMap.range A.diracPlus) +
          finrank ℝ (closedSelfDualForms g o) := by
  obtain ⟨e⟩ := A.nonempty_kerEquationsEquiv
  have : FiniteDimensional ℝ (LinearMap.ker A.sliceOperator) :=
    A.isDirac_sliceOperator.finiteDimensional_ker
  have : FiniteDimensional ℝ ↥(LinearMap.ker A.sliceOperator ⊓
      LinearMap.range (1 - S.domainCharts.fstGrading S.codomainCharts -
        SpectralFlow.SolvableOperator.lineProjection S.constSection)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have := Module.Finite.equiv e
  have := Module.Finite.of_surjective
    (LinearMap.fst ℝ (S.minusSections ⧸ LinearMap.range A.diracPlus) (closedSelfDualForms g o))
    LinearMap.fst_surjective
  have := Module.Finite.of_surjective
    (LinearMap.snd ℝ (S.minusSections ⧸ LinearMap.range A.diracPlus) (closedSelfDualForms g o))
    LinearMap.snd_surjective
  have : Module.Finite ℂ (S.minusSections ⧸ LinearMap.range A.diracPlus) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  exact ⟨inferInstance, by rw [e.finrank_eq, finrank_prod, finrank_real_of_complex]⟩

/-- **The index of the linearised equations**: `2 · index D + dim ℋ¹ - dim ℋ⁺`. -/
theorem index_sliceEquation [PreconnectedSpace M]
    {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hξ : IsSmoothForm (𝓡 4) ξ)
    (hsd : IsSelfDual g o ξ) :
    (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓ LinearMap.range (A.sliceEquation hξ hsd).P) : ℤ) -
        finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓ LinearMap.range (A.sliceEquation hξ hsd).Q) =
      2 * A.diracPlus.index + finrank ℝ (harmonicForms g o 1) -
        finrank ℝ (closedSelfDualForms g o) := by
  show (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
        LinearMap.range (S.domainCharts.fstGrading S.codomainCharts)) : ℤ) -
      finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
        LinearMap.range (1 - S.domainCharts.fstGrading S.codomainCharts -
          SpectralFlow.SolvableOperator.lineProjection S.constSection)) = _
  refine (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) A.finrank_ker_unknowns.2
    A.finrank_ker_equations.2).trans ?_
  simp only [LinearMap.index_eq_finrank_sub]
  push_cast
  ring

end DeterminantConnection

end Manifold.SpincStructureFour

end
