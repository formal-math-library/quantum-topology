/-
The Hodge decomposition of forms on a closed oriented Riemannian manifold.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner
import Canon.Manifold.DeRham

/-!
# The Hodge decomposition

On a closed oriented Riemannian manifold every smooth form is the sum of a harmonic form, an
exact form and a form in the range of the codifferential, the three spaces are orthogonal, the
harmonic forms of each degree have finite dimension and each de Rham class contains exactly one.

## Main definitions

* `Manifold.harmonicForms g o k`: the smooth forms killed by `d` and `d⋆`.

## Main results

* `Manifold.exists_hodge_decomposition`: every form decomposes.
* `Manifold.hodge_decomposition_eq_zero`: the decomposition is unique.
* `Manifold.exists_harmonic_add_exact`: a closed form is harmonic plus exact.
* `Manifold.finiteDimensional_harmonicForms`: finiteness.
* `Manifold.harmonicFormsEquivDeRham`: harmonic forms are de Rham cohomology.
* `Manifold.mem_harmonicForms_of_hodgeStar_eq`: closed self-dual forms are harmonic.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- The harmonic forms of degree `k`: the smooth forms killed by `d` and `d⋆`. -/
def harmonicForms (k : ℕ) : Submodule ℝ ((x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {η | IsSmoothForm (𝓡 n) η ∧ extDeriv (𝓡 n) η = 0 ∧
    extDeriv (𝓡 n) (hodgeStar g o (n - k) η) = 0}
  add_mem' := fun {η ζ} hη hζ => ⟨hη.1.add hζ.1,
    by rw [extDeriv_add hη.1 hζ.1, hη.2.1, hζ.2.1, add_zero],
    by rw [map_add, extDeriv_add (hη.1.hodgeStar _) (hζ.1.hodgeStar _), hη.2.2, hζ.2.2, add_zero]⟩
  zero_mem' := ⟨isSmoothForm_zero,
    by simpa using extDeriv_smul (I := 𝓡 n) (k := k) (V := ℝ) 0
              (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ),
    by simpa using extDeriv_smul (I := 𝓡 n) (k := n - k) (V := ℝ) 0
              (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (n - k)]→L[ℝ] ℝ)⟩
  smul_mem' := fun r η hη => ⟨hη.1.const_smul r, by rw [extDeriv_smul, hη.2.1, smul_zero],
    by rw [map_smul, extDeriv_smul, hη.2.2, smul_zero]⟩

variable {g o}

/-- A harmonic form has no codifferential. -/
theorem codiff_eq_zero_of_mem_harmonicForms {j : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ}
    (h : η ∈ harmonicForms g o (j + 1)) : codiff g o j η = 0 := by
  rw [codiff, h.2.2, map_zero, smul_zero]

/-- A form without codifferential is killed by `d⋆`. -/
theorem extDeriv_hodgeStar_eq_zero {j : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ}
    (h : codiff g o j η = 0) : extDeriv (𝓡 n) (hodgeStar g o (n - (j + 1)) η) = 0 := by
  by_cases hj : j + 1 ≤ n
  · have h1 : hodgeStar g o j (extDeriv (𝓡 n) (hodgeStar g o (n - (j + 1)) η)) = 0 :=
      (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
    have h2 := hodgeStar_hodgeStar (g := g) (o := o) (k := n - (j + 1) + 1) (l := j) (by omega)
      (extDeriv (𝓡 n) (hodgeStar g o (n - (j + 1)) η))
    rw [h1, map_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · rw [hodgeStar_eq_zero_of_ne (by omega) η]
    simpa using extDeriv_smul (I := 𝓡 n) (k := n - (j + 1)) (V := ℝ) 0
              (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (n - (j + 1))]→L[ℝ] ℝ)

/-- A closed form equal to its star, in dimension twice its degree, is harmonic. -/
theorem mem_harmonicForms_of_hodgeStar_eq {k : ℕ} (hn : k + k = n)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hd : extDeriv (𝓡 n) η = 0) (hs : hodgeStar g o k η = η) : η ∈ harmonicForms g o k := by
  refine ⟨hη, hd, ?_⟩
  rw [show n - k = k by omega, hs, hd]

variable [T2Space M] [CompactSpace M]

/-- Harmonic forms are orthogonal to exact forms. -/
theorem formInner_harmonic_extDeriv {j : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ}
    (h : η ∈ harmonicForms g o (j + 1))
    {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) :
    formInner g o η (extDeriv (𝓡 n) α) = 0 := by
  rw [formInner_comm h.1 hα.extDeriv, formInner_extDeriv_left hα h.1,
    codiff_eq_zero_of_mem_harmonicForms h, formInner_comm hα isSmoothForm_zero,
    formInner_zero_left]

/-- Harmonic forms are orthogonal to the range of the codifferential. -/
theorem formInner_harmonic_codiff {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (h : η ∈ harmonicForms g o k)
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β) :
    formInner g o η (codiff g o k β) = 0 := by
  rw [← formInner_extDeriv_left h.1 hβ, h.2.1, formInner_zero_left]

/-- Exact forms are orthogonal to the range of the codifferential. -/
theorem formInner_extDeriv_codiff {j : ℕ} {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1 + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hβ : IsSmoothForm (𝓡 n) β) :
    formInner g o (extDeriv (𝓡 n) α) (codiff g o (j + 1) β) = 0 := by
  rw [← formInner_extDeriv_left hα.extDeriv hβ, extDeriv_extDeriv hα, formInner_zero_left]

omit [NeZero n] [T2Space M] [CompactSpace M] in
/-- A smooth exact form has a smooth form as primitive and is closed. -/
theorem isSmoothForm_of_mem_exactForms : ∀ {k : ℕ}
    {e : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}, e ∈ exactForms (𝓡 n) M k →
      IsSmoothForm (𝓡 n) e ∧ extDeriv (𝓡 n) e = 0
  | 0, e, he => by
    obtain rfl : e = 0 := he
    have h0 := extDeriv_smul (I := 𝓡 n) (k := 0) (V := ℝ) 0
      (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ)
    exact ⟨isSmoothForm_zero, by simpa using h0⟩
  | j + 1, e, he => by
    obtain ⟨⟨α, hα⟩, rfl⟩ := he
    exact ⟨hα.extDeriv, extDeriv_extDeriv hα⟩

/-- Harmonic forms are orthogonal to exact forms of their degree. -/
theorem formInner_harmonic_exact : ∀ {k : ℕ}
    {η e : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}, η ∈ harmonicForms g o k →
      e ∈ exactForms (𝓡 n) M k → formInner g o η e = 0
  | 0, η, e, hη, he => by
    obtain rfl : e = 0 := he
    rw [formInner_comm hη.1 isSmoothForm_zero, formInner_zero_left]
  | j + 1, η, e, hη, he => by
    obtain ⟨⟨α, hα⟩, rfl⟩ := he
    exact formInner_harmonic_extDeriv hη hα

/-- The components of a family killed by `d + δ` are harmonic. -/
theorem mem_harmonicForms_of_totalOperator_eq_zero {s : (formCharts g o).sections}
    (h : totalOperator g o s = 0) (k : ℕ) : (fun x => s.1 x k) ∈ harmonicForms g o k := by
  have hs := (mem_sections_formCharts_iff g o _).1 s.2
  have heq : ∀ j, extDeriv (𝓡 n) (fun x => s.1 x j) +
      codiff g o (j + 1) (fun x => s.1 x (j + 1 + 1)) = 0 := fun j =>
    funext fun x => congrFun (congrFun (congrArg Subtype.val h) x) (j + 1)
  have hd : ∀ j, extDeriv (𝓡 n) (fun x => s.1 x j) = 0 := fun j => by
    refine eq_zero_of_formInner_self (g := g) (o := o) (hs j).extDeriv ?_
    have h1 := formInner_add_right (g := g) (o := o) (hs j).extDeriv (hs j).extDeriv
      ((hs (j + 1 + 1)).codiff (g := g) (o := o))
    rw [heq j, formInner_extDeriv_codiff (hs j) (hs _), add_zero,
      formInner_comm (hs j).extDeriv isSmoothForm_zero, formInner_zero_left] at h1
    exact h1.symm
  refine ⟨hs k, hd k, ?_⟩
  match k with
  | 0 => exact eq_zero_of_lt (by omega) _
  | j + 1 =>
    refine extDeriv_hodgeStar_eq_zero (funext fun x => ?_)
    have hx := congrFun (congrFun (congrArg Subtype.val h) x) j
    change totalD s.1 x j + codiff g o j (fun y => s.1 y (j + 1)) x = 0 at hx
    match j with
    | 0 => rwa [totalD, zero_add] at hx
    | i + 1 => rwa [totalD, congrFun (hd i) x, Pi.zero_apply, zero_add] at hx

omit [T2Space M] [CompactSpace M] in
/-- The section of a harmonic form is killed by `d + δ`. -/
theorem totalOperator_formSection : ∀ {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (h : η ∈ harmonicForms g o k),
      totalOperator g o (formSection g o η h.1) = 0
  | 0, η, h => Subtype.ext <| by
    show totalD (formSingle 0 η) + totalCodiff g o (formSingle 0 η) = 0
    rw [totalD_formSingle, totalCodiff_formSingle_zero, h.2.1, add_zero]
    exact funext fun x => Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) 1
  | j + 1, η, h => Subtype.ext <| by
    show totalD (formSingle (j + 1) η) + totalCodiff g o (formSingle (j + 1) η) = 0
    rw [totalD_formSingle, totalCodiff_formSingle_succ, h.2.1,
      codiff_eq_zero_of_mem_harmonicForms h]
    exact funext fun x => (congrArg₂ (· + ·)
      (Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (j + 1 + 1))
      (Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) j)).trans (add_zero _)

variable (g o) in
/-- **The Hodge decomposition.** Every smooth form is a harmonic form plus an exact form plus
the codifferential of a smooth form. -/
theorem exists_hodge_decomposition {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    ∃ h ∈ harmonicForms g o k, ∃ e ∈ exactForms (𝓡 n) M k,
      ∃ β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 n) β ∧ η = h + e + codiff g o k β := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have hD := isDirac_totalOperator g o
  obtain ⟨p, hp, u, hpq⟩ := hD.exists_mem_ker_add_apply (formSection g o η hη)
  have hu := (mem_sections_formCharts_iff g o _).1 u.2
  refine ⟨_, mem_harmonicForms_of_totalOperator_eq_zero (LinearMap.mem_ker.1 hp) k,
    fun x => totalD u.1 x k, ?_, fun x => u.1 x (k + 1), hu (k + 1), funext fun x => ?_⟩
  · match k with
    | 0 => exact rfl
    | j + 1 => exact ⟨⟨fun x => u.1 x j, hu j⟩, rfl⟩
  · have hx := congrFun (congrFun (congrArg Subtype.val hpq) x) k
    change formSingle k η x k = p.1 x k + (totalD u.1 x k + totalCodiff g o u.1 x k) at hx
    rw [congrFun (formSingle_same k η) x, ← add_assoc] at hx
    exact hx

/-- **The Hodge decomposition is unique.** -/
theorem hodge_decomposition_eq_zero {k : ℕ}
    {h e : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hh : h ∈ harmonicForms g o k)
    (he : e ∈ exactForms (𝓡 n) M k)
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    (hsum : h + e + codiff g o k β = 0) : h = 0 ∧ e = 0 ∧ codiff g o k β = 0 := by
  have hes := (isSmoothForm_of_mem_exactForms he).1
  have h0 : h = 0 := by
    refine eq_zero_of_formInner_self (g := g) (o := o) hh.1 ?_
    have h1 := formInner_add_right (g := g) (o := o) hh.1 (hh.1.add hes)
      (hβ.codiff (g := g) (o := o))
    rw [hsum, formInner_add_right hh.1 hh.1 hes, formInner_harmonic_exact hh he,
      formInner_harmonic_codiff hh hβ, formInner_comm hh.1 isSmoothForm_zero,
      formInner_zero_left, add_zero, add_zero] at h1
    exact h1.symm
  subst h0
  rw [zero_add] at hsum
  have hc : codiff g o k β = 0 := by
    refine eq_zero_of_formInner_self (g := g) (o := o) hβ.codiff ?_
    have hec : e = -codiff g o k β := eq_neg_of_add_eq_zero_left hsum
    have hdc : extDeriv (𝓡 n) (codiff g o k β) = 0 := by
      have h1 := (isSmoothForm_of_mem_exactForms he).2
      rw [hec, ← neg_one_smul ℝ (codiff g o k β), extDeriv_smul, neg_one_smul, neg_eq_zero] at h1
      exact h1
    rw [← formInner_extDeriv_left hβ.codiff hβ, hdc, formInner_zero_left]
  rw [hc, add_zero] at hsum
  exact ⟨rfl, hsum, hc⟩

variable (g o) in
/-- A closed form is the sum of a harmonic form and an exact form. -/
theorem exists_harmonic_add_exact {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hd : extDeriv (𝓡 n) η = 0) :
    ∃ h ∈ harmonicForms g o k, ∃ e ∈ exactForms (𝓡 n) M k, η = h + e := by
  obtain ⟨h, hh, e, he, β, hβ, rfl⟩ := exists_hodge_decomposition g o hη
  obtain ⟨hes, hde⟩ := isSmoothForm_of_mem_exactForms he
  refine ⟨h, hh, e, he, ?_⟩
  have hc : codiff g o k β = 0 := by
    rw [extDeriv_add (hh.1.add hes) hβ.codiff, extDeriv_add hh.1 hes, hh.2.1, hde, add_zero,
      zero_add] at hd
    refine eq_zero_of_formInner_self (g := g) (o := o) hβ.codiff ?_
    rw [← formInner_extDeriv_left hβ.codiff hβ, hd, formInner_zero_left]
  rw [hc, add_zero]

/-- A harmonic form that is exact vanishes. -/
theorem eq_zero_of_mem_harmonicForms_of_mem_exactForms {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ harmonicForms g o k)
    (he : η ∈ exactForms (𝓡 n) M k) : η = 0 :=
  eq_zero_of_formInner_self hη.1 (formInner_harmonic_exact hη he)

variable (g o) in
/-- **The harmonic forms of each degree have finite dimension.** -/
theorem finiteDimensional_harmonicForms (k : ℕ) :
    FiniteDimensional ℝ (harmonicForms g o k) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have := (isDirac_totalOperator g o).finiteDimensional_ker
  let f : harmonicForms g o k →ₗ[ℝ] LinearMap.ker (totalOperator g o) :=
    { toFun := fun η => ⟨formSection g o η.1 η.2.1, totalOperator_formSection η.2⟩
      map_add' := fun η ζ => Subtype.ext <| Subtype.ext <| funext fun x => Pi.single_add
        (f := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k (η.1 x) (ζ.1 x)
      map_smul' := fun r η => Subtype.ext <| Subtype.ext <| funext fun x => Pi.single_smul
        (f := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k r (η.1 x) }
  refine FiniteDimensional.of_injective f fun η ζ hf => Subtype.ext ?_
  rw [← formSingle_same k η.1, ← formSingle_same k ζ.1]
  exact funext fun x => congrFun (congrFun (congrArg (fun v => v.1.1) hf) x) k

variable (g o) in
/-- A harmonic form as a closed form. -/
def harmonicToClosed (k : ℕ) :
    harmonicForms g o k →ₗ[ℝ] LinearMap.ker (extDerivLinear (𝓡 n) M k) :=
  LinearMap.codRestrict _
    (LinearMap.codRestrict (smoothForms (𝓡 n) M k) (harmonicForms g o k).subtype fun η => η.2.1)
    fun η => η.2.2.1

variable (g o) in
/-- The de Rham class of a harmonic form. -/
def harmonicClass (k : ℕ) : harmonicForms g o k →ₗ[ℝ] deRhamCohomology (𝓡 n) M k :=
  Submodule.mkQ _ ∘ₗ harmonicToClosed g o k

/-- Every de Rham class has exactly one harmonic form. -/
theorem bijective_harmonicClass (k : ℕ) : Function.Bijective (harmonicClass g o k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η h => Subtype.ext ?_, fun c => ?_⟩
  · have h' := (Submodule.Quotient.mk_eq_zero _ (x := harmonicToClosed g o k η)).1 h
    exact eq_zero_of_mem_harmonicForms_of_mem_exactForms η.2 h'
  · obtain ⟨⟨⟨η, hη⟩, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨h, hh, e, he, rfl⟩ := exists_harmonic_add_exact g o hη (LinearMap.mem_ker.1 hd)
    refine ⟨⟨h, hh⟩, (Submodule.Quotient.eq _).2 ?_⟩
    show h - (h + e) ∈ exactForms (𝓡 n) M k
    rw [sub_add_cancel_left]
    exact neg_mem he

variable (g o) in
/-- **Harmonic forms are de Rham cohomology.** -/
def harmonicFormsEquivDeRham (k : ℕ) : harmonicForms g o k ≃ₗ[ℝ] deRhamCohomology (𝓡 n) M k :=
  LinearEquiv.ofBijective (harmonicClass g o k) (bijective_harmonicClass k)

include g o in
/-- The de Rham cohomology of a closed oriented manifold with a metric has finite dimension. -/
theorem finiteDimensional_deRhamCohomology_of_closed (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology (𝓡 n) M k) :=
  have := finiteDimensional_harmonicForms g o k
  (harmonicFormsEquivDeRham g o k).finiteDimensional

end Manifold

end
