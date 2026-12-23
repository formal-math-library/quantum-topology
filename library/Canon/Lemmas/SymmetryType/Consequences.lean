/-
Consequences of the existence of a Lorentzian real form.
-/
import Canon.Lemmas.SymmetryType.RealForm

/-!
# Consequences of a Lorentzian real form

Let `ρ : H → O(n)` be a homomorphism with a Lorentzian real form.  Then `H` is a Hausdorff
topological group with a faithful continuous representation on some `ℂ^N`, the homomorphism `ρ` is
continuous, its kernel is compact, and the image in the complex group of the kernel of `ρ` lies in
the Lorentz group.  For `n = 2` the Lorentz group contains elements over every boost.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SymmetryType

namespace LorentzianRealForm

variable {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
  (D : LorentzianRealForm ρ)

/-- The inclusion of `H` in the complex group is injective. -/
theorem incl_injective : Function.Injective D.incl :=
  D.isEmbedding_incl.injective

/-- The inclusion of `H` in the complex group is continuous. -/
theorem continuous_incl : Continuous D.incl :=
  D.isEmbedding_incl.continuous

include D in
/-- A group with a Lorentzian real form is a Hausdorff space. -/
theorem t2Space : T2Space H :=
  D.isEmbedding_incl.t2Space

include D in
/-- A group with a Lorentzian real form is a topological group. -/
theorem isTopologicalGroup : IsTopologicalGroup H :=
  D.isEmbedding_incl.isInducing.topologicalGroup D.incl

include D in
/-- A group with a Lorentzian real form has a faithful continuous complex representation of
finite dimension. -/
theorem exists_faithful :
    ∃ (N : ℕ) (f : H →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f :=
  ⟨D.N, D.complexGroup.toSubgroup.subtype.comp D.incl,
    continuous_subtype_val.comp D.continuous_incl,
    Subtype.val_injective.comp D.incl_injective⟩

/-- The homomorphism `ρ(ℂ)` is continuous. -/
theorem continuous_ρC : Continuous D.ρC := by
  obtain ⟨U, F, -, hF, hFG⟩ := D.isHolomorphic_ρC
  have h1 : Continuous fun g : D.complexGroup.toSubgroup =>
      ((g : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun g : D.complexGroup.toSubgroup =>
      F ((g : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) :=
    hF.continuousOn.comp_continuous h1 fun g => (hFG g).1
  have h3 : Continuous fun g : D.complexGroup.toSubgroup =>
      ((D.ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    refine h2.congr fun g => (hFG g).2
  have h4 : Continuous fun g : D.complexGroup.toSubgroup =>
      (((D.ρC g)⁻¹ : complexOrthogonalGroup n) : GL (Fin n) ℂ).1 := by
    have h5 : (fun g : D.complexGroup.toSubgroup =>
        (((D.ρC g)⁻¹ : complexOrthogonalGroup n) : GL (Fin n) ℂ).1) =
        fun g => ((D.ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
      funext g
      exact coe_inv_of_mem_complexOrthogonalGroup (D.ρC g).2
    rw [h5]
    exact h3.matrix_transpose
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h3, ?_⟩)
  exact h4

include D in
/-- A homomorphism `ρ` with a Lorentzian real form is continuous. -/
theorem continuous_ρ : Continuous ρ := by
  have h1 : Continuous fun h : H => ((D.ρC (D.incl h) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
    Units.continuous_val.comp (continuous_subtype_val.comp (D.continuous_ρC.comp D.continuous_incl))
  have h2 : Continuous fun h : H => (ρ h : Matrix (Fin n) (Fin n) ℝ) := by
    have h3 : (fun h : H => (ρ h : Matrix (Fin n) (Fin n) ℝ)) = fun h =>
        (((D.ρC (D.incl h) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).map Complex.re := by
      funext h
      rw [D.ρC_incl h]
      ext i j
      simp
    rw [h3]
    exact h1.matrix_map Complex.continuous_re
  exact continuous_induced_rng.2 h2

/-- The image in the complex group of an element of the kernel of `ρ` lies in the Lorentz
group. -/
theorem incl_mem_lorentzGroup {k : H} (hk : ρ k = 1) : D.incl k ∈ D.lorentzGroup :=
  ((D.ρC_eq_one_iff _).mpr ⟨k, hk, rfl⟩).1

/-- An element of the Lorentz group in the kernel of `ρ(ℂ)` comes from the kernel of `ρ`. -/
theorem exists_incl_eq_of_ρC_eq_one {g : D.complexGroup.toSubgroup} (hg : g ∈ D.lorentzGroup)
    (h : D.ρC g = 1) : ∃ k : H, ρ k = 1 ∧ D.incl k = g :=
  (D.ρC_eq_one_iff g).mp ⟨hg, h⟩

include D in
/-- The kernel of a homomorphism `ρ` with a Lorentzian real form is compact. -/
theorem isCompact_ker_ρ : IsCompact {k : H | ρ k = 1} := by
  have h : {k : H | ρ k = 1} = D.incl ⁻¹' {g | g ∈ D.lorentzGroup ∧ D.ρC g = 1} := by
    ext k
    constructor
    · intro hk
      exact (D.ρC_eq_one_iff _).mpr ⟨k, hk, rfl⟩
    · intro hk
      obtain ⟨k', hk', hkk'⟩ := (D.ρC_eq_one_iff _).mp hk
      rwa [← D.incl_injective hkk']
  rw [h]
  refine (D.isEmbedding_incl.isInducing.isCompact_preimage_iff ?_).mpr D.isCompact_ker
  intro g hg
  obtain ⟨k, -, hk⟩ := (D.ρC_eq_one_iff g).mp hg
  exact ⟨k, hk⟩

end LorentzianRealForm

/-! ### Boosts -/

/-- The boost `(a, b; b, a)` with `a = √(1 + b²)` is an orthochronous Lorentz matrix. -/
theorem boost_mem_orthochronousLorentz (b : ℝ) :
    !![√(1 + b ^ 2), b; b, √(1 + b ^ 2)] ∈ orthochronousLorentz 2 := by
  have ha : √(1 + b ^ 2) * √(1 + b ^ 2) = 1 + b ^ 2 := Real.mul_self_sqrt (by positivity)
  refine ⟨?_, fun i hi => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [ha]
  · obtain rfl : i = 0 := Fin.ext hi
    exact Real.sqrt_pos.mpr (by positivity)

/-- The boosts lie in the connected component of the identity of the orthochronous Lorentz
matrices of size `2`. -/
theorem boost_mem_connectedComponentIn (b : ℝ) :
    !![√(1 + b ^ 2), b; b, √(1 + b ^ 2)] ∈ connectedComponentIn (orthochronousLorentz 2) 1 := by
  have hγ : Continuous fun s : ℝ => (!![√(1 + s ^ 2), s; s, √(1 + s ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h0 : (!![√(1 + (0 : ℝ) ^ 2), 0; 0, √(1 + (0 : ℝ) ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsub : Set.range (fun s : ℝ => (!![√(1 + s ^ 2), s; s, √(1 + s ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ)) ⊆ orthochronousLorentz 2 := by
    rintro _ ⟨s, rfl⟩
    exact boost_mem_orthochronousLorentz s
  exact (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, h0⟩ hsub ⟨b, rfl⟩

/-- For `n = 2`, the Lorentz group of a Lorentzian real form has an element over every boost. -/
theorem LorentzianRealForm.exists_ρC_eq_wickRotate_boost {H : Type*} [Group H]
    [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin 2) ℝ} (D : LorentzianRealForm ρ) (b : ℝ) :
    ∃ g ∈ D.lorentzGroup, ((D.ρC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      wickRotate 2 !![√(1 + b ^ 2), b; b, √(1 + b ^ 2)] :=
  D.exists_mem_lorentzGroup _ (boost_mem_connectedComponentIn b)

end SymmetryType
