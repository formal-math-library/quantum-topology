import Canon.Lemmas.Published5.SchwartzAction.ModularDouble
import Canon.Lemmas.Published5.SchwartzAction.Functions

/-!
# The modular double on the entire vectors

The functions on the quantum moduli space of a surface act on the entire vectors of a representation
of a triangulation in two commuting ways, with the parameters `ħ` and `1 / ħ`.

## Main definitions

* `Published5.SchwartzAction.IsDoubleAction`: the two actions.

## Main results

* `Published5.SchwartzAction.exists_isDoubleAction`: existence.
* `Published5.SchwartzAction.IsDoubleAction.inner_eq`: the operators of flips carry the actions to
  each other, as forms.
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial Real TensorProduct

noncomputable section

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operators `a c` on the entire vectors are the action of the functions on the quantum moduli
space of a surface by Laurent polynomials, with the parameter `ħ` and with `1 / ħ`. -/
structure IsDoubleAction (ħ : ℝ) (T : NondegenerateTriangulation G p cusp ι)
    (W : (ι → ℝ) → H →L[ℂ] H)
    (a : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (entireVectors W)) : Prop where
  /-- The first factor has the parameter `ħ`. -/
  apply_left (A : QuantumFunctions G p cusp ι) (x : entireVectors W) :
    (a (A ⊗ₜ 1) x : H) = torusValue (phaseHom ħ) (extendedOrbit W x) (inverseChart T A)
  /-- The second factor has the parameter `1 / ħ`. -/
  apply_right (A : QuantumFunctions G p cusp ι) (x : entireVectors W) :
    (a (1 ⊗ₜ A) x : H) = torusValue (phaseHom (ħ⁻¹ : ℝ))
      (fun v => extendedOrbit W x fun i => (ħ⁻¹ : ℝ) * v i) (inverseChart T A)

/-- The modular double acts on the entire vectors. -/
theorem exists_isDoubleAction [CompleteSpace H] {ħ : ℝ} (hħ : ħ ≠ 0) {lam : C → ℝ}
    {T : NondegenerateTriangulation G p cusp ι} {W : (ι → ℝ) → H →L[ℂ] H}
    (hW : T.1.IsHeisenbergRepresentation ħ lam W) : ∃ a, IsDoubleAction ħ T W a := by
  have hM : ∀ m n : ι → ℤ, complexForm (fun e f => π * ħ * T.1.adjacency e f) (fun i => m i)
      (fun i => n i) = π * ħ * T.1.edgeForm m n := fun m n => by
    show ∑ e, ∑ f, _ = π * ħ * ((∑ e, ∑ f, T.1.adjacency e f * (m e * n f) : ℤ) : ℂ)
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hW' : ∀ u v, W u * W v =
      cexp ((-∑ e, ∑ f, u e * v f * (π * ħ * T.1.adjacency e f) : ℝ) * I) • W (u + v) :=
    fun u v => by
    rw [hW.map_mul]
    congr 4
    simp only [Finset.mul_sum, neg_inj]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  obtain ⟨θ, hθ⟩ := exists_torusAction (s := 1) hM hW' hW.map_zero (χ := phaseHom ħ)
    ((phaseHom_formalParameter ħ).trans (by simp))
  obtain ⟨θ', hθ'⟩ := exists_torusAction (s := ħ⁻¹) hM hW' hW.map_zero (χ := phaseHom (ħ⁻¹ : ℝ))
    ((phaseHom_formalParameter _).trans (by field_simp))
  replace hθ : ∀ A x, (θ A x : H) = torusValue (phaseHom ħ) (fun v => extendedOrbit W x v) A := by
    simpa using hθ
  have hc := commute_torusAction hħ (fun a b => T.1.edgeForm_antisymm b a) hM hW' hθ hθ'
  have hc' : ∀ A B, Commute ((θ.comp (inverseChart T)).toIntAlgHom A)
    ((θ'.comp (inverseChart T)).toIntAlgHom B) := fun A B => hc _ _
  refine ⟨(Algebra.TensorProduct.lift _ _ hc' : _ →+* _), fun A x => ?_, fun A x => ?_⟩
  · refine Eq.trans (congrArg (fun f : Module.End ℂ (entireVectors W) => (f x : H))
      (Algebra.TensorProduct.lift_tmul _ _ hc' _ _)) ?_
    simp [hθ]
  · refine Eq.trans (congrArg (fun f : Module.End ℂ (entireVectors W) => (f x : H))
      (Algebra.TensorProduct.lift_tmul _ _ hc' _ _)) ?_
    simp [hθ']

variable {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}

/-- The operators of flips carry the actions of the modular double to each other, as forms on the
entire vectors. -/
theorem IsDoubleAction.inner_eq (hħ : 0 < ħ) {w : List (ι ⊕ Equiv.Perm ι)}
    {T T' : NondegenerateTriangulation G p cusp ι} {Z : V T' →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T' Z)
    {a : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (entireVectors (W T))} (ha : IsDoubleAction ħ T (W T) a)
    {a' : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (entireVectors (W T'))} (ha' : IsDoubleAction ħ T' (W T') a')
    (c : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι) (x : entireVectors (W T))
    (y : entireVectors (W T')) :
    ⟪(a c x : V T), Z y⟫_ℂ = ⟪(x : V T), Z (a' (star c) y)⟫_ℂ := by
  have key : ∀ (A : QuantumFunctions G p cusp ι) (s : ℝ), s = 1 ∨ s = ħ⁻¹ →
      ∀ (x : entireVectors (W T)) (y : entireVectors (W T')),
      ⟪torusValue (phaseHom (s ^ 2 * ħ)) (fun v => extendedOrbit (W T) x fun i => s * v i)
        (inverseChart T A), Z y⟫_ℂ =
      ⟪(x : V T), Z (torusValue (phaseHom (s ^ 2 * ħ))
        (fun v => extendedOrbit (W T') y fun i => s * v i) (inverseChart T' (star A)))⟫_ℂ :=
    fun A s hs x y => (isGlued_inverseChart (star A)).inner_eq hħ h
      (χ := fun s => phaseHom (s ^ 2 * ħ))
      (fun s => (phaseHom_formalParameter _).trans (by push_cast; rfl))
      (fun a => differentiable_phaseHom a (by fun_prop))
      (τ := (LaurentPolynomial.invert (R := ℤ)).toRingHom)
      (fun s a => by
        have := phaseHom_invert (s ^ 2 * ħ) a
        push_cast at this
        exact this)
      (fun m => by
        have := repr_inverseChart_star T (star A) m
        rwa [star_star] at this)
      (isEntireOrbit_extendedOrbit (W T) x) (isEntireOrbit_extendedOrbit (W T') y) hs
  have h1 : ∀ (A : QuantumFunctions G p cusp ι) (x : entireVectors (W T))
      (y : entireVectors (W T')),
      ⟪(a (A ⊗ₜ 1) x : V T), Z y⟫_ℂ = ⟪(x : V T), Z (a' (star A ⊗ₜ 1) y)⟫_ℂ := fun A x y => by
    have := key A 1 (Or.inl rfl) x y
    rw [ha.apply_left, ha'.apply_left]
    simpa using this
  have h2 : ∀ (A : QuantumFunctions G p cusp ι) (x : entireVectors (W T))
      (y : entireVectors (W T')),
      ⟪(a (1 ⊗ₜ A) x : V T), Z y⟫_ℂ = ⟪(x : V T), Z (a' (1 ⊗ₜ star A) y)⟫_ℂ := fun A x y => by
    have := key A ħ⁻¹ (Or.inr rfl) x y
    have e : ((ħ⁻¹ : ℝ) : ℂ) ^ 2 * ħ = (ħ⁻¹ : ℝ) := by
      have : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
      push_cast
      field_simp
    rw [e] at this
    rw [ha.apply_right, ha'.apply_right]
    exact this
  induction c using TensorProduct.induction_on generalizing x y with
  | zero => simp
  | tmul A B =>
    have e1 : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by simp
    have e2 : star (A ⊗ₜ[ℤ] B) = (1 ⊗ₜ star B) * (star A ⊗ₜ 1) := by simp
    rw [e2, e1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  | add c d hc hd =>
    rw [star_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
      Submodule.coe_add, inner_add_left, map_add, inner_add_right, hc, hd]

end Published5.SchwartzAction
