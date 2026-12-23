/-
The wedge product of real two-forms, and its agreement with iterated wedges with one-forms.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# The wedge product of two real two-forms

## Main results

* `CechDeRham.wedgeAt_wedgeOneAt`: `(a ∧ b) ∧ β = a ∧ (b ∧ β)` for one-forms `a`, `b`.
* `CechDeRham.wedgeForms_diffWedge`: the same for differentials of functions.
-/

open Equiv Finset
open scoped Manifold ContDiff

noncomputable section

namespace CechDeRham

open Manifold

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the wedge product of real forms: a normalised signed sum over permutations. -/
theorem wedgeAt_apply {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) :
    wedgeAt a b v = ((p.factorial : ℝ) * q.factorial)⁻¹ *
      ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℝ) *
        (a (v ∘ ⇑σ ∘ Fin.castAdd q) * b (v ∘ ⇑σ ∘ Fin.natAdd p)) := by
  simp [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum,
    Units.smul_def, Function.comp_assoc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The signed sum over the permutations of four letters, written out. -/
theorem sum_perm_four (G : (Fin 4 → E) → ℝ) (v : Fin 4 → E) :
    ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℝ) * G (v ∘ ⇑σ) =
      G ![v 0, v 1, v 2, v 3] - G ![v 0, v 1, v 3, v 2] - G ![v 0, v 2, v 1, v 3]
        + G ![v 0, v 2, v 3, v 1] + G ![v 0, v 3, v 1, v 2] - G ![v 0, v 3, v 2, v 1]
        - G ![v 1, v 0, v 2, v 3] + G ![v 1, v 0, v 3, v 2] + G ![v 1, v 2, v 0, v 3]
        - G ![v 1, v 2, v 3, v 0] - G ![v 1, v 3, v 0, v 2] + G ![v 1, v 3, v 2, v 0]
        + G ![v 2, v 0, v 1, v 3] - G ![v 2, v 0, v 3, v 1] - G ![v 2, v 1, v 0, v 3]
        + G ![v 2, v 1, v 3, v 0] + G ![v 2, v 3, v 0, v 1] - G ![v 2, v 3, v 1, v 0]
        - G ![v 3, v 0, v 1, v 2] + G ![v 3, v 0, v 2, v 1] + G ![v 3, v 1, v 0, v 2]
        - G ![v 3, v 1, v 2, v 0] - G ![v 3, v 2, v 0, v 1] + G ![v 3, v 2, v 1, v 0] := by
  have e : ∀ σ : Perm (Fin 4), v ∘ ⇑σ = ![v (σ 0), v (σ 1), v (σ 2), v (σ 3)] := fun σ => by
    funext i
    fin_cases i <;> rfl
  simp only [e, Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Equiv.coe_toEmbedding]
  have d42 : ∀ (q : Fin 4) (τ : Perm (Fin 3)),
      Perm.decomposeFin.symm (q, τ) 2 = Equiv.swap 0 q (τ 1).succ := fun q τ =>
    Perm.decomposeFin_symm_apply_succ τ q 1
  have d43 : ∀ (q : Fin 4) (τ : Perm (Fin 3)),
      Perm.decomposeFin.symm (q, τ) 3 = Equiv.swap 0 q (τ 2).succ := fun q τ =>
    Perm.decomposeFin_symm_apply_succ τ q 2
  have d32 : ∀ (q : Fin 3) (τ : Perm (Fin 2)),
      Perm.decomposeFin.symm (q, τ) 2 = Equiv.swap 0 q (τ 1).succ := fun q τ =>
    Perm.decomposeFin_symm_apply_succ τ q 1
  simp [d42, d43, d32, Equiv.swap_apply_def, Fin.ext_iff]
  ring

/-- **Associativity**: `(a ∧ b) ∧ β = a ∧ (b ∧ β)` for one-forms `a`, `b` and a two-form `β`. -/
theorem wedgeAt_wedgeOneAt (a b : E [⋀^Fin 1]→L[ℝ] ℝ) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeAt (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b) β =
      wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a
        (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) b β) := by
  ext v
  have swap : ∀ u w : E, β ![w, u] = -β ![u, w] := fun u w => by
    have h := β.toAlternatingMap.map_swap ![u, w] (i := (0 : Fin 2)) (j := 1) (by decide)
    have e : (![u, w] : Fin 2 → E) ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := by
      funext i
      fin_cases i <;> simp
    rw [e] at h
    exact h
  rw [wedgeAt_apply]
  have hsplit : ∀ w : Fin (2 + 2) → E, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b
      (w ∘ Fin.castAdd 2) * β (w ∘ Fin.natAdd 2) =
      (a ![w 0] * b ![w 1] - a ![w 1] * b ![w 0]) * β ![w 2, w 3] := fun w => by
    have h1 : w ∘ Fin.castAdd 2 = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    have h2 : w ∘ Fin.natAdd 2 = ![w 2, w 3] := by funext i; fin_cases i <;> rfl
    rw [h1, h2, wedgeOneAt_apply]
    have r0 : Fin.removeNth (0 : Fin 2) ![w 0, w 1] = ![w 1] := by funext i; fin_cases i; rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![w 0, w 1] = ![w 0] := by funext i; fin_cases i; rfl
    simp [Fin.sum_univ_two, r0, r1]
    exact Or.inl (by ring)
  simp only [← Function.comp_assoc]
  refine (congrArg _ (sum_perm_four (fun w => wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b
    (w ∘ Fin.castAdd 2) * β (w ∘ Fin.natAdd 2)) v)).trans ?_
  simp only [hsplit]
  have h4 : ∀ γ : E [⋀^Fin 3]→L[ℝ] ℝ, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a γ v =
      a ![v 0] * γ ![v 1, v 2, v 3] - a ![v 1] * γ ![v 0, v 2, v 3] +
        a ![v 2] * γ ![v 0, v 1, v 3] - a ![v 3] * γ ![v 0, v 1, v 2] := fun γ => by
    refine ((wedgeOneAt_apply _ a γ v).trans (Fin.sum_univ_four _)).trans ?_
    have r0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have r1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have r2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by funext i; fin_cases i <;> rfl
    have r3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [r0, r1, r2, r3]
    simp [pow_succ]
    ring
  have h3 : ∀ x y z : E, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) b β ![x, y, z] =
      b ![x] * β ![y, z] - b ![y] * β ![x, z] + b ![z] * β ![x, y] := fun x y z => by
    refine ((wedgeOneAt_apply _ b β _).trans (Fin.sum_univ_three _)).trans ?_
    have s0 : Fin.removeNth (0 : Fin 3) ![x, y, z] = ![y, z] := by funext i; fin_cases i <;> rfl
    have s1 : Fin.removeNth (1 : Fin 3) ![x, y, z] = ![x, z] := by funext i; fin_cases i <;> rfl
    have s2 : Fin.removeNth (2 : Fin 3) ![x, y, z] = ![x, y] := by funext i; fin_cases i <;> rfl
    rw [s0, s1, s2]
    simp
    ring
  refine Eq.trans ?_ (h4 _).symm
  simp [h3, swap (v 2) (v 3), swap (v 1) (v 3), swap (v 1) (v 2), swap (v 0) (v 3),
    swap (v 0) (v 2), swap (v 0) (v 1), Nat.factorial]
  ring

/-- The wedge product is additive in the first factor. -/
theorem wedgeAt_add_left {p q : ℕ} (a a' : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeAt (a + a') b = wedgeAt a b + wedgeAt a' b := by
  ext v
  simp [wedgeAt_apply, add_mul, mul_add, sum_add_distrib]

/-- The wedge product is additive in the second factor. -/
theorem wedgeAt_add_right {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℝ) (b b' : E [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeAt a (b + b') = wedgeAt a b + wedgeAt a b' := by
  ext v
  simp [wedgeAt_apply, mul_add, sum_add_distrib]

/-- The wedge product commutes with multiples of the first factor. -/
theorem wedgeAt_smul_left {p q : ℕ} (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeAt (c • a) b = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, mul_sum, mul_left_comm c, mul_assoc]

/-- The wedge product commutes with multiples of the second factor. -/
theorem wedgeAt_smul_right {p q : ℕ} (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeAt a (c • b) = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, mul_sum, mul_left_comm c, mul_assoc]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The wedge of forms is additive in the first form. -/
theorem wedgeForms_add_left {p q : ℕ} (α α' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (α + α') β = wedgeForms α β + wedgeForms α' β :=
  funext fun _ => wedgeAt_add_left (E := E) _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge of forms is additive in the second form. -/
theorem wedgeForms_add_right {p q : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β β' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms α (β + β') = wedgeForms α β + wedgeForms α β' :=
  funext fun _ => wedgeAt_add_right (E := E) _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge of forms commutes with multiples of the first form by functions. -/
theorem wedgeForms_smul_left {p q : ℕ} (f : M → ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (fun x => f x • α x) β = fun x => f x • wedgeForms α β x :=
  funext fun _ => wedgeAt_smul_left (E := E) _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge of forms commutes with multiples of the second form by functions. -/
theorem wedgeForms_smul_right {p q : ℕ} (f : M → ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms α (fun x => f x • β x) = fun x => f x • wedgeForms α β x :=
  funext fun _ => wedgeAt_smul_right (E := E) _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge of forms commutes with sums in the first form. -/
theorem wedgeForms_sum_left {p q : ℕ} {ι : Type*} (s : Finset ι)
    (α : ι → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (∑ i ∈ s, α i) β = ∑ i ∈ s, wedgeForms (α i) β :=
  map_sum (AddMonoidHom.mk' (fun α => wedgeForms α β) fun a a' => wedgeForms_add_left a a' β) α s

/-- **The product with an iterated differential**: `(df ∧ dg) ∧ β = df ∧ (dg ∧ β)`. -/
theorem wedgeForms_diffWedge (f g : M → ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeForms (diffWedge I f (differential I g)) β = diffWedge I f (diffWedge I g β) :=
  funext fun _ => wedgeAt_wedgeOneAt (E := E) _ _ _

end CechDeRham
