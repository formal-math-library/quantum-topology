import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.AdaptedLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Complex

/-!
# Forms with values in delta functions

Let functions and vector fields of a Lie–Rinehart ring `L` over `A` act in a ring `D`, and let `E`
be a finite projective flat connection.  At a point of `A`, given by a maximal ideal `m`, with an
element of `L` that contracts towards it and has negative roots on the fibre of `E`, the forms with
values in `E ⊗ D ⧸ D m` are exact.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Point.IsContracting`: elements contracting towards a point.
* `SatakeTheory.CoarseFunctor.Point.exists_diff_eq_delta`: exactness at such a point.
-/

universe u

noncomputable section

open scoped TensorProduct

open ClassicalLanglands ClassicalLanglands.DeRhamForm SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Point

/-- A horizontal vector up to an integer shifts the roots of a tensor product. -/
theorem applyRoots_tmul {A L E N : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [AddCommGroup E] [Module A E] [LieRingModule L E] [IsFlatConnection A L E]
    [AddCommGroup N] [Module A N] [LieRingModule L N] [IsFlatConnection A L N] {ξ : L} {ν : N}
    {a : ℤ} (hν : ⁅ξ, ν⁆ = a • ν) (l : List ℤ) (x : E) :
    applyRoots (lieHom (E ⊗[A] N) ξ) (l.map (· + a)) (x ⊗ₜ[A] ν) =
      applyRoots (lieHom E ξ) l x ⊗ₜ[A] ν := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, applyRoots, applyRoots, ← ih]
    congr 1
    have h₁ : x ⊗ₜ[A] (a • ν) = a • (x ⊗ₜ[A] ν) := map_zsmul (TensorProduct.mk A E N x) a ν
    have h₂ : (c • x) ⊗ₜ[A] ν = c • (x ⊗ₜ[A] ν) := map_zsmul ((TensorProduct.mk A E N).flip ν) c x
    rw [lieHom_apply, lieHom_apply, lie_tmul, hν, TensorProduct.sub_tmul, add_smul, h₁, h₂]
    abel

variable {A L D E : Type u} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Ring D] {ρ : FieldAction A L D} [AddCommGroup E] [Module A E]
  {m : Ideal A}

/-- If powers of an ideal `m` kill the elements of `D ⧸ D m`, the same holds for tensor products
with it. -/
theorem exists_mem_powerTorsion_tensor
    (hm : ∀ P : D, ∃ j : ℕ, ∀ a ∈ m ^ j, ρ.coeff a * P ∈ m.map ρ.coeff)
    (t : E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)) : ∃ j, t ∈ powerTorsion m _ j := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _⟩
  | tmul x κ =>
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (ρ.toConnection.symm κ)
    obtain ⟨j, hj⟩ := hm P
    refine ⟨j, (Submodule.mem_torsionBySet_iff _ _).2 fun a => ?_⟩
    have h : (a : A) • κ = 0 := (congrArg (ρ.coeff a • ·) hP).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 (hj a a.2))
    change (a : A) • (x ⊗ₜ[A] κ) = 0
    rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero]
  | add s t hs ht =>
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    exact ⟨max i j, add_mem (monotone_powerTorsion (le_max_left i j) hi)
      (monotone_powerTorsion (le_max_right i j) hj)⟩

variable [Module.Finite A E] [Module.Projective A E]

/-- If the ideal `m` kills only multiples of the delta function in `D ⧸ D m`, the same holds for
the tensor product with a finite projective module. -/
theorem exists_tmul_delta_eq
    (hm : ∀ P : D, (∀ a ∈ m, ρ.coeff a * P ∈ m.map ρ.coeff) → ∃ s, P - ρ.coeff s ∈ m.map ρ.coeff)
    {t : E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)} (ht : t ∈ powerTorsion m _ 1) :
    ∃ x : E, x ⊗ₜ[A] ρ.toConnection (Submodule.Quotient.mk 1) = t := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A E
  have h (j : Fin n) : ∃ s : A, s • ρ.toConnection (Submodule.Quotient.mk (1 : D)) =
      coordinate ρ g (.of D (D ⧸ m.map ρ.coeff)) j t := by
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _
      (ρ.toConnection.symm (coordinate ρ g (.of D (D ⧸ m.map ρ.coeff)) j t))
    obtain ⟨s, hs⟩ := hm P fun a ha => (Submodule.Quotient.mk_eq_zero _).1 <|
      (congrArg (ρ.coeff a • ·) hP).trans <|
        (map_smul (coordinate ρ g (.of D (D ⧸ m.map ρ.coeff)) j) a t).symm.trans <|
          (congrArg (coordinate ρ g (.of D (D ⧸ m.map ρ.coeff)) j)
            ((Submodule.mem_torsionBySet_iff _ _).1 ht ⟨a, by rwa [pow_one]⟩)).trans (map_zero _)
    refine ⟨s, ρ.toConnection.symm.injective (Eq.trans ?_ hP)⟩
    refine Eq.trans ?_ ((Submodule.Quotient.eq _).2 hs).symm
    exact congrArg Submodule.Quotient.mk (mul_one (ρ.coeff s))
  choose s hs using h
  refine ⟨∑ j, s j • f (Pi.single j 1), ?_⟩
  rw [TensorProduct.sum_tmul, ← sum_tmul_coordinate ρ f g hfg (.of D (D ⧸ m.map ρ.coeff)) t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.smul_tmul, hs]

variable [LieRingModule L E] [IsFlatConnection A L E]

/-- **Roots on the tensor product with delta functions**: on the vectors that `m` kills these are
the roots on `E / m E` shifted by the eigenvalue of the delta function. -/
theorem applyRoots_tensor_delta
    (hm : ∀ P : D, (∀ a ∈ m, ρ.coeff a * P ∈ m.map ρ.coeff) → ∃ s, P - ρ.coeff s ∈ m.map ρ.coeff)
    {ξ : L} {a : ℤ} (hξ : ρ.field ξ - (a : D) ∈ m.map ρ.coeff) {l : List ℤ}
    (hl : ∀ x : E, applyRoots (lieHom E ξ) l x ∈ m • (⊤ : Submodule A E))
    {t : E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)} (ht : t ∈ powerTorsion m _ 1) :
    applyRoots (lieHom _ ξ) (l.map (· + a)) t = 0 := by
  obtain ⟨x, rfl⟩ := exists_tmul_delta_eq hm ht
  rw [applyRoots_tmul]
  · refine Submodule.smul_induction_on (hl x) (fun a ha y _ => ?_) fun y z hy hz => ?_
    · rw [TensorProduct.smul_tmul]
      refine (congrArg (y ⊗ₜ[A] ·) ?_).trans (TensorProduct.tmul_zero _ y)
      refine (congrArg Submodule.Quotient.mk (mul_one (ρ.coeff a))).trans ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_map_of_mem _ ha)
    · rw [TensorProduct.add_tmul, hy, hz, add_zero]
  · refine (congrArg Submodule.Quotient.mk (mul_one (ρ.field ξ))).trans
      (((Submodule.Quotient.eq _).2 hξ).trans ?_)
    rw [← zsmul_one]
    exact map_zsmul (m.map ρ.coeff).mkQ a 1

/-- An element `ξ` of a Lie–Rinehart ring that fixes the point of `m`, whose roots are at least zero
on the elements that fix this point and on the conormal vectors that `L` kills, and negative on
the fibre of the flat connection `E`. -/
structure IsContracting (m : Ideal A) (E : Type*) [AddCommGroup E] [Module A E] [LieRingModule L E]
    (ξ : L) : Prop where
  lie_mem (a : A) : ⁅ξ, a⁆ ∈ m
  stabiliser : ∃ l : List ℤ, (∀ a ∈ l, 0 ≤ a) ∧ ∀ x : L, (∀ a : A, ⁅x, a⁆ ∈ m) →
    applyRoots (lieHom L ξ) l x ∈ m • (⊤ : Submodule A L)
  conormal : ∃ l : List ℤ, (∀ a ∈ l, 0 ≤ a) ∧ ∀ r ∈ m, (∀ x : L, ⁅x, r⁆ ∈ m) →
    applyRoots (lieHom A ξ) l r ∈ m ^ 2
  fibre : ∃ l : List ℤ, (∀ a ∈ l, a < 0) ∧ ∀ x : E,
    applyRoots (lieHom E ξ) l x ∈ m • (⊤ : Submodule A E)

/-- **Forms with values in delta functions are exact** at a point with a contracting element. -/
theorem exists_diff_eq_delta [Algebra ℚ A] [Module.Finite A L] [m.IsMaximal]
    (h₁ : ∀ P : D, ∃ j : ℕ, ∀ a ∈ m ^ j, ρ.coeff a * P ∈ m.map ρ.coeff)
    (h₂ : ∀ P : D, (∀ a ∈ m, ρ.coeff a * P ∈ m.map ρ.coeff) → ∃ s, P - ρ.coeff s ∈ m.map ρ.coeff)
    (h₃ : ∀ ξ : L, (∀ a : A, ⁅ξ, a⁆ ∈ m) → ∀ l : List ℤ, (∀ a ∈ l, 0 ≤ a) →
      (∀ r ∈ m, applyRoots (lieHom A ξ) l r ∈ m ^ 2) →
        ∃ a : ℤ, a ≤ 0 ∧ ρ.field ξ - (a : D) ∈ m.map ρ.coeff)
    {ξ₀ : L} (h : IsContracting m E ξ₀) :
    (∀ θ : L [⋀^Fin 0]→ₗ[A] E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff), diff 0 θ = 0 → θ = 0) ∧
      ∀ p j : ℕ, ∀ θ ∈ formsInto (L := L) (N := E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)) (p + 1)
        (powerTorsion m _ j), diff (p + 1) θ = 0 →
          ∃ θ' ∈ formsInto p (powerTorsion m _ j), diff p θ' = θ := by
  obtain ⟨l₁, hl₁, hL⟩ := h.stabiliser
  obtain ⟨l₂, hl₂, hA⟩ := h.conormal
  obtain ⟨l₃, hl₃, hE⟩ := h.fibre
  obtain ⟨ξ, hξ, hL, hA⟩ := exists_adapted h.lie_mem hL hA
  have hξA : ∀ a : A, ⁅ξ, a⁆ ∈ m := fun a => by
    rw [← sub_add_cancel ξ ξ₀, add_lie]
    refine add_mem (Submodule.smul_induction_on hξ (fun b hb y _ => ?_) fun y z hy hz => ?_)
      (h.lie_mem a)
    · rw [LieRinehartRing.lie_smul_eq_mul]
      exact m.mul_mem_right _ hb
    · rw [add_lie]
      exact add_mem hy hz
  have hξE : ∀ x : E, applyRoots (lieHom E ξ) l₃ x ∈ m • (⊤ : Submodule A E) := fun x => by
    have := applyRoots_sub_mem (K := ⊤) (W := (m • (⊤ : Submodule A E)).toAddSubgroup)
      (T := lieHom E ξ) (U := lieHom E ξ₀) (fun x hx => ?_) (fun _ _ => trivial) (fun x _ => ?_) l₃
      (x := x) (y := x) trivial (by simp)
    · simpa using add_mem this (hE x)
    · refine Submodule.smul_induction_on hx (fun b hb y _ => ?_) fun y z hy hz => ?_
      · rw [lieHom_apply, IsFlatConnection.lie_smul]
        exact add_mem (Submodule.smul_mem_smul (hξA b) trivial) (Submodule.smul_mem_smul hb trivial)
      · rw [map_add]
        exact add_mem hy hz
    · rw [lieHom_apply, lieHom_apply, ← sub_lie]
      refine Submodule.smul_induction_on hξ (fun b hb y _ => ?_) fun y z hy hz => ?_
      · rw [IsFlatConnection.smul_lie]
        exact Submodule.smul_mem_smul hb trivial
      · rw [add_lie]
        exact add_mem hy hz
  have hl₂' : ∀ a ∈ 0 :: l₂, 0 ≤ a := by simpa using hl₂
  obtain ⟨a, ha, hξa⟩ := h₃ ξ hξA (0 :: l₂) hl₂' hA
  refine exists_diff_eq_of_weights (exists_mem_powerTorsion_tensor h₁) hξA
    (by simpa using hl₁) hl₂' (l₃ := l₃.map (· + a)) (fun b hb => ?_) hL hA fun ν hν =>
      applyRoots_tensor_delta h₂ hξa hξE hν
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
  exact add_neg_of_neg_of_nonpos (hl₃ b' hb') ha

end SatakeTheory.CoarseFunctor.Point
