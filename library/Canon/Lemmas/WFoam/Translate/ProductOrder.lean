import Canon.Lemmas.KashiwaraVergne.ProductOrder
import Canon.Lemmas.KashiwaraVergne.TAutExp
import Canon.Lemmas.WFoam.Translate.NormalisedSolution

/-!
# The order of the factors in the associator equation

The right side `(F^{3(12)})⁻¹ (F^{21})⁻¹ F^{32} F^{(23)1}` of the associator equation of Bar-Natan
and Dancso is a product of automorphisms of the free Lie algebra on `x₁`, `x₂`, `x₃`. In
`WFoamB.IsAssociatorSolution` the right factor acts first. In this order the product is the image of
the product of arrow diagrams from which the equation comes, and it fixes `x₁ + x₂ + x₃` whenever
`F (x + y) = log (e^x e^y)`. In the order of right actions, in which the left factor acts first, the
product moves `x₁ + x₂ + x₃` for every such `F`. So no solution of the Kashiwara–Vergne equations
satisfies the equation read in that order, for any special derivation on its left side.

## Main results

* `FurtherNotions.isAssociatorSolution_iff_expTAut`: the associator equation in the group `KV.TAut K 3`,
  whose product is that of right actions, has the factors in the opposite order.
* `FurtherNotions.expTAut_ne_of_isSolution`: with the factors in the printed order, the equation in
  `KV.TAut K 3` has no solution of the Kashiwara–Vergne equations.
* `FurtherNotions.exists_isAssociatorSolution_expTAut_ne`: for every horizontal chord associator some
  `F` satisfies the one equation and not the other.
-/

open GradedCompletion FreeAlgebra
open KV KV.Ass

namespace FurtherNotions

variable {K : Type*} [Field K] [CharZero K]

/-- The product on the right side of the associator equation, with the right factor acting first,
for a tangential derivation `u` with `exp u (x + y) = log (e^x e^y)`: it fixes `x₁ + x₂ + x₃`. -/
theorem associator_apply_sum {u : Fin 2 → Ass K (Fin 2)} (_ : u ∈ tder K 2)
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    (tanExp (-ins ![some 1, some 1, some 0] u) * tanExp (-ins ![some 1, some 0, none] u) *
        tanExp (ins ![none, some 1, some 0] u) * tanExp (ins ![some 1, some 0, some 0] u))
      (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 :=
  associator_rightFirst_apply_sum hF

/-! ### The equation in the group of tangential automorphisms -/

/-- The element `exp D` of the group `TAut_n`, for a tangential derivation `D`. -/
noncomputable def expTAut {n : ℕ} (D : tder K n) : TAut K n :=
  (exists_mem_TAut_eq_tanExp D).choose

/-- The element `exp D` acts on the Lie series as the exponential of `D`. -/
theorem expTAut_apply {n : ℕ} (D : tder K n) (f : lie K (Fin n)) :
    ((expTAut D).1.unop f : Ass K (Fin n)) = tanExp (D : Fin n → Ass K (Fin n)) f :=
  (exists_mem_TAut_eq_tanExp D).choose_spec f

/-- The inverse of `exp D` acts on the Lie series as the exponential of `-D`. -/
theorem expTAut_inv_apply {n : ℕ} (D : tder K n) (f : lie K (Fin n)) :
    (((expTAut D)⁻¹).1.unop f : Ass K (Fin n)) = tanExp (-(D : Fin n → Ass K (Fin n))) f := by
  have h1 := expTAut_apply D (((expTAut D)⁻¹).1.unop f)
  have h2 : (expTAut D).1.unop (((expTAut D)⁻¹).1.unop f) = f :=
    LinearEquiv.apply_symm_apply (expTAut D).1.unop f
  rw [h2] at h1
  rw [h1, ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply]

/-- In a product of two elements of `TAut_n` the left factor acts first. -/
theorem unop_mul_apply {n : ℕ} {F G : TAut K n} {S T : Module.End K (Ass K (Fin n))}
    (hF : ∀ f, (F.1.unop f : Ass K (Fin n)) = S f) (hG : ∀ f, (G.1.unop f : Ass K (Fin n)) = T f)
    (f : lie K (Fin n)) : ((F * G).1.unop f : Ass K (Fin n)) = (T * S) f := by
  rw [Module.End.mul_apply, ← hF, ← hG]
  rfl

/-- An element of `TAut_n` that acts as a filtered algebra map `T` is `exp D` exactly when `T` is
the exponential of `D`. -/
theorem expTAut_eq_iff {n : ℕ} {D : tder K n} {F : TAut K n} {T : Module.End K (Ass K (Fin n))}
    (hT : IsFilteredAlgHom T) (hF : ∀ f, (F.1.unop f : Ass K (Fin n)) = T f) :
    expTAut D = F ↔ tanExp (D : Fin n → Ass K (Fin n)) = T := by
  constructor
  · rintro rfl
    refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp _) hT fun i => ?_
    exact (expTAut_apply D ⟨gen i, gen_mem_lie i⟩).symm.trans (hF ⟨gen i, gen_mem_lie i⟩)
  · intro h
    refine Subtype.ext (MulOpposite.unop_injective (LinearEquiv.ext fun f => Subtype.ext ?_))
    rw [expTAut_apply, h, hF]

/-- **The associator equation in `TAut_3`**: the product of this group is that of right actions, so
the factors of the equation stand in the opposite order. -/
theorem isAssociatorSolution_iff_expTAut {Φ : Ass K (Fin 3)} {u : tder K 2} :
    WFoamB.IsAssociatorSolution Φ u ↔ ∃ φ ∈ lie K (Fin 3), ∃ D : tder K 3,
      (∀ d, WFoamB.IsAssociatorSolution.chordClass d (GradedCompletion.exp φ) =
        WFoamB.IsAssociatorSolution.chordClass d Φ) ∧
      tupleDer (D : Fin 3 → Ass K (Fin 3)) (gen 0 + gen 1 + gen 2) = 0 ∧
      tupleDer (D : Fin 3 → Ass K (Fin 3)) =
        opEval φ (WFoamB.IsAssociatorSolution.piAlpha K) ∧
      expTAut D = expTAut ⟨_, ins_mem_tder ![some 1, some 0, some 0] u.2⟩ *
        expTAut ⟨_, ins_mem_tder ![none, some 1, some 0] u.2⟩ *
        (expTAut ⟨_, ins_mem_tder ![some 1, some 0, none] u.2⟩)⁻¹ *
        (expTAut ⟨_, ins_mem_tder ![some 1, some 1, some 0] u.2⟩)⁻¹ := by
  have key := fun D : tder K 3 => expTAut_eq_iff (D := D)
    ((isFilteredAlgHom_tanExp _).comp ((isFilteredAlgHom_tanExp _).comp
      ((isFilteredAlgHom_tanExp _).comp (isFilteredAlgHom_tanExp _))))
    (unop_mul_apply (unop_mul_apply (unop_mul_apply
      (expTAut_apply ⟨_, ins_mem_tder ![some 1, some 0, some 0] u.2⟩)
      (expTAut_apply ⟨_, ins_mem_tder ![none, some 1, some 0] u.2⟩))
      (expTAut_inv_apply ⟨_, ins_mem_tder ![some 1, some 0, none] u.2⟩))
      (expTAut_inv_apply ⟨_, ins_mem_tder ![some 1, some 1, some 0] u.2⟩))
  constructor
  · rintro ⟨φ, hφ, D, hD, h1, h2, h3, h4⟩
    refine ⟨φ, hφ, ⟨D, hD⟩, h1, h2, h3, (key ⟨D, hD⟩).2 (h4.trans ?_)⟩
    simp only [mul_assoc]
    rfl
  · rintro ⟨φ, hφ, D, h1, h2, h3, h4⟩
    refine ⟨φ, hφ, D, D.2, h1, h2, h3, ((key D).1 h4).trans ?_⟩
    simp only [mul_assoc]
    rfl

/-- **In the order of right actions the associator equation excludes the Kashiwara–Vergne
solutions**: for `F` with `F (x + y) = log (e^x e^y)` the product `(F^{3(12)})⁻¹ (F^{21})⁻¹ F^{32}
F^{(23)1}` in the group `TAut_3` is the exponential of no special derivation. -/
theorem expTAut_ne_of_isSolution {u : tder K 2}
    (hF : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1)) {D : tder K 3}
    (hD : tupleDer (D : Fin 3 → Ass K (Fin 3)) (gen 0 + gen 1 + gen 2) = 0) :
    expTAut D ≠ (expTAut ⟨_, ins_mem_tder ![some 1, some 1, some 0] u.2⟩)⁻¹ *
      (expTAut ⟨_, ins_mem_tder ![some 1, some 0, none] u.2⟩)⁻¹ *
      expTAut ⟨_, ins_mem_tder ![none, some 1, some 0] u.2⟩ *
      expTAut ⟨_, ins_mem_tder ![some 1, some 0, some 0] u.2⟩ := by
  intro h
  have h1 := unop_mul_apply (unop_mul_apply (unop_mul_apply
      (expTAut_inv_apply ⟨_, ins_mem_tder ![some 1, some 1, some 0] u.2⟩)
      (expTAut_inv_apply ⟨_, ins_mem_tder ![some 1, some 0, none] u.2⟩))
      (expTAut_apply ⟨_, ins_mem_tder ![none, some 1, some 0] u.2⟩))
      (expTAut_apply ⟨_, ins_mem_tder ![some 1, some 0, some 0] u.2⟩)
      (⟨gen 0, gen_mem_lie 0⟩ + ⟨gen 1, gen_mem_lie 1⟩ + ⟨gen 2, gen_mem_lie 2⟩)
  rw [← h, expTAut_apply] at h1
  refine associator_leftFirst_apply_sum_ne u.2 hF ?_
  rw [mul_assoc, mul_assoc]
  exact h1.symm.trans (tanExp_apply_of_tupleDer_eq_zero _ hD)

/-- **The two orders differ**: for every horizontal chord associator `Φ` some solution of the
Kashiwara–Vergne equations and of the twist equation satisfies the associator equation with the
right factor acting first, and not with the left factor acting first. -/
theorem exists_isAssociatorSolution_expTAut_ne {Φ : Ass K (Fin 3)}
    (hA : WFoamB.IsHorizontalChordAssociator Φ) :
    ∃ u : tder K 2, IsSolution u ∧ WFoamB.IsTwistSolution u ∧ WFoamB.IsAssociatorSolution Φ u ∧
      ∀ D : tder K 3, tupleDer (D : Fin 3 → Ass K (Fin 3)) (gen 0 + gen 1 + gen 2) = 0 →
        expTAut D ≠ (expTAut ⟨_, ins_mem_tder ![some 1, some 1, some 0] u.2⟩)⁻¹ *
          (expTAut ⟨_, ins_mem_tder ![some 1, some 0, none] u.2⟩)⁻¹ *
          expTAut ⟨_, ins_mem_tder ![none, some 1, some 0] u.2⟩ *
          expTAut ⟨_, ins_mem_tder ![some 1, some 0, some 0] u.2⟩ := by
  obtain ⟨u, hu, htw, hass, -⟩ := WFoamB.exists_normalised_isSolution hA
  exact ⟨u, hu, htw, hass, fun D hD => expTAut_ne_of_isSolution hu.1 hD⟩

end FurtherNotions
