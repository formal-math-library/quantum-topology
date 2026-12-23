/-
Independence of the symplectic density of the system of standard generators, for every group
with standard generators.
-/
import Canon.Lemmas.SU2Rep.TwistPairing
import Canon.Lemmas.SU2Rep.TraceChart

/-!
# Groups with standard generators and the surface group

A group with standard generators `a`, `b` is isomorphic to the surface group
`SU2Rep.SurfaceGroup g` by an isomorphism that carries the generators of the presentation to
`a`, `b`: `SU2Rep.IsStandardGenerators.exists_mulEquiv_surfaceGroup`.  The Goldman pairing is
natural for homomorphisms of groups, so the results on the surface group carry over:

* `SU2Rep.exists_sign_goldmanForm_of_isStandardGenerators`: the Goldman pairings formed with two
  systems of standard generators agree up to a sign that depends only on the systems.
* `SU2Rep.IsStandardGenerators.familyDensity_eq`: the symplectic density of a differentiable
  family of representations does not depend on the system of standard generators.
-/

open Matrix

namespace SU2Rep

variable {Γ Γ₂ : Type*} [Group Γ] [Group Γ₂] {g : ℕ}

/-- A homomorphism maps the partial products of commutators to those of the images. -/
theorem map_commutatorProd (e : Γ₂ →* Γ) (a b : Fin g → Γ₂) (k : ℕ) :
    e (commutatorProd a b k) = commutatorProd (fun j => e (a j)) (fun j => e (b j)) k := by
  unfold commutatorProd
  rw [map_list_prod, List.map_take, List.map_ofFn]
  congr 3
  funext j
  simp

/-- The Goldman pairing is natural for homomorphisms of groups. -/
theorem goldmanForm_map (e : Γ₂ →* Γ) (a b : Fin g → Γ₂)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm (fun j => e (a j)) (fun j => e (b j)) ρ u v =
      goldmanForm a b (ρ.comp e) (fun x => u (e x)) (fun x => v (e x)) := by
  unfold goldmanForm cupForm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← map_commutatorProd, MonoidHom.comp_apply, map_mul, map_inv]

/-- The images of standard generators under an isomorphism of groups are standard generators. -/
theorem IsStandardGenerators.map_mulEquiv (e : Γ ≃* Γ₂) {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) :
    IsStandardGenerators (fun j => e (a j)) (fun j => e (b j)) := by
  have h : FreeGroup.lift (Sum.elim (fun j => e (a j)) (fun j => e (b j))) =
      e.toMonoidHom.comp (FreeGroup.lift (Sum.elim a b)) := by
    apply FreeGroup.ext_hom
    rintro (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [h]
    exact e.surjective.comp hab.1
  · rw [h, ← hab.2]
    ext w
    simp [MonoidHom.mem_ker]

/-- A group with standard generators `a`, `b` is isomorphic to the surface group, by an
isomorphism that sends the generators of the presentation to `a`, `b`. -/
theorem IsStandardGenerators.exists_mulEquiv_surfaceGroup {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) :
    ∃ e : SurfaceGroup g ≃* Γ, (∀ j, e (surfaceA j) = a j) ∧ ∀ j, e (surfaceB j) = b j := by
  obtain ⟨φ, hφA, hφB⟩ := exists_surfaceGroup_hom a b hab.commutatorProd_eq_one
  obtain ⟨ψ, hψ⟩ := hab.exists_hom (H := SurfaceGroup g) (Sum.elim surfaceA surfaceB)
    isStandardGenerators_surface.lift_relator
  have hψa : ∀ k, ψ (Sum.elim a b k) = Sum.elim surfaceA surfaceB k := fun k => by
    simpa using hψ (FreeGroup.of k)
  have h1 : ψ.comp φ = MonoidHom.id _ :=
    surfaceGroup_hom_ext (fun j => by simpa [hφA] using hψa (Sum.inl j))
      (fun j => by simpa [hφB] using hψa (Sum.inr j))
  have h2 : φ.comp ψ = MonoidHom.id _ := hab.hom_ext fun k => by
    rw [MonoidHom.comp_apply, hψa k]
    rcases k with j | j
    · exact hφA j
    · exact hφB j
  exact ⟨MonoidHom.toMulEquiv φ ψ h1 h2, hφA, hφB⟩

/-- The Goldman pairings of crossed homomorphisms formed with two systems of standard
generators of a group agree up to a sign that depends only on the two systems. -/
theorem exists_sign_goldmanForm_of_isStandardGenerators {a b a' b' : Fin g → Γ}
    (hab : IsStandardGenerators a b) (hab' : IsStandardGenerators a' b') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x y, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1) →
        (∀ x y, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) →
        goldmanForm a' b' ρ u v = ε * goldmanForm a b ρ u v := by
  obtain ⟨e, heA, heB⟩ := hab.exists_mulEquiv_surfaceGroup
  obtain ⟨ε, hε, h⟩ := exists_sign_goldmanForm (fun j => e.symm (a' j)) (fun j => e.symm (b' j))
    (hab'.map_mulEquiv e.symm)
  refine ⟨ε, hε, fun ρ u v hu hv => ?_⟩
  have h1 := goldmanForm_map e.toMonoidHom (fun j => e.symm (a' j)) (fun j => e.symm (b' j))
    ρ u v
  have h2 := goldmanForm_map e.toMonoidHom surfaceA surfaceB ρ u v
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, heA, heB] at h1 h2
  rw [h1, h2]
  exact h (ρ.comp e.toMonoidHom) _ _ (fun x y => by simp [hu]) (fun x y => by simp [hv])

/-- The symplectic density of a family of representations of a group with standard generators
does not depend on the system of standard generators, at a parameter where the matrix entries
of the family are differentiable. -/
theorem IsStandardGenerators.familyDensity_eq {n : ℕ} {a b a' b' : Fin g → Γ}
    (hab : IsStandardGenerators a b) (hab' : IsStandardGenerators a' b')
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) :
    familyDensity a' b' ρ x = familyDensity a b ρ x := by
  obtain ⟨ε, hε, h⟩ := exists_sign_goldmanForm_of_isStandardGenerators hab hab'
  have hc : ∀ i : Fin n, ∀ γ δ : Γ,
      tangentCocycle ρ x i (γ * δ) = tangentCocycle ρ x i γ
        + (ρ x γ).1 * tangentCocycle ρ x i δ * (ρ x γ)⁻¹.1 :=
    fun i γ δ => of_fderiv_map_mul_inv ρ hρ _ γ δ
  have hm : (Matrix.of fun i j : Fin n => goldmanForm a' b' (ρ x) (tangentCocycle ρ x i)
        (tangentCocycle ρ x j))
      = ε • Matrix.of fun i j : Fin n => goldmanForm a b (ρ x)
        (tangentCocycle ρ x i) (tangentCocycle ρ x j) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
    exact h (ρ x) _ _ (hc i) (hc j)
  unfold familyDensity
  rw [hm, Matrix.det_smul, abs_mul, abs_pow]
  rcases hε with h1 | h1 <;> rw [h1] <;> simp

end SU2Rep
