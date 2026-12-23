import Canon.Lemmas.Soergel.LastVariable
import Canon.Lemmas.Soergel.EvalVar
import Canon.Lemmas.Soergel.ConeHomology

/-!
# The triply graded homology of `M[y]`

For a complex `M` of graded bimodules over the polynomial ring in `n` variables, the complex
`M[y] = Soergel.BimoduleComplex.extend M` over `n + 1` variables is `M` with a free strand
added. Its triply graded homology is that of `M` times the series `(1 + A Q⁻²) / (1 - Q²)`.

* `Soergel.IsKoszulMap`, `Soergel.HHH.mapKoszul`: a linear map between modules of Koszul cochains
  that commutes with the Koszul differentials and with the differentials of the complexes
  induces a map of triply graded homologies.
* `Soergel.HHH.nonempty_linearEquiv_prod`: a decomposition of the Koszul cochains into a direct
  sum, by maps of this kind, gives a decomposition of the triply graded homology into a product.
* `Soergel.HHH.nonempty_linearEquiv_prod_of_theta_last`: if the last variable acts in the same
  way on both sides, the homology in tridegree `(a, j, b)` is the product of the homologies over
  the other variables in tridegrees `(a, j, b)` and `(a + 2, j - 1, b)`.
* `Soergel.HHH.nonempty_linearEquiv_prod_extendInit`: over the old variables, `M[y]` is the
  direct sum of `M` and of `y M[y]`.
* `Soergel.HHH.isEvenFree_extend`: if the homology of `M` is even and free and vanishes in all
  sufficiently small internal degrees, the same holds for `M[y]`, and
  `rank HHH M[y] (a, j, b) = rank HHH M[y] (a - 2, j, b) + rank HHH M (a, j, b)
    + rank HHH M (a + 2, j - 1, b)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

/-- A linear map `Φ` from the Koszul cochains of `N` to those of `C` is a *map of Koszul
cochains* from the tridegrees `(a, j, ·)` to the tridegrees `(a', j', ·)`: it carries the
cochains of Hochschild degrees `j` and `j - 1` into those of Hochschild degrees `j'` and
`j' - 1`, and it commutes with the Koszul differentials and with the differentials of the two
complexes. -/
structure IsKoszulMap {n₁ n₂ : ℕ} (N : BimoduleComplex k n₁) (C : BimoduleComplex k n₂)
    (a j a' j' : ℤ)
    (Φ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₂) → C.carrier)) : Prop where
  mem : ∀ b φ, φ ∈ N.hochschildCochain a j b → Φ φ ∈ C.hochschildCochain a' j' b
  mem' : ∀ b φ, φ ∈ N.hochschildCochain a (j - 1) b → Φ φ ∈ C.hochschildCochain a' (j' - 1) b
  koszulD : ∀ φ, Φ (N.koszulD φ) = C.koszulD (Φ φ)
  d : ∀ φ, Φ (LinearMap.compLeft N.d (Finset (Fin n₁)) φ) =
    LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ)

namespace IsKoszulMap

variable {n₁ n₂ : ℕ} {N : BimoduleComplex k n₁} {C : BimoduleComplex k n₂} {a j a' j' : ℤ}
  {Φ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₂) → C.carrier)}

/-- A map of Koszul cochains preserves the cocycles. -/
theorem mem_hochschildCocycle (h : IsKoszulMap N C a j a' j' Φ) {b : ℤ}
    {φ : Finset (Fin n₁) → N.carrier} (hφ : φ ∈ N.hochschildCocycle a j b) :
    Φ φ ∈ C.hochschildCocycle a' j' b := by
  refine Submodule.mem_inf.mpr ⟨h.mem b φ (Submodule.mem_inf.mp hφ).1, ?_⟩
  rw [LinearMap.mem_ker, ← h.koszulD, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2, map_zero]

/-- A map of Koszul cochains preserves the coboundaries. -/
theorem mem_hochschildCoboundary (h : IsKoszulMap N C a j a' j' Φ) {b : ℤ}
    {φ : Finset (Fin n₁) → N.carrier} (hφ : φ ∈ N.hochschildCoboundary a j b) :
    Φ φ ∈ C.hochschildCoboundary a' j' b := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ⟨Φ ψ, h.mem' b ψ hψ, (h.koszulD ψ).symm⟩

/-- A map of Koszul cochains preserves the representatives of the classes of the triply graded
homology. -/
theorem mem_tripleCocycle (h : IsKoszulMap N C a j a' j' Φ) {b : ℤ}
    {φ : Finset (Fin n₁) → N.carrier} (hφ : φ ∈ N.tripleCocycle a j b) :
    Φ φ ∈ C.tripleCocycle a' j' b := by
  refine ⟨h.mem_hochschildCocycle hφ.1, ?_⟩
  show LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ) ∈ C.hochschildCoboundary a' j' (b + 1)
  rw [← h.d]
  exact h.mem_hochschildCoboundary hφ.2

/-- A map of Koszul cochains preserves the representatives of the zero class of the triply
graded homology. -/
theorem mem_tripleCoboundary (h : IsKoszulMap N C a j a' j' Φ) {b : ℤ}
    {φ : Finset (Fin n₁) → N.carrier} (hφ : φ ∈ N.tripleCoboundary a j b) :
    Φ φ ∈ C.tripleCoboundary a' j' b := by
  obtain ⟨β, hβ, _, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hφ
  rw [map_add, h.d]
  exact Submodule.add_mem_sup (h.mem_hochschildCoboundary hβ)
    (Submodule.mem_map_of_mem (h.mem_hochschildCocycle hψ))

end IsKoszulMap

section MapKoszul

variable {n₁ n₂ : ℕ} {N : BimoduleComplex k n₁} {C : BimoduleComplex k n₂} {a j a' j' : ℤ}
  {Φ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₂) → C.carrier)}

/-- The map induced on the triply graded homology by a map of Koszul cochains. -/
def HHH.mapKoszul (h : IsKoszulMap N C a j a' j' Φ) (b : ℤ) :
    HHH N a j b →ₗ[k] HHH C a' j' b :=
  (LinearMap.ker (HHH.ofCocycle N a j b)).liftQ
      (HHH.ofCocycle C a' j' b ∘ₗ Φ.restrict fun _ hφ => h.mem_tripleCocycle hφ)
      (fun φ hφ => by
        rw [LinearMap.mem_ker] at hφ ⊢
        rw [LinearMap.comp_apply, HHH.ofCocycle_eq_zero_iff]
        exact h.mem_tripleCoboundary ((HHH.ofCocycle_eq_zero_iff N φ).mp hφ)) ∘ₗ
    ((HHH.ofCocycle N a j b).quotKerEquivOfSurjective
      (HHH.ofCocycle_surjective N a j b)).symm.toLinearMap

/-- The induced map sends the class of a cocycle to the class of its image. -/
theorem HHH.mapKoszul_ofCocycle (h : IsKoszulMap N C a j a' j' Φ) (b : ℤ)
    (φ : N.tripleCocycle a j b) :
    HHH.mapKoszul h b (HHH.ofCocycle N a j b φ) =
      HHH.ofCocycle C a' j' b ⟨Φ φ.1, h.mem_tripleCocycle φ.2⟩ := by
  have h1 : ((HHH.ofCocycle N a j b).quotKerEquivOfSurjective
      (HHH.ofCocycle_surjective N a j b)).symm (HHH.ofCocycle N a j b φ) =
      Submodule.Quotient.mk φ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [HHH.mapKoszul, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.liftQ_apply]
  rfl

end MapKoszul

/-- **Direct sums of Koszul cochains.** Let `Φ₁, Ψ₁` be maps of Koszul cochains between `N`, in
the tridegrees `(a, j, ·)`, and `A`, in the tridegrees `(a₁, j₁, ·)`, and `Φ₂, Ψ₂` maps of
Koszul cochains between `N` and `B`, in the tridegrees `(a₂, j₂, ·)`, such that
`Φ₁ Ψ₁ = 1`, `Φ₂ Ψ₂ = 1`, `Φ₁ Ψ₂ = 0`, `Φ₂ Ψ₁ = 0` and `Ψ₁ Φ₁ + Ψ₂ Φ₂ = 1`. Then the triply
graded homology of `N` in tridegree `(a, j, b)` is the product of those of `A` in tridegree
`(a₁, j₁, b)` and of `B` in tridegree `(a₂, j₂, b)`. -/
theorem HHH.nonempty_linearEquiv_prod {n₁ n₂ n₃ : ℕ} (N : BimoduleComplex k n₁)
    (A : BimoduleComplex k n₂) (B : BimoduleComplex k n₃) {a j a₁ j₁ a₂ j₂ : ℤ}
    {Φ₁ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₂) → A.carrier)}
    {Ψ₁ : (Finset (Fin n₂) → A.carrier) →ₗ[k] (Finset (Fin n₁) → N.carrier)}
    {Φ₂ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₃) → B.carrier)}
    {Ψ₂ : (Finset (Fin n₃) → B.carrier) →ₗ[k] (Finset (Fin n₁) → N.carrier)}
    (hΦ₁ : IsKoszulMap N A a j a₁ j₁ Φ₁) (hΨ₁ : IsKoszulMap A N a₁ j₁ a j Ψ₁)
    (hΦ₂ : IsKoszulMap N B a j a₂ j₂ Φ₂) (hΨ₂ : IsKoszulMap B N a₂ j₂ a j Ψ₂)
    (h₁₁ : ∀ χ, Φ₁ (Ψ₁ χ) = χ) (h₂₂ : ∀ χ, Φ₂ (Ψ₂ χ) = χ) (h₁₂ : ∀ χ, Φ₁ (Ψ₂ χ) = 0)
    (h₂₁ : ∀ χ, Φ₂ (Ψ₁ χ) = 0) (hsum : ∀ φ, Ψ₁ (Φ₁ φ) + Ψ₂ (Φ₂ φ) = φ) (b : ℤ) :
    Nonempty (HHH N a j b ≃ₗ[k] HHH A a₁ j₁ b × HHH B a₂ j₂ b) := by
  refine ⟨LinearEquiv.ofLinearMap
    ((HHH.mapKoszul hΦ₁ b).prod (HHH.mapKoszul hΦ₂ b))
    ((HHH.mapKoszul hΨ₁ b).coprod (HHH.mapKoszul hΨ₂ b)) ?_ ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨χ₁, rfl⟩ := HHH.ofCocycle_surjective A a₁ j₁ b x₁
    obtain ⟨χ₂, rfl⟩ := HHH.ofCocycle_surjective B a₂ j₂ b x₂
    have e11 : (⟨Φ₁ (Ψ₁ χ₁.1), hΦ₁.mem_tripleCocycle (hΨ₁.mem_tripleCocycle χ₁.2)⟩ :
        A.tripleCocycle a₁ j₁ b) = χ₁ := Subtype.ext (h₁₁ χ₁.1)
    have e12 : (⟨Φ₁ (Ψ₂ χ₂.1), hΦ₁.mem_tripleCocycle (hΨ₂.mem_tripleCocycle χ₂.2)⟩ :
        A.tripleCocycle a₁ j₁ b) = 0 := Subtype.ext (h₁₂ χ₂.1)
    have e21 : (⟨Φ₂ (Ψ₁ χ₁.1), hΦ₂.mem_tripleCocycle (hΨ₁.mem_tripleCocycle χ₁.2)⟩ :
        B.tripleCocycle a₂ j₂ b) = 0 := Subtype.ext (h₂₁ χ₁.1)
    have e22 : (⟨Φ₂ (Ψ₂ χ₂.1), hΦ₂.mem_tripleCocycle (hΨ₂.mem_tripleCocycle χ₂.2)⟩ :
        B.tripleCocycle a₂ j₂ b) = χ₂ := Subtype.ext (h₂₂ χ₂.1)
    change (HHH.mapKoszul hΦ₁ b (HHH.mapKoszul hΨ₁ b (HHH.ofCocycle A a₁ j₁ b χ₁) +
        HHH.mapKoszul hΨ₂ b (HHH.ofCocycle B a₂ j₂ b χ₂)),
      HHH.mapKoszul hΦ₂ b (HHH.mapKoszul hΨ₁ b (HHH.ofCocycle A a₁ j₁ b χ₁) +
        HHH.mapKoszul hΨ₂ b (HHH.ofCocycle B a₂ j₂ b χ₂))) =
      (HHH.ofCocycle A a₁ j₁ b χ₁, HHH.ofCocycle B a₂ j₂ b χ₂)
    rw [map_add, map_add, HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle,
      HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle,
      HHH.mapKoszul_ofCocycle, e11, e12, e21, e22, map_zero, map_zero, add_zero, zero_add]
  · refine LinearMap.ext fun x => ?_
    obtain ⟨φ, rfl⟩ := HHH.ofCocycle_surjective N a j b x
    change HHH.mapKoszul hΨ₁ b (HHH.mapKoszul hΦ₁ b (HHH.ofCocycle N a j b φ)) +
        HHH.mapKoszul hΨ₂ b (HHH.mapKoszul hΦ₂ b (HHH.ofCocycle N a j b φ)) =
      HHH.ofCocycle N a j b φ
    rw [HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle,
      HHH.mapKoszul_ofCocycle, ← map_add]
    congr 1
    exact Subtype.ext (hsum φ.1)

section LastVariable

/-- A family indexed by the sets of `n + 1` variables is the sum of its part on the sets that
do not contain the last variable and of its part on the sets that contain it. -/
theorem BimoduleComplex.inRest_restrictFamily_add_inLast_restrictLast {n : ℕ} {V : Type}
    [AddCommGroup V] [Module k V] (φ : Finset (Fin (n + 1)) → V) :
    inRest k V (restrictFamily k V (Fin.last n) φ) + inLast k V (restrictLast k V φ) = φ := by
  refine ext_last (k := k) ?_ ?_
  · rw [map_add, restrictFamily_inRest, restrictFamily_inLast, add_zero]
  · rw [map_add, restrictLast_inRest, restrictLast_inLast, zero_add]

variable {n : ℕ} (N : BimoduleComplex k (n + 1))

/-- The restriction of the Koszul cochains to the sets that do not contain the last variable is
a map of Koszul cochains, to the cochains of the other variables. -/
theorem isKoszulMap_restrictFamily (a j : ℤ) :
    IsKoszulMap N (N.restrictVariables (Fin.last n).succAbove) a j a j
      (restrictFamily k N.carrier (Fin.last n)) where
  mem b φ hφ := restrictFamily_mem_hochschildCochain N (Fin.last n) a j b φ hφ
  mem' b φ hφ := restrictFamily_mem_hochschildCochain N (Fin.last n) a (j - 1) b φ hφ
  koszulD φ := restrictFamily_koszulD N (Fin.last n) φ
  d φ := restrictFamily_compLeft (Fin.last n) N.d φ

/-- If the last variable acts on `N` in the same way on both sides, the inclusion of the Koszul
cochains of the other variables, on the sets that do not contain it, is a map of Koszul
cochains. -/
theorem isKoszulMap_inRest (hθ : N.theta (Fin.last n) = 0) (a j : ℤ) :
    IsKoszulMap (N.restrictVariables (Fin.last n).succAbove) N a j a j
      (inRest k N.carrier) where
  mem _ _ hc := inRest_mem_hochschildCochain N hc
  mem' _ _ hc := inRest_mem_hochschildCochain N hc
  koszulD c := by
    have h0 : LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n)) c = 0 := by
      rw [hθ]
      rfl
    have h := koszulD_inRest N c
    rw [h0, map_zero, map_zero, add_zero] at h
    exact h.symm
  d c := inRest_compLeft N.d c

/-- If the last variable acts on `N` in the same way on both sides, the values of the Koszul
cochains on the sets that contain it form a map of Koszul cochains, to the tridegrees
`(a + 2, j - 1, ·)` of the other variables. -/
theorem isKoszulMap_restrictLast (hθ : N.theta (Fin.last n) = 0) (a j : ℤ) :
    IsKoszulMap N (N.restrictVariables (Fin.last n).succAbove) a j (a + 2) (j - 1)
      (restrictLast k N.carrier) where
  mem _ _ hφ := restrictLast_mem_hochschildCochain N hφ
  mem' _ _ hφ := restrictLast_mem_hochschildCochain N hφ
  koszulD φ := by
    have h0 : LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
        (restrictFamily k N.carrier (Fin.last n) φ) = 0 := by
      rw [hθ]
      rfl
    have h := restrictLast_koszulD N φ
    rw [h0, map_zero, add_zero] at h
    exact h
  d φ := restrictLast_compLeft N.d φ

/-- The inclusion of the Koszul cochains of the other variables, of the tridegrees
`(a + 2, j - 1, ·)`, on the sets that contain the last variable, is a map of Koszul
cochains. -/
theorem isKoszulMap_inLast (a j : ℤ) :
    IsKoszulMap (N.restrictVariables (Fin.last n).succAbove) N (a + 2) (j - 1) a j
      (inLast k N.carrier) where
  mem _ _ hc := inLast_mem_hochschildCochain N hc
  mem' _ _ hc := inLast_mem_hochschildCochain N hc
  koszulD c := (koszulD_inLast N c).symm
  d c := inLast_compLeft N.d c

/-- **Splitting off a variable that acts in the same way on both sides.** If the last variable
acts on `N` in the same way from the left and from the right, the triply graded homology of
`N` in tridegree `(a, j, b)` is the product of the triply graded homologies of `N` over the
other variables in the tridegrees `(a, j, b)` and `(a + 2, j - 1, b)`. -/
theorem HHH.nonempty_linearEquiv_prod_of_theta_last (hθ : N.theta (Fin.last n) = 0)
    (a j b : ℤ) :
    Nonempty (HHH N a j b ≃ₗ[k]
      HHH (N.restrictVariables (Fin.last n).succAbove) a j b ×
        HHH (N.restrictVariables (Fin.last n).succAbove) (a + 2) (j - 1) b) := by
  refine HHH.nonempty_linearEquiv_prod N _ _ (isKoszulMap_restrictFamily N a j)
    (isKoszulMap_inRest N hθ a j) (isKoszulMap_restrictLast N hθ a j) (isKoszulMap_inLast N a j)
    (fun c => restrictFamily_inRest c) (fun c => restrictLast_inLast c)
    (fun c => restrictFamily_inLast c) (fun c => restrictLast_inRest c)
    (fun φ => inRest_restrictFamily_add_inLast_restrictLast φ) b

end LastVariable

section EvalZero

variable {V : Type} [AddCommGroup V] [Module k V]

namespace BimoduleComplex

/-- Removing the constant coefficient of `y f` and dividing by `y` gives `f` back. -/
theorem divDiff_zero_mulVar (u : ℕ →₀ V) :
    divDiff (0 : V →ₗ[k] V) (mulVar (k := k) V u) = u := by
  have h := divDiff_mulVar_sub (0 : V →ₗ[k] V) u
  have h0 : Finsupp.mapRange.linearMap (0 : V →ₗ[k] V) u = 0 := by
    ext m
    simp
  rwa [h0, map_zero, sub_zero] at h

/-- The constant coefficient of `y f` is zero. -/
theorem evalVar_zero_mulVar (u : ℕ →₀ V) :
    evalVar (0 : V →ₗ[k] V) (mulVar (k := k) V u) = 0 := by
  rw [evalVar_mulVar]
  rfl

/-- A polynomial is its constant coefficient plus `y` times the quotient of the rest by `y`. -/
theorem single_evalVar_zero_add_mulVar_divDiff (u : ℕ →₀ V) :
    Finsupp.single 0 (evalVar (0 : V →ₗ[k] V) u) +
      mulVar (k := k) V (divDiff (0 : V →ₗ[k] V) u) = u := by
  have h := mulVar_divDiff_sub (0 : V →ₗ[k] V) u
  have h0 : Finsupp.mapRange.linearMap (0 : V →ₗ[k] V) (divDiff (0 : V →ₗ[k] V) u) = 0 := by
    ext m
    simp
  rw [h0, sub_zero] at h
  rw [h]
  abel

/-- The coefficient of `y ^ m` in the quotient by `y` is the coefficient of `y ^ (m + 1)`. -/
theorem divDiff_zero_apply (u : ℕ →₀ V) (m : ℕ) :
    divDiff (0 : V →ₗ[k] V) u m = u (m + 1) := by
  have h := congrArg (fun f : ℕ →₀ V => f (m + 1)) (single_evalVar_zero_add_mulVar_divDiff
    (k := k) u)
  simp only [Finsupp.add_apply, mulVar_apply_succ] at h
  rw [Finsupp.single_eq_of_ne (by omega), zero_add] at h
  exact h

end BimoduleComplex

end EvalZero

section ThetaHom

variable {n : ℕ} {M N : BimoduleComplex k n}

/-- A linear map of bidegree `(p, 0)` that commutes with the operators `m ↦ x_i m - m x_i` and
with the differentials, applied to the values of the Koszul cochains, is a map of Koszul
cochains. -/
theorem BimoduleComplex.IsThetaHom.isKoszulMap {p : ℤ} {g : M.carrier →ₗ[k] N.carrier}
    (hg : IsThetaHom M N p 0 g) (hd : ∀ m, g (M.d m) = N.d (g m)) {a a' : ℤ} (ha : a + p = a')
    (j : ℤ) : IsKoszulMap M N a j a' j (LinearMap.compLeft g (Finset (Fin n))) where
  mem b _ hφ := hg.compLeft_mem ha (add_zero b) hφ
  mem' b _ hφ := hg.compLeft_mem ha (add_zero b) hφ
  koszulD φ := (hg.koszulD_compLeft φ).symm
  d φ := by
    funext I
    simp only [LinearMap.compLeft_apply, Function.comp_apply, hd]

end ThetaHom

namespace BimoduleComplex

variable {n : ℕ} (M : BimoduleComplex k n)

/-- The complex `M[y]` as a complex of graded bimodules over the old variables. -/
abbrev extendInit : BimoduleComplex k n :=
  M.extend.restrictVariables (Fin.last n).succAbove

/-- The old variables act on `M[y]` through the coefficients. -/
theorem extendInit_theta (i : Fin n) (u : ℕ →₀ M.carrier) :
    M.extendInit.theta i u = Finsupp.mapRange.linearMap (M.theta i) u := by
  change M.extend.xl ((Fin.last n).succAbove i) u - M.extend.xr ((Fin.last n).succAbove i) u = _
  rw [Fin.succAbove_last, extend_xl_castSucc, extend_xr_castSucc]
  refine Finsupp.ext fun m => ?_
  change Finsupp.mapRange.linearMap (M.xl i) u m - Finsupp.mapRange.linearMap (M.xr i) u m = _
  simp [theta_apply]

/-- The constant coefficient is a map from `M[y]` to `M` that commutes with the operators
`m ↦ x_i m - m x_i` of the old variables. -/
theorem isThetaHom_evalVar_zero :
    IsThetaHom M.extendInit M 0 0 (evalVar (0 : M.carrier →ₗ[k] M.carrier)) where
  theta i u := (congrArg (evalVar 0) (M.extendInit_theta i u)).trans
    (evalVar_mapRange (A := 0) (B := 0) (g := M.theta i) (fun v => by simp) u)
  mem a b u hu := by
    have hu' : u ∈ M.extendPiece a b := hu
    have h := M.evalVar_mem_piece (A := 0) (fun _ _ _ _ => by simp) hu'
    rw [← add_zero a, ← add_zero b] at h
    exact h

/-- The constant polynomials form a map from `M` to `M[y]` that commutes with the operators
`m ↦ x_i m - m x_i` of the old variables. -/
theorem isThetaHom_lsingle_zero :
    IsThetaHom M M.extendInit 0 0 (Finsupp.lsingle (0 : ℕ)) where
  theta i m := ((M.extendInit_theta i (Finsupp.single 0 m)).trans
    (Finsupp.mapRange_single (f := M.theta i) (hf := map_zero _) (a := 0) (b := m))).symm
  mem a b m hm := by
    have h := M.single_mem_extendPiece 0 hm
    rw [Nat.cast_zero, mul_zero, add_zero] at h
    rw [← add_zero a, ← add_zero b] at h
    exact h

/-- Removing the constant coefficient and dividing by `y` is a map from `M[y]` to `M[y]`, of
internal degree `-2`, that commutes with the operators `m ↦ x_i m - m x_i` of the old
variables. -/
theorem isThetaHom_divDiff_zero :
    IsThetaHom M.extendInit M.extendInit (-2) 0 (divDiff (0 : M.carrier →ₗ[k] M.carrier)) where
  theta i u := (congrArg (divDiff 0) (M.extendInit_theta i u)).trans
    ((divDiff_mapRange (A := 0) (B := 0) (g := M.theta i) (fun v => by simp) u).trans
      (M.extendInit_theta i (divDiff 0 u)).symm)
  mem a b u hu := by
    have hu' : u ∈ M.extendPiece a b := hu
    have h := M.divDiff_mem_extendPiece (A := 0) (fun _ _ _ _ => by simp) hu'
    rw [sub_eq_add_neg, ← add_zero b] at h
    exact h

/-- Multiplication by `y` is a map from `M[y]` to `M[y]`, of internal degree `2`, that commutes
with the operators `m ↦ x_i m - m x_i` of the old variables. -/
theorem isThetaHom_mulVar :
    IsThetaHom M.extendInit M.extendInit 2 0 (mulVar (k := k) M.carrier) where
  theta i u := (congrArg (mulVar (k := k) M.carrier) (M.extendInit_theta i u)).trans
    ((mulVar_mapRange (M.theta i) u).trans (M.extendInit_theta i (mulVar M.carrier u)).symm)
  mem a b u hu := by
    have hu' : u ∈ M.extendPiece a b := hu
    have h := M.mulVar_mem_extendPiece hu'
    rw [← add_zero b] at h
    exact h

/-- The constant coefficient commutes with the differentials. -/
theorem evalVar_zero_extendInit_d (u : ℕ →₀ M.carrier) :
    evalVar (0 : M.carrier →ₗ[k] M.carrier) (M.extendInit.d u) =
      M.d (evalVar (0 : M.carrier →ₗ[k] M.carrier) u) :=
  evalVar_mapRange (A := 0) (B := 0) (g := M.d) (fun v => by simp) u

/-- The constant polynomials commute with the differentials. -/
theorem lsingle_zero_extendInit_d (m : M.carrier) :
    (Finsupp.lsingle (R := k) (0 : ℕ) (M.d m) : ℕ →₀ M.carrier) =
      M.extendInit.d (Finsupp.lsingle (R := k) (0 : ℕ) m : ℕ →₀ M.carrier) :=
  (Finsupp.mapRange_single (f := M.d) (hf := map_zero _) (a := 0) (b := m)).symm

/-- The quotient by `y` commutes with the differentials. -/
theorem divDiff_zero_extendInit_d (u : ℕ →₀ M.carrier) :
    divDiff (0 : M.carrier →ₗ[k] M.carrier) (M.extendInit.d u) =
      M.extendInit.d (divDiff (0 : M.carrier →ₗ[k] M.carrier) u) :=
  divDiff_mapRange (A := 0) (B := 0) (g := M.d) (fun v => by simp) u

/-- Multiplication by `y` commutes with the differentials. -/
theorem mulVar_extendInit_d (u : ℕ →₀ M.carrier) :
    mulVar (k := k) M.carrier (M.extendInit.d u) =
      M.extendInit.d (mulVar (k := k) M.carrier u) :=
  mulVar_mapRange M.d u

end BimoduleComplex

section Extend

variable {n : ℕ} (M : BimoduleComplex k n)

/-- **`M[y] = M ⊕ y M[y]` over the old variables.** The triply graded homology of `M[y]` over
the old variables in internal degree `a` is the product of the triply graded homology of `M`
in internal degree `a` and of that of `M[y]` in internal degree `a - 2`. -/
theorem HHH.nonempty_linearEquiv_prod_extendInit (a j b : ℤ) :
    Nonempty (HHH M.extendInit a j b ≃ₗ[k] HHH M a j b × HHH M.extendInit (a - 2) j b) := by
  refine HHH.nonempty_linearEquiv_prod M.extendInit M M.extendInit
    (M.isThetaHom_evalVar_zero.isKoszulMap M.evalVar_zero_extendInit_d (add_zero a) j)
    (M.isThetaHom_lsingle_zero.isKoszulMap M.lsingle_zero_extendInit_d (add_zero a) j)
    (M.isThetaHom_divDiff_zero.isKoszulMap M.divDiff_zero_extendInit_d
      (sub_eq_add_neg a 2).symm j)
    (M.isThetaHom_mulVar.isKoszulMap M.mulVar_extendInit_d (sub_add_cancel a 2) j)
    (fun χ => ?_) (fun χ => ?_) (fun χ => ?_) (fun χ => ?_) (fun φ => ?_) b
  · funext I
    exact evalVar_single_zero 0 (χ I)
  · funext I
    exact divDiff_zero_mulVar (χ I)
  · funext I
    exact evalVar_zero_mulVar (χ I)
  · funext I
    exact divDiff_single_zero 0 (χ I)
  · funext I
    exact single_evalVar_zero_add_mulVar_divDiff (φ I)

/-- A cocycle of `M[y]` over the old variables represents the zero class of the triply graded
homology as soon as its quotient by `y` does, if the triply graded homology of `M` vanishes in
the tridegree of the cocycle. -/
theorem BimoduleComplex.mem_tripleCoboundary_extendInit_of_divDiff {a j b : ℤ}
    (hM : Subsingleton (HHH M a j b)) {φ : Finset (Fin n) → M.extendInit.carrier}
    (hφ : φ ∈ M.extendInit.tripleCocycle a j b)
    (h : LinearMap.compLeft (divDiff (0 : M.carrier →ₗ[k] M.carrier)) (Finset (Fin n)) φ ∈
      M.extendInit.tripleCoboundary (a - 2) j b) :
    φ ∈ M.extendInit.tripleCoboundary a j b := by
  have hK1 := M.isThetaHom_evalVar_zero.isKoszulMap M.evalVar_zero_extendInit_d (add_zero a) j
  have hK2 := M.isThetaHom_lsingle_zero.isKoszulMap M.lsingle_zero_extendInit_d (add_zero a) j
  have hK4 := M.isThetaHom_mulVar.isKoszulMap M.mulVar_extendInit_d (sub_add_cancel a 2) j
  have h1 := hK1.mem_tripleCocycle hφ
  have h2 : LinearMap.compLeft (evalVar (0 : M.carrier →ₗ[k] M.carrier)) (Finset (Fin n)) φ ∈
      M.tripleCoboundary a j b :=
    (HHH.ofCocycle_eq_zero_iff M ⟨_, h1⟩).mp (Subsingleton.elim _ _)
  have h3 := hK2.mem_tripleCoboundary h2
  have h4 := hK4.mem_tripleCoboundary h
  have e : φ = LinearMap.compLeft (Finsupp.lsingle (R := k) (0 : ℕ)) (Finset (Fin n))
        (LinearMap.compLeft (evalVar (0 : M.carrier →ₗ[k] M.carrier)) (Finset (Fin n)) φ) +
      LinearMap.compLeft (mulVar (k := k) M.carrier) (Finset (Fin n))
        (LinearMap.compLeft (divDiff (0 : M.carrier →ₗ[k] M.carrier)) (Finset (Fin n)) φ) := by
    funext I
    exact (single_evalVar_zero_add_mulVar_divDiff (φ I)).symm
  rw [e]
  exact add_mem h3 h4

/-- **Vanishing.** If the triply graded homology of `M` vanishes in the internal degrees
`a, a - 2, a - 4, …`, then the triply graded homology of `M[y]` over the old variables vanishes
in internal degree `a`. -/
theorem HHH.subsingleton_extendInit {a j b : ℤ}
    (hM : ∀ i : ℕ, Subsingleton (HHH M (a - 2 * i) j b)) :
    Subsingleton (HHH M.extendInit a j b) := by
  have key : ∀ D : ℕ, ∀ a : ℤ, (∀ i : ℕ, Subsingleton (HHH M (a - 2 * i) j b)) →
      ∀ φ : Finset (Fin n) → (ℕ →₀ M.carrier), φ ∈ M.extendInit.tripleCocycle a j b →
        (∀ I m, D ≤ m → φ I m = 0) → φ ∈ M.extendInit.tripleCoboundary a j b := by
    intro D
    induction D with
    | zero =>
      intro a _ φ _ h0
      have : φ = 0 := by
        funext I
        exact Finsupp.ext fun m => h0 I m (Nat.zero_le m)
      rw [this]
      exact zero_mem _
    | succ D ih =>
      intro a hM φ hφ h0
      have hK3 := M.isThetaHom_divDiff_zero.isKoszulMap M.divDiff_zero_extendInit_d
        (sub_eq_add_neg a 2).symm j
      have hM0 : Subsingleton (HHH M a j b) := by
        have := hM 0
        rwa [Nat.cast_zero, mul_zero, sub_zero] at this
      refine M.mem_tripleCoboundary_extendInit_of_divDiff hM0 hφ
        (ih (a - 2) (fun i => ?_) _ (hK3.mem_tripleCocycle hφ) (fun I m hm => ?_))
      · have := hM (i + 1)
        rwa [show a - 2 * ((i + 1 : ℕ) : ℤ) = a - 2 - 2 * i by push_cast; ring] at this
      · show divDiff (0 : M.carrier →ₗ[k] M.carrier) (φ I) m = 0
        rw [divDiff_zero_apply]
        exact h0 I (m + 1) (by omega)
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : HHH M.extendInit a j b, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨φ, rfl⟩ := HHH.ofCocycle_surjective M.extendInit a j b x
  rw [HHH.ofCocycle_eq_zero_iff]
  let ψ : Finset (Fin n) → (ℕ →₀ M.carrier) := φ.1
  refine key (Finset.univ.sup fun I => (ψ I).support.sup id + 1) a hM ψ φ.2 (fun I m hm => ?_)
  by_contra hne
  have h1 : m ∈ (ψ I).support := Finsupp.mem_support_iff.mpr hne
  have h2 : m ≤ (ψ I).support.sup id := Finset.le_sup (f := id) h1
  have h3 : (ψ I).support.sup id + 1 ≤ Finset.univ.sup fun I => (ψ I).support.sup id + 1 :=
    Finset.le_sup (f := fun I => (ψ I).support.sup id + 1) (Finset.mem_univ I)
  omega

/-- If the triply graded homology of `M` is even and free and vanishes, for every Hochschild
and homological degree, in all sufficiently small internal degrees, then the same holds for
`M[y]` over the old variables, and its rank in internal degree `a` is the rank of that of `M`
in internal degree `a` plus its rank in internal degree `a - 2`. -/
theorem HHH.isEvenFree_extendInit [Nontrivial k]
    (hM : ∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ → Subsingleton (HHH M a j b))
    (hE : HHH.IsEvenFree M) :
    HHH.IsEvenFree M.extendInit ∧
      (∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ → Subsingleton (HHH M.extendInit a j b)) ∧
      ∀ a j b : ℤ, Module.finrank k (HHH M.extendInit a j b) =
        Module.finrank k (HHH M a j b) + Module.finrank k (HHH M.extendInit (a - 2) j b) := by
  have hvan : ∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ →
      Subsingleton (HHH M.extendInit a j b) := by
    intro j b
    obtain ⟨a₀, h⟩ := hM j b
    refine ⟨a₀, fun a ha => HHH.subsingleton_extendInit M fun i => h _ ?_⟩
    have : (0 : ℤ) ≤ 2 * (i : ℤ) := by positivity
    omega
  have key : ∀ j b a : ℤ, Module.Free k (HHH M.extendInit a j b) ∧
      Module.Finite k (HHH M.extendInit a j b) := by
    intro j b
    obtain ⟨a₀, h⟩ := hvan j b
    have step : ∀ m : ℕ, ∀ a : ℤ, a < a₀ + m →
        Module.Free k (HHH M.extendInit a j b) ∧ Module.Finite k (HHH M.extendInit a j b) := by
      intro m
      induction m with
      | zero =>
        intro a ha
        have := h a (by simpa using ha)
        exact ⟨inferInstance, inferInstance⟩
      | succ m ih =>
        intro a ha
        obtain ⟨i1, i2⟩ := ih (a - 2) (by push_cast at ha; omega)
        obtain ⟨e⟩ := HHH.nonempty_linearEquiv_prod_extendInit M a j b
        have i3 := (hE a j b).1
        have i4 := (hE a j b).2.1
        exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    intro a
    exact step (a - a₀ + 1).toNat a (by omega)
  refine ⟨fun a j b => ⟨(key j b a).1, (key j b a).2, fun hb => ?_⟩, hvan, fun a j b => ?_⟩
  · exact HHH.subsingleton_extendInit M fun i => (hE _ j b).2.2 hb
  · obtain ⟨e⟩ := HHH.nonempty_linearEquiv_prod_extendInit M a j b
    have i1 := (key j b (a - 2)).1
    have i2 := (key j b (a - 2)).2
    have i3 := (hE a j b).1
    have i4 := (hE a j b).2.1
    rw [e.finrank_eq, Module.finrank_prod]

/-- **Adding a free strand** (rule (E) of the computation of Elias and Hogancamp). Let `M` be a
complex of graded bimodules whose triply graded homology is even and free and vanishes, for
every Hochschild and homological degree, in all sufficiently small internal degrees. Then the
same holds for `M[y]`, the complex `M` with a variable added that acts in the same way on both
sides, and

`rank HHH M[y] (a, j, b) = rank HHH M[y] (a - 2, j, b) + rank HHH M (a, j, b)
  + rank HHH M (a + 2, j - 1, b)`,

that is, the Poincaré series of `M[y]` is that of `M` times `(1 + A Q⁻²) / (1 - Q²)`. -/
theorem HHH.isEvenFree_extend [Nontrivial k]
    (hM : ∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ → Subsingleton (HHH M a j b))
    (hE : HHH.IsEvenFree M) :
    HHH.IsEvenFree M.extend ∧
      (∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ → Subsingleton (HHH M.extend a j b)) ∧
      ∀ a j b : ℤ, Module.finrank k (HHH M.extend a j b) =
        Module.finrank k (HHH M.extend (a - 2) j b) + Module.finrank k (HHH M a j b) +
          Module.finrank k (HHH M (a + 2) (j - 1) b) := by
  obtain ⟨hX, hXv, hXr⟩ := HHH.isEvenFree_extendInit M hM hE
  have hθ : M.extend.theta (Fin.last n) = 0 := by
    rw [theta, M.extend_xl_last_eq_xr_last, sub_self]
  have hsplit : ∀ a j b : ℤ, Nonempty (HHH M.extend a j b ≃ₗ[k]
      HHH M.extendInit a j b × HHH M.extendInit (a + 2) (j - 1) b) :=
    fun a j b => HHH.nonempty_linearEquiv_prod_of_theta_last M.extend hθ a j b
  refine ⟨fun a j b => ?_, fun j b => ?_, fun a j b => ?_⟩
  · obtain ⟨e⟩ := hsplit a j b
    have i1 := (hX a j b).1
    have i2 := (hX a j b).2.1
    have i3 := (hX (a + 2) (j - 1) b).1
    have i4 := (hX (a + 2) (j - 1) b).2.1
    refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb => ?_⟩
    have := (hX a j b).2.2 hb
    have := (hX (a + 2) (j - 1) b).2.2 hb
    exact e.toEquiv.subsingleton
  · obtain ⟨a₁, h₁⟩ := hXv j b
    obtain ⟨a₂, h₂⟩ := hXv (j - 1) b
    refine ⟨min a₁ (a₂ - 2), fun a ha => ?_⟩
    obtain ⟨e⟩ := hsplit a j b
    have := h₁ a (by omega)
    have := h₂ (a + 2) (by omega)
    exact e.toEquiv.subsingleton
  · obtain ⟨e1⟩ := hsplit a j b
    obtain ⟨e2⟩ := hsplit (a - 2) j b
    have i1 := (hX a j b).1
    have i2 := (hX a j b).2.1
    have i3 := (hX (a + 2) (j - 1) b).1
    have i4 := (hX (a + 2) (j - 1) b).2.1
    have i5 := (hX (a - 2) j b).1
    have i6 := (hX (a - 2) j b).2.1
    have i7 := (hX (a - 2 + 2) (j - 1) b).1
    have i8 := (hX (a - 2 + 2) (j - 1) b).2.1
    rw [e1.finrank_eq, Module.finrank_prod, e2.finrank_eq, Module.finrank_prod, hXr a j b,
      hXr (a + 2) (j - 1) b, show a + 2 - 2 = a - 2 + 2 by ring]
    ring

end Extend

end Soergel
