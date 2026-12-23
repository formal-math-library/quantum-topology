import Canon.Lemmas.Soergel.KoszulLast
import Canon.Lemmas.Soergel.KoszulRetract

/-!
# Removing the last variable from the triply graded homology

Let `N` be a complex of graded bimodules over the polynomial ring in `n + 1` variables, `θ` the
operator `m ↦ x m - m x` of its last variable `x`, and `C` a complex over the first `n`
variables. The Koszul complex of `N` is the cone of `θ` on the Koszul complex of the first `n`
variables of `N`. This file gives two criteria for the triply graded homology of `N` to be
that of `C`, by elimination of the part of `N` on which `θ` is invertible:

* `Soergel.HHH.nonempty_linearEquiv_of_rest`: `C` is a retract of `N` on which `θ` vanishes, and
  the homology of `N` in tridegree `(a, j, b)` is that of `C` in the same tridegree;
* `Soergel.HHH.nonempty_linearEquiv_of_last`: `C` is a retract of `N` through which `θ`
  vanishes, and the homology of `N` in tridegree `(a, j, b)` is that of `C` in tridegree
  `(a + 2, j - 1, b)`.

The maps involved commute with the operators `m ↦ x_i m - m x_i` of the first `n` variables
only, and they are inverse to each other up to `θ` and up to homotopy.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

variable (N : BimoduleComplex k (n + 1))

/-- For a Koszul cocycle, the operator `m ↦ x m - m x` of the last variable `x` applied to the
values on the sets that do not contain `x` is a Koszul coboundary of the first variables. -/
theorem compLeft_theta_last_restrictFamily {φ : Finset (Fin (n + 1)) → N.carrier}
    (hφ : N.koszulD φ = 0) :
    LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
        (restrictFamily k N.carrier (Fin.last n) φ) =
      N.koszulDInit (signFamily k N.carrier (restrictLast k N.carrier φ)) := by
  have h := restrictLast_koszulD N φ
  rw [hφ, map_zero] at h
  have h2 := congrArg (signFamily k N.carrier) h
  rw [map_zero, map_add, signFamily_signFamily] at h2
  rw [koszulDInit_signFamily]
  exact (eq_neg_of_add_eq_zero_right h2.symm)

/-- For a Koszul cocycle `φ` and a linear map `β` that commutes with the operators
`m ↦ x_i m - m x_i` of the first variables, the Koszul differential of the family `± β ∘ φ` of
the values of `φ` on the sets that contain the last variable `x`, placed on the sets that do not
contain `x`: it is `β ∘ θ ∘ φ` on the sets that do not contain `x` and `θ ∘ β ∘ φ` on the sets
that contain `x`, where `θ` is the operator `m ↦ x m - m x`. -/
theorem koszulD_inRest_compLeft_signFamily_restrictLast {p q : ℤ}
    {β : N.carrier →ₗ[k] N.carrier}
    (hβ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N.restrictVariables (Fin.last n).succAbove) p q β)
    {φ : Finset (Fin (n + 1)) → N.carrier} (hφ : N.koszulD φ = 0) :
    N.koszulD (inRest k N.carrier (LinearMap.compLeft β (Finset (Fin n))
        (signFamily k N.carrier (restrictLast k N.carrier φ)))) =
      inRest k N.carrier (LinearMap.compLeft β (Finset (Fin n))
        (LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
          (restrictFamily k N.carrier (Fin.last n) φ))) +
      inLast k N.carrier (LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
        (LinearMap.compLeft β (Finset (Fin n)) (restrictLast k N.carrier φ))) := by
  rw [koszulD_inRest, hβ.koszulDInit_compLeft_init, compLeft_theta_last_restrictFamily N hφ,
    ← signFamily_compLeft, ← signFamily_compLeft, signFamily_signFamily]

end BimoduleComplex

/-- **Removing the last variable, first case.** Let `N` be a complex of graded bimodules over
`n + 1` variables, `θ` the operator `m ↦ x m - m x` of its last variable and `C` a complex over
`n` variables. Let `π : N → C`, `ι : C → N`, `γ : N → C` and `β, h : N → N` be linear maps which
commute with the operators `m ↦ x_i m - m x_i` of the first `n` variables, of bidegrees `(0, 0)`,
`(0, 0)`, `(-2, 1)`, `(-2, 0)` and `(0, -1)`, such that `θ ι = 0`, `h θ = 0`, `π ι = 1`,
`d ι = ι d`, `π d - d π = γ θ`, `1 - ι π = β θ` and `1 - (d h + h d) = θ β`. Then the triply
graded homology of `N` is that of `C`, in every tridegree. -/
theorem HHH.nonempty_linearEquiv_of_rest (N : BimoduleComplex k (n + 1))
    (C : BimoduleComplex k n) (π γ : N.carrier →ₗ[k] C.carrier) (ι : C.carrier →ₗ[k] N.carrier)
    (β h : N.carrier →ₗ[k] N.carrier)
    (hπ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hι : IsThetaHom C (N.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hγ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove) C (-2) 1 γ)
    (hβ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N.restrictVariables (Fin.last n).succAbove) (-2) 0 β)
    (hh : IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N.restrictVariables (Fin.last n).succAbove) 0 (-1) h)
    (hθι : ∀ c, N.theta (Fin.last n) (ι c) = 0)
    (hhθ : ∀ x, h (N.theta (Fin.last n) x) = 0)
    (hπι : ∀ c, π (ι c) = c)
    (hιd : ∀ c, N.d (ι c) = ι (C.d c))
    (hπd : ∀ x, π (N.d x) - C.d (π x) = γ (N.theta (Fin.last n) x))
    (hιπ : ∀ x, x - ι (π x) = β (N.theta (Fin.last n) x))
    (hdh : ∀ x, x - (N.d (h x) + h (N.d x)) = N.theta (Fin.last n) (β x))
    (a j b : ℤ) : Nonempty (HHH N a j b ≃ₗ[k] HHH C a j b) := by
  refine HHH.nonempty_linearEquiv_of_retract N C a a j j
    (LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictFamily k N.carrier (Fin.last n))
    (inRest k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n)))
    (inLast k N.carrier ∘ₗ LinearMap.compLeft h (Finset (Fin n)) ∘ₗ restrictLast k N.carrier)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b
  · intro b φ hφ
    exact hπ.compLeft_mem (add_zero a) (add_zero b)
      (restrictFamily_mem_hochschildCochain N (Fin.last n) a j b φ hφ)
  · intro b φ hφ
    exact hπ.compLeft_mem (add_zero a) (add_zero b)
      (restrictFamily_mem_hochschildCochain N (Fin.last n) a (j - 1) b φ hφ)
  · intro b χ hχ
    exact inRest_mem_hochschildCochain N (hι.compLeft_mem (add_zero a) (add_zero b) hχ)
  · intro b χ hχ
    exact inRest_mem_hochschildCochain N (hι.compLeft_mem (add_zero a) (add_zero b) hχ)
  · intro b φ hφ
    exact inLast_mem_hochschildCochain N (hh.compLeft_mem (add_zero (a + 2))
      (sub_eq_add_neg b 1).symm (restrictLast_mem_hochschildCochain N hφ))
  · intro b φ hφ
    exact inLast_mem_hochschildCochain N (hh.compLeft_mem (add_zero (a + 2))
      (sub_eq_add_neg b 1).symm (restrictLast_mem_hochschildCochain N hφ))
  · intro φ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictFamily_last_koszulD,
      hπ.koszulD_compLeft_init]
  · intro χ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulD_inRest, hι.koszulDInit_compLeft]
    have h0 : LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
        (LinearMap.compLeft ι (Finset (Fin n)) χ) = 0 := funext fun J => hθι (χ J)
    rw [h0, map_zero, map_zero, add_zero]
  · intro φ
    have h0 : LinearMap.compLeft h (Finset (Fin n))
        (LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
          (restrictFamily k N.carrier (Fin.last n) φ)) = 0 :=
      funext fun J => hhθ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      koszulD_inLast, hh.koszulDInit_compLeft_init, restrictLast_koszulD, map_add,
      ← signFamily_compLeft, h0, map_zero, add_zero]
  · intro b φ hφ
    have hφ0 : N.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
    have hφ1 := (Submodule.mem_inf.mp hφ).1
    refine ⟨LinearMap.compLeft γ (Finset (Fin n))
      (signFamily k N.carrier (restrictLast k N.carrier φ)), ?_, ?_⟩
    · exact hγ.compLeft_mem (by ring) rfl (signFamily_mem_hochschildCochain
        (N.restrictVariables (Fin.last n).succAbove) (restrictLast_mem_hochschildCochain N hφ1))
    · rw [hγ.koszulD_compLeft_init, ← compLeft_theta_last_restrictFamily N hφ0]
      funext J
      exact (hπd _).symm
  · intro b χ _
    have h0 : (inRest k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n)))
          (LinearMap.compLeft C.d (Finset (Fin n)) χ) -
        LinearMap.compLeft N.d (Finset (Fin (n + 1)))
          ((inRest k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n))) χ) = 0 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← inRest_compLeft, sub_eq_zero]
      congr 1
      funext J
      exact (hιd _).symm
    rw [h0]
    exact zero_mem _
  · intro b χ _
    have h0 : (LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictFamily k N.carrier (Fin.last n))
        ((inRest k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n))) χ) - χ = 0 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictFamily_inRest, sub_eq_zero]
      funext J
      exact hπι _
    rw [h0]
    exact zero_mem _
  · intro b φ hφ
    have hφ0 : N.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
    have hφ1 := (Submodule.mem_inf.mp hφ).1
    refine ⟨inRest k N.carrier (LinearMap.compLeft β (Finset (Fin n))
      (signFamily k N.carrier (restrictLast k N.carrier φ))), ?_, ?_⟩
    · exact inRest_mem_hochschildCochain N (hβ.compLeft_mem (by ring) (add_zero b)
        (signFamily_mem_hochschildCochain (N.restrictVariables (Fin.last n).succAbove)
          (restrictLast_mem_hochschildCochain N hφ1)))
    · rw [koszulD_inRest_compLeft_signFamily_restrictLast N hβ hφ0]
      refine ext_last (k := k) ?_ ?_
      · simp only [map_add, map_sub, LinearMap.comp_apply, restrictFamily_inRest,
          restrictFamily_inLast, restrictFamily_compLeft, map_zero, add_zero, sub_zero]
        funext J
        exact (hιπ _).symm
      · simp only [map_add, map_sub, LinearMap.comp_apply, restrictLast_inRest,
          restrictLast_inLast, restrictLast_compLeft, zero_add, sub_zero]
        funext J
        exact (hdh _).symm

/-- **Removing the last variable, second case.** Let `N` be a complex of graded bimodules over
`n + 1` variables, `θ` the operator `m ↦ x m - m x` of its last variable and `C` a complex over
`n` variables. Let `π : N → C`, `ι, κ : C → N` and `β, η : N → N` be linear maps which commute
with the operators `m ↦ x_i m - m x_i` of the first `n` variables, of bidegrees `(0, 0)`,
`(0, 0)`, `(-2, 1)`, `(-2, 0)` and `(0, -1)`, such that `π θ = 0`, `θ η = 0`, `π ι = 1`,
`π d = d π`, `d ι - ι d = θ κ`, `1 - ι π = θ β` and `1 - (d η + η d) = β θ`. Then the triply
graded homology of `N` in tridegree `(a, j, b)` is that of `C` in tridegree
`(a + 2, j - 1, b)`. -/
theorem HHH.nonempty_linearEquiv_of_last (N : BimoduleComplex k (n + 1))
    (C : BimoduleComplex k n) (π : N.carrier →ₗ[k] C.carrier) (ι κ : C.carrier →ₗ[k] N.carrier)
    (β η : N.carrier →ₗ[k] N.carrier)
    (hπ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hι : IsThetaHom C (N.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hκ : IsThetaHom C (N.restrictVariables (Fin.last n).succAbove) (-2) 1 κ)
    (hβ : IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N.restrictVariables (Fin.last n).succAbove) (-2) 0 β)
    (hη : IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N.restrictVariables (Fin.last n).succAbove) 0 (-1) η)
    (hπθ : ∀ x, π (N.theta (Fin.last n) x) = 0)
    (hθη : ∀ x, N.theta (Fin.last n) (η x) = 0)
    (hπι : ∀ c, π (ι c) = c)
    (hπd : ∀ x, π (N.d x) = C.d (π x))
    (hιd : ∀ c, N.d (ι c) - ι (C.d c) = N.theta (Fin.last n) (κ c))
    (hιπ : ∀ x, x - ι (π x) = N.theta (Fin.last n) (β x))
    (hdη : ∀ x, x - (N.d (η x) + η (N.d x)) = β (N.theta (Fin.last n) x))
    (a j b : ℤ) : Nonempty (HHH N a j b ≃ₗ[k] HHH C (a + 2) (j - 1) b) := by
  refine HHH.nonempty_linearEquiv_of_retract N C a (a + 2) j (j - 1)
    (LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictLast k N.carrier)
    (inLast k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n)))
    (inRest k N.carrier ∘ₗ LinearMap.compLeft η (Finset (Fin n)) ∘ₗ
      restrictFamily k N.carrier (Fin.last n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b
  · intro b φ hφ
    exact hπ.compLeft_mem (add_zero (a + 2)) (add_zero b)
      (restrictLast_mem_hochschildCochain N hφ)
  · intro b φ hφ
    exact hπ.compLeft_mem (add_zero (a + 2)) (add_zero b)
      (restrictLast_mem_hochschildCochain N hφ)
  · intro b χ hχ
    exact inLast_mem_hochschildCochain N (hι.compLeft_mem (add_zero (a + 2)) (add_zero b) hχ)
  · intro b χ hχ
    exact inLast_mem_hochschildCochain N (hι.compLeft_mem (add_zero (a + 2)) (add_zero b) hχ)
  · intro b φ hφ
    exact inRest_mem_hochschildCochain N (hη.compLeft_mem (add_zero a)
      (sub_eq_add_neg b 1).symm (restrictFamily_mem_hochschildCochain N (Fin.last n) a j b φ hφ))
  · intro b φ hφ
    exact inRest_mem_hochschildCochain N (hη.compLeft_mem (add_zero a)
      (sub_eq_add_neg b 1).symm
      (restrictFamily_mem_hochschildCochain N (Fin.last n) a (j - 1) b φ hφ))
  · intro φ
    have h0 : LinearMap.compLeft π (Finset (Fin n))
        (LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
          (restrictFamily k N.carrier (Fin.last n) φ)) = 0 :=
      funext fun J => hπθ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictLast_koszulD, map_add,
      ← signFamily_compLeft, h0, map_zero, add_zero, hπ.koszulD_compLeft_init]
  · intro χ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulD_inLast, hι.koszulDInit_compLeft]
  · intro φ
    have h0 : LinearMap.compLeft (N.theta (Fin.last n)) (Finset (Fin n))
        (LinearMap.compLeft η (Finset (Fin n))
          (restrictFamily k N.carrier (Fin.last n) φ)) = 0 :=
      funext fun J => hθη _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      koszulD_inRest, hη.koszulDInit_compLeft_init, restrictFamily_last_koszulD, h0, map_zero,
      map_zero, add_zero]
  · intro b φ _
    have h0 : (LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictLast k N.carrier)
          (LinearMap.compLeft N.d (Finset (Fin (n + 1))) φ) -
        LinearMap.compLeft C.d (Finset (Fin n))
          ((LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictLast k N.carrier) φ) = 0 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictLast_compLeft, sub_eq_zero]
      funext J
      exact hπd _
    rw [h0]
    exact zero_mem _
  · intro b χ hχ
    have hχ0 : C.koszulD χ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hχ).2
    have hχ1 := (Submodule.mem_inf.mp hχ).1
    have hmem : inRest k N.carrier (signFamily k N.carrier
        (LinearMap.compLeft κ (Finset (Fin n)) χ)) ∈ N.hochschildCochain a (j - 1) (b + 1) :=
      inRest_mem_hochschildCochain N (signFamily_mem_hochschildCochain
        (N.restrictVariables (Fin.last n).succAbove) (hκ.compLeft_mem (by ring) rfl hχ1))
    have heq : N.koszulD (inRest k N.carrier (signFamily k N.carrier
        (LinearMap.compLeft κ (Finset (Fin n)) χ))) =
        -((inLast k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n)))
            (LinearMap.compLeft C.d (Finset (Fin n)) χ) -
          LinearMap.compLeft N.d (Finset (Fin (n + 1)))
            ((inLast k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n))) χ)) := by
      rw [koszulD_inRest, koszulDInit_signFamily, hκ.koszulDInit_compLeft, hχ0, map_zero,
        map_zero, neg_zero, map_zero, zero_add, ← signFamily_compLeft, signFamily_signFamily,
        LinearMap.comp_apply, LinearMap.comp_apply, ← inLast_compLeft, ← map_sub, ← map_neg]
      congr 1
      funext J
      rw [Pi.neg_apply, Pi.sub_apply, neg_sub]
      exact (hιd _).symm
    have h1 : N.koszulD (inRest k N.carrier (signFamily k N.carrier
        (LinearMap.compLeft κ (Finset (Fin n)) χ))) ∈ N.hochschildCoboundary a j (b + 1) :=
      ⟨_, hmem, rfl⟩
    rw [heq] at h1
    exact (neg_mem_iff.mp h1)
  · intro b χ _
    have h0 : (LinearMap.compLeft π (Finset (Fin n)) ∘ₗ restrictLast k N.carrier)
        ((inLast k N.carrier ∘ₗ LinearMap.compLeft ι (Finset (Fin n))) χ) - χ = 0 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictLast_inLast, sub_eq_zero]
      funext J
      exact hπι _
    rw [h0]
    exact zero_mem _
  · intro b φ hφ
    have hφ0 : N.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
    have hφ1 := (Submodule.mem_inf.mp hφ).1
    refine ⟨inRest k N.carrier (LinearMap.compLeft β (Finset (Fin n))
      (signFamily k N.carrier (restrictLast k N.carrier φ))), ?_, ?_⟩
    · exact inRest_mem_hochschildCochain N (hβ.compLeft_mem (by ring) (add_zero b)
        (signFamily_mem_hochschildCochain (N.restrictVariables (Fin.last n).succAbove)
          (restrictLast_mem_hochschildCochain N hφ1)))
    · rw [koszulD_inRest_compLeft_signFamily_restrictLast N hβ hφ0]
      refine ext_last (k := k) ?_ ?_
      · simp only [map_add, map_sub, LinearMap.comp_apply, restrictFamily_inRest,
          restrictFamily_inLast, restrictFamily_compLeft, add_zero, sub_zero]
        funext J
        exact (hdη _).symm
      · simp only [map_add, map_sub, LinearMap.comp_apply, restrictLast_inRest,
          restrictLast_inLast, restrictLast_compLeft, map_zero, zero_add, sub_zero]
        funext J
        exact (hιπ _).symm

end Soergel
