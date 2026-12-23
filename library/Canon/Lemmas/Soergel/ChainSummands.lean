import Canon.Lemmas.Soergel.ExtendHomology
import Canon.Lemmas.Soergel.NullHom

/-!
# Triply graded homology of a finite direct sum of shifts

If chain maps of internal degrees `-d e` from `N` to `C` and of degrees `d e` back, `e` in a
finite type, exhibit `N` as the direct sum of the shifts of `C`, the triply graded homology of `N`
in tridegree `(a, j, b)` is the product of those of `C` in tridegrees `(a - d e, j, b)`.

## Main results

* `Soergel.BimoduleComplex.IsChainMap.isKoszulMap`: a chain map of any internal degree is a map
  of Koszul cochains.
* `Soergel.HHH.nonempty_linearEquiv_pi`: the homology of a direct sum of shifts.
* `Soergel.HHH.nonempty_linearEquiv_pi_tensorLeft`: the same after tensoring on the left.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A chain map of internal degree `p` and homological degree zero, applied to the values, is a
map of Koszul cochains from internal degree `a` to internal degree `a + p`. -/
theorem BimoduleComplex.IsChainMap.isKoszulMap {M N : BimoduleComplex k n} {p : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N p 0 f) {a a' : ℤ} (h : a + p = a')
    (j : ℤ) : IsKoszulMap M N a j a' j (LinearMap.compLeft f (Finset (Fin n))) := by
  have hmem : ∀ (j b : ℤ) (φ : Finset (Fin n) → M.carrier), φ ∈ M.hochschildCochain a j b →
      LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCochain a' j b := by
    intro j b φ hφ I
    refine ⟨?_, fun hI => by
      rw [LinearMap.compLeft_apply, Function.comp_apply, (hφ I).2 hI, map_zero]⟩
    have := hf.mem _ _ _ (hφ I).1
    rwa [add_zero, show a + 2 * j + p = a' + 2 * j by omega] at this
  refine ⟨hmem j, hmem (j - 1), fun φ => ?_, fun φ => funext fun I => hf.comm (φ I)⟩
  funext I
  rw [LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, theta_apply, theta_apply, map_sub, hf.xl, hf.xr]
  rfl


/-- **The homology of a direct sum of shifts.** Chain maps `π e : N → C` of internal degree
`-d e` and `ι e : C → N` of internal degree `d e` with `π e ι e' = δ` and `∑ ι e π e = 1` identify
the triply graded homology of `N` with the product of those of the shifts of `C`. -/
theorem HHH.nonempty_linearEquiv_pi {N C : BimoduleComplex k n} {E : Type} [Fintype E]
    [DecidableEq E] (d : E → ℤ) (π : E → N.carrier →ₗ[k] C.carrier)
    (ι : E → C.carrier →ₗ[k] N.carrier) (hπ : ∀ e, IsChainMap N C (-d e) 0 (π e))
    (hι : ∀ e, IsChainMap C N (d e) 0 (ι e))
    (hδ : ∀ e e' x, π e (ι e' x) = if e = e' then x else 0)
    (hsum : ∀ x, ∑ e, ι e (π e x) = x) (a j b : ℤ) :
    Nonempty (HHH N a j b ≃ₗ[k] ((e : E) → HHH C (a - d e) j b)) := by
  have hP := fun e => (hπ e).isKoszulMap (show a + -d e = a - d e by ring) j
  have hI := fun e => (hι e).isKoszulMap (show a - d e + d e = a by ring) j
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.pi fun e => HHH.mapKoszul (hP e) b)
    (∑ e, HHH.mapKoszul (hI e) b ∘ₗ LinearMap.proj e) ?_ ?_⟩
  · refine LinearMap.ext fun x => funext fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply,
      LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.proj_apply]
    rw [Finset.sum_eq_single e]
    · obtain ⟨φ, hφ⟩ := HHH.ofCocycle_surjective C (a - d e) j b (x e)
      rw [← hφ, HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle]
      exact congrArg _ (Subtype.ext (funext fun I =>
        (hδ e e (φ.1 I)).trans (if_pos rfl)))
    · intro e' _ hne
      obtain ⟨φ, hφ⟩ := HHH.ofCocycle_surjective C (a - d e') j b (x e')
      rw [← hφ, HHH.mapKoszul_ofCocycle, HHH.mapKoszul_ofCocycle]
      have h0 : ∀ ψ : C.tripleCocycle (a - d e) j b, ψ.1 = 0 →
          HHH.ofCocycle C (a - d e) j b ψ = 0 := fun ψ hψ => by
        rw [show ψ = 0 from Subtype.ext hψ, map_zero]
      exact h0 _ (funext fun I => (hδ e e' (φ.1 I)).trans (if_neg (Ne.symm hne)))
    · exact fun h => absurd (Finset.mem_univ e) h
  · refine LinearMap.ext fun x => ?_
    obtain ⟨φ, rfl⟩ := HHH.ofCocycle_surjective N a j b x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, HHH.mapKoszul_ofCocycle]
    rw [← map_sum]
    refine congrArg _ (Subtype.ext (funext fun I => ?_))
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact hsum (φ.1 I)

/-- **The homology of a tensor product with a direct sum of shifts.** If chain maps exhibit `N` as
the direct sum of shifts of `C`, the triply graded homology of `U ⊗ N` is the product of those of
the shifts of `U ⊗ C`. -/
theorem HHH.nonempty_linearEquiv_pi_tensorLeft (U : BimoduleComplex k n) {N C : BimoduleComplex k n}
    {E : Type} [Fintype E] [DecidableEq E] (d : E → ℤ) (π : E → N.carrier →ₗ[k] C.carrier)
    (ι : E → C.carrier →ₗ[k] N.carrier) (hπ : ∀ e, IsChainMap N C (-d e) 0 (π e))
    (hι : ∀ e, IsChainMap C N (d e) 0 (ι e))
    (hδ : ∀ e e' x, π e (ι e' x) = if e = e' then x else 0)
    (hsum : ∀ x, ∑ e, ι e (π e x) = x) (a j b : ℤ) :
    Nonempty (HHH (U.tensor N) a j b ≃ₗ[k] ((e : E) → HHH (U.tensor C) (a - d e) j b)) := by
  refine HHH.nonempty_linearEquiv_pi d _ _ (fun e => (hπ e).tensorLeft U)
    (fun e => (hι e).tensorLeft U) (fun e e' x => ?_) (fun x => ?_) a j b
  · induction x using tensor_induction with
    | tmul u v =>
      rw [tensorMap_tmul, tensorMap_tmul, hδ]
      split_ifs
      · rfl
      · exact (tmulₗ U C _).map_zero
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      split_ifs
      · rfl
      · exact add_zero 0
  · induction x using tensor_induction with
    | tmul u v =>
      simp only [tensorMap_tmul, LinearMap.id_coe, id_eq]
      conv_rhs => rw [← hsum v]
      exact (map_sum (tmulₗ U N u) _ _).symm
    | add x y hx hy =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [hx, hy]

end Soergel
