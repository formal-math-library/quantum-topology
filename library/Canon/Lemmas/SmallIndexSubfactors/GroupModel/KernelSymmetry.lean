import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelTower

/-!
# Permutations acting on the kernel tower

A permutation of `Fin n` acts on each site of the infinite tensor power of `M_n(ℂ)` by the
corresponding permutation matrix. These star-automorphisms preserve the trace and the levels of
the kernel tower and fix its Jones projections.

## Main definitions

* `SmallIndexSubfactors.permAut`: the action of `Equiv.Perm (Fin n)`.

## Main results

* `SmallIndexSubfactors.permAut_mem_kernelLevel`
* `SmallIndexSubfactors.permAut_kernelJones`
* `SmallIndexSubfactors.tr_permAut`
-/

open TensorTower

namespace SmallIndexSubfactors

variable {n : ℕ}

/-- A permutation of the values acts on the configurations on a set of sites. -/
def configPerm (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) : Config n T ≃ Config n T :=
  Equiv.piCongrRight fun _ => σ

/-- A permutation acts on each local algebra, compatibly with the inclusions. -/
theorem submatrix_incl (σ : Equiv.Perm (Fin n)) {T T' : Finset ℕ} (h : T ⊆ T') (x : Loc n T) :
    (incl h x).submatrix (configPerm σ T').symm (configPerm σ T').symm =
      incl h (x.submatrix (configPerm σ T).symm (configPerm σ T).symm) := by
  ext p q
  simp only [incl_apply, Matrix.submatrix_apply, inclFun_apply]
  refine if_congr ?_ rfl rfl
  exact forall₂_congr fun m _ => σ.symm.injective.eq_iff

/-- The action of a permutation on the infinite tensor power, as a homomorphism. -/
noncomputable def permHom (σ : Equiv.Perm (Fin n)) : TensorTower n →⋆ₐ[ℂ] TensorTower n where
  toFun := DirectLimit.lift (fun _ _ (h : _ ≤ _) => incl (n := n) h)
    (fun T x => of T (x.submatrix (configPerm σ T).symm (configPerm σ T).symm))
    (fun _ _ h x => by rw [submatrix_incl, of_incl])
  map_one' := by
    rw [← map_one (of (n := n) ∅)]
    exact congrArg (of ∅) (Matrix.submatrix_one_equiv _)
  map_mul' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_mul]
    exact (congrArg (of T) (Matrix.submatrix_mul_equiv x y _ _ _).symm).trans (map_mul (of T) _ _)
  map_zero' := by
    rw [← map_zero (of (n := n) ∅)]
    exact congrArg (of ∅) (Matrix.ext fun _ _ => rfl)
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_add]
    exact map_add (of T) _ _
  commutes' c := by
    rw [← AlgHomClass.commutes (of (n := n) ∅) c]
    refine congrArg (of ∅) ?_
    ext p q
    simp [Matrix.algebraMap_matrix_apply]
  map_star' x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    rw [← map_star]
    exact map_star (of T) _

/-- The identity acts trivially. -/
theorem permHom_one : permHom (1 : Equiv.Perm (Fin n)) = StarAlgHom.id ℂ _ := by
  ext x
  obtain ⟨T, x, rfl⟩ := exists_of x
  rfl

/-- Permutations act compatibly with composition. -/
theorem permHom_mul (σ τ : Equiv.Perm (Fin n)) :
    permHom (σ * τ) = (permHom σ).comp (permHom τ) := by
  ext x
  obtain ⟨T, x, rfl⟩ := exists_of x
  rfl

/-- **The action of the permutations of `Fin n`** by star-automorphisms of the infinite tensor
power, the same permutation matrix at every site. -/
noncomputable def permAut : Equiv.Perm (Fin n) →* (TensorTower n ≃⋆ₐ[ℂ] TensorTower n) where
  toFun σ := StarAlgEquiv.ofStarAlgHom (permHom σ) (permHom σ⁻¹)
    (by rw [← permHom_mul, inv_mul_cancel, permHom_one])
    (by rw [← permHom_mul, mul_inv_cancel, permHom_one])
  map_one' := StarAlgEquiv.ext fun x => congrArg (· x) permHom_one
  map_mul' σ τ := StarAlgEquiv.ext fun x => congrArg (· x) (permHom_mul σ τ)

/-- The action on a local operator permutes its entries. -/
theorem permAut_of (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) (x : Loc n T) :
    permAut σ (of T x) = of T (x.submatrix (configPerm σ T).symm (configPerm σ T).symm) :=
  rfl

/-- The action on matrix units. -/
theorem permAut_siteUnit (σ : Equiv.Perm (Fin n)) (a : ℕ) (i j : Fin n) :
    permAut σ (siteUnit a i j) = siteUnit a (σ i) (σ j) := by
  refine congrArg (of {a}) ?_
  rw [Matrix.submatrix_single_equiv]
  rfl

/-- The action preserves each local algebra. -/
theorem permAut_mem_loc (σ : Equiv.Perm (Fin n)) {T : Finset ℕ} {x : TensorTower n}
    (hx : x ∈ loc n T) : permAut σ x ∈ loc n T := by
  obtain ⟨y, rfl⟩ := mem_loc.1 hx
  rw [permAut_of]
  exact of_mem_loc _

/-- The action preserves the levels of the kernel tower. -/
theorem permAut_mem_kernelLevel (σ : Equiv.Perm (Fin n)) (k : ℕ) {x : TensorTower n}
    (hx : x ∈ kernelLevel n k) : permAut σ x ∈ kernelLevel n k := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [kernelLevel_two_mul] at hx ⊢
    exact permAut_mem_loc σ hx
  · rw [mem_kernelLevel_odd] at hx ⊢
    refine ⟨permAut_mem_loc σ hx.1, fun i => ?_⟩
    have h := congrArg (permAut σ) (hx.2 (σ.symm i))
    rwa [map_mul, map_mul, permAut_siteUnit, Equiv.apply_symm_apply] at h

/-- The action fixes the Jones projections of the kernel tower. -/
theorem permAut_kernelJones (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permAut σ (kernelJones n k) = kernelJones n k := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rcases l with _ | l
    · simp [kernelJones]
    · rw [show 2 * (l + 1) = 2 * l + 2 by ring, kernelJones_even, diagProj, map_sum]
      simp only [map_mul, permAut_siteUnit]
      exact Equiv.sum_comp σ fun i => siteUnit l i i * siteUnit (l + 1) i i
  · rw [kernelJones_odd, meanProj, map_smul, map_sum]
    simp only [map_sum, permAut_siteUnit]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ∑ j, siteUnit (n := n) l i j)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => siteUnit l (σ i) j

/-- The action preserves the trace. -/
theorem tr_permAut [NeZero n] (σ : Equiv.Perm (Fin n)) (x : TensorTower n) :
    tr (permAut σ x) = tr x := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  rw [permAut_of, tr_of, tr_of, locTr, locTr]
  congr 1
  exact Equiv.sum_comp (configPerm σ T).symm fun p => x p p

end SmallIndexSubfactors
