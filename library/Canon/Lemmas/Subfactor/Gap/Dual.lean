import Canon.Lemmas.LambdaLattice.Basic

/-!
# The dual of a λ-lattice

The algebras `A (i + 1) (j + 1)` of a λ-lattice, with the same trace and expectations and the
Jones projections `e 2, e 3, …`, form a λ-lattice again, inside the union of the algebras `A 1 n`:
the dual lattice. For the lattice of higher relative commutants of `N ⊆ M` it is the lattice of
`M ⊆ M₁`, and its principal graph is the dual principal graph.

## Main definitions

* `LambdaLattice.dualCarrier`: the union of the algebras `A 1 n`.
* `LambdaLattice.dual`: the dual lattice.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- A star-subalgebra `T` contained in a star-subalgebra `S` is linearly isomorphic to its
preimage in `S`. -/
theorem nonempty_linearEquiv_comap_subtype {S T : StarSubalgebra ℂ 𝔄} (h : T ≤ S) :
    Nonempty (T.comap S.subtype ≃ₗ[ℂ] T) := by
  let f : T.comap S.subtype →ₗ[ℂ] T :=
    { toFun := fun x => ⟨((x : S) : 𝔄), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.ext ?_), ?_⟩
    · exact congrArg (fun z : T => (z : 𝔄)) hxy
    · rintro ⟨x, hx⟩
      exact ⟨⟨⟨x, h hx⟩, hx⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective f hf⟩

/-- The preimage in `S` of a star-subalgebra contained in `S` has the same dimension. -/
theorem finrank_comap_subtype {S T : StarSubalgebra ℂ 𝔄} (h : T ≤ S) :
    finrank ℂ (T.comap S.subtype) = finrank ℂ T :=
  (nonempty_linearEquiv_comap_subtype h).some.finrank_eq

/-- For a star-subalgebra `T` contained in `S` and `e` in `S`, the right multiples of `e` in the
preimage of `T` in `S` form a space of the same dimension as the right multiples of `e` in
`T`. -/
theorem finrank_map_mulRight_comap_subtype {S T : StarSubalgebra ℂ 𝔄} (h : T ≤ S) (e : S) :
    finrank ℂ ((T.comap S.subtype).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)) =
      finrank ℂ (T.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e : 𝔄))) := by
  let P := (T.comap S.subtype).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)
  let Q := T.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e : 𝔄))
  have hPQ : ∀ x : P, (((x : S) : 𝔄)) ∈ Q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨(x : 𝔄), hx, rfl⟩
  let f : P →ₗ[ℂ] Q :=
    { toFun := fun x => ⟨((x : S) : 𝔄), hPQ x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.ext ?_), ?_⟩
    · exact congrArg (fun z : Q => (z : 𝔄)) hxy
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨⟨x, h hx⟩ * e, ⟨x, h hx⟩, hx, rfl⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

/-- The union of the algebras `A 1 n` of a λ-lattice, a star-subalgebra of the ambient algebra. -/
def dualCarrier : StarSubalgebra ℂ 𝔄 where
  carrier := {x | ∃ n, x ∈ L.alg 1 n}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, mul_mem (L.alg_mono 1 n 1 (max n m) le_rfl (le_max_left _ _) hn)
      (L.alg_mono 1 m 1 (max n m) le_rfl (le_max_right _ _) hm)⟩
  one_mem' := ⟨0, one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, add_mem (L.alg_mono 1 n 1 (max n m) le_rfl (le_max_left _ _) hn)
      (L.alg_mono 1 m 1 (max n m) le_rfl (le_max_right _ _) hm)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  algebraMap_mem' r := ⟨0, algebraMap_mem _ r⟩
  star_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, star_mem hn⟩

/-- The algebras `A (i + 1) (j + 1)` lie in the union of the algebras `A 1 n`. -/
theorem alg_succ_le_dualCarrier (i j : ℕ) : L.alg (i + 1) (j + 1) ≤ L.dualCarrier :=
  fun _ hx => ⟨j + 1, L.alg_mono (i + 1) (j + 1) 1 (j + 1) (by omega) le_rfl hx⟩

/-- The dual of a λ-lattice: the algebras `A (i + 1) (j + 1)`, inside the union of the `A 1 n`,
with the restricted trace and expectations, the Jones projections `e (j + 1)` and the same
modulus. -/
noncomputable def dual : LambdaLattice L.dualCarrier where
  alg i j := (L.alg (i + 1) (j + 1)).comap L.dualCarrier.subtype
  tr := L.tr.comp L.dualCarrier.subtype.toAlgHom.toLinearMap
  cond i j :=
    { toFun := fun x => ⟨L.cond (i + 1) (j + 1) x, j + 1,
        L.alg_mono (i + 1) (j + 1) 1 (j + 1) (by omega) le_rfl (L.cond_mem _ _ _)⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  e j := if h : 1 ≤ j then ⟨L.e (j + 1), j + 2,
      L.alg_mono j (j + 2) 1 (j + 2) h le_rfl (by simpa using L.e_mem (j + 1) (by omega))⟩ else 0
  modulus := L.modulus
  alg_eq_bot i j h := by
    rw [L.alg_eq_bot (i + 1) (j + 1) (by omega)]
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (show (x : 𝔄) ∈ (⊥ : StarSubalgebra ℂ 𝔄) from hx)
      exact StarSubalgebra.mem_bot.2 ⟨c, Subtype.ext hc⟩
    · intro hx
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
      exact StarSubalgebra.mem_bot.2 ⟨c, rfl⟩
  alg_mono i j k l h₁ h₂ := fun _ hx =>
    L.alg_mono (i + 1) (j + 1) (k + 1) (l + 1) (by omega) (by omega) hx
  alg_finite i j := by
    have := L.alg_finite (i + 1) (j + 1)
    exact Module.Finite.equiv
      (nonempty_linearEquiv_comap_subtype (L.alg_succ_le_dualCarrier i j)).some.symm
  exists_mem_alg := by
    rintro ⟨x, n, hn⟩
    exact ⟨n, L.alg_mono 1 n 1 (n + 1) le_rfl (by omega) hn⟩
  tr_one := L.tr_one
  tr_mul_comm x y := L.tr_mul_comm x y
  tr_star_mul_self_pos x hx :=
    L.tr_star_mul_self_pos (x : 𝔄) fun h0 => hx (Subtype.ext h0)
  cond_mem i j x := L.cond_mem (i + 1) (j + 1) x
  tr_cond_mul i j x y hy := L.tr_cond_mul (i + 1) (j + 1) x y hy
  cond_cond i j k l h₁ h₂ h₃ x :=
    Subtype.ext (L.cond_cond (i + 1) (j + 1) (k + 1) (l + 1) (by omega) (by omega) (by omega) x)
  e_zero := dif_neg (by omega)
  e_mem j hj := by
    rw [dif_pos hj]
    show L.e (j + 1) ∈ L.alg (j - 1 + 1) (j + 1 + 1)
    have h := L.e_mem (j + 1) (by omega)
    rwa [show j - 1 + 1 = j + 1 - 1 by omega]
  e_isStarProjection j hj := by
    rw [dif_pos hj]
    have h := L.e_isStarProjection (j + 1) (by omega)
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  e_mul_comm i j hi hij := by
    rw [dif_pos hi, dif_pos (show 1 ≤ j by omega)]
    exact Subtype.ext (L.e_mul_comm (i + 1) (j + 1) (by omega) (by omega))
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e j hj := by
    rw [dif_pos hj, dif_pos (show 1 ≤ j + 1 by omega)]
    exact Subtype.ext (L.e_mul_e_succ_mul_e (j + 1) (by omega))
  e_succ_mul_e_mul_e_succ j hj := by
    rw [dif_pos hj, dif_pos (show 1 ≤ j + 1 by omega)]
    exact Subtype.ext (L.e_succ_mul_e_mul_e_succ (j + 1) (by omega))
  e_mul_mul_e i j hij x hx := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [dif_pos (show 1 ≤ m + 1 by omega)]
    exact Subtype.ext (L.e_mul_mul_e (i + 1) (m + 1 + 1) (by omega) (x : 𝔄) hx)
  e_mul_mul_e' i j hi hij x hx := by
    rw [dif_pos hi]
    exact Subtype.ext (L.e_mul_mul_e' (i + 1) (j + 1) (by omega) (by omega) (x : 𝔄) hx)
  finrank_alg_succ i j hij := by
    rw [finrank_comap_subtype (L.alg_succ_le_dualCarrier i j),
      finrank_comap_subtype (L.alg_succ_le_dualCarrier (i + 1) (j + 1)),
      L.finrank_alg_succ (i + 1) (j + 1) (by omega)]
  finrank_alg_mul_e i j hij := by
    rw [dif_pos (show 1 ≤ j by omega),
      finrank_map_mulRight_comap_subtype (L.alg_succ_le_dualCarrier i (j + 1)),
      finrank_comap_subtype (L.alg_succ_le_dualCarrier i j)]
    exact L.finrank_alg_mul_e (i + 1) (j + 1) (by omega)
  cond_e i j hij := by
    rw [dif_pos (show 1 ≤ j by omega)]
    exact Subtype.ext (L.cond_e (i + 1) (j + 1) (by omega))
  cond_e' j k hj hjk := by
    rw [dif_pos hj]
    exact Subtype.ext (L.cond_e' (j + 1) (k + 1) (by omega) (by omega))

/-- The Jones projection of index `j ≥ 1` of the dual lattice is `e (j + 1)`. -/
theorem dual_e {j : ℕ} (hj : 1 ≤ j) : ((L.dual.e j : L.dualCarrier) : 𝔄) = L.e (j + 1) := by
  show ((if h : 1 ≤ j then _ else 0 : L.dualCarrier) : 𝔄) = _
  rw [dif_pos hj]

/-- The dual lattice has the modulus of the lattice. -/
theorem dual_modulus : L.dual.modulus = L.modulus :=
  rfl

/-- The dual of a standard λ-lattice is standard. -/
theorem dual_isStandard (h : L.IsStandard) : L.dual.IsStandard :=
  fun i j k l hjk hij hkl x hx y hy =>
    Subtype.ext (h (i + 1) (j + 1) (k + 1) (l + 1) (by omega) (by omega) (by omega) (x : 𝔄) hx
      (y : 𝔄) hy)

end LambdaLattice
