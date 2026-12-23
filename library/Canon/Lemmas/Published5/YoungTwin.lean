/-
The Young idempotent in two normalisations of the Hecke algebra.
-/
import Canon.Lemmas.SharedLemmasB.YoungIdempotent
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Published5.HeckeMatrixUnit

/-!
# The Young idempotent in two normalisations of the Hecke algebra

`HeckeAlgebra.youngIdempotent x N μ` is formed in the algebra whose generators `σ` satisfy
`x σ - x⁻¹ σ⁻¹ = x ^ N - x ^ (-N)`, and `Published5.youngIdempotent t` in the one whose generators
satisfy `(T - t) (T + 1) = 0`. For `t = x ^ (2 N)` the two algebras are isomorphic by
`σ ↦ x ^ (-N - 1) T`, and this isomorphism matches the two elements.

* `Published5.exists_equiv_generator`: the isomorphism.
* `Published5.map_youngIdempotent`: the image of the Young idempotent.
-/

open HeckeAlgebra

namespace Published5

variable {k : Type*} [Field k] {x : kˣ} {N n : ℕ} {t c : kˣ}

/-- The isomorphism of the two algebras. -/
theorem exists_equiv_generator (x : kˣ) (N n : ℕ) :
    ∃ e : SlNParam x N n ≃ₐ[k] HeckeAlgebraB k (((x ^ (2 * N) : kˣ) : k) - 1)
        ((x ^ (2 * N) : kˣ) : k) n,
      ∀ i, e (generator x N n i) = (((x ^ (N + 1))⁻¹ : kˣ) : k) • HeckeAlgebraB.T _ _ i := by
  have hx : ((x⁻¹ : kˣ) : k)⁻¹ = x := by rw [← Units.val_inv_eq_inv_val, inv_inv]
  have hx0 : (x : k) ≠ 0 := x.ne_zero
  refine ⟨(skeinEquiv x⁻¹ _ n).trans (Homfly.SkeinAlgebra.heckeEquiv ((x⁻¹ : kˣ) : k)⁻¹
    ((x : k) ^ N - ((x : k) ^ N)⁻¹) (by rw [hx]; exact hx0) ((x : k) ^ (N + 1))
    (pow_ne_zero _ hx0) _ _ ?_ ?_ n).symm, fun i => ?_⟩
  · rw [hx]
    push_cast
    field_simp
    ring
  · rw [hx]
    push_cast
    ring
  · rw [AlgEquiv.trans_apply, skeinEquiv_T, Homfly.SkeinAlgebra.heckeEquiv_symm_ofBraid_σ]
    push_cast
    rfl

variable {ψ : SlNParam x N n →ₐ[k] HeckeAlgebraB k ((t : k) - 1) t n}

/-- The element of a permutation goes to a multiple of the class of its positive braid. -/
theorem map_permBraid (hψ : ∀ i, ψ (generator x N n i) = (c : k) • HeckeAlgebraB.T _ _ i)
    (π : Equiv.Perm (Fin n)) :
    ψ (permBraid x N n π) = (c : k) ^ permLength π •
      HeckeAlgebraB.braidHom ((t : k) - 1) t n (Hecke.positivePermBraid π) := by
  have hlist : ∀ w : List (Fin (n - 1)), (w.map (ψ ∘ generator x N n)).prod =
      (c : k) ^ w.length • (w.map fun i => HeckeAlgebraB.T ((t : k) - 1) t i).prod := fun w => by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ih, Function.comp_apply, hψ, smul_mul_smul_comm,
        List.length_cons, pow_succ', List.map_cons, List.prod_cons]
  rcases n with _ | m
  · have h : permLength π = 0 := by
      rw [permLength_eq_invCount, Subsingleton.elim π 1, Garside.Perm.invCount_one]
    rw [h, pow_zero, one_smul, Subsingleton.elim π 1, permBraid_one, map_one]
    exact (map_one (HeckeAlgebraB.braidHom ((t : k) - 1) t 0)).symm
  · obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
    have hl : w.length = permLength π := by rw [permLength_eq_invCount, ← hw]; exact hr.symm
    rw [permBraid_eq_prod (n := m + 1) (w := w) x N hw hl, map_list_prod, List.map_map, hlist, hl,
      Hecke.positivePermBraid, ← hw, Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hr,
      map_list_prod, List.map_map]
    refine congrArg _ (congrArg List.prod (List.map_congr_left fun i _ => ?_))
    exact (HeckeAlgebraB.braidHom_σ _ _ (n := m + 1) i).symm

/-- The weighted sum over a Young subgroup. -/
theorem map_sum_permBraid (hψ : ∀ i, ψ (generator x N n i) = (c : k) • HeckeAlgebraB.T _ _ i)
    {ν : YoungDiagram} (h : ν.cells.card = n) (a b : k) (hb : a * c = b)
    {F : Finset (Equiv.Perm (Fin n))} (hF : ∀ π, π ∈ F ↔ π ∈ ν.rowStabilizer h) :
    ψ (∑ π ∈ F, a ^ permLength π • permBraid x N n π) =
      ofBraids (t : k) n (Homfly.rowSum b ν h) := by
  rw [map_sum, Homfly.rowSum, map_sum]
  refine Finset.sum_congr (Finset.ext fun π => by simp [hF]) fun π _ => ?_
  rw [map_smul, map_permBraid hψ, permLength_eq_invCount, ofBraids, MonoidAlgebra.lift_single,
    smul_smul, ← mul_pow, hb]

/-- The scalars of the two forms agree: the powers of `x` from the rows, the columns and the quantum
integers give the power of `t`. -/
theorem hookNumber_inv_mul (x : kˣ) (N : ℕ) (μ : YoungDiagram) :
    (hookNumber x N μ)⁻¹ *
        (((x ^ (-((N * ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i).choose 2 : ℕ) : ℤ)) : kˣ) : k) *
          (x : k) ^ (N * ∑ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).choose 2)) =
      ((x ^ (2 * N) : kˣ) : k) ^ (∑ c ∈ μ.cells, c.1) * Ring.inverse (∏ c ∈ μ.cells,
        ∑ i ∈ Finset.range (μ.hookLength c), ((x ^ (2 * N) : kˣ) : k) ^ i) := by
  have ht : x ^ (2 * N) = x ^ N * x ^ N := by rw [← pow_add, two_mul]
  have h := congrArg (·⁻¹) (Homfly.hookScalar_eq (x ^ N) μ)
  simp only [← ht, mul_inv, Units.val_inv_eq_inv_val, inv_pow, inv_inv,
    HeckeAlgebraB.ContentRep.qnum_natCast] at h
  rw [SharedLemmasB.YoungIdempotent.hookNumber_eq_hookProduct, Ring.inverse_eq_inv', h,
    YoungDiagram.sum_content_eq, ← Units.val_pow_eq_pow_val x, ← Units.val_mul,
    ← Units.val_inv_eq_inv_val]
  congr 2
  rw [← zpow_natCast x N, ← zpow_natCast x (N * _), ← zpow_add, ← zpow_mul, ← zpow_neg]
  congr 1
  push_cast
  ring

/-- **The Young idempotent.** The isomorphism of the two algebras matches the Young idempotents. -/
theorem map_youngIdempotent {μ : YoungDiagram}
    {ψ : SlNParam x N μ.cells.card →ₐ[k] HeckeAlgebraB k (((x ^ (2 * N) : kˣ) : k) - 1)
      ((x ^ (2 * N) : kˣ) : k) μ.cells.card}
    (hψ : ∀ i, ψ (generator x N _ i) =
      (((x ^ (N + 1))⁻¹ : kˣ) : k) • HeckeAlgebraB.T _ _ i) :
    ψ (HeckeAlgebra.youngIdempotent x N μ) =
      Published5.youngIdempotent ((x ^ (2 * N) : kˣ) : k) (μ := μ) rfl := by
  have hrow := map_sum_permBraid hψ (ν := μ) rfl ((x : k) ^ (N + 1)) 1 (by
      rw [← Units.val_pow_eq_pow_val, Units.mul_inv])
    (F := Finset.univ.filter fun π => ∀ a, (readingCell μ (π a)).1 = (readingCell μ a).1)
    fun π => by simp only [Finset.mem_filter_univ]; rfl
  have hF : ∀ π : Equiv.Perm (Fin μ.cells.card),
      (π ∈ Finset.univ.filter fun π => ∀ c, (readingCell μ (columnReading μ (π c))).2 =
        (readingCell μ (columnReading μ c)).2) ↔
      π ∈ μ.transpose.rowStabilizer (YoungDiagram.card_cells_transpose μ) := fun π => by
    have h : ∀ c, (readingCell μ (columnReading μ c)).2 = (ofLex (μ.transpose.readingEquiv
        (YoungDiagram.card_cells_transpose μ) c : ℕ ×ₗ ℕ)).1 := fun c => by
      rw [← SharedLemmasB.YoungIdempotent.toLex_swap_readingCell,
        SharedLemmasB.YoungIdempotent.columnReading_eq]
      rfl
    simp only [Finset.mem_filter_univ, h]
    rfl
  have hcol := map_sum_permBraid hψ (YoungDiagram.card_cells_transpose μ)
    (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) (-⅟((x ^ (2 * N) : kˣ) : k)) (by
      rw [invOf_units, neg_mul, ← Units.val_mul]
      congr 2
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add]
      congr 1
      push_cast
      ring) hF
  have hβ := map_permBraid hψ (columnReading μ)
  have hI := congrArg ψ (permBraid_mul_inverse x N (columnReading μ)).1
  rw [map_mul, map_one, hβ, smul_mul_assoc, ← mul_smul_comm] at hI
  have hI' : ((((x ^ (N + 1))⁻¹ : kˣ) : k) ^ permLength (columnReading μ)) •
      ψ (Ring.inverse (permBraid x N _ (columnReading μ))) =
      HeckeAlgebraB.braidHom (((x ^ (2 * N) : kˣ) : k) - 1) ((x ^ (2 * N) : kˣ) : k) _
        (Hecke.positivePermBraid (columnReading μ))⁻¹ :=
    (left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one]) hI).symm
  have hcol' : ψ (youngColumnAntisymmetrizer x N μ) =
      (x : k) ^ (N * ∑ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).choose 2) •
        ofBraids ((x ^ (2 * N) : kˣ) : k) _
          (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading rfl)⁻¹) 1 *
            Homfly.rowSum (-⅟((x ^ (2 * N) : kˣ) : k)) μ.transpose
              (YoungDiagram.card_cells_transpose μ) *
            MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading rfl)⁻¹)⁻¹ 1) := by
    rw [youngColumnAntisymmetrizer, map_mul, map_mul, map_smul, hcol, hβ, smul_mul_assoc,
      smul_mul_assoc, ← mul_smul_comm, hI', mul_smul_comm, smul_mul_assoc, map_mul, map_mul,
      SharedLemmasB.YoungIdempotent.columnReading_eq, ofBraids, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]
  have hrow' : ψ (youngRowSymmetrizer x N μ) =
      ((x ^ (-((N * ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i).choose 2 : ℕ) : ℤ)) : kˣ) : k) •
        ofBraids ((x ^ (2 * N) : kˣ) : k) _ (Homfly.rowSum 1 μ rfl) := by
    rw [youngRowSymmetrizer, map_smul, ← hrow]
    simp only [pow_mul (x : k) (N + 1)]
  rw [HeckeAlgebra.youngIdempotent, youngQuasiIdempotent, map_smul, map_mul, hrow', hcol',
    smul_mul_smul_comm, smul_smul, hookNumber_inv_mul, ← map_mul]
  rfl

end Published5
