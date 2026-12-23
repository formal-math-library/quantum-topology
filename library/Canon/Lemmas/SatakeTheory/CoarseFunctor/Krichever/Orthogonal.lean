import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Retract

/-!
# The orthogonal of a complement of a coordinate subspace of Laurent series

Let `Λ` be a complement of the subspace of the vectors of Laurent series with exponents in a set `J`
that is bounded below.  The orthogonal of `Λ` for the residue pairing represents all classes modulo
the orthogonal of this subspace: the covector is the transpose of the projection along `Λ`, applied
to a representative.

## Main results

* `SatakeTheory.CoarseFunctor.exists_orthogonal_of_complement`: the covectors orthogonal to `Λ`.
-/

open Matrix LaurentSeries Function

namespace SatakeTheory.CoarseFunctor

variable {R : Type*} [CommRing R]

/-- **Orthogonals of complements.**  If `Λ` is a complement of the coordinate subspace of the
series with exponents in `J`, its orthogonal for the residue pairing represents all classes modulo
the orthogonal of this subspace. -/
theorem exists_orthogonal_of_complement {n : Type*} [Fintype n] [DecidableEq n]
    {J : n → Set ℤ} {M : ℤ} (hJ : ∀ i m, M ≤ m → m ∈ J i)
    {Λ : Submodule R (n → R⸨X⸩)}
    (hΛ : ∀ w : n → R⸨X⸩, ∃ v ∈ Λ, ∀ i, ∀ m ∉ J i, (v i).coeff m = (w i).coeff m)
    (hΛ₀ : ∀ v ∈ Λ, (∀ i, ∀ m ∉ J i, (v i).coeff m = 0) → v = 0) (w : n → R⸨X⸩) :
    ∃ ψ : n → R⸨X⸩, (∀ v ∈ Λ, (v ⬝ᵥ ψ).coeff (-1) = 0) ∧
      ∀ i, ∀ m ∈ J i, (ψ i).coeff (-m - 1) = (w i).coeff (-m - 1) := by
  let L : Submodule R (n → R⸨X⸩) :=
    { carrier := {w | ∀ i, ∀ m ∉ J i, (w i).coeff m = 0}
      add_mem' := fun {v w} hv hw i m hm => by
        rw [Pi.add_apply, HahnSeries.coeff_add, hv i m hm, hw i m hm, add_zero]
      zero_mem' := fun i m _ => by simp
      smul_mem' := fun r w hw i m hm => by
        rw [Pi.smul_apply, HahnSeries.coeff_smul, hw i m hm, smul_zero] }
  have hcompl : IsCompl L Λ := by
    refine ⟨Submodule.disjoint_def.2 fun v hvL hv => hΛ₀ v hv hvL, codisjoint_iff.2 ?_⟩
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨v, hv, h⟩ := hΛ w
    refine Submodule.mem_sup.2 ⟨w - v, fun i m hm => ?_, v, hv, sub_add_cancel _ _⟩
    rw [Pi.sub_apply, HahnSeries.coeff_sub, h i m hm, sub_self]
  let pairing (w : n → R⸨X⸩) : (n → R⸨X⸩) →ₗ[R] R :=
    { toFun := fun u => (u ⬝ᵥ w).coeff (-1)
      map_add' := fun u v => by rw [add_dotProduct, HahnSeries.coeff_add]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← HahnSeries.coeff_smul]
        simp only [dotProduct, Finset.smul_sum, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul,
          mul_assoc] }
  obtain ⟨φ, hφL, hφΛ⟩ : ∃ φ : (n → R⸨X⸩) →ₗ[R] R,
      (∀ u ∈ L, φ u = pairing w u) ∧ ∀ u ∈ Λ, φ u = 0 :=
    ⟨pairing w ∘ₗ L.projection Λ hcompl,
      fun u hu => congrArg (pairing w) (Submodule.projection_apply_of_mem_left hcompl hu),
      fun u hu => (congrArg (pairing w)
        (Submodule.projection_apply_of_mem_right hcompl hu)).trans (map_zero _)⟩
  let E : n → ℤ → n → R⸨X⸩ := fun i m => Pi.single i (HahnSeries.single m 1)
  have hE (i j : n) (l m : ℤ) : (E i l j).coeff m = if j = i ∧ m = l then 1 else 0 := by
    by_cases h : j = i
    · subst h; simp [E, HahnSeries.coeff_single]
    · simp [E, h]
  have hpair (w : n → R⸨X⸩) (i : n) (m : ℤ) : pairing w (E i m) = (w i).coeff (-m - 1) := by
    refine (congrArg (fun z : R⸨X⸩ => z.coeff (-1)) (single_dotProduct w _ i)).trans ?_
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    ring
  have hEL (i : n) (m : ℤ) (hm : m ∈ J i) : φ (E i m) = (w i).coeff (-m - 1) := by
    rw [hφL _ fun j l hl => by rw [hE, if_neg]; rintro ⟨rfl, rfl⟩; exact hl hm, hpair]
  let ψ : n → R⸨X⸩ := fun i => HahnSeries.ofSuppBddBelow (fun c => φ (E i (-c - 1)))
    ⟨min (-M) (w i).order, fun c hc => by
      by_contra h
      exact hc ((hEL i _ (hJ i _ (by omega))).trans
        (HahnSeries.coeff_eq_zero_of_lt_order (by omega)))⟩
  have hψ (i : n) (b : ℤ) : (ψ i).coeff (-b - 1) = φ (E i b) :=
    (congrFun HahnSeries.coeff_ofSuppBddBelow (-b - 1)).trans
      (congrArg (fun m => φ (E i m)) (by ring))
  refine ⟨ψ, fun v hv => ?_, fun i m hm => (hψ i m).trans (hEL i m hm)⟩
  let v' : n → R⸨X⸩ := ∑ i, ∑ b ∈ Finset.Ico (v i).order M, (v i).coeff b • E i b
  have hv' : pairing ψ v' = φ v' := by
    simp only [v', map_sum, map_smul, hpair, hψ]
  have hL : v - v' ∈ L := fun i m hm => by
    have hm' : m < M := by
      by_contra h
      exact hm (hJ i m (by omega))
    have h : (v' i).coeff m =
        ∑ b ∈ Finset.Ico (v i).order M, if m = b then (v i).coeff m else 0 := by
      simp only [v']
      rw [Finset.sum_apply, HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
        Finset.sum_apply, HahnSeries.coeff_sum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.smul_apply, HahnSeries.coeff_smul, hE, smul_eq_mul]
        split_ifs with h1 h2 h2 <;> simp_all
      · intro j _ hj
        rw [Finset.sum_apply, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Pi.smul_apply, HahnSeries.coeff_smul, hE, if_neg fun h => hj h.1.symm, smul_zero]
    rw [Pi.sub_apply, HahnSeries.coeff_sub, h, Finset.sum_ite_eq, sub_eq_zero]
    split_ifs with h
    · rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by simp at h; omega)
  have hL' : pairing ψ (v - v') = φ (v - v') := by
    rw [hφL _ hL]
    simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, HahnSeries.coeff_sum,
      coeff_mul_eq_finsum]
    refine Finset.sum_congr rfl fun i _ => finsum_congr fun b => ?_
    rw [neg_add_cancel, zero_add]
    by_cases hb : b ∈ J i
    · rw [hψ, hEL i b hb]
    · rw [hL i b hb, zero_mul, zero_mul]
  change pairing ψ v = 0
  rw [← hφΛ v hv, ← sub_add_cancel v v', map_add, map_add, hL', hv']

end SatakeTheory.CoarseFunctor
