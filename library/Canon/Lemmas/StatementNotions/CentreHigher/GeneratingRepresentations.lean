import Canon.Lemmas.StatementNotions.CentreHigher.ConjugateBasis
import Mathlib.LinearAlgebra.Trace

/-!
# Representations that generate the matrices of a group

A representation of a surface group in a connected linearly reductive group of matrices is good
when its values generate an algebra that contains the group.

## Main results

* `StatementNotions.CentreHigher.isGood_of_forall_mem_adjoin`
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

namespace StatementNotions.CentreHigher

section Closure

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {n g : ℕ} (m : Matrix (Fin n) (Fin n) H)

/-- The values of noncommutative polynomials at a representation. -/
abbrev wordAt (τ : Representation H g) :
    FreeAlgebra ℂ (Loops g) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  FreeAlgebra.lift ℂ fun i => m.map (τ.1 i).hom

variable (g) in
/-- The values of noncommutative polynomials at the tautological representation. -/
abbrev word : FreeAlgebra ℂ (Loops g) →ₐ[ℂ] Matrix (Fin n) (Fin n) (RepRing H g) :=
  FreeAlgebra.lift ℂ fun i => m.map (repPoint H g i).hom

theorem map_word (τ : Representation H g) (p : FreeAlgebra ℂ (Loops g)) :
    (word g m p).map τ.eval = wordAt m τ p := by
  have h : (τ.eval.mapMatrix).comp (word g m) = wordAt m τ := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    have h1 : Points.map τ.eval (repPoint H g i) = τ.1 i := map_framedLift_universalPoint τ.1 i
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    ext a b
    exact DFunLike.congr_fun (congrArg Points.hom h1) (m a b)
  exact DFunLike.congr_fun h p

variable {m} (hm : ∀ x y : Points ℂ H ℂ, m.map (x * y).hom = m.map x.hom * m.map y.hom)
  (hm1 : m.map (1 : Points ℂ H ℂ).hom = 1)

include hm hm1

theorem map_mul_map_inv (x : Points ℂ H ℂ) : m.map x.hom * m.map x⁻¹.hom = 1 := by
  rw [← hm, mul_inv_cancel, hm1]

theorem map_inv_mul_map (x : Points ℂ H ℂ) : m.map x⁻¹.hom * m.map x.hom = 1 := by
  rw [← hm, inv_mul_cancel, hm1]

theorem wordAt_conj (x : Points ℂ H ℂ) (τ : Representation H g) (p : FreeAlgebra ℂ (Loops g)) :
    wordAt m (Representation.conj x τ) p = m.map x.hom * wordAt m τ p * m.map x⁻¹.hom := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, map_mul_map_inv hm hm1,
      mul_one]
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← hm, ← hm]
    rfl
  | mul p q hp hq =>
    rw [map_mul, map_mul, hp, hq]
    simp only [mul_assoc]
    rw [← mul_assoc (m.map x⁻¹.hom) (m.map x.hom), map_inv_mul_map hm hm1, one_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]

/-- The values at a representation are spanned by the matrices of the group. -/
theorem wordAt_mem_span (τ : Representation H g) (p : FreeAlgebra ℂ (Loops g)) :
    wordAt m τ p ∈ Submodule.span ℂ (Set.range fun x : Points ℂ H ℂ => m.map x.hom) := by
  let M : Points ℂ H ℂ →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => m.map x.hom, map_one' := hm1, map_mul' := hm }
  have h : Submodule.span ℂ (Set.range fun x : Points ℂ H ℂ => m.map x.hom) =
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range M)) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
    rfl
  rw [h]
  change _ ∈ Algebra.adjoin ℂ (Set.range M)
  have h1 : wordAt m τ p ∈ (wordAt m τ).range := ⟨p, rfl⟩
  rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift] at h1
  refine Algebra.adjoin_mono (Set.range_subset_iff.2 fun i => ?_) h1
  exact ⟨τ.1 i, rfl⟩

variable {ρ σ : Representation H g}
  (hσ : ∀ f : RepRing H g, (∀ x, (Representation.conj x ρ).eval f = 0) → σ.eval f = 0)

include hσ

/-- Relations of a representation hold in the closure of its orbit. -/
theorem wordAt_eq_zero_of_closure {p : FreeAlgebra ℂ (Loops g)} (hp : wordAt m ρ p = 0) :
    wordAt m σ p = 0 := by
  rw [← map_word]
  ext i j
  refine hσ _ fun x => ?_
  have h := congrFun (congrFun (map_word m (Representation.conj x ρ) p) i) j
  rw [wordAt_conj hm hm1, hp, mul_zero, zero_mul] at h
  exact h

/-- Traces are constant on the closure of an orbit. -/
theorem trace_wordAt (p : FreeAlgebra ℂ (Loops g)) :
    (wordAt m σ p).trace = (wordAt m ρ p).trace := by
  have h (τ : Representation H g) : τ.eval (word g m p).trace = (wordAt m τ p).trace := by
    rw [← map_word, Matrix.trace, map_sum]
    rfl
  have h1 := hσ ((word g m p).trace - algebraMap ℂ _ (wordAt m ρ p).trace) fun x => by
    rw [map_sub, h, AlgHom.commutes, wordAt_conj hm hm1, Matrix.trace_mul_comm, ← mul_assoc,
      map_inv_mul_map hm hm1, one_mul]
    exact sub_self _
  rw [map_sub, h, AlgHom.commutes] at h1
  exact sub_eq_zero.1 h1

variable [IsDomain H] [Algebra.FiniteType ℂ H] {μ : H →ₗ[ℂ] ℂ}
  (hμ : RightComodule.IsNormalizedIntegral μ)
  (hρ : ∀ x : Points ℂ H ℂ, m.map x.hom ∈ (wordAt m ρ).range)

include hμ hρ in
/-- Relations in the closure of an orbit hold on the orbit, if the representation generates the
matrices of the group. -/
theorem wordAt_eq_zero_of_wordAt {p : FreeAlgebra ℂ (Loops g)} (hp : wordAt m σ p = 0) :
    wordAt m ρ p = 0 := by
  let L := (LinearMap.ker (wordAt m σ).toLinearMap).map (wordAt m ρ).toLinearMap
  obtain ⟨f, ⟨q, hq, rfl⟩, hf⟩ := exists_mem_forall_mul_eq hμ hm hm1 (L := L)
    (fun x u hu => by
      obtain ⟨q, hq, rfl⟩ := hu
      obtain ⟨q', hq'⟩ := hρ x
      refine ⟨q' * q, ?_, ?_⟩
      · have : wordAt m σ q = 0 := hq
        exact (map_mul (wordAt m σ) q' q).trans (by rw [this, mul_zero])
      · exact (map_mul (wordAt m ρ) q' q).trans (congrArg (· * _) hq'))
    (fun u hu => by
      obtain ⟨q, -, rfl⟩ := hu
      exact wordAt_mem_span hm hm1 ρ q)
  have h1 : wordAt m ρ q = 0 := by
    have h2 : IsIdempotentElem (Matrix.toLin' (wordAt m ρ q)) :=
      (Matrix.toLin'_mul _ _).symm.trans (congrArg Matrix.toLin' (hf _ ⟨q, hq, rfl⟩))
    refine Matrix.toLin'.injective (((LinearMap.IsIdempotentElem.trace_eq_zero_iff h2).1
      ?_).trans (map_zero _).symm)
    rw [Matrix.trace_toLin'_eq, ← trace_wordAt hm hm1 hσ, show wordAt m σ q = 0 from hq,
      Matrix.trace_zero]
  exact (hf _ ⟨p, hp, rfl⟩).symm.trans ((congrArg (_ * ·) h1).trans (mul_zero _))

include hμ hρ in
/-- **Orbits of representations that generate** the matrices of the group are closed. -/
theorem exists_conj_eq (hm' : ∀ x y : Points ℂ H ℂ, m.map x.hom = m.map y.hom → x = y) :
    ∃ x, Representation.conj x ρ = σ := by
  classical
  let A := LinearMap.range (wordAt m ρ).toLinearMap
  have hA (τ : Representation H g) (p : FreeAlgebra ℂ (Loops g)) : wordAt m τ p ∈ A := by
    refine Submodule.span_le.2 ?_ (wordAt_mem_span hm hm1 τ p)
    rintro _ ⟨x, rfl⟩
    exact hρ x
  let b := Module.finBasis ℂ A
  choose p hp using fun i => (b i).2
  have hi : LinearIndependent ℂ fun j => (word g m (p j)).map σ.eval := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have h1 : wordAt m σ (∑ j, v j • p j) = 0 := by
      simp only [map_sum, map_smul]
      exact (Finset.sum_congr rfl fun j _ => by rw [map_word]).trans hv
    have h2 := wordAt_eq_zero_of_wordAt hm hm1 hσ hμ hρ h1
    refine Fintype.linearIndependent_iff.1 b.linearIndependent v (Subtype.ext ?_)
    simp only [map_sum, map_smul] at h2
    rw [← A.subtype_apply, map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h2
    rw [map_smul]
    exact congrArg (v j • ·) (hp j).symm
  obtain ⟨x, hx⟩ := exists_conj_basis hm hm1 b
    (fun x u hu => by
      obtain ⟨q, rfl⟩ := hu
      have h1 := wordAt_conj hm hm1 x ρ q
      exact h1 ▸ hA _ q)
    (τ := fun x => (Representation.conj x ρ).eval) hσ (u := fun j => word g m (p j))
    (fun x j => by
      rw [map_word, wordAt_conj hm hm1, ← hp]
      rfl)
    (fun j => by
      rw [map_word]
      exact hA _ _) hi
  refine ⟨x, Subtype.ext (funext fun i => hm' _ _ ?_)⟩
  let v := b.repr ⟨wordAt m ρ (FreeAlgebra.ι ℂ i), hA _ _⟩
  have h1 : wordAt m ρ (FreeAlgebra.ι ℂ i - ∑ j, v j • p j) = 0 := by
    have h := congrArg A.subtype (b.sum_repr ⟨wordAt m ρ (FreeAlgebra.ι ℂ i), hA _ _⟩)
    rw [map_sub, sub_eq_zero]
    simp only [map_sum, map_smul] at h ⊢
    exact h.symm.trans (Finset.sum_congr rfl fun j _ => congrArg (v j • ·) (hp j).symm)
  have h2 := wordAt_eq_zero_of_closure hm hm1 hσ h1
  have h3 := wordAt_conj hm hm1 x ρ (FreeAlgebra.ι ℂ i - ∑ j, v j • p j)
  rw [h1, mul_zero, zero_mul] at h3
  rw [map_sub, sub_eq_zero, FreeAlgebra.lift_ι_apply] at h2 h3
  rw [h2, h3]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (v j • ·) ?_
  rw [wordAt_conj hm hm1, ← map_word m σ, hx, ← hp]
  rfl

end Closure

/-- **Representations that generate** the matrices of a group are good. -/
theorem isGood_of_forall_mem_adjoin {H : Type} [CommRing H] [HopfAlgebra ℂ H] [IsDomain H]
    [Algebra.FiniteType ℂ H] {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {n : ℕ} {m : Matrix (Fin n) (Fin n) H}
    (hm : ∀ x y : Points ℂ H ℂ, m.map (x * y).hom = m.map x.hom * m.map y.hom)
    (hm1 : m.map (1 : Points ℂ H ℂ).hom = 1)
    (hm' : ∀ x y : Points ℂ H ℂ, m.map x.hom = m.map y.hom → x = y) {g : ℕ}
    {ρ : Representation H g}
    (hρ : ∀ x : Points ℂ H ℂ,
      m.map x.hom ∈ Algebra.adjoin ℂ (Set.range fun i => m.map (ρ.1 i).hom)) :
    ρ.IsGood := by
  refine ⟨⟨{f | ∀ x, (Representation.conj x ρ).eval f = 0}, Set.ext fun σ => ⟨?_, fun hσ => ?_⟩⟩,
    fun h => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · rintro ⟨x, rfl⟩ f hf
    exact hf x
  · simp only [Algebra.adjoin_range_eq_range_freeAlgebra_lift] at hρ
    exact exists_conj_eq hm hm1 hσ hμ hρ hm'
  · refine Subgroup.mem_center_iff.2 fun x => hm' _ _ ?_
    have h1 : Algebra.adjoin ℂ (Set.range fun i => m.map (ρ.1 i).hom) ≤
        Subalgebra.centralizer ℂ {m.map h.hom} := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      have h2 : h * ρ.1 i * h⁻¹ = ρ.1 i := congrFun (congrArg Subtype.val hh) i
      rw [← hm, ← hm, ← mul_inv_eq_iff_eq_mul.1 h2]
    rw [hm, hm]
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 (h1 (hρ x)) _ rfl).symm
  · refine Subtype.ext (funext fun i => ?_)
    change h * ρ.1 i * h⁻¹ = ρ.1 i
    rw [← Subgroup.mem_center_iff.1 hh, mul_inv_cancel_right]

end StatementNotions.CentreHigher
