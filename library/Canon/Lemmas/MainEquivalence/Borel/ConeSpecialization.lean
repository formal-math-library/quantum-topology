import Canon.Lemmas.MainEquivalence.Nilpotency.SemisimplePart
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Homogeneous equations of a family of functions

Families `a`, `v` of elements of two algebras over a field are compared by their homogeneous
equations: those of `a` hold for `v` when, in projective space, `v` lies in the closure of `a`.
Over an algebraically closed field a closed cone that misses a hyperplane consists of finitely
many lines, so over a larger field its points are multiples of points over the field.

## Main definitions and results

* `MvPolynomial.IsConeSpecialization`: the relation.
* `MvPolynomial.exists_eq_mul_of_isConeSpecialization`: closed cones over larger fields.
* `MvPolynomial.exists_eq_algebraMap_mul`: cones that miss a hyperplane.
-/

namespace MvPolynomial

section

variable {k : Type*} [CommRing k] {σ A B C : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

/-- A homogeneous polynomial scales with its degree. -/
theorem aeval_mul_of_isHomogeneous {d : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous d) (t : A)
    (a : σ → A) : aeval (fun i ↦ t * a i) F = t ^ d * aeval a F := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hF.degree_eq_sum_deg_support he]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

variable (k) in
/-- The homogeneous equations of the family `a` hold for the family `v`: in projective space `v`
lies in the closure of `a`. -/
def IsConeSpecialization (a : σ → A) (v : σ → B) : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial σ k), F.IsHomogeneous d → aeval a F = 0 → aeval v F = 0

/-- The relation is transitive. -/
theorem IsConeSpecialization.trans {a : σ → A} {b : σ → B} {c : σ → C}
    (h : IsConeSpecialization k a b) (h' : IsConeSpecialization k b c) :
    IsConeSpecialization k a c := fun d F hF ha ↦ h' d F hF (h d F hF ha)

/-- The equations of a family hold for its images. -/
theorem isConeSpecialization_comp (a : σ → A) (φ : A →ₐ[k] B) :
    IsConeSpecialization k a (fun i ↦ φ (a i)) := fun d F hF ha ↦ by
  rw [← comp_aeval_apply, ha, map_zero]

/-- The equations of a family hold for its multiples. -/
theorem isConeSpecialization_mul (t : A) (a : σ → A) :
    IsConeSpecialization k a (fun i ↦ t * a i) := fun d F hF ha ↦ by
  rw [aeval_mul_of_isHomogeneous hF, ha, mul_zero]

/-- A polynomial vanishes on the cone of a family exactly when its homogeneous parts do. -/
theorem aeval_C_mul_X_eq_zero_iff (a : σ → A) (F : MvPolynomial σ k) :
    aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) F = 0 ↔
      ∀ d, aeval a (homogeneousComponent d F) = 0 := by
  have h (d : ℕ) : aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) (homogeneousComponent d F) =
      Polynomial.C (aeval a (homogeneousComponent d F)) * Polynomial.X ^ d := by
    simp_rw [mul_comm (Polynomial.C _)]
    rw [aeval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous d F)]
    congr 1
    exact (comp_aeval_apply (φ := (Polynomial.CAlgHom (R := k) (A := A))) _ _).symm
  have hF : aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) F =
      ∑ d ∈ Finset.range (F.totalDegree + 1),
        Polynomial.C (aeval a (homogeneousComponent d F)) * Polynomial.X ^ d := by
    conv_lhs => rw [← sum_homogeneousComponent F, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ h d
  rw [hF]
  constructor
  · intro h0 d
    rcases lt_or_ge F.totalDegree d with hd | hd
    · rw [homogeneousComponent_eq_zero _ _ hd, map_zero]
    · have := congrArg (Polynomial.coeff · d) h0
      simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff.mpr hd,
        if_true, Polynomial.coeff_zero] using this
  · intro h0
    exact Finset.sum_eq_zero fun d _ ↦ by rw [h0, map_zero, zero_mul]

/-- A map out of the functions on the cone of a family at a coordinate. -/
theorem apply_aeval_C_mul_X (a : σ → A) (y : Polynomial A →ₐ[k] B) (j : σ) :
    y (aeval (fun j ↦ Polynomial.C (a j) * Polynomial.X) (X (R := k) j)) =
      y Polynomial.X * y (Polynomial.C (a j)) := by
  rw [mul_comm, aeval_X, map_mul]

end

/-- **A closed cone over a larger field.**  If every zero over an algebraically closed field of
the homogeneous equations of a family is a multiple of a value of the family, the same holds over
all algebraically closed extensions. -/
theorem exists_eq_mul_of_isConeSpecialization {k A K : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [IsAlgClosed K] [Algebra k K] {n : ℕ}
    {a : Fin n → A} (ε : A →ₐ[k] k)
    (h : ∀ v : Fin n → k, v ≠ 0 → IsConeSpecialization k a v →
      ∃ (t : k) (g : A →ₐ[k] k), v = fun j ↦ t * g (a j))
    {v : Fin n → K} (hv : IsConeSpecialization k a v) :
    ∃ (t : K) (g : A →ₐ[k] K), v = fun j ↦ t * g (a j) := by
  let I := RingHom.ker (aeval (R := k) v)
  let φ : MvPolynomial (Fin n) k →ₐ[k] Polynomial A :=
    aeval fun j ↦ Polynomial.C (a j) * Polynomial.X
  let f : (MvPolynomial (Fin n) k ⧸ I) →ₐ[k] (Polynomial A ⧸ I.map φ) :=
    Ideal.quotientMapₐ _ φ Ideal.le_comap_map
  have hp (p : (MvPolynomial (Fin n) k ⧸ I) →ₐ[k] k) :
      ∃ b : (Polynomial A ⧸ I.map φ) →ₐ[k] k, b.comp f = p := by
    let q := p.comp (Ideal.Quotient.mkₐ k I)
    have hqI (F : MvPolynomial (Fin n) k) (hF : F ∈ I) : q F = 0 :=
      (congrArg p (Ideal.Quotient.eq_zero_iff_mem.mpr hF)).trans (map_zero p)
    have hqX : aeval (fun j ↦ q (X j)) = q := algHom_ext fun j ↦ aeval_X _ _
    have hq : IsConeSpecialization k a fun j ↦ q (X j) := hv.trans fun d F hF h0 ↦ by
      rw [hqX]
      exact hqI F h0
    obtain ⟨t, g, hg⟩ : ∃ (t : k) (g : A →ₐ[k] k), (fun j ↦ q (X j)) = fun j ↦ t * g (a j) := by
      by_cases h0 : (fun j ↦ q (X j)) = 0
      · exact ⟨0, ε, by rw [h0]; funext j; simp⟩
      · exact h _ h0 hq
    let y : Polynomial A →ₐ[k] k := Polynomial.eval₂AlgHom g t fun _ ↦ Commute.all _ _
    have hy : y.comp φ = q := algHom_ext fun j ↦ by
      refine (apply_aeval_C_mul_X a y j).trans ((congrFun hg j).trans ?_).symm
      simp [y]
    refine ⟨Ideal.Quotient.liftₐ _ y fun F hF ↦ ?_, Ideal.Quotient.algHom_ext _ ?_⟩
    · suffices I.map φ ≤ RingHom.ker y from this hF
      exact Ideal.map_le_iff_le_comap.mpr fun F hF ↦
        (DFunLike.congr_fun hy F).trans (hqI F hF)
    · exact AlgHom.ext fun F ↦ DFunLike.congr_fun hy F
  obtain ⟨b, hb⟩ := AlgHom.exists_comp_eq_of_forall_exists hp
    (j := Ideal.Quotient.liftₐ I (aeval v) fun _ h ↦ h) (RingHom.kerLift_injective _)
  refine ⟨b (Ideal.Quotient.mk _ Polynomial.X),
    (b.comp (Ideal.Quotient.mkₐ k _)).comp Polynomial.CAlgHom, ?_⟩
  funext j
  refine (Eq.trans ?_ (apply_aeval_C_mul_X a (b.comp (Ideal.Quotient.mkₐ k _)) j))
  exact (aeval_X v j).symm.trans (DFunLike.congr_fun hb (Ideal.Quotient.mk _ (X j))).symm

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {n : ℕ}

/-- **Cones that miss a hyperplane.**  If homogeneous equations over an algebraically closed field
have no common zero on the hyperplane `l = 0`, then their zeros over any larger field are
multiples of zeros over the field. -/
theorem exists_eq_algebraMap_mul {S : Set (MvPolynomial (Fin n) k)}
    (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d) {l : MvPolynomial (Fin n) k} (hl : l.IsHomogeneous 1)
    (h : ∀ y : Fin n → k, (∀ F ∈ S, aeval y F = 0) → aeval y l = 0 → y = 0) {u : Fin n → K}
    (hu : ∀ F ∈ S, aeval u F = 0) (i : Fin n) :
    ∃ c : k, u i = algebraMap k K c * aeval u l := by
  have hN (i : Fin n) : ∃ (N : ℕ) (b : MvPolynomial (Fin n) k),
      X i ^ N - b * l ∈ Ideal.span S := by
    have : X i ∈ (Ideal.span S ⊔ Ideal.span {l}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro y hy
      have : y = 0 := h y (fun F hF ↦ hy F (Ideal.mem_sup_left (Ideal.subset_span hF)))
        (hy l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self l)))
      simp [this]
    obtain ⟨N, hN⟩ := this
    obtain ⟨p, hp, q, hq, h⟩ := Submodule.mem_sup.mp hN
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    exact ⟨N, b, by rwa [← h, add_sub_cancel_right]⟩
  have hzero {v : Fin n → K} (hv : ∀ F ∈ S, aeval v F = 0) (i : Fin n) :
      ∃ (N : ℕ) (b : MvPolynomial (Fin n) k), v i ^ N = aeval v b * aeval v l := by
    obtain ⟨N, b, hb⟩ := hN i
    refine ⟨N, b, ?_⟩
    have : aeval v (X i ^ N - b * l) = 0 :=
      (Ideal.span_le (I := RingHom.ker (aeval v)).mpr hv) hb
    rwa [map_sub, map_pow, aeval_X, map_mul, sub_eq_zero] at this
  by_cases hl0 : aeval u l = 0
  · obtain ⟨N, b, hb⟩ := hzero hu i
    rw [hl0, mul_zero] at hb
    exact ⟨0, by rw [hl0, mul_zero]; exact eq_zero_of_pow_eq_zero hb⟩
  set t := aeval u l
  set v : Fin n → K := fun i ↦ t⁻¹ * u i with hv
  have hvS : ∀ F ∈ S, aeval v F = 0 := fun F hF ↦ by
    obtain ⟨d, hd⟩ := hS F hF
    rw [hv, aeval_mul_of_isHomogeneous hd, hu F hF, mul_zero]
  have hvl : aeval v l = 1 := by
    rw [hv, aeval_mul_of_isHomogeneous hl, pow_one, inv_mul_cancel₀ hl0]
  -- no valuation that is trivial on the ground field has a pole
  have key (V : ValuationSubring K) (hV : Set.range (algebraMap k K) ⊆ V.toSubring) (i : Fin n) :
      v i ∈ V.toSubring := by
    by_contra hi
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun i ↦ V.valuation (v i)
    have hm1 : 1 < V.valuation (v m) :=
      (not_le.mp fun h ↦ hi ((V.valuation_le_one_iff _).mp h)).trans_le (hm i)
    have hm0 : v m ≠ 0 := fun h ↦ by simp [h] at hm1
    let y : Fin n → K := fun i ↦ (v m)⁻¹ * v i
    have hy : ∀ F ∈ S, aeval y F = 0 := fun F hF ↦ by
      obtain ⟨d, hd⟩ := hS F hF
      rw [aeval_mul_of_isHomogeneous hd, hvS F hF, mul_zero]
    obtain ⟨N, b, hb⟩ := hzero hy m
    rw [show y m = 1 from inv_mul_cancel₀ hm0, one_pow, aeval_mul_of_isHomogeneous hl, hvl,
      mul_one, pow_one] at hb
    have hbV : aeval y b ∈ V.toSubring := eval₂_mem (fun _ _ ↦ hV ⟨_, rfl⟩) fun i ↦
      (V.valuation_le_one_iff _).mp (by
        rw [map_mul, map_inv₀]
        exact (inv_mul_le_one₀ (zero_lt_one.trans hm1)).mpr (hm i))
    rw [eq_mul_inv_iff_mul_eq₀ hm0, one_mul] at hb
    exact hm1.not_ge ((V.valuation_le_one_iff _).mpr (hb ▸ hbV))
  have hint : IsIntegral k (v i) := by
    set A := Subring.closure (Set.range (algebraMap k K)) with hA
    have h1 : v i ∈ (integralClosure A K).toSubring := by
      rw [hA, ← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V ↦ key V.1 V.2 i
    let f : k →+* A := (algebraMap k K).codRestrict A fun a ↦ Subring.subset_closure ⟨a, rfl⟩
    let := f.toAlgebra
    have : IsScalarTower k A K := .of_algebraMap_eq fun _ ↦ rfl
    have hf : Function.Surjective f := fun ⟨a, ha⟩ ↦ by
      obtain ⟨b, rfl⟩ := (Subring.closure_le (t := (algebraMap k K).range)).mpr subset_rfl ha
      exact ⟨b, rfl⟩
    have : Algebra.IsIntegral k A := Algebra.isIntegral_of_surjective hf
    exact isIntegral_trans _ h1
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k K)).2 ⟨v i, hint⟩
  have hc : algebraMap k K c = t⁻¹ * u i := congrArg Subtype.val hc
  exact ⟨c, by rw [hc, mul_comm, mul_inv_cancel_left₀ hl0]⟩

end MvPolynomial
