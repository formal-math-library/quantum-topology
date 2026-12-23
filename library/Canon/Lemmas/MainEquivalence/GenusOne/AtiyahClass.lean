import Canon.Lemmas.MainEquivalence.CurveBundle.ConstantRoots
import Canon.Lemmas.MainEquivalence.GenusOne.TraceDegree
import Canon.Lemmas.MainEquivalence.Higgs.Nilpotent
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Mathlib.Algebra.Lie.Killing

/-!
# The Atiyah class of a bundle of Lie algebras on a curve of genus one

Let the lattices of a bundle of Lie algebras on a curve have local connections that differ from one
connection of the generic fibre by vectors.  These form an adele, whose class in the first
cohomology is the Atiyah class.  Against an endomorphism of the bundle it gives the sum of the
eigenvalues times the degrees of the eigenbundles.  So in genus one it is zero if sections and forms
commute.

## Main results

* `IsAlgebraic.exists_idempotents`: spectral idempotents of an algebraic element.
* `CurveField.formPairing_traceSmul_eq_zero`: the Atiyah class against an endomorphism.
* `CurveField.exists_sub_mem_of_derivation`: the Atiyah class of a general bundle.
-/

open AlgebraicSet KaehlerDifferential Module Polynomial

/-- **Spectral idempotents**: an algebraic element of an algebra over an algebraically closed field
is a combination of idempotents up to nilpotent elements, and all these are polynomials in it. -/
theorem IsAlgebraic.exists_idempotents {k E : Type*} [Field k] [IsAlgClosed k] [Ring E]
    [Algebra k E] {T : E} (hT : IsAlgebraic k T) :
    ∃ (s : Finset k) (q : k → k[X]), ∑ c ∈ s, aeval T (q c) = 1 ∧
      ∀ c ∈ s, IsIdempotentElem (aeval T (q c)) ∧ ∃ m, aeval T ((X - C c) ^ m * q c) = 0 := by
  classical
  obtain ⟨p, hp0, hp⟩ := hT
  obtain ⟨P, hP'⟩ : ∃ P : k → k[X], ∀ c, P c = (X - C c) ^ p.roots.count c := ⟨_, fun c ↦ rfl⟩
  have hP : aeval T (∏ c ∈ p.roots.toFinset, P c) = 0 := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rw [Finset.prod_multiset_map_count] at h
    simp only [← hP'] at h
    rw [h, map_mul, aeval_C, ← Algebra.smul_def] at hp
    exact (smul_eq_zero.1 hp).resolve_left (leadingCoeff_ne_zero.2 hp0)
  generalize p.roots.toFinset = s at hP
  rcases s.eq_empty_or_nonempty with rfl | h0
  · rw [Finset.prod_empty, map_one] at hP
    exact ⟨∅, 0, by rw [Finset.sum_empty, hP], by simp⟩
  have hcop : Pairwise (Function.onFun IsCoprime fun i : s ↦ P i) := fun c c' h ↦ by
    simp only [Function.onFun, hP']
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' ↦ h (Subtype.ext h')).isUnit).pow
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime h0).2 hcop
  obtain ⟨q, hq⟩ : ∃ q : k → k[X], ∀ c, q c = μ c * ∏ j ∈ s \ {c}, P j := ⟨_, fun c ↦ rfl⟩
  simp only [← hq] at hμ
  have h1 (c) (hc : c ∈ s) : aeval T (P c * q c) = 0 := by
    rw [hq, mul_left_comm, ← Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hc, map_mul, hP,
      mul_zero]
  have hsum : ∑ c ∈ s, aeval T (q c) = 1 := by rw [← map_sum, hμ, map_one]
  refine ⟨s, q, hsum, fun c hc ↦ ⟨?_, _, hP' c ▸ h1 c hc⟩⟩
  have h2 := congrArg (aeval T (q c) * ·) hsum
  simp only [Finset.mul_sum, mul_one] at h2
  rw [Finset.sum_eq_single_of_mem c hc fun c' hc' h ↦ ?_] at h2
  · exact h2
  · obtain ⟨r, hr⟩ : P c' ∣ q c :=
      hq c ▸ (Finset.dvd_prod_of_mem P (by simp [hc', h])).mul_left _
    rw [← map_mul, hr, mul_right_comm, map_mul, h1 c' hc', zero_mul]

namespace CurveField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k] [LieRing V] [LieAlgebra K V] [Module k V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {δ : Derivation k K K} {D : V →+ V} {a : adeles L} {η : Ω[K⁄k]}

/-- The trace of the adjoint action against an endomorphism, times a form. -/
noncomputable def traceSmul (η : Ω[K⁄k]) : End K V →ₗ[K] V →ₗ[K] Ω[K⁄k] :=
  LinearMap.mk₂ K (fun N v ↦ LinearMap.trace K V (LieAlgebra.ad K V v * N) • η)
    (fun N N' v ↦ by rw [mul_add, map_add, add_smul])
    (fun c N v ↦ by rw [mul_smul_comm, map_smul, smul_assoc])
    (fun N v w ↦ by rw [map_add, add_mul, map_add, add_smul])
    (fun c N v ↦ by rw [map_smul, smul_mul_assoc, map_smul, smul_assoc])

/-- **The Atiyah class against an endomorphism** is zero if the summands on which the endomorphism
is invertible have degree zero. -/
theorem formPairing_traceSmul_eq_zero [FiniteDimensional K V] (hL : IsLatticeFamily L)
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v)
    (ha : ∀ x, ∀ v ∈ L x, D v + ⁅a.1 x, v⁆ ∈ L x)
    (hδ : ∀ f, δ f • η = KaehlerDifferential.D k K f) (hη : ∀ x, η ∈ regularForms x) {T : End K V}
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x)
    (h : ∀ q r : k[X], IsIdempotentElem (aeval T q) → aeval T (r * X * q) = aeval T q →
      chi (restrict L (LinearMap.range (aeval T q))) =
        finrank K (LinearMap.range (aeval T q)) * (1 - genus k K)) :
    formPairing hL (traceSmul η T) a = 0 := by
  have hnil {N : End K V} (hN : ∀ x, ∀ v ∈ L x, N v ∈ L x) (hN' : IsNilpotent N) :
      formPairing hL (traceSmul η N) a = 0 :=
    hL.finsum_placeResidue_trace_smul_eq_zero (δ := δ.restrictScalars ℤ) hD ha hN' fun x ↦
      ⟨1, one_ne_zero, by simpa using hN x, by simpa using hη x⟩
  obtain ⟨p, hp, hpT⟩ := exists_map_eq_charpoly hL hT
  obtain ⟨s, q, hsum, hq⟩ := IsAlgebraic.exists_idempotents (T := T) ⟨p, hp.ne_zero, by
    rw [← aeval_map_algebraMap K, hpT, LinearMap.aeval_self_charpoly]⟩
  have hT' : T = ∑ c ∈ s, (c • aeval T (q c) + aeval T ((X - C c) * q c)) := by
    conv_lhs => rw [← mul_one T, ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, ← Algebra.smul_def, add_sub_cancel]
  rw [hT', map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨hidem, m, hm⟩ := hq c hc
  rw [map_add, map_add, LinearMap.add_apply, hnil (fun x v ↦ aeval_mem (hT x) _) ?_, add_zero]
  · rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_smul, map_zero, map_zero, LinearMap.zero_apply]
    obtain ⟨u, w, huw⟩ : IsCoprime (X : k[X]) ((X - C c) ^ m) := by
      have h := isCoprime_X_sub_C_of_isUnit_sub (a := 0) (b := c) (by simpa using hc0)
      rw [C_0, sub_zero] at h
      exact h.pow_right
    have hinv : aeval T (u * X * q c) = aeval T (q c) := by
      rw [show u * X * q c = q c - w * ((X - C c) ^ m * q c) by linear_combination q c * huw,
        map_sub, map_mul, hm, mul_zero, sub_zero]
    have hchi := h _ _ hidem hinv
    have hπL (x) (v) (hv : v ∈ L x) : aeval T (q c) v ∈ L x := aeval_mem (hT x) _ hv
    generalize aeval T (q c) = π at *
    have hπ (v : LinearMap.range π) : π.rangeRestrict v = v := by
      obtain ⟨_, v, rfl⟩ := v
      exact Subtype.ext (LinearMap.congr_fun hidem v)
    have key := (hL.restrict (LinearMap.range π)).finsum_placeResidue_trace (η := η)
      (D := π.rangeRestrict.toAddMonoidHom.comp (D.comp (LinearMap.range π).subtype.toAddMonoidHom))
      (A := fun x ↦ π.rangeRestrict ∘ₗ LieAlgebra.ad K V (a.1 x) ∘ₗ (LinearMap.range π).subtype)
      (δ := δ) (fun f v ↦ ?_) (fun x v hv ↦ ?_) hδ hη
    · rw [hchi, sub_self, Int.cast_zero] at key
      rw [← algebraMap_smul K c, map_smul, algebraMap_smul, map_smul, LinearMap.smul_apply,
        formPairing_apply]
      refine (congrArg (c • ·) ?_).trans (smul_zero c)
      rw [← key]
      refine finsum_congr fun x ↦ congrArg (fun f : K ↦ placeResidue x (f • η)) ?_
      exact LinearMap.trace_comp_comm' π.rangeRestrict
        (LieAlgebra.ad K V (a.1 x) ∘ₗ (LinearMap.range π).subtype)
    · change π.rangeRestrict (D (f • (v : V))) = _
      rw [hD, map_add, map_smul, map_smul, hπ]
      rfl
    · have h1 := hπL x _ (ha x v hv)
      rw [map_add] at h1
      exact h1
  · refine ⟨m + 1, ?_⟩
    rw [← map_pow, mul_pow, pow_succ, pow_succ, mul_comm (q c ^ m), mul_mul_mul_comm,
      mul_comm _ (q c), mul_assoc, ← mul_assoc, map_mul, mul_comm (q c), hm, zero_mul]

omit [IsAlgClosed k] in
/-- The linear maps to the differentials are the multiples of one nonzero form by a nondegenerate
bilinear form. -/
theorem exists_smulRight_eq {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hη : η ≠ 0) (φ : V →ₗ[K] Ω[K⁄k]) :
    ∃ w, φ = (B w).smulRight η := by
  choose s hs using fun v ↦ exists_smul_eq_of_ne_zero hη (φ v)
  have hinj := smul_left_injective K hη
  let s' : Dual K V :=
    { toFun := s
      map_add' v w := hinj (by simp [add_smul, hs])
      map_smul' c w := hinj (by simp [hs, mul_smul]) }
  obtain ⟨w, hw⟩ := (B.toDual hB).surjective s'
  refine ⟨w, LinearMap.ext fun v ↦ ?_⟩
  have h : B w v = s v := LinearMap.congr_fun hw v
  rw [LinearMap.smulRight_apply, h, hs]

/-- **The Atiyah class of a general bundle of Lie algebras** on a curve of genus one is zero. -/
theorem exists_sub_mem_of_derivation [FiniteDimensional K V] [LieAlgebra.IsKilling K V]
    (hL : IsLatticeFamily L) (hself : IsSelfDual L (killingForm K V))
    (hlie : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x) (hg : genus k K = 1)
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v)
    (ha : ∀ x, ∀ v ∈ L x, D v + ⁅a.1 x, v⁆ ∈ L x)
    (hδ : ∀ f, δ f • η = KaehlerDifferential.D k K f) (hη0 : η ≠ 0)
    (hη : ∀ (x : Place k K) f, f • η ∈ regularForms x ↔ f ∈ x.ring)
    (h : ∀ φ ∈ dualForms L, ∀ s ∈ H0 L, φ ∘ₗ LieAlgebra.ad K V s = 0) :
    ∃ b, ∀ x, a.1 x - b ∈ L x := by
  have hκ := LieAlgebra.IsKilling.killingForm_nondegenerate K V
  have hη' (x) : η ∈ regularForms x := by simpa using (hη x 1).2 (one_mem _)
  have hmem (w : V) : (killingForm K V w).smulRight η ∈ dualForms L ↔ w ∈ H0 L := by
    rw [mem_dualForms, mem_H0]
    exact forall_congr' fun x ↦ (forall₂_congr fun v _ ↦ hη x _).trans (hself x w).symm
  have hz : (Submodule.Quotient.mk a : H1 L) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f ↦ ?_
    obtain ⟨φ, rfl⟩ := (bijective_dualityPairing hL).2 f
    obtain ⟨w, hw⟩ := exists_smulRight_eq hκ hη0 φ.1
    have hw0 : w ∈ H0 L := (hmem w).1 (hw ▸ φ.2)
    have h1 : φ.1 = traceSmul η (LieAlgebra.ad K V w) := hw.trans (LinearMap.ext fun v ↦
      congrArg (· • η) (LieModule.traceForm_comm K V V w v))
    rw [dualityPairing_mk, h1]
    have hwL (x) (v) (hv : v ∈ L x) : LieAlgebra.ad K V w v ∈ L x := hlie x w (mem_H0.1 hw0 x) v hv
    refine formPairing_traceSmul_eq_zero hL hD ha hδ hη' hwL fun q r hq hr ↦ ?_
    set W := LinearMap.range (aeval (LieAlgebra.ad K V w) q)
    have hT (v : V) (hv : ⁅w, v⁆ = 0) : aeval (LieAlgebra.ad K V w) q v = 0 := by
      rw [← hr, mul_right_comm, map_mul, Module.End.mul_apply, aeval_X, LieAlgebra.ad_apply, hv,
        map_zero]
    have hW (v : W) : aeval (LieAlgebra.ad K V w) q v = v := by
      obtain ⟨_, v, rfl⟩ := v
      exact LinearMap.congr_fun hq v
    have h2 : H0 (restrict L W) = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv ↦ by
      have hv' : (v : V) ∈ H0 L := mem_H0.2 fun x ↦ mem_H0.1 hv x
      refine Subtype.ext ((hW v).symm.trans (hT _ (hκ.1 _ fun u ↦ ?_)))
      have h2 : killingForm K V v ⁅w, u⁆ • η = 0 :=
        LinearMap.congr_fun (h _ ((hmem v).2 hv') w hw0) u
      rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
        neg_eq_zero]
      exact (smul_eq_zero.1 h2).resolve_right hη0
    have h3 : dualForms (restrict L W) = ⊥ := (Submodule.eq_bot_iff _).2 fun ψ hψ ↦ by
      have h3 := h (ψ ∘ₗ (aeval (LieAlgebra.ad K V w) q).rangeRestrict ∘ₗ
        aeval (LieAlgebra.ad K V w) r) (fun x v hv ↦ hψ x _ ?_) w hw0
      · refine LinearMap.ext fun v ↦ ?_
        have h4 : (aeval (LieAlgebra.ad K V w) q).rangeRestrict
            (aeval (LieAlgebra.ad K V w) r ⁅w, (v : V)⁆) = v := Subtype.ext (by
          rw [← hW v]
          conv_rhs => rw [← hr, mul_comm, map_mul, map_mul, aeval_X]
          rw [hW]
          rfl)
        exact (congrArg ψ h4).symm.trans (LinearMap.congr_fun h3 v)
      · exact aeval_mem (hwL x) q (aeval_mem (hwL x) r hv)
    rw [chi, h2, ← finrank_dualForms (hL.restrict W), h3, hg]
    simp
  obtain ⟨u, hu, _, ⟨b, rfl⟩, hub⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1
    ((Submodule.Quotient.mk_eq_zero _).1 hz))
  refine ⟨b, fun x ↦ ?_⟩
  have h1 : u x + b = a.1 x := congrFun hub x
  rw [← h1, add_sub_cancel_right]
  exact mem_boundedAdeles.1 hu x

end CurveField
