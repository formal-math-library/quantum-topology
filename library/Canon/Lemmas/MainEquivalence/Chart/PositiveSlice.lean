import Canon.Lemmas.MainEquivalence.Chart.Slice

/-!
# Slices of charts along exponentials

In a chart along exponentials the coordinates of weight zero and those of negative weight vanish on
an affine space with the coordinates of positive weight.

## Main results

* `SatakeTheory.CoarseFunctor.paramExp_append_zero`: exponentials with coefficient zero.
* `SatakeTheory.CoarseFunctor.ExponentialChart.exists_slice`: the affine space in the chart.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

section Word

variable {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}

/-- Exponentials with coefficient zero may be left out. -/
theorem expWord_append_of_forall (L : List (B × nilpotentDerivations P))
    {L' : List (B × nilpotentDerivations P)} (h : ∀ p ∈ L', p.1 = 0) :
    expWord (L ++ L') = expWord L := by
  induction L with
  | nil =>
    induction L' with
    | nil => rfl
    | cons p L' ih =>
      refine Eq.trans (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ ?_))
        (ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
      have h₀ (a : P) : ((scale p.1 p.2).1 ^ 1) a = 0 := by
        rw [pow_one]
        change algebraMap B P p.1 * p.2.1 a = 0
        rw [h p List.mem_cons_self, map_zero, zero_mul]
      have h₁ (a : P) : (expHom (scale p.1 p.2)).toAlgHom a = a :=
        (Module.End.locExp_apply_eq_truncExp (scale p.1 p.2).2.2 (h₀ a) le_rfl).trans
          (by simp [Module.End.truncExp_apply])
      exact h₁ _
  | cons p L ih => exact AffineTorsor.Hom.ext (congrArg (fun θ ↦ (expHom _).toAlgHom.comp
      (AffineTorsor.Hom.toAlgHom θ)) ih)

end Word

variable {C : TwoChartCurve k} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {p n d : ℕ}

/-- Exponentials of a family with coefficient zero may be left out. -/
theorem paramExp_append_zero {ψ : R →ₐ[k] S} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C S}
    (q : TwoChartTorsor.Hom ψ T T') (η : Fin (p + n) → nilpotentDerivations T.P) (x : Fin p → S) :
    paramExp q η (Fin.append x 0) = paramExp q (fun i ↦ η (Fin.castAdd n i)) x := by
  rw [paramExp, List.ofFn_add, paramWord, List.map_append, expWord_append_of_forall]
  · exact congrArg (fun L ↦ paramWord (List.ofFn L)) (funext fun i ↦
      congrArg (·, pushNilpotent q.homOverlap (η (Fin.castAdd n i))) (Fin.append_left x 0 i))
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    simp

variable {T₀ : TwoChartTorsor H C k}

/-- **The slice of a chart** where the coordinates of weight zero and others than the first ones,
which have positive weight, vanish. -/
theorem ExponentialChart.exists_slice (V : ExponentialChart T₀ R d (p + n))
    (hw : ∀ i, 0 < V.weight (Fin.castAdd n i)) (x : Fin p → S) :
    ∃ φ : V.functions →ₐ[k] S, (∀ r, φ (algebraMap R V.functions r) = algebraMap k S (V.point r)) ∧
      (∀ i, φ (V.x i) = Fin.append x 0 i) ∧ (Function.Bijective (MvPolynomial.aeval (R := k) x) →
        Function.Surjective φ ∧ RingHom.ker φ = Ideal.span
          (Set.range (fun i ↦ algebraMap R V.functions (V.base.coord i)) ∪
            Set.range fun j ↦ V.x (Fin.natAdd p j))) := by
  let f : MvPolynomial (Fin (p + n)) R →ₐ[k] S :=
    MvPolynomial.aevalTower ((Algebra.ofId k S).comp V.point) (Fin.append x 0)
  have hf : f V.multiplier = 1 := by
    have h₀ : V.point (V.multiplier.coeff 0) = 1 := by
      rw [← V.point_multiplier, MvPolynomial.aeval_zero]
      rfl
    rw [MvPolynomial.as_sum V.multiplier, map_sum, Finset.sum_eq_single 0]
    · exact (MvPolynomial.aevalTower_C ..).trans ((congrArg _ h₀).trans
        (map_one (Algebra.ofId k S)))
    · intro v hv hv₀
      have hw₀ := V.isWeightedHomogeneous (MvPolynomial.mem_support_iff.1 hv)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_add] at hw₀
      obtain ⟨j, hj⟩ : ∃ j, v (Fin.natAdd p j) ≠ 0 := by
        by_contra! h
        simp only [h, zero_smul, Finset.sum_const_zero, add_zero] at hw₀
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ nsmul_nonneg (hw i).le _] at hw₀
        refine hv₀ (Finsupp.ext fun i ↦ Fin.addCases (fun i ↦ ?_) h i)
        exact (smul_eq_zero.1 (hw₀ i (Finset.mem_univ _))).resolve_right (hw i).ne'
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
        Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd p j)), mul_zero]
      rw [map_pow, MvPolynomial.aevalTower_X, Fin.append_right, Pi.zero_apply, zero_pow hj]
    · intro h
      rw [MvPolynomial.notMem_support_iff.1 h, map_zero, map_zero]
  let φ : V.functions →ₐ[k] S := IsLocalization.liftAlgHom (M := Submonoid.powers V.multiplier)
    (f := f) (by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, hf, one_pow]
      exact isUnit_one)
  have hφ (z : MvPolynomial (Fin (p + n)) R) : φ (algebraMap _ V.functions z) = f z :=
    IsLocalization.lift_eq _ z
  have hφ₀ (r : R) : φ (algebraMap R V.functions r) = algebraMap k S (V.point r) :=
    (congrArg φ (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (p + n)) R) _ r)).trans
      ((hφ _).trans (MvPolynomial.aevalTower_C ..))
  have hφ₁ (i : Fin (p + n)) : φ (V.x i) = Fin.append x 0 i :=
    (hφ _).trans (MvPolynomial.aevalTower_X ..)
  refine ⟨φ, hφ₀, hφ₁, fun hx ↦ ?_⟩
  let g : S →ₐ[k] V.functions := (MvPolynomial.aeval fun i ↦ V.x (Fin.castAdd n i)).comp
    (AlgEquiv.ofBijective _ hx).symm.toAlgHom
  have hg (i : Fin p) : g (x i) = V.x (Fin.castAdd n i) := by
    have : (AlgEquiv.ofBijective _ hx).symm (x i) = .X i :=
      (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.aeval_X x i).symm
    exact (congrArg (MvPolynomial.aeval fun i ↦ V.x (Fin.castAdd n i)) this).trans
      (MvPolynomial.aeval_X _ i)
  have hφg (s : S) : φ (g s) = s := by
    obtain ⟨q, rfl⟩ := hx.2 s
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := (φ.comp g).comp (MvPolynomial.aeval x)) (g := MvPolynomial.aeval x) fun i ↦ by
        simp [hg, hφ₁]) q
  refine ⟨fun s ↦ ⟨g s, hφg s⟩, le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.2 ?_)⟩
  · set I := Ideal.span (Set.range (fun i ↦ algebraMap R V.functions (V.base.coord i)) ∪
      Set.range fun j ↦ V.x (Fin.natAdd p j))
    have hI {r : R} (hr : V.point r = 0) : algebraMap R V.functions r ∈ I := by
      have : Ideal.span (Set.range V.base.coord) ≤ I.comap (algebraMap R V.functions) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span (.inl ⟨i, rfl⟩)
      exact this (V.ker_point.le hr)
    have key : (Ideal.Quotient.mk I).comp ((g.comp φ : V.functions →ₐ[k] V.functions) :
        V.functions →+* V.functions) = Ideal.Quotient.mk I := by
      refine IsLocalization.ringHom_ext (Submonoid.powers V.multiplier)
        (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
      · change Ideal.Quotient.mk I (g (φ (algebraMap R V.functions r))) =
          Ideal.Quotient.mk I (algebraMap R V.functions r)
        rw [hφ₀, AlgHom.commutes, eq_comm, Ideal.Quotient.eq,
          IsScalarTower.algebraMap_apply k R V.functions, ← map_sub]
        exact hI (by rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self])
      · change Ideal.Quotient.mk I (g (φ (V.x i))) = Ideal.Quotient.mk I (V.x i)
        rw [hφ₁]
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left, hg]
        | right j =>
          rw [Fin.append_right, Pi.zero_apply, map_zero, map_zero, eq_comm,
            Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (.inr ⟨j, rfl⟩)
    have h₀ : Ideal.Quotient.mk I (g (φ z)) = Ideal.Quotient.mk I z := DFunLike.congr_fun key z
    have hz : φ z = 0 := hz
    rw [hz, map_zero, map_zero] at h₀
    exact Ideal.Quotient.eq_zero_iff_mem.1 h₀.symm
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have : V.point (V.base.coord i) = 0 := V.ker_point.ge (Ideal.subset_span ⟨i, rfl⟩)
      exact (hφ₀ _).trans (by rw [this, map_zero])
    · exact (hφ₁ _).trans (Fin.append_right ..)

end SatakeTheory.CoarseFunctor
