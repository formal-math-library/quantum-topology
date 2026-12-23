/-
The closed formula for the braiding of the vector representation is the braiding of the quantum
group.
-/
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.UniversalRMatrix
import Canon.Lemmas.Hopf.FRT.ClassicalPairing
import Canon.Lemmas.Hopf.FRT.YangBaxterBCD
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.MixedLemmas.YangBaxter.VectorModule

/-!
# The matrix of the vector representation is the braiding of the quantum group

For the series of types `B`, `C` and `D`, in a rescaled basis whose first vector has the highest
weight, the braiding that the universal R-matrix gives on the tensor square of the vector
representation has the matrix `YangBaxter.vectorBraiding`.

## Main results

* `MixedLemmas.VectorRep.vectorBraiding_mul_pairMatrix`: the closed formula commutes with the
  quantum group.
* `MixedLemmas.VectorRep.isHighestWeightSum_frontRep`: the representation is the irreducible one
  with the highest weight of the vector representation.
* `MixedLemmas.VectorRep.braiding_frontRep`: the braiding is the closed formula.
* `MixedLemmas.VectorRep.exists_braiding_mul_eq`: the same for the vector representation itself,
  up to a change of basis.
-/

open scoped TensorProduct Kronecker

open Matrix QuantumGroup Bialgebra.FRT FurtherTheory.ClassicalRMatrix

universe u

namespace MixedLemmas.VectorRep

open ClassicalSeries (A)

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ}

section Pair

variable {U : Type*} [Semiring U] [Algebra k U] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (π : U →ₐ[k] Matrix ι ι k)

/-- The matrix of a pure tensor in a pair of copies of a representation. -/
theorem pairMatrix_tmul (u v : U) : pairMatrix π (u ⊗ₜ v) = π u ⊗ₖ π v := by
  ext
  simp [pairMatrix]

/-- The matrix of a sum in a pair of copies of a representation. -/
theorem pairMatrix_add (X Y : U ⊗[k] U) :
    pairMatrix π (X + Y) = pairMatrix π X + pairMatrix π Y := by
  ext
  simp [pairMatrix]

end Pair

section Commutation

variable {t : kˣ} {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
  Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}

/-- The action on the tensor square through the opposite coproduct, in the new basis. -/
theorem pairMatrix_frontRep_comm
    (X : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) ⊗[k]
      Uq k t (RootDatum.rootLattice (S.cartanDatum n)))
    (p q : Fin (S.dim n) × Fin (S.dim n)) :
    pairMatrix (frontRep π) (TensorProduct.comm k _ _ X) p q =
      (S.gauge n t p.2.rev * S.gauge n t p.1.rev)⁻¹ *
        (pairMatrix π X (p.2.rev, p.1.rev) (q.2.rev, q.1.rev) *
          (S.gauge n t q.2.rev * S.gauge n t q.1.rev)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [pairMatrix]
  | tmul u v =>
    simp only [TensorProduct.comm_tmul, pairMatrix_tmul, kroneckerMap_apply, frontRep_apply,
      mul_inv]
    ring
  | add u v hu hv =>
    rw [map_add, pairMatrix_add, pairMatrix_add, Matrix.add_apply, Matrix.add_apply, hu, hv]
    ring

variable (hS : S ≠ A)
include hS

/-- The closed formula is the flip after the standard matrix, in the new basis. -/
theorem vectorBraiding_eq (hq : (t ^ S.scale) ^ 2 ≠ 1) (p q : Fin (S.dim n) × Fin (S.dim n)) :
    YangBaxter.vectorBraiding S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) p q =
      (S.gauge n t p.2.rev * S.gauge n t p.1.rev)⁻¹ *
        ((S.rMatrix n t).submatrix Prod.swap id (p.2.rev, p.1.rev) (q.2.rev, q.1.rev) *
          (S.gauge n t q.2.rev * S.gauge n t q.1.rev)) := by
  obtain ⟨d, hd⟩ := ClassicalSeries.exists_isVector hS hq
  have h := hd.X_rev p.1 p.2 q.1 q.2
  rw [hd.X_eq, hd.X_eq] at h
  have h1 := S.gauge_ne_zero n t p.1.rev
  have h2 := S.gauge_ne_zero n t p.2.rev
  have h3 := S.gauge_ne_zero n t q.1.rev
  have h4 := S.gauge_ne_zero n t q.2.rev
  rw [submatrix_apply, Prod.swap_prod_mk, id, ClassicalSeries.rMatrix_eq_gauge hS, h]
  field_simp

/-- **The closed formula commutes with the quantum group**, which acts on the tensor square of
the vector representation through the opposite coproduct. -/
theorem vectorBraiding_mul_pairMatrix (hn : S.minParam ≤ n) (hq : (t ^ S.scale) ^ 2 ≠ 1)
    (hπ : S.IsVectorRepresentation n t π)
    (x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))) :
    YangBaxter.vectorBraiding S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) *
        pairMatrix (frontRep π) (TensorProduct.comm k _ _ (Coalgebra.comul x)) =
      pairMatrix (frontRep π) (TensorProduct.comm k _ _ (Coalgebra.comul x)) *
        YangBaxter.vectorBraiding S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) := by
  obtain ⟨d, hd⟩ := ClassicalSeries.exists_isVector (n := n) hS hq
  have hR : S.rMatrix n t * pairMatrix π (Coalgebra.comul x) =
      pairMatrix π (TensorProduct.comm k _ _ (Coalgebra.comul x)) * S.rMatrix n t :=
    ClassicalSeries.intertwine_rMatrix hS hd
      (ClassicalSeries.IsVectorRepresentation.intertwines_gauge hS hn hd hπ .braid) x
  have h := submatrix_swap_mul π hR
  ext p q
  have h' := congrFun (congrFun h (p.2.rev, p.1.rev)) (q.2.rev, q.1.rev)
  simp only [Matrix.mul_apply] at h' ⊢
  let σ : Fin (S.dim n) × Fin (S.dim n) ≃ Fin (S.dim n) × Fin (S.dim n) :=
    (Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)
  have hσ : ∀ r, σ r = (r.2.rev, r.1.rev) := fun _ => rfl
  rw [← σ.sum_comp, ← σ.sum_comp (fun r => pairMatrix π (Coalgebra.comul x) _ r * _)] at h'
  simp only [hσ] at h'
  have hg := fun r : Fin (S.dim n) × Fin (S.dim n) =>
    mul_ne_zero (S.gauge_ne_zero n t r.2.rev) (S.gauge_ne_zero n t r.1.rev)
  have key : ∀ a b c d e : k, b ≠ 0 → (a⁻¹ * (c * b)) * (b⁻¹ * (d * e)) = a⁻¹ * (c * d) * e :=
    fun a b c d e hb => by field_simp
  simp only [vectorBraiding_eq hS hq, pairMatrix_frontRep_comm, key _ _ _ _ _ (hg _),
    ← Finset.mul_sum, ← Finset.sum_mul, h']

end Commutation

variable {s : kˣ}

/-- The closed formula exchanges a basis vector and the first one, with a scalar. -/
theorem vectorBraiding_apply_first (hS : S ≠ A) (hn : S.minParam ≤ n) {e : Fin (S.dim n)}
    (he : (e : ℕ) = 0) (p : Fin (S.dim n) × Fin (S.dim n)) (a : Fin (S.dim n)) :
    YangBaxter.vectorBraiding S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k) p (a, e) =
      if p = (e, a) then ((s ^ (S.cartanDatum n).scaledWeightForm (coordinate S n a.rev)
        (coordinate S n e.rev) : kˣ) : k) else 0 := by
  have hrev : e ≠ e.rev := fun h => by
    have h' := congrArg Fin.val h
    have := ClassicalSeries.two_mul_le_dim (n := n) hS
    have : 0 < n := lt_of_lt_of_le
      (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
    rw [Fin.val_rev] at h'
    omega
  have h1 : ¬ a < e := fun h => by have := Fin.lt_def.1 h; omega
  have h2 : ¬ (e = a.rev ∧ p.1 = p.2.rev ∧ a < p.2) := fun h => by
    have := Fin.lt_def.1 h.2.2
    have := congrArg Fin.val h.1
    have := p.2.isLt
    simp only [Fin.val_rev] at *
    omega
  have h3 : (p.1 = e ∧ p.2 = a) = (p = (e, a)) := by rw [Prod.ext_iff]
  simp only [YangBaxter.vectorBraiding, h1, and_false, if_false, add_zero, h2, sub_zero, h3]
  refine if_congr Iff.rfl ?_ rfl
  rw [scaledWeightForm_of_ne_A hS hn, Fin.rev_rev, _root_.zpow_mul, ← _root_.zpow_natCast]
  rcases eq_or_ne a e with rfl | h
  · simp [hrev, hrev.symm]
  · by_cases h4 : e = a.rev
    · subst h4
      simp [h, h.symm]
    · simp [h, h4, Ne.symm h4]

variable {π : Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k} (hn : S.minParam ≤ n)
  (hπ : S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π)
include hn hπ

omit hπ in
/-- A basis vector on which the torus acts through a weight of the vector representation is a
weight vector. -/
theorem isWeightVector_single {σ : Fin (S.dim n) → Fin (S.dim n)}
    (hK : ∀ μ : Fin (S.rank n) →₀ ℤ, π (Uq.K k _ _ μ) = diagonal fun a =>
      (((s ^ (S.cartanDatum n).index) ^ ∑ i, μ i * S.rootWeightPairing n i (σ a) : kˣ) : k))
    (a : Fin (S.dim n)) :
    IsWeightVector (S.cartanDatum n) s π (coordinate S n (σ a)) (Pi.single a 1) := by
  intro i
  rw [hK, d_mul_coordinate hn]
  ext b
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne b a with rfl | h
  · simp [Finsupp.single_apply, ite_mul]
  · simp [h]

/-- The first basis vector is singular. -/
theorem isSingular_single {e : Fin (S.dim n)} (he : (e : ℕ) = 0) :
    IsSingular (S.cartanDatum n) s (frontRep π) (Pi.single e 1) := by
  intro i
  ext b
  rw [mulVec_single_one, col_apply, frontRep_apply, (hπ i).2.1, Pi.zero_apply]
  refine mul_eq_zero_of_right _ ?_
  by_contra h
  have h1 := Fin.lt_def.1 (vectorE_shift hn h).1
  have := b.isLt
  simp only [Fin.val_rev] at h1
  omega

/-- A singular vector with a coordinate that is not zero at a basis vector, and no other, is a
multiple of the first basis vector. -/
theorem val_eq_zero_of_isSingular {y : Fin (S.dim n) → k}
    (hy : IsSingular (S.cartanDatum n) s (frontRep π) y) {e : Fin (S.dim n)} (he : y e ≠ 0)
    (hy' : y = y e • Pi.single e 1) : (e : ℕ) = 0 := by
  by_contra h
  have := e.isLt
  obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn (s ^ (S.cartanDatum n).index) (a := e.rev)
    (by rw [Fin.val_rev]; omega)
  have h1 := congrFun (hy i) r.rev
  rw [hy', mulVec_smul, mulVec_single_one, Pi.smul_apply, col_apply, frontRep_apply,
    (hπ i).2.1, Fin.rev_rev] at h1
  exact mul_ne_zero he (mul_ne_zero (mul_ne_zero (inv_ne_zero (S.gauge_ne_zero n _ _))
    (S.gauge_ne_zero n _ _)) hr) h1

variable (hs : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1)
include hs

/-- The weight of a weight vector with a coordinate that is not zero. -/
theorem eq_coordinate_of_isWeightVector {μ : Fin (S.rank n) → ℤ} {x : Fin (S.dim n) → k}
    (hx : IsWeightVector (S.cartanDatum n) s (frontRep π) μ x) {a : Fin (S.dim n)}
    (ha : x a ≠ 0) : μ = coordinate S n a.rev := by
  funext i
  have h := congrFun (hx i) a
  rw [frontRep_K hπ, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have h1 := zpow_injective hs (Units.ext (mul_right_cancel₀ ha h))
  have hd : ((S.cartanDatum n).d i : ℤ) ≠ 0 := by exact_mod_cast ((S.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  rw [d_mul_coordinate hn, ← h1]
  simp [Finsupp.single_apply, ite_mul]

/-- A weight vector is a multiple of a basis vector. -/
theorem eq_smul_single_of_isWeightVector {μ : Fin (S.rank n) → ℤ} {x : Fin (S.dim n) → k}
    (hx : IsWeightVector (S.cartanDatum n) s (frontRep π) μ x) {a : Fin (S.dim n)}
    (ha : x a ≠ 0) : x = x a • Pi.single a 1 := by
  ext b
  rcases eq_or_ne b a with rfl | hb
  · simp
  · by_contra h
    have h1 : x b ≠ 0 := fun h' => h (by simp [h', hb])
    exact hb (Fin.rev_injective (coordinate_injective hn
      ((eq_coordinate_of_isWeightVector hn hπ hs hx h1).symm.trans
        (eq_coordinate_of_isWeightVector hn hπ hs hx ha))))

/-- **The vector representation is the irreducible representation** with its highest weight. -/
theorem isHighestWeightSum_frontRep {e : Fin (S.dim n)} (he : (e : ℕ) = 0) :
    QuantumInvariant.IsLinkValue.IsHighestWeightSum (S.cartanDatum n) s (frontRep π)
      fun _ => coordinate S n e.rev := by
  refine ⟨fun _ _ _ h => absurd rfl h, fun _ => ⟨⟨Pi.single e 1, ?_, fun _ h => absurd rfl h,
    isWeightVector_single hn (frontRep_K hπ) e, isSingular_single hn hπ he⟩, fun y hy _ t _ => ?_⟩⟩
  · simp
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 hy
    obtain ⟨u, hu⟩ := frontRep_surjective hπ hn hs
      (Matrix.of fun a b => if b = c then t a * (y c)⁻¹ else 0)
    refine ⟨u, funext fun a => ?_⟩
    rw [hu, mulVec, dotProduct, Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp [mul_assoc, inv_mul_cancel₀ hc]

variable (hS : S ≠ A)
include hS

/-- The closed formula has the two properties that characterise the braiding. -/
theorem isBraiding_vectorBraiding :
    IsBraiding (S.cartanDatum n) s (frontRep π) (YangBaxter.vectorBraiding S.formParity (S.dim n)
      (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k)) := by
  have hsc : S.scale ≠ 0 := by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
  have hq : ((s ^ (S.cartanDatum n).index) ^ S.scale) ^ 2 ≠ 1 := by
    rw [← pow_mul]
    exact hs _ (mul_ne_zero hsc two_ne_zero)
  have hcomm := vectorBraiding_mul_pairMatrix hS hn hq hπ
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, fun κ ν z y hz hy hy' => ?_⟩
  · have h := hcomm (Uq.E k _ _ i)
    rwa [Uq.comul_apply, Uq.comul_E, LatticeDatum.rootLattice_root, map_add,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, pairMatrix_add, pairMatrix_tmul,
      pairMatrix_tmul, map_one, add_comm] at h
  · have h := hcomm (Uq.F k _ _ i)
    rwa [Uq.comul_apply, Uq.comul_F, LatticeDatum.rootLattice_root, map_add,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, pairMatrix_add, pairMatrix_tmul,
      pairMatrix_tmul, map_one, add_comm] at h
  · have h := hcomm (Uq.K k _ _ γ)
    rwa [Uq.comul_apply, Uq.comul_K, TensorProduct.comm_tmul, pairMatrix_tmul] at h
  rcases eq_or_ne z 0 with rfl | hz0
  · ext
    simp [mulVec, dotProduct]
  rcases eq_or_ne y 0 with rfl | hy0
  · ext
    simp [mulVec, dotProduct]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hz0
  obtain ⟨e, he⟩ := Function.ne_iff.1 hy0
  have hz1 := eq_smul_single_of_isWeightVector hn hπ hs hz ha
  have hy1 := eq_smul_single_of_isWeightVector hn hπ hs hy he
  have hz2 : ∀ b, b ≠ a → z b = 0 := fun b hb => by rw [hz1]; simp [hb]
  have hy2 : ∀ b, b ≠ e → y b = 0 := fun b hb => by rw [hy1]; simp [hb]
  rw [eq_coordinate_of_isWeightVector hn hπ hs hz ha,
    eq_coordinate_of_isWeightVector hn hπ hs hy he]
  ext p
  rw [mulVec, dotProduct, Finset.sum_eq_single (a, e) _ (by simp),
    vectorBraiding_apply_first hS hn (val_eq_zero_of_isSingular hn hπ hy' he hy1), Pi.smul_apply,
    smul_eq_mul]
  · split_ifs with h
    · rw [h, mul_comm (z a)]
    · rw [zero_mul, eq_comm]
      refine mul_eq_zero_of_right _ ?_
      by_cases h1 : p.1 = e
      · rw [hz2 p.2 fun h2 => h (Prod.ext h1 h2), mul_zero]
      · rw [hy2 _ h1, zero_mul]
  · intro b _ hb
    refine mul_eq_zero_of_right _ ?_
    by_cases h1 : b.1 = a
    · rw [hy2 b.2 fun h2 => hb (Prod.ext h1 h2), mul_zero]
    · rw [hz2 _ h1, zero_mul]

/-- **The braiding of the vector representation is the closed formula**, in the new basis. -/
theorem braiding_frontRep {w : List (Fin (S.rank n))} (hw : (S.cartanDatum n).IsLongestWord w) :
    braiding (S.cartanDatum n) s (frontRep π) (frontRep π) w =
      YangBaxter.vectorBraiding S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k) := by
  have hdim : 0 < S.dim n := by
    have := ClassicalSeries.two_mul_le_dim (n := n) hS
    have : 0 < n := lt_of_lt_of_le
      (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
    omega
  have h := isHighestWeightSum_frontRep hn hπ hs (e := ⟨0, hdim⟩) rfl
  exact IsBraiding.unique _ s _ hs _ h (isBraiding_braiding _ s hs _ _ h w hw)
    (isBraiding_vectorBraiding hn hπ hs hS)

omit hπ in
/-- **The braiding of the vector representation is the closed formula**, after a change of
basis. -/
theorem exists_braiding_mul_eq :
    ∃ (π : Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) (g : Matrix (Fin (S.dim n)) (Fin (S.dim n)) k),
      S.IsVectorRepresentation n _ π ∧ IsUnit g ∧
        ∀ w, (S.cartanDatum n).IsLongestWord w →
          braiding (S.cartanDatum n) s π π w * g ⊗ₖ g =
            g ⊗ₖ g * YangBaxter.vectorBraiding S.formParity (S.dim n)
              (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k) := by
  obtain ⟨π, hπ, -⟩ := ClassicalSeries.exists_isVectorRepresentation hS hn (hs 4 four_ne_zero)
  set g := S.gauge n (s ^ (S.cartanDatum n).index) with hg
  have hg0 : ∀ a, g a ≠ 0 := S.gauge_ne_zero n _
  set T := (diagonal g).submatrix id Fin.revPerm with hT
  set T' := (diagonal fun a => (g a)⁻¹).submatrix Fin.revPerm id with hT'
  have h1 : T * T' = 1 := by
    rw [hT, hT', submatrix_mul_equiv, diagonal_mul_diagonal]
    simp [hg0]
  have h2 : T' * T = 1 := by
    rw [hT, hT', ← submatrix_mul _ _ _ _ _ Function.bijective_id, diagonal_mul_diagonal]
    simp [hg0]
  have h3 : ∀ u, T' * π u = frontRep π u * T' := fun u => by
    ext a b
    rw [hT', mul_apply, mul_apply,
      Finset.sum_eq_single a.rev (fun c _ hc => by simp [Ne.symm hc]) (by simp),
      Finset.sum_eq_single b.rev (fun c _ hc => by simp [Fin.rev_eq_iff, hc]) (by simp)]
    simp [frontRep_apply, ← hg, hg0, mul_right_comm]
  refine ⟨π, T, hπ, ⟨⟨T, T', h1, h2⟩, rfl⟩, fun w hw => ?_⟩
  have hW : ⨆ μ, weightVectors (S.cartanDatum n) s π μ = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun k _).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply]
    exact Submodule.mem_iSup_of_mem _ (isWeightVector_single hn (σ := id)
      (ClassicalSeries.IsVectorRepresentation.map_K hπ) a)
  have hdim : 0 < S.dim n := by
    have := ClassicalSeries.two_mul_le_dim (n := n) hS
    have : 0 < n := lt_of_lt_of_le
      (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
    omega
  rw [← IsBraiding.unique _ s _ hs _ (isHighestWeightSum_frontRep hn hπ hs (e := ⟨0, hdim⟩) rfl)
    ((isBraiding_braiding_of_iSup_weightVectors hs hW hw).conj h1 h2 h3)
    (isBraiding_vectorBraiding hn hπ hs hS), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, h1, one_kronecker_one, Matrix.one_mul]

end MixedLemmas.VectorRep
