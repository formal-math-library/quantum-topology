/-
Points of a classical group that are near the unit and triangular are determined by their products.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.GeneratedRootPairing
import Canon.Lemmas.SatakeCategory.DualGroup.RootData
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints

/-!
# Triangular points near the unit

The big cell of a classical group has coordinates: near the unit a point is in at most one way the
product of an upper and a lower triangular point with the same diagonal.  A lower triangular point
near the unit that a point near the torus takes to the inverse of an upper triangular one is the
unit.  Both follow from the matrices of the points in bases of weight vectors.

## Main results

* `StatementNotions.GenusOne.eq_one_of_isTriangular`: rigidity.
* `StatementNotions.GenusOne.eq_of_isTriangular`: uniqueness of the triangular factors.
-/

noncomputable section

open AffineGroup ChainFactorization QuantumGroup ReductiveDatum.envelopingAlgebra
open ShortProofs.GoodLocus StatementNotions.CommutingPairs

namespace StatementNotions.GenusOne

/-- The entries of a product of matrices lie in the product of the ideals. -/
theorem mul_apply_mem {S : Type*} [CommRing S] {n : ℕ} {A B : Matrix (Fin n) (Fin n) S}
    {J K : Ideal S} (hA : ∀ i j, A i j ∈ J) (hB : ∀ i j, B i j ∈ K) (i j : Fin n) :
    (A * B) i j ∈ J * K := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_mul (hA i l) (hB l j)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {S : Type*} [CommRing S] [Algebra ℂ S]

/-- No sum of simple roots is a sum of their negatives. -/
theorem eq_zero_of_mem_closure {x : Λ} (h : x ∈ AddSubmonoid.closure (Set.range G.root))
    (h' : x ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)) : x = 0 := by
  classical
  have h1 : -x ∈ AddSubmonoid.closure (Set.range G.root) := by
    clear h
    induction h' using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (neg_neg (G.root i)).symm ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩
    | zero => exact (neg_zero (G := Λ)).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact neg_add x y ▸ add_mem hx hy
  exact SatakeCategory.eq_zero_of_mem_closure_of_neg_mem
    (FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.linearIndependent_simpleRoots
      (Module.Dual.eval ℤ Λ) (γ := fun i => (G.coroot i).toIntLinearMap) G.coroot_root
        G.isFiniteType) h h1

/-- A representation of the group has a basis of weight vectors. -/
theorem exists_weightBasis {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℂ M.V) (w : Fin n → Λ),
      (∀ i, e i ∈ weightSpace G ℂ M.ρ (w i)) ∧
        ∀ i, ∀ z ≠ w i, ∀ v ∈ weightSpace G ℂ M.ρ z, e.coord i v = 0 := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace M.ρ) hM
  let b := h.collectedBasis fun x => Module.finBasis ℂ (weightSpace G ℂ M.ρ x)
  have : Finite (Σ x : Λ, Fin (Module.finrank ℂ (weightSpace G ℂ M.ρ x))) :=
    Module.Finite.finite_basis b
  let f := Finite.equivFin (Σ x : Λ, Fin (Module.finrank ℂ (weightSpace G ℂ M.ρ x)))
  refine ⟨_, b.reindex f, fun i => (f.symm i).1, fun i => ?_, fun i z hz v hv => ?_⟩
  · rw [Module.Basis.reindex_apply]
    exact h.collectedBasis_mem _ _
  · rw [Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
    exact h.collectedBasis_repr_of_mem_ne _ hz hv

/-- The coefficients in a basis are a matrix representation. -/
theorem isComatrix_coeffAt {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    {n : ℕ} (e : Module.Basis (Fin n) ℂ M.V) :
    FDComod.IsComatrix (k := ℂ) fun i j => coeffAt hM (e.coord i) (e j) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · refine Hopf.DualSubalgebra.comul_eq
      (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) fun x y => ?_
    refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
      (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) _ _) _).trans ?_
    rw [LinearMap.sum_apply]
    change ∑ l, e.coord i (M.ρ x (e l)) * e.coord l (M.ρ y (e j)) = e.coord i (M.ρ (x * y) (e j))
    rw [map_mul, Module.End.mul_apply]
    conv_rhs => rw [← e.sum_repr (M.ρ y (e j)), map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      rfl
  · change e.coord i (M.ρ 1 (e j)) = _
    rw [map_one, Module.End.one_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

/-- A coefficient in terms of those of a basis. -/
theorem coeffAt_eq_sum {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    {n : ℕ} (e : Module.Basis (Fin n) ℂ M.V) (φ : Module.Dual ℂ M.V) (v : M.V) :
    coeffAt hM φ v = ∑ j, ∑ i, (e.repr v j * φ (e i)) • coeffAt hM (e.coord i) (e j) := by
  refine functional_injective G (LinearMap.ext fun a => ?_)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, functional_coeffAt]
  conv_lhs => rw [← e.sum_repr v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  conv_lhs => rw [← e.sum_repr (M.ρ a (e j)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
  exact congrArg _ (mul_comm _ _)

/-- Points with equal matrices in all bases of weight vectors are equal. -/
theorem eq_of_forall_weightBasis {u u' : Points ℂ (ClassicalFunctions G) S}
    (h : ∀ M (hM : isGroupRep G M) (n : ℕ) (e : Module.Basis (Fin n) ℂ M.V) (w : Fin n → Λ),
      (∀ i, e i ∈ weightSpace G ℂ M.ρ (w i)) →
      (∀ i, ∀ z ≠ w i, ∀ v ∈ weightSpace G ℂ M.ρ z, e.coord i v = 0) → ∀ i j,
        u.hom (coeffAt hM (e.coord i) (e j)) = u'.hom (coeffAt hM (e.coord i) (e j))) :
    u = u' := by
  refine Points.ext fun f => span_coeffAt
    (LinearMap.eqLocus u.hom.toLinearMap u'.hom.toLinearMap) (fun M hM φ v => ?_) f
  obtain ⟨n, e, w, he, he'⟩ := exists_weightBasis hM
  change u.hom _ = u'.hom _
  rw [coeffAt_eq_sum hM e]
  simp only [map_sum, map_smul, h M hM n e w he he']

/-- The unit is triangular. -/
theorem isTriangular_one (N : AddSubmonoid Λ) :
    IsTriangular N (fun _ => 1) (1 : Points ℂ (ClassicalFunctions G) S) := by
  intro M hM x y v hv ψ hψ
  have h : (1 : Points ℂ (ClassicalFunctions G) S).hom (coeffAt hM ψ v) = algebraMap ℂ S (ψ v) := by
    refine congrArg (algebraMap ℂ S) ?_
    change ψ (M.ρ 1 v) = ψ v
    rw [map_one, Module.End.one_apply]
  refine ⟨fun _ => h.trans (Algebra.algebraMap_eq_smul_one _), fun hN => ?_⟩
  rw [h, hψ x (fun hxy => hN (by rw [hxy, sub_self]; exact zero_mem _)) v hv, map_zero]

/-- **Triangular points that move the weights in opposite directions**: a difference is known from a
sum. -/
theorem IsTriangular.sub_mem {t t' : Λ → S} {u p u' p' : Points ℂ (ClassicalFunctions G) S}
    (hut : IsTriangular (.closure (Set.range fun i => -G.root i)) t u)
    (hpt : IsTriangular (.closure (Set.range G.root)) t p)
    (hut' : IsTriangular (.closure (Set.range fun i => -G.root i)) t' u')
    (hpt' : IsTriangular (.closure (Set.range G.root)) t' p')
    {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M) {x y : Λ} {v : M.V}
    (hv : v ∈ weightSpace G ℂ M.ρ x) {ψ : Module.Dual ℂ M.V}
    (hψ : ∀ z ≠ y, ∀ w ∈ weightSpace G ℂ M.ρ z, ψ w = 0) {J : Ideal S} {a b : S} (hb : IsUnit b)
    (hab : x = y → a = b) (h : (p'.hom (coeffAt hM ψ v) - p.hom (coeffAt hM ψ v)) * a +
      b * (u'.hom (coeffAt hM ψ v) - u.hom (coeffAt hM ψ v)) ∈ J) :
    u'.hom (coeffAt hM ψ v) - u.hom (coeffAt hM ψ v) ∈ J := by
  have hu := hut M hM x y v hv ψ hψ
  have hp := hpt M hM x y v hv ψ hψ
  have hu' := hut' M hM x y v hv ψ hψ
  have hp' := hpt' M hM x y v hv ψ hψ
  by_cases hxy : x = y
  · have h2 : IsUnit (2 : S) := by
      rw [← map_ofNat (algebraMap ℂ S) 2]
      exact (IsUnit.mk0 _ two_ne_zero).map _
    rw [hp'.1 hxy, hp.1 hxy, ← hu'.1 hxy, ← hu.1 hxy, hab hxy, mul_comm, ← two_mul] at h
    exact (Ideal.unit_mul_mem_iff_mem J hb).1 ((Ideal.unit_mul_mem_iff_mem J h2).1 h)
  · by_cases hN : y - x ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)
    · have hN' : y - x ∉ AddSubmonoid.closure (Set.range G.root) := fun hN' =>
        hxy (sub_eq_zero.1 (eq_zero_of_mem_closure hN' hN)).symm
      rw [hp'.2 hN', hp.2 hN', sub_self, zero_mul, zero_add] at h
      exact (Ideal.unit_mul_mem_iff_mem J hb).1 h
    · rw [hu'.2 hN, hu.2 hN, sub_self]
      exact zero_mem J

/-- A point is equal to the unit modulo an ideal. -/
theorem map_mk_eq_one_iff {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {J : Ideal S}
    {u : Points ℂ H S} : Points.map (Ideal.Quotient.mkₐ ℂ J) u = 1 ↔
      ∀ f, u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J := by
  refine ⟨fun h f => Ideal.Quotient.eq.1 ?_, fun h => Points.ext fun f => ?_⟩
  · exact (AlgHom.congr_fun (congrArg Points.hom h) f).trans (Points.one_hom_apply f)
  · exact (Ideal.Quotient.eq.2 (h f)).trans rfl

/-- The matrix of a point that is equal to the unit modulo an ideal. -/
theorem pointMatrix_sub_one_apply_mem {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := ℂ) c) {J : Ideal S} {u : Points ℂ H S}
    (hu : ∀ f, u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J) (i j : Fin n) :
    (pointMatrix c u - 1) i j ∈ J := by
  rw [← pointMatrix_one hc]
  exact hu (c i j)

/-- **Rigidity**: a lower triangular point near `1` whose conjugate under a point near the torus is
the inverse of an upper triangular point with the same diagonal. -/
theorem eq_one_of_isTriangular {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ₀ : IsWeightTorus G φ₀) {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} {m J : Ideal S} (hJm : J ≤ m)
    (hmJ : m * J = ⊥) {x u p : Points ℂ (ClassicalFunctions G) S}
    (hx : ∀ f, x.hom f - algebraMap ℂ S ((torusPoints φ₀ τ).hom f) ∈ m)
    (hu : ∀ f, u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J) {t : Λ → S}
    (hut : IsTriangular (.closure (Set.range fun i => -G.root i)) t u)
    (hpt : IsTriangular (.closure (Set.range G.root)) t p) (h : p = x * u⁻¹ * x⁻¹) : u = 1 := by
  have hp : ∀ f, p.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J := map_mk_eq_one_iff.1 (by
    rw [h, map_mul, map_mul, map_inv, map_inv, map_mk_eq_one_iff.2 hu, inv_one, mul_one,
      mul_inv_cancel])
  have hpxu : p * x * u = x := by
    rw [h]
    group
  refine eq_of_forall_weightBasis fun M hM n e w he he' i j => ?_
  let c (i j : Fin n) := coeffAt hM (e.coord i) (e j)
  have hc : FDComod.IsComatrix (k := ℂ) c := isComatrix_coeffAt hM e
  have hE := pointMatrix_sub_one_apply_mem hc hp
  have hD := pointMatrix_sub_one_apply_mem hc hu
  -- the torus
  let T (i : Fin n) : S := algebraMap ℂ S (τ.hom (AddMonoidAlgebra.single (w i) 1))
  have hT : ∀ i j, (pointMatrix c x - Matrix.diagonal T) i j ∈ m := fun i j => by
    have h1 : φ₀ (c i j) = if i = j then AddMonoidAlgebra.single (w i) 1 else 0 := by
      rw [hφ₀ M hM _ (w j) (e j) (he j), Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      split_ifs with h1 h2 h2
      exacts [h1 ▸ rfl, (h2 h1.symm).elim, (h1 h2.symm).elim, AddMonoidAlgebra.single_zero _]
    have h2 := hx (c i j)
    rwa [show (torusPoints φ₀ τ).hom (c i j) = τ.hom (φ₀ (c i j)) from rfl, h1, apply_ite τ.hom,
      map_zero, apply_ite (algebraMap ℂ S), map_zero] at h2
  have hTu (i) : IsUnit (T i) := by
    refine IsUnit.map _ (IsUnit.map _ (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-w i) 1) ?_))
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  -- only the part that `m` does not kill is left of the equation
  have h0 := congrArg (pointMatrix c) hpxu
  rw [pointMatrix_mul hc, pointMatrix_mul hc] at h0
  have h1 : (pointMatrix c p - 1) * Matrix.diagonal T + Matrix.diagonal T * (pointMatrix c u - 1) =
      -((pointMatrix c p - 1) * (pointMatrix c x - Matrix.diagonal T)) -
        (pointMatrix c x - Matrix.diagonal T) * (pointMatrix c u - 1) -
          (pointMatrix c p - 1) * (pointMatrix c x * (pointMatrix c u - 1)) := by
    have h2 : pointMatrix c p * pointMatrix c x * pointMatrix c u - pointMatrix c x = 0 :=
      sub_eq_zero.2 h0
    rw [← sub_eq_zero, ← h2]
    noncomm_ring
  have hD' : ∀ i j, (pointMatrix c x * (pointMatrix c u - 1)) i j ∈ J := fun i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => J.mul_mem_left _ (hD l j)
  have h2 : (pointMatrix c p - 1) i j * T j + T i * (pointMatrix c u - 1) i j ∈ m * J := by
    rw [← Matrix.mul_diagonal, ← Matrix.diagonal_mul, ← Matrix.add_apply, h1, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.neg_apply]
    exact sub_mem (sub_mem (neg_mem (mul_comm J m ▸ mul_apply_mem hE hT i j))
      (mul_apply_mem hT hD i j)) (Ideal.mul_mono_left hJm (mul_apply_mem hE hD' i j))
  rw [hmJ, ← pointMatrix_one hc] at h2
  have hT' : w j = w i → T j = T i := fun hij => by simp only [T, hij]
  exact sub_eq_zero.1 ((isTriangular_one _).sub_mem (isTriangular_one _) hut hpt hM (he j) (he' i)
    (hTu i) hT' h2)

/-- **The triangular factors of a point near `1`** are unique. -/
theorem eq_of_isTriangular {m : Ideal S} [IsHausdorff m S]
    {u u' p p' : Points ℂ (ClassicalFunctions G) S}
    (hu : ∀ f, u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m)
    (hp : ∀ f, p.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m)
    (hu' : ∀ f, u'.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m) {t t' : Λ → S}
    (hut : IsTriangular (.closure (Set.range fun i => -G.root i)) t u)
    (hpt : IsTriangular (.closure (Set.range G.root)) t p)
    (hut' : IsTriangular (.closure (Set.range fun i => -G.root i)) t' u')
    (hpt' : IsTriangular (.closure (Set.range G.root)) t' p') (h : p * u = p' * u') : u = u' := by
  have hp' : ∀ f, p'.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ m := map_mk_eq_one_iff.1 (by
    have h1 := congrArg (Points.map (Ideal.Quotient.mkₐ ℂ m)) h
    rwa [map_mul, map_mul, map_mk_eq_one_iff.2 hu, map_mk_eq_one_iff.2 hp,
      map_mk_eq_one_iff.2 hu', mul_one, mul_one, eq_comm] at h1)
  refine eq_of_forall_weightBasis fun M hM n e w he he' i j => ?_
  let c (i j : Fin n) := coeffAt hM (e.coord i) (e j)
  have hc : FDComod.IsComatrix (k := ℂ) c := isComatrix_coeffAt hM e
  have hU := pointMatrix_sub_one_apply_mem hc hu
  have hP := pointMatrix_sub_one_apply_mem hc hp
  have hU' := pointMatrix_sub_one_apply_mem hc hu'
  have hP' := pointMatrix_sub_one_apply_mem hc hp'
  have h0 := congrArg (pointMatrix c) h
  rw [pointMatrix_mul hc, pointMatrix_mul hc] at h0
  have h1 : (pointMatrix c p' - pointMatrix c p) + (pointMatrix c u' - pointMatrix c u) =
      -((pointMatrix c p - 1) * (pointMatrix c u' - pointMatrix c u)) -
        (pointMatrix c p' - pointMatrix c p) * (pointMatrix c u' - 1) := by
    have h2 : pointMatrix c p' * pointMatrix c u' - pointMatrix c p * pointMatrix c u = 0 :=
      sub_eq_zero.2 h0.symm
    rw [← sub_eq_zero, ← h2]
    noncomm_ring
  have key (k : ℕ) : (∀ i j, (pointMatrix c u' - pointMatrix c u) i j ∈ m ^ (k + 1)) ∧
      ∀ i j, (pointMatrix c p' - pointMatrix c p) i j ∈ m ^ (k + 1) := by
    induction k with
    | zero =>
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · rw [zero_add, pow_one, ← sub_sub_sub_cancel_right _ _ (1 : Matrix (Fin n) (Fin n) S)]
        exact sub_mem (hU' i j) (hU i j)
      · rw [zero_add, pow_one, ← sub_sub_sub_cancel_right _ _ (1 : Matrix (Fin n) (Fin n) S)]
        exact sub_mem (hP' i j) (hP i j)
    | succ k ih =>
      have h2 (i j) : (pointMatrix c p' - pointMatrix c p) i j +
          (pointMatrix c u' - pointMatrix c u) i j ∈ m ^ (k + 1 + 1) := by
        rw [← Matrix.add_apply, h1, Matrix.sub_apply, Matrix.neg_apply]
        exact sub_mem (neg_mem (pow_succ' m (k + 1) ▸ mul_apply_mem hP ih.1 i j))
          (pow_succ m (k + 1) ▸ mul_apply_mem ih.2 hU' i j)
      have h3 (i j) : (pointMatrix c u' - pointMatrix c u) i j ∈ m ^ (k + 1 + 1) :=
        hut.sub_mem hpt hut' hpt' hM (he j) (he' i) isUnit_one (fun _ => rfl)
          (by rw [mul_one, one_mul]; exact h2 i j)
      exact ⟨h3, fun i j => (add_mem_cancel_right (h3 i j)).1 (h2 i j)⟩
  refine (sub_eq_zero.1 (IsHausdorff.haus (I := m) inferInstance _ fun k => ?_)).symm
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right k.le_succ ((key k).1 i j)

end StatementNotions.GenusOne
