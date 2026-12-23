import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SubcomplexTorsion
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The torsion of a subdivided circle

A based complex with as many edges as vertices, every edge `e` going with weight `a e` out of one
vertex and with weight `b e` into the next along a single cycle, is acyclic exactly when
`∏ b ≠ ∏ a`, and then its torsion is, up to a sign that only depends on the cycle, the inverse of
`∏ b - ∏ a`: for lifts along the arcs this is a monomial divided by `t - 1`.

## Main results

* `Canon.BasedChainComplex.det_cycleIncidence`
* `Canon.BasedChainComplex.sign_mul_torsion_of_cycles`: several cycles, with the sign of the
  sign-refined real torsion.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

/-- A permutation that moves some point as a transitive one does, and otherwise fixes it, is the
transitive one. -/
theorem eq_one_or_eq_of_forall_eq {V : Type*} [Finite V] (σ τ : Equiv.Perm V)
    (hσ : ∀ x y, σ.SameCycle x y) (hτ : ∀ x, τ x = x ∨ τ x = σ x) : τ = 1 ∨ τ = σ := by
  by_cases h : ∀ x, τ x = x
  · exact Or.inl (Equiv.ext h)
  push Not at h
  obtain ⟨x, hx⟩ := h
  have step : ∀ z, τ z = σ z → τ (σ z) = σ (σ z) := fun z hz => by
    rcases hτ (σ z) with h | h
    · have : σ z = z := τ.injective (h.trans hz.symm)
      rw [this, hz]
    · exact h
  refine Or.inr (Equiv.ext fun y => ?_)
  obtain ⟨n, rfl⟩ := (hσ x y).exists_nat_pow_eq
  have key : ∀ n : ℕ, τ ((σ ^ n) x) = σ ((σ ^ n) x) := fun n => by
    induction n with
    | zero => exact (hτ x).resolve_left hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact step _ ih
  exact key n

/-- The incidence matrix of a cycle has as determinant the difference of the two products, up to
the sign of the cycle. -/
theorem det_cycleIncidence {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [CommRing R]
    (σ : Equiv.Perm V) (hσ : ∀ x y, σ.SameCycle x y) (a b : V → R) :
    (Matrix.of fun v e => (if σ e = v then b e else 0) - if e = v then a e else 0).det =
      ((Equiv.Perm.sign σ : ℤ) : R) * (∏ e, b e - ∏ e, a e) := by
  by_cases h1 : σ = 1
  · subst h1
    obtain ⟨x⟩ := ‹Nonempty V›
    have : Subsingleton V := ⟨fun p q => by
      obtain ⟨n, hn⟩ := (hσ p q).exists_nat_pow_eq
      simpa using hn⟩
    let _ : Unique V := uniqueOfSubsingleton x
    rw [det_unique, Fintype.prod_unique, Fintype.prod_unique, map_one]
    simp
  have hfix : ∀ x, σ x ≠ x := fun x hx => h1 <| Equiv.ext fun y => by
    obtain ⟨n, rfl⟩ := (hσ x y).exists_nat_pow_eq
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx]
    exact hx
  rw [det_apply', sum_eq_add_of_mem σ 1 (mem_univ _) (mem_univ _) h1 fun τ _ hτ => ?_]
  · have hcard : (Equiv.Perm.sign σ : ℤˣ) = -(-1) ^ Fintype.card V := by
      have hs : σ.support = univ := by ext x; simp [hfix x]
      rw [Equiv.Perm.IsCycle.sign ⟨Classical.arbitrary V, hfix _, fun y _ => hσ _ y⟩, hs,
        card_univ]
    simp only [of_apply, hfix, fun e => Ne.symm (hfix e), if_true, if_false, sub_zero, zero_sub,
      Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, one_mul]
    rw [Finset.prod_neg, card_univ, hcard]
    push_cast
    ring
  · obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x ∧ τ x ≠ σ x := by
      by_contra hno
      push Not at hno
      rcases eq_one_or_eq_of_forall_eq σ τ hσ fun x => or_iff_not_imp_left.2 (hno x) with h | h
      · exact hτ.2 h
      · exact hτ.1 h
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ x) ?_)
    simp [Ne.symm hx.1, Ne.symm hx.2]

/-- The incidence matrix of several cycles has as determinant the product of the differences, up to
the sign of the permutation. -/
theorem det_cyclesIncidence {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [LinearOrder W] [CommRing R] (σ : Equiv.Perm V) (c : V → W) (hc₀ : Function.Surjective c)
    (hc : ∀ x y, σ.SameCycle x y ↔ c x = c y) (a b : V → R) :
    (Matrix.of fun v e => (if σ e = v then b e else 0) - if e = v then a e else 0).det =
      ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ k, (∏ e : {e // c e = k}, b e - ∏ e : {e // c e = k}, a e) := by
  have hσc : ∀ x, c (σ x) = c x := fun x =>
    ((hc _ _).1 (Equiv.Perm.SameCycle.refl σ x).apply_right).symm
  let σ' : ∀ k, Equiv.Perm {e // c e = k} := fun k =>
    σ.subtypePerm fun x => by simp only [hσc]
  have hσ' : ∀ k x y, (σ' k).SameCycle x y := fun k x y => by
    obtain ⟨n, hn⟩ := (hc _ _).2 (x.2.trans y.2.symm)
    refine ⟨n, Subtype.ext ?_⟩
    rw [Equiv.Perm.subtypePerm_zpow]
    exact hn
  have key : ∀ a b : V → R,
      (Matrix.of fun v e => (if σ e = v then b e else 0) - if e = v then a e else 0).det =
        ∏ k, ((Equiv.Perm.sign (σ' k) : ℤ) : R) *
          (∏ e : {e // c e = k}, b e - ∏ e : {e // c e = k}, a e) := fun a b => by
    have ht : (Matrix.of fun v e => (if σ e = v then b e else 0) -
        if e = v then a e else 0).BlockTriangular c := fun v e hve => by
      rw [of_apply, if_neg, if_neg, sub_self] <;> rintro rfl
      · exact lt_irrefl _ hve
      · rw [hσc] at hve
        exact lt_irrefl _ hve
    rw [ht.det_fintype]
    refine prod_congr rfl fun k _ => ?_
    obtain ⟨x, hx⟩ := hc₀ k
    have : Nonempty {e // c e = k} := ⟨⟨x, hx⟩⟩
    rw [← det_cycleIncidence (σ' k) (hσ' k) (fun e => a e) fun e => b e]
    congr 1
    ext v e
    simp [toSquareBlock_def, σ', Subtype.ext_iff, Equiv.Perm.subtypePerm_apply]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = ∏ k, ((Equiv.Perm.sign (σ' k) : ℤ) : R) := by
    have h := key 0 1
    have hz : ∀ k, ∏ e : {e // c e = k}, (0 : R) = 0 := fun k => by
      obtain ⟨x, hx⟩ := hc₀ k
      exact prod_eq_zero (mem_univ ⟨x, hx⟩) rfl
    simp only [Pi.one_apply, Pi.zero_apply, prod_const_one, hz, sub_zero, mul_one, ite_self] at h
    rw [← h, ← Equiv.Perm.sign_symm σ, ← det_permutation]
    congr 1
    ext v e
    simp [Equiv.toPEquiv, Equiv.eq_symm_apply, eq_comm]
  rw [key, prod_mul_distrib, hsign]

section Field

variable {F : Type*} [Field F] {C : BasedChainComplex F}

/-- In a complex with nothing above degree one and a bijective first differential the torsion is
the inverse of its determinant. -/
theorem torsion_of_square (hr : ∀ i, 2 ≤ i → C.rank i = 0) (e : Fin (C.rank 0) ≃ Fin (C.rank 1)) :
    (C.IsAcyclic ↔ ((C.differential 0).submatrix id e).det ≠ 0) ∧
      ∀ h : C.IsAcyclic, h.torsion =
        (((Equiv.Perm.sign (e.trans (finCongr (Fin.equiv_iff_eq.1 ⟨e⟩).symm)) : ℤˣ) : ℤ) : F) *
          ((C.differential 0).submatrix id e).det⁻¹ := by
  set M := (C.differential 0).submatrix id e with hM
  have hmul : ∀ x, C.d 0 x = M *ᵥ (x ∘ e) := fun x => by
    rw [hM, submatrix_mulVec_equiv]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rfl
  have hdet : C.IsAcyclic → M.det ≠ 0 := fun h => by
    refine ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_surjective_iff_isUnit.1
      fun y => ?_)).ne_zero
    have := h 0
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero
      ((C.boundaries 0).comap (C.cycles 0).subtype) (x := ⟨y, trivial⟩)).1 (Subsingleton.elim _ _))
    exact ⟨x ∘ e, (hmul x).symm.trans hx⟩
  let Z : BasedChainComplex F :=
    { length := 0, rank := fun _ => 0, rank_eq_zero := fun _ _ => rfl, differential := fun _ => 0
      differential_mul := fun _ => by simp }
  let r : ℕ → ℕ := fun i => match i with | 0 => C.rank 0 | _ + 1 => 0
  have hcard : C.rank 0 = C.rank 1 := Fin.equiv_iff_eq.1 ⟨e⟩
  have hrank : ∀ i, C.rank i = Z.expandRank r i := fun i => by
    rcases i with _ | _ | i <;> simp [expandRank, pairTops, r, Z, hcard, hr _ (le_add_self)]
  let f : ∀ i, Z.Chains i →ₗ[F] C.Chains i := fun _ => 0
  let u : ∀ i, Fin (r i) → C.Chains (i + 1) := fun i => match i with
    | 0 => fun j => Pi.single (e j) 1
    | _ + 1 => Fin.elim0
  set σ : Equiv.Perm (Fin (C.rank 0)) :=
    e.trans (finCongr (Fin.equiv_iff_eq.1 ⟨e⟩).symm) with hσ
  have h0 : (completedMatrix f u hrank 0).det = M.det := by
    rw [← det_submatrix_equiv_self (finCongr (hrank 0))]
    congr 1
    ext l k
    simp only [completedMatrix, completedFamily, submatrix_apply, of_apply]
    obtain ⟨j, hj⟩ : ∃ j, (Z.expandPart r 0) (finCongr (hrank 0) k) = .inl (.inl j) := by
      rcases (Z.expandPart r 0) (finCongr (hrank 0) k) with (j | j) | j
      · exact ⟨j, rfl⟩
      · exact j.elim0
      · exact j.elim0
    have hjk : j = k := Fin.ext (by
      have := congrArg ((Z.expandPart r 0).symm) hj
      rw [Equiv.symm_apply_apply, Fin.ext_iff] at this
      simpa [expandPart] using this.symm)
    rw [hj, hjk]
    simp [u, d, hM]
  have h1 : (completedMatrix f u hrank 1).det = ((Equiv.Perm.sign σ : ℤ) : F) := by
    rw [← det_submatrix_equiv_self (finCongr (hcard.trans (hrank 1))),
      ← Equiv.Perm.sign_symm σ, ← Matrix.det_permutation]
    congr 1
    ext l k
    simp only [completedMatrix, completedFamily, submatrix_apply, of_apply]
    obtain ⟨j, hj⟩ : ∃ j, (Z.expandPart r 1) (finCongr (hcard.trans (hrank 1)) k) = .inr j := by
      rcases (Z.expandPart r 1) (finCongr (hcard.trans (hrank 1)) k) with (j | j) | j
      · exact j.elim0
      · exact j.elim0
      · exact ⟨j, rfl⟩
    have hjk : j = k := Fin.ext (by
      have := congrArg ((Z.expandPart r 1).symm) hj
      rw [Equiv.symm_apply_apply, Fin.ext_iff] at this
      simpa [expandPart, Z, r] using this.symm)
    rw [hj, hjk]
    simp [addedTops, u, hσ, Pi.single_apply, Equiv.toPEquiv, Equiv.symm_apply_eq, Fin.ext_iff]
  have h2 : ∀ i, (completedMatrix f u hrank (i + 2)).det = 1 := fun i => by
    have : IsEmpty (Fin (Z.expandRank r (i + 2))) := by
      rw [← hrank, hr _ le_add_self]
      infer_instance
    exact det_isEmpty
  have hne : M.det ≠ 0 → ∀ i, (completedMatrix f u hrank i).det ≠ 0 := fun h i => by
    rcases i with _ | _ | i
    · rwa [h0]
    · rw [h1]
      exact intCast_units_ne_zero _
    · rw [h2]
      exact one_ne_zero
  have hr' : ∀ i, max C.length 1 ≤ i → r i = 0 := fun i hi => by
    rcases i with _ | i
    · omega
    · rfl
  have hf : ∀ i x, C.d i (f (i + 1) x) = f i (Z.d i x) := fun i x => map_zero _
  have hZ : Z.IsAcyclic := fun i =>
    Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  have hiff : C.IsAcyclic ↔ M.det ≠ 0 := ⟨hdet, fun h =>
    (isAcyclic_iff_completed f u hrank (hne h) (Nat.zero_le _) hr' hf).2 hZ⟩
  refine ⟨hiff, fun h => ?_⟩
  have key := signRefinedTorsion_completed f u hrank (hne (hdet h)) (Nat.zero_le _) hr' hf
    (le_max_left C.length 1) (by simp [Z]) hZ.homologyBasis
  rw [h.homologyBasis_eq (completedBasis _ _ _ _ _ _ _ _)] at key
  obtain ⟨A⟩ := Z.nonempty_adaptedLifts hZ.homologyBasis
  have hone : Z.torsion hZ.homologyBasis = 1 := by
    rw [← A.value_eq_torsion]
    exact Finset.prod_eq_one fun i _ => by rw [det_isEmpty, _root_.one_zpow]
  simp only [signRefinedTorsion, signExponent, betti_eq_zero h, betti_eq_zero hZ, sum_const_zero,
    mul_zero, pow_zero, one_mul, hone, mul_one, Z] at key
  obtain ⟨n, hn⟩ : ∃ n, max C.length 1 + 1 = n + 2 := ⟨max C.length 1 - 1, by omega⟩
  rw [hn, prod_range_succ', prod_range_succ', h0, h1, prod_eq_one fun i _ => by
    rw [h2, _root_.one_zpow]] at key
  rw [IsAcyclic.torsion, key]
  simp

/-- A complex with zero differentials has the standard bases as bases of its homology, and its
sign-refined torsion for them is the sign of the correction. -/
theorem exists_basis_of_differential_eq_zero (Z : BasedChainComplex F)
    (hd : ∀ i, Z.differential i = 0) :
    ∃ hb : Z.HomologyBasis, (∀ i, Z.betti i = Z.rank i) ∧
      (∀ i (j : Fin (Z.betti i)) (k : Fin (Z.rank i)) (z : Z.cycles i), (j : ℕ) = k →
        (z : Z.Chains i) = Pi.single k 1 → Z.homologyMk i z = hb i j) ∧
      Z.signRefinedTorsion hb = (-1) ^ Z.signExponent := by
  have hd0 : ∀ i, Z.d i = 0 := fun i => by simp [d, hd]
  have hbd : ∀ i, Z.boundaryRank i = 0 := fun i => by
    rw [boundaryRank, boundaries, hd0, LinearMap.range_zero, finrank_bot]
  have hbetti : ∀ i, Z.betti i = Z.rank i := fun i => by
    have h := Z.rank_eq i
    rcases i with _ | i <;> simp only [prevRank, hbd] at h <;> omega
  have hcyc : ∀ i (x : Z.Chains i), x ∈ Z.cycles i := fun i x => by
    rcases i with _ | i
    · trivial
    · show Z.d i x = 0
      rw [hd0]
      rfl
  let π : ∀ i, Z.Chains i →ₗ[F] Z.Homology i := fun i =>
    Z.homologyMk i ∘ₗ LinearMap.codRestrict _ LinearMap.id (hcyc i)
  have hπ : ∀ i, Function.Bijective (π i) := fun i => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · have hx' : Submodule.Quotient.mk (p := (Z.boundaries i).comap (Z.cycles i).subtype)
          (⟨x, hcyc i x⟩ : Z.cycles i) = 0 := hx
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero
        ((Z.boundaries i).comap (Z.cycles i).subtype) (x := ⟨x, hcyc i x⟩)).1 hx')
      rw [hd0] at hw
      exact hw.symm
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨z, rfl⟩
  let hb : Z.HomologyBasis := fun i => ((Pi.basisFun F (Fin (Z.rank i))).map
    (LinearEquiv.ofBijective (π i) (hπ i))).reindex (finCongr (hbetti i).symm)
  refine ⟨hb, hbetti, fun i j k z hjk hz => ?_, ?_⟩
  · simp only [hb, Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
    rw [show (finCongr (hbetti i).symm).symm j = k from Fin.ext hjk, ← hz]
    rfl
  · let A : Z.AdaptedLifts hb :=
      { cycle := fun i j => ⟨Pi.single (Fin.cast (hbetti i) j) 1, hcyc i _⟩
        homologyMk_cycle := fun i j => by
          simp only [hb, Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
          rfl
        lift := fun i j => (Fin.cast (hbd i) j).elim0
        span_lift := fun i => le_antisymm
          (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Fin.cast (hbd i) j).elim0))
          (by rintro _ ⟨x, rfl⟩; simp [hd0]) }
    rw [signRefinedTorsion, ← A.value_eq_torsion, AdaptedLifts.value,
      prod_eq_one fun i _ => ?_, mul_one]
    rw [show A.matrix i = 1 from ?_, det_one, _root_.one_zpow]
    ext k l
    have hp : Z.prevRank i = 0 := by rcases i with _ | i <;> simp [prevRank, hbd]
    obtain ⟨(j | j) | j, rfl⟩ := (Z.blockEquiv i).symm.surjective k
    · exact (Fin.cast (hbd i) j).elim0
    · simp only [AdaptedLifts.matrix, of_apply, Equiv.apply_symm_apply]
      simp [AdaptedLifts.vec, A, Pi.single_apply, one_apply, Fin.ext_iff, blockEquiv, hbd, eq_comm]
    · exact (Fin.cast hp j).elim0

/-- Several cycles over the reals, each edge with one weight at both ends: the sign-refined
torsion for one vertex and one fundamental cycle of each. -/
theorem signRefinedTorsion_of_cycles {C : BasedChainComplex ℝ}
    (hr : ∀ i, 2 ≤ i → C.rank i = 0) (tail : Fin (C.rank 1) ≃ Fin (C.rank 0))
    (σ : Equiv.Perm (Fin (C.rank 1))) {m : ℕ} (c : Fin (C.rank 1) → Fin m)
    (hc : ∀ x y, σ.SameCycle x y ↔ c x = c y) (last : Fin m → Fin (C.rank 1))
    (hlast : ∀ k, c (last k) = k) (ε : Fin (C.rank 1) → ℝ) (hε : ∀ e, ε e ≠ 0)
    (hd : ∀ v e, C.differential 0 v e =
      (if tail (σ e) = v then ε e else 0) - if tail e = v then ε e else 0)
    (hb : C.HomologyBasis)
    (hb₀ : ∀ (j : Fin (C.betti 0)) (k : Fin m), (j : ℕ) = k →
      hb 0 j = C.homologyMk 0 ⟨Pi.single (tail (σ (last k))) 1, trivial⟩)
    (hb₁ : ∀ (j : Fin (C.betti 1)) (k : Fin m), (j : ℕ) = k →
      ∃ z : C.cycles 1, C.homologyMk 1 z = hb 1 j ∧
        ∀ e, (z : C.Chains 1) e = if c e = k then (ε e)⁻¹ else 0) :
    C.signRefinedTorsion hb = (-1) ^ m * (((Equiv.Perm.sign
        (tail.symm.trans (finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm)) *
          Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * (∏ e, ε e)⁻¹ := by
  classical
  have hc₀ : Function.Surjective c := fun k => ⟨last k, hlast k⟩
  set sσ : ℤˣ := Equiv.Perm.sign σ
  set sτ : ℤˣ := Equiv.Perm.sign
    (tail.symm.trans (finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm)) with hsτ
  -- the real complex is completed from its homology by all edges but the last of each cycle
  let p : Fin (C.rank 1) → Prop := fun x => ∃ k, last k = x
  obtain ⟨q, ⟨E⟩⟩ : ∃ q, Nonempty ({x // ¬ p x} ≃ Fin q) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hinj : Function.Injective last := fun k k' h => by rw [← hlast k, h, hlast]
  let T : Fin (C.rank 1) ≃ Fin q ⊕ Fin m :=
    ((Equiv.sumCompl p).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr E (Equiv.ofInjective last hinj).symm)
  have hT : ∀ k, T.symm (.inr k) = last k := fun k => rfl
  have hTl : ∀ j k, T.symm (.inl j) ≠ last k := fun j k h => by
    rw [← hT] at h
    exact Sum.inl_ne_inr (T.symm.injective h)
  have hn : C.rank 1 = q + m := Fin.equiv_iff_eq.1 ⟨T.trans finSumFinEquiv⟩
  have hn0 : C.rank 0 = q + m := (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).trans hn
  let Z : BasedChainComplex ℝ :=
    { length := 1
      rank := fun i => if i < 2 then m else 0
      rank_eq_zero := fun i hi => if_neg (by omega)
      differential := fun _ => 0
      differential_mul := fun _ => Matrix.zero_mul _ }
  let r : ℕ → ℕ := fun i => match i with | 0 => q | _ + 1 => 0
  have hrank : ∀ i, C.rank i = Z.expandRank r i := fun i => by
    show C.rank i = _
    rcases i with _ | _ | i
    · simp [expandRank, pairTops, r, Z, hn0]
    · simp [expandRank, pairTops, r, Z, hn, add_comm]
    · simp [expandRank, pairTops, r, Z, hr _ le_add_self]
  let f : ∀ i, Z.Chains i →ₗ[ℝ] C.Chains i := fun i => match i with
    | 0 => (Matrix.of fun v k => if tail (σ (last k)) = v then (1 : ℝ) else 0 :
        Matrix (Fin (C.rank 0)) (Fin m) ℝ).mulVecLin
    | 1 => (Matrix.of fun e k => if c e = k then (ε e)⁻¹ else 0 :
        Matrix (Fin (C.rank 1)) (Fin m) ℝ).mulVecLin
    | _ + 2 => 0
  let u : ∀ i, Fin (r i) → C.Chains (i + 1) := fun i => match i with
    | 0 => fun j => Pi.single (T.symm (.inl j)) 1
    | _ + 1 => Fin.elim0
  have hσc : ∀ x, c (σ x) = c x := fun x =>
    ((hc _ _).1 (Equiv.Perm.SameCycle.refl σ x).apply_right).symm
  have hf : ∀ i x, C.d i (f (i + 1) x) = f i (Z.d i x) := fun i x => by
    rw [show Z.d i x = 0 by simp [d, Z], map_zero]
    rcases i with _ | i
    · refine LinearMap.congr_fun (?_ : C.d 0 ∘ₗ f 1 = 0) x
      refine (Pi.basisFun ℝ (Fin m)).ext fun k => funext fun v => ?_
      show ∑ e, C.differential 0 v e *
        (Matrix.of (fun e k => if c e = k then (ε e)⁻¹ else 0) *ᵥ Pi.basisFun ℝ (Fin m) k) e = 0
      simp only [Pi.basisFun_apply, mulVec_single_one, Matrix.col_apply, of_apply]
      calc (∑ e : Fin (C.rank 1), C.differential 0 v e *
            if c e = k then (ε e)⁻¹ else 0)
          = (∑ e : Fin (C.rank 1), if tail (σ e) = v ∧ c (σ e) = k then (1 : ℝ) else 0) -
            ∑ e : Fin (C.rank 1), if tail e = v ∧ c e = k then (1 : ℝ) else 0 := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun e _ => ?_
            rw [hd, hσc]
            split_ifs <;> simp_all [hε e]
        _ = 0 := by
            rw [Equiv.sum_comp σ (fun e => if tail e = v ∧ c e = k then (1 : ℝ) else 0), sub_self]
    · exact map_zero _
  set εl := fun j => ε (T.symm (.inl j))
  have h0 : (completedMatrix f u hrank 0).det =
      ((Equiv.Perm.sign (splitPerm (tail.symm.trans T)) : ℤ) : ℝ) *
        (((sσ : ℤ) : ℝ) * ∏ j, εl j) := by
    let e0 : Fin (Z.expandRank r 0) ≃ Fin q ⊕ Fin m :=
      (finCongr (by simp [expandRank, pairTops, r, Z])).trans finSumFinEquiv.symm
    have hlift : ∀ x, (¬ p x) → ∃ j, T.symm (.inl j) = x := fun x hx => by
      obtain ⟨j | k, rfl⟩ := T.symm.surjective x
      · exact ⟨j, rfl⟩
      · exact absurd ⟨k, (hT k).symm⟩ hx
    let a' : Fin (C.rank 1) → ℝ := fun e => if p e then 0 else ε e
    let b' : Fin (C.rank 1) → ℝ := fun e => if p e then 1 else ε e
    have hN : (completedMatrix f u hrank 0).det =
        ((Equiv.Perm.sign (splitPerm (tail.symm.trans T)) * Equiv.Perm.sign (splitPerm e0) : ℤˣ) :
          ℤ) * ((Matrix.of fun v e => (if σ e = v then b' e else 0) -
            if e = v then a' e else 0).submatrix T.symm T.symm).det := by
      refine det_of_columns (F := ℝ) (tail.symm.trans T) (hrank 0) e0 _ _ fun l k => ?_
      simp only [completedMatrix, of_apply, Fin.cast_cast, Fin.cast_eq_self, submatrix_apply,
        Equiv.trans_apply, Equiv.symm_apply_apply]
      obtain ⟨x, rfl⟩ := tail.surjective l
      obtain ⟨(j | j) | j, rfl⟩ := (Z.expandPart r 0).symm.surjective k
      · rw [Equiv.apply_symm_apply]
        have he : e0 ((Z.expandPart r 0).symm (.inl (.inl j))) = .inl j := by
          rw [← Equiv.eq_symm_apply]
          exact Fin.ext (by simp [e0, expandPart])
        rw [he]
        have hp : ¬ p (T.symm (.inl j)) := fun ⟨k, hk⟩ => hTl j k hk.symm
        show (C.differential 0 *ᵥ Pi.single (T.symm (.inl j)) 1) (tail x) = _
        rw [mulVec_single_one, Matrix.col_apply, hd]
        simp [a', b', hp]
      · rw [Equiv.apply_symm_apply]
        have he : e0 ((Z.expandPart r 0).symm (.inl (.inr j))) = .inr j := by
          rw [← Equiv.eq_symm_apply]
          exact Fin.ext (by simp [e0, expandPart, r])
        rw [he]
        have hp : p (last j) := ⟨j, rfl⟩
        show (Matrix.of (fun v k => if tail (σ (last k)) = v then (1 : ℝ) else 0) *ᵥ
          Pi.single j 1) (tail x) = _
        rw [mulVec_single_one, Matrix.col_apply]
        simp [a', b', hT, hp]
      · exact j.elim0
    have he0 : Equiv.Perm.sign (splitPerm e0) = 1 := by
      rw [show splitPerm e0 = 1 from Equiv.ext fun k => Fin.ext (by simp [splitPerm, e0]), map_one]
    rw [hN, he0, mul_one, det_submatrix_equiv_self, det_cyclesIncidence σ c hc₀ hc]
    congr 2
    have hza : ∀ k, ∏ e : {e // c e = k}, a' e = 0 := fun k =>
      prod_eq_zero (mem_univ ⟨last k, hlast k⟩) (if_pos ⟨k, rfl⟩)
    simp only [hza, sub_zero]
    rw [Fintype.prod_fiberwise c b', ← T.symm.prod_comp, Fintype.prod_sum_type]
    have hp1 : ∀ j, b' (T.symm (.inl j)) = εl j := fun j => if_neg fun ⟨k, hk⟩ => hTl j k hk.symm
    have hp2 : ∀ k, b' (T.symm (.inr k)) = 1 := fun k => if_pos ⟨k, (hT k).symm⟩
    simp [hp1, hp2]
  have h1 : (completedMatrix f u hrank 1).det =
      ((Equiv.Perm.sign (splitPerm T) * (-1) ^ (m * q) : ℤˣ) : ℤ) * ∏ k, (ε (last k))⁻¹ := by
    let e1 : Fin (Z.expandRank r 1) ≃ Fin q ⊕ Fin m :=
      (Z.expandPart r 1).trans
        { toFun := Sum.elim (Sum.elim Fin.elim0 Sum.inr) Sum.inl
          invFun := Sum.elim Sum.inr fun k => .inl (.inr k)
          left_inv := by rintro ((j | j) | j) <;> first | exact j.elim0 | rfl
          right_inv := by rintro (j | j) <;> rfl }
    let M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℝ := fromBlocks 1
      (Matrix.of fun j k => if c (T.symm (.inl j)) = k then (ε (T.symm (.inl j)))⁻¹ else 0) 0
      (diagonal fun k => (ε (last k))⁻¹)
    have hN : (completedMatrix f u hrank 1).det =
        ((Equiv.Perm.sign (splitPerm T) * Equiv.Perm.sign (splitPerm e1) : ℤˣ) : ℤ) * M.det := by
      refine det_of_columns (F := ℝ) T (hrank 1) e1 M _ fun l k => ?_
      obtain ⟨s, rfl⟩ := T.symm.surjective l
      simp only [completedMatrix, of_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
      obtain ⟨(j | j) | j, rfl⟩ := (Z.expandPart r 1).symm.surjective k
      · exact j.elim0
      · rw [Equiv.apply_symm_apply]
        show (Matrix.of (fun e k => if c e = k then (ε e)⁻¹ else 0) *ᵥ Pi.single j 1) (T.symm s) = _
        rw [mulVec_single_one, Matrix.col_apply]
        simp only [e1, Equiv.trans_apply, Equiv.apply_symm_apply]
        rcases s with s | s
        · simp [M]
        · simp only [M, of_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₂,
            diagonal_apply, hT, hlast]
      · rw [Equiv.apply_symm_apply]
        show Pi.single (M := fun _ => ℝ) (T.symm (.inl j)) 1 (T.symm s) = _
        simp only [e1, Equiv.trans_apply, Equiv.apply_symm_apply]
        rcases s with s | s <;> simp [M, one_apply, Pi.single_apply]
    have he1 : Equiv.Perm.sign (splitPerm e1) = (-1) ^ (m * q) := by
      rw [sign_of_adjacentSwap (o := 0) (m := m) (n := q) (splitPerm e1)
        (by simp [expandRank, pairTops, r, Z])]
      all_goals intro k
      all_goals obtain ⟨(j | j) | j, rfl⟩ := (Z.expandPart r 1).symm.surjective k
      all_goals first | exact j.elim0 | skip
      all_goals simp only [splitPerm, e1, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr]
      all_goals simp [expandPart, r, Z, pairTops]
      all_goals omega
    rw [hN, he1, det_fromBlocks_zero₂₁, det_one, one_mul, det_diagonal]
  have h2 : ∀ i, (completedMatrix f u hrank (i + 2)).det = 1 := fun i => by
    have : IsEmpty (Fin (Z.expandRank r (i + 2))) := by
      simp only [expandRank, pairTops, r, Z, show ¬ i + 2 < 2 by omega, if_false, add_zero]
      infer_instance
    exact det_isEmpty
  have hne : ∀ i, (completedMatrix f u hrank i).det ≠ 0 := fun i => by
    rcases i with _ | _ | i
    · rw [h0]
      exact mul_ne_zero (intCast_units_ne_zero _) (mul_ne_zero (intCast_units_ne_zero _)
        (prod_ne_zero_iff.2 fun j _ => hε _))
    · rw [h1]
      exact mul_ne_zero (intCast_units_ne_zero _)
        (prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hε _))
    · rw [h2]
      exact one_ne_zero
  have hr' : ∀ i, max C.length 1 ≤ i → r i = 0 := fun i hi => by
    rcases i with _ | i
    · omega
    · rfl
  obtain ⟨hbZ, hZb, hZclass, hZτ⟩ := exists_basis_of_differential_eq_zero Z fun _ => rfl
  have key : hb = completedBasis f u hrank hne (le_max_right C.length 1) hr' hf hbZ := by
    funext i
    refine Basis.eq_of_apply_eq fun j => ?_
    set j' := Fin.cast (betti_completed f u hrank hne (le_max_right C.length 1) hr' hf i) j
    rw [show j = Fin.cast (betti_completed f u hrank hne (le_max_right C.length 1) hr' hf i).symm j'
      from Fin.ext rfl]
    rcases i with _ | _ | i
    · let k : Fin m := Fin.cast ((hZb 0).trans (show Z.rank 0 = m by simp [Z])) j'
      rw [completedBasis_apply f u hrank hne _ hr' hf hbZ
        (hZclass 0 j' k ⟨Pi.single k 1, trivial⟩ rfl rfl)]
      refine (hb₀ _ k rfl).trans (congrArg _ (Subtype.ext (funext fun v => ?_)))
      show (Pi.single (tail (σ (last k))) 1 : Fin (C.rank 0) → ℝ) v =
        (Matrix.of (fun v k => if tail (σ (last k)) = v then (1 : ℝ) else 0) *ᵥ Pi.single k 1) v
      rw [mulVec_single_one]
      simp [Pi.single_apply, eq_comm]
    · let k : Fin m := Fin.cast ((hZb 1).trans (show Z.rank 1 = m by simp [Z])) j'
      have hk : (Pi.single k 1 : Z.Chains 1) ∈ Z.cycles 1 := by
        show Z.d 0 _ = 0
        simp [d, Z]
      rw [completedBasis_apply f u hrank hne _ hr' hf hbZ
        (hZclass 1 j' k ⟨Pi.single k 1, hk⟩ rfl rfl)]
      obtain ⟨z, hz, hze⟩ := hb₁ (Fin.cast
        (betti_completed f u hrank hne (le_max_right C.length 1) hr' hf 1).symm j') k rfl
      rw [← hz]
      refine congrArg _ (Subtype.ext (funext fun e => ?_))
      show (z : C.Chains 1) e =
        (Matrix.of (fun e k => if c e = k then (ε e)⁻¹ else 0) *ᵥ Pi.single k 1) e
      rw [mulVec_single_one, hze]
      rfl
    · exact (Fin.cast ((hZb _).trans (if_neg (show ¬ _ < 2 by omega))) j').elim0
  have hev : Even (∑ i ∈ range (Z.length + 1), Z.rank i) := ⟨m, by simp [Z, sum_range_succ]⟩
  rw [key, signRefinedTorsion_completed f u hrank hne (le_max_right C.length 1) hr' hf
    (le_max_left C.length 1) hev hbZ, hZτ]
  obtain ⟨n, hn2⟩ : ∃ n, max C.length 1 + 1 = n + 2 := ⟨max C.length 1 - 1, by omega⟩
  rw [hn2, prod_range_succ', prod_range_succ', h0, h1, prod_eq_one fun i _ => by
    rw [h2, _root_.one_zpow], sum_range_succ' _ (n + 1), sum_range_succ']
  have hexp : Z.signExponent = m * m + (m + m) * (m + m) := by
    simp [signExponent, Z, sum_range_succ, hZb]
  have hsplit : Equiv.Perm.sign (splitPerm (tail.symm.trans T)) =
      sτ * Equiv.Perm.sign (splitPerm T) := by
    rw [show splitPerm (tail.symm.trans T) = (tail.symm.trans (finCongr
        (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm)).trans
      ((finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩)).trans
        ((splitPerm T).trans (finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm))) from
      Equiv.ext fun v => Fin.ext rfl, Equiv.Perm.sign_trans, mul_comm, hsτ]
    congr 1
    exact Equiv.Perm.sign_permCongr (finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm) (splitPerm T)
  rw [hexp, hsplit]
  have hprod : ∏ e, ε e = (∏ j, εl j) * ∏ k, ε (last k) := by
    rw [← T.symm.prod_comp, Fintype.prod_sum_type]
    simp [εl, hT]
  rw [hprod, prod_inv_distrib, mul_inv]
  have hinvR : ∀ v : ℤˣ, ((v : ℤ) : ℝ)⁻¹ = ((v : ℤ) : ℝ) := fun v => by
    rcases Int.units_eq_one_or v with h | h <;> simp [h]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, mul_inv, hinvR, r, Z, zero_mul, sum_const_zero,
    pow_zero, zero_add, one_mul, Nat.reduceLT, if_true, sum_range_zero, sum_range_succ,
    zpow_one, zpow_neg, pow_succ, neg_mul, neg_neg]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (splitPerm T)) with hu | hu <;>
    simp [hu, pow_add, Nat.mul_comm q m] <;>
    rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd q with hq | hq <;>
      simp [hm, hq, Odd.neg_one_pow] <;> ring


/-- Several cycles over the reals and over a field: the product of the sign of the sign-refined
torsion, for one vertex and one fundamental cycle of each, with the torsion. -/
theorem sign_mul_torsion_of_cycles {R : Type*} [CommRing R] {C : BasedChainComplex R}
    (hr : ∀ i, 2 ≤ i → C.rank i = 0) (tail : Fin (C.rank 1) ≃ Fin (C.rank 0))
    (σ : Equiv.Perm (Fin (C.rank 1))) {m : ℕ} (c : Fin (C.rank 1) → Fin m)
    (hc : ∀ x y, σ.SameCycle x y ↔ c x = c y) (last : Fin m → Fin (C.rank 1))
    (hlast : ∀ k, c (last k) = k) (a b : Fin (C.rank 1) → R)
    (hd : ∀ v e, C.differential 0 v e =
      (if tail (σ e) = v then b e else 0) - if tail e = v then a e else 0)
    (ρ : R →+* ℝ) (ε : Fin (C.rank 1) → ℝ) (hε : ∀ e, ε e ≠ 0) (hρa : ∀ e, ρ (a e) = ε e)
    (hρb : ∀ e, ρ (b e) = ε e) (hb : (C.baseChange ρ).HomologyBasis)
    (hb₀ : ∀ (j : Fin ((C.baseChange ρ).betti 0)) (k : Fin m), (j : ℕ) = k →
      hb 0 j = (C.baseChange ρ).homologyMk 0 ⟨Pi.single (tail (σ (last k))) 1, trivial⟩)
    (hb₁ : ∀ (j : Fin ((C.baseChange ρ).betti 1)) (k : Fin m), (j : ℕ) = k →
      ∃ z : (C.baseChange ρ).cycles 1, (C.baseChange ρ).homologyMk 1 z = hb 1 j ∧
        ∀ e, (z : (C.baseChange ρ).Chains 1) e = if c e = k then (ε e)⁻¹ else 0)
    (g : R →+* F) :
    ((C.baseChange g).IsAcyclic ↔
        ∀ k, ∏ e : {e // c e = k}, g (b e) ≠ ∏ e : {e // c e = k}, g (a e)) ∧
      ∀ h : (C.baseChange g).IsAcyclic,
        ((SignType.sign ((C.baseChange ρ).signRefinedTorsion hb) : ℤ) : F) * h.torsion =
          (-1) ^ m * ((SignType.sign (∏ e, ε e) : ℤ) : F) *
            (∏ k, (∏ e : {e // c e = k}, g (b e) - ∏ e : {e // c e = k}, g (a e)))⁻¹ := by
  classical
  have hc₀ : Function.Surjective c := fun k => ⟨last k, hlast k⟩
  set sσ : ℤˣ := Equiv.Perm.sign σ
  set sτ : ℤˣ := Equiv.Perm.sign
    (tail.symm.trans (finCongr (Fin.equiv_iff_eq.1 ⟨tail.symm⟩).symm)) with hsτ
  have hinv : ∀ u : ℤˣ, ((u : ℤ) : F)⁻¹ = ((u : ℤ) : F) := fun u => by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hdF : ((C.baseChange g).differential 0).submatrix id tail.symm =
      Matrix.submatrix (Matrix.of fun v e => (if σ e = v then g (b e) else 0) -
        if e = v then g (a e) else 0) tail.symm tail.symm := by
    ext v e
    show g (C.differential 0 v (tail.symm e)) = (if σ (tail.symm e) = tail.symm v then
      g (b (tail.symm e)) else 0) - if tail.symm e = tail.symm v then g (a (tail.symm e)) else 0
    erw [hd]
    simp only [map_sub, apply_ite g, map_zero, Equiv.apply_symm_apply]
    exact congrArg₂ (· - ·) (if_congr (Equiv.eq_symm_apply tail).symm rfl rfl)
      (if_congr (Equiv.apply_eq_iff_eq tail.symm).symm rfl rfl)
  have hdetF : (((C.baseChange g).differential 0).submatrix id tail.symm).det =
      ((sσ : ℤ) : F) * ∏ k, (∏ e : {e // c e = k}, g (b e) - ∏ e : {e // c e = k}, g (a e)) := by
    erw [hdF, det_submatrix_equiv_self, det_cyclesIncidence σ c hc₀ hc]
  obtain ⟨hiff, htors⟩ := torsion_of_square (C := C.baseChange g) hr tail.symm
  refine ⟨?_, fun h => ?_⟩
  · rw [hiff]
    erw [hdetF]
    rw [mul_ne_zero_iff, and_iff_right (intCast_units_ne_zero sσ), prod_ne_zero_iff]
    simp [sub_ne_zero]
  suffices hreal : (C.baseChange ρ).signRefinedTorsion hb =
      (-1) ^ m * ((sτ * sσ : ℤˣ) : ℤ) * (∏ e, ε e)⁻¹ by
    have ht : h.torsion = ((sτ : ℤ) : F) * (((sσ : ℤ) : F) *
        ∏ k, (∏ e : {e // c e = k}, g (b e) - ∏ e : {e // c e = k}, g (a e)))⁻¹ := by
      rw [htors h]
      erw [hdetF]
      rfl
    have hP : (∏ e, ε e) ≠ 0 := prod_ne_zero_iff.2 fun e _ => hε e
    rw [ht, hreal, mul_inv, hinv sσ, sign_mul, sign_mul, sign_pow, Left.sign_neg, sign_one]
    rcases Int.units_eq_one_or sσ with h₁ | h₁ <;> rcases Int.units_eq_one_or sτ with h₂ | h₂ <;>
      rcases hP.lt_or_gt with h₃ | h₃ <;> simp [h₁, h₂, h₃, inv_pos.2, inv_lt_zero.2]
  refine signRefinedTorsion_of_cycles (C := C.baseChange ρ) hr tail σ c hc last hlast ε hε
    (fun v e => ?_) hb hb₀ hb₁
  show ρ (C.differential 0 v e) = _
  refine (congrArg ρ (hd v e)).trans ?_
  simp only [map_sub, apply_ite ρ, map_zero]
  exact congrArg₂ (· - ·) (if_congr Iff.rfl (hρb e) rfl) (if_congr Iff.rfl (hρa e) rfl)

end Field

end Canon.BasedChainComplex
