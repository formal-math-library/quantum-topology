import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes
import Canon.Lemmas.Subfactor.Gap.Lattice

/-!
# Duality on the vertices of the principal graphs

In a standard λ-lattice the rotation gives, at each even depth, an involution of the vertices of
the principal graph and, at each odd depth, a bijection between the vertices of the principal
graph and those of the dual principal graph. Both preserve the trace weights: they are the duality
of the bimodules.

## Main results

* `SmallIndexSubfactors.vertexClass`: the vertex of a minimal projection.
* `SmallIndexSubfactors.evenDual`, `evenDual_evenDual`, `traceWeight_evenDual`.
* `SmallIndexSubfactors.oddDual`, `traceWeight_oddDual`.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The vertex of depth `k` of a minimal projection of `A 0 k` outside the basic ideal. -/
def vertexClass (k : ℕ) (p : 𝔄) (hp : IsMinimalProjection (L.alg 0 k) p)
    (hn : p ∉ L.basicIdeal k) : {v : L.PrincipalVertex // v.1 = k} :=
  ⟨⟨k, Quot.mk _ ⟨p, hp, hn⟩⟩, rfl⟩

/-- A minimal projection is equivalent to the representative of its vertex. -/
theorem projectionEquiv_vertexClass {k : ℕ} {p : 𝔄} (hp : IsMinimalProjection (L.alg 0 k) p)
    (hn : p ∉ L.basicIdeal k) :
    ProjectionEquiv (L.alg 0 k) p (vertexClass L k p hp hn).1.2.out.1 :=
  L.projectionEquiv_out k ⟨p, hp, hn⟩

/-- A minimal projection equivalent to the representative of a vertex has that vertex. -/
theorem vertexClass_eq {k : ℕ} {p : 𝔄} {hp : IsMinimalProjection (L.alg 0 k) p}
    {hn : p ∉ L.basicIdeal k} {v : {v : L.PrincipalVertex // v.1 = k}}
    (h : ProjectionEquiv (L.alg 0 k) p v.1.2.out.1) : vertexClass L k p hp hn = v :=
  Subtype.ext (L.eq_of_projectionEquiv_out rfl v.2
    ((projectionEquiv_vertexClass hp hn).symm.trans
      (L.isMinimalProjection_out _ rfl).1.2.1.isIdempotentElem
      (L.isMinimalProjection_out _ v.2).1.2.1.isIdempotentElem h))

/-- At an even level the rotation keeps the minimal projections outside the basic ideal. -/
theorem rotation_isMinimalProjection_of_even (hst : L.IsStandard) {k : ℕ} (hk : Even k) {p : 𝔄}
    (hp : IsMinimalProjection (L.alg 0 k) p) (hn : p ∉ L.basicIdeal k) :
    IsMinimalProjection (L.alg 0 k) (rotation L k p) ∧ rotation L k p ∉ L.basicIdeal k := by
  have hk0 := Nat.even_iff.1 hk
  have hq : IsMinimalProjection (L.alg 0 k) (rotation L k p) := by
    have := (isMinimalProjection_rotation_iff hst hp.1).2 hp
    rwa [hk0, Nat.zero_add] at this
  refine ⟨hq, (notMem_basicIdeal_iff hq).2 ?_⟩
  have h := (notMem_basicIdeal_iff hp).1 hn
  rcases k with _ | _ | m
  · intro z _
    rw [L.e_zero, zero_mul, zero_mul]
  · omega
  · have h2 := (forall_e_mul_rotation_iff hst hp.1 hp.2.1.isSelfAdjoint.star_eq).2 h
    rw [hk0, Nat.zero_add, show m % 2 + 1 = 1 by omega] at h2
    exact (forall_e_mul_mul_eq_zero_iff (by omega) (by omega)).2 h2

variable (L) in
/-- The involution of the vertices of an even depth. -/
noncomputable def evenDual (hst : L.IsStandard) {k : ℕ} (hk : Even k)
    (v : {v : L.PrincipalVertex // v.1 = k}) : {v : L.PrincipalVertex // v.1 = k} :=
  vertexClass L k (rotation L k v.1.2.out.1)
    (rotation_isMinimalProjection_of_even hst hk (L.isMinimalProjection_out v.1 v.2).1
      (L.isMinimalProjection_out v.1 v.2).2).1
    (rotation_isMinimalProjection_of_even hst hk (L.isMinimalProjection_out v.1 v.2).1
      (L.isMinimalProjection_out v.1 v.2).2).2

/-- The rotation of the representative of a vertex of even depth is equivalent to the
representative of the dual vertex. -/
theorem projectionEquiv_evenDual (hst : L.IsStandard) {k : ℕ} (hk : Even k)
    (v : {v : L.PrincipalVertex // v.1 = k}) :
    ProjectionEquiv (L.alg 0 k) (rotation L k v.1.2.out.1) (evenDual L hst hk v).1.2.out.1 :=
  projectionEquiv_vertexClass _ _

/-- The rotation preserves and reflects equivalence at an even level. -/
theorem projectionEquiv_rotation_iff_of_even (hst : L.IsStandard) {k : ℕ} (hk : Even k)
    {p q : 𝔄} (hp : p ∈ L.alg 0 k) (hq : q ∈ L.alg 0 k) :
    ProjectionEquiv (L.alg 0 k) (rotation L k p) (rotation L k q) ↔
      ProjectionEquiv (L.alg 0 k) p q := by
  have := projectionEquiv_rotation_iff hst hp hq
  rwa [Nat.even_iff.1 hk, Nat.zero_add] at this

/-- Duality at an even depth is an involution. -/
theorem evenDual_evenDual (hst : L.IsStandard) {k : ℕ} (hk : Even k)
    (v : {v : L.PrincipalVertex // v.1 = k}) :
    evenDual L hst hk (evenDual L hst hk v) = v := by
  have hv := (L.isMinimalProjection_out v.1 v.2).1
  have hw := (L.isMinimalProjection_out (evenDual L hst hk v).1 (evenDual L hst hk v).2).1
  have h := (projectionEquiv_rotation_iff_of_even hst hk hw.1 (rotation_mem_of_even hk _)).2
    (projectionEquiv_evenDual hst hk v).symm
  rw [rotation_rotation hst hk hv.1] at h
  exact vertexClass_eq h

/-- The weight of a vertex, read off a projection of its class. -/
theorem traceWeight_eq_of_projectionEquiv {k : ℕ} {v : L.PrincipalVertex} (hv : v.1 = k) {p : 𝔄}
    (h : ProjectionEquiv (L.alg 0 k) p v.2.out.1) :
    L.traceWeight v = L.modulus ^ k * (L.tr p).re := by
  subst hv
  rw [LambdaLattice.traceWeight, ProjectionEquiv.tr_eq L h]

/-- Duality at an even depth preserves the weights. -/
theorem traceWeight_evenDual (hst : L.IsStandard) {k : ℕ} (hk : Even k)
    (v : {v : L.PrincipalVertex // v.1 = k}) :
    L.traceWeight (evenDual L hst hk v).1 = L.traceWeight v.1 := by
  have hv := (L.isMinimalProjection_out v.1 v.2).1
  rw [traceWeight_eq_of_projectionEquiv (evenDual L hst hk v).2
    (projectionEquiv_evenDual hst hk v), tr_rotation hv.1]
  exact (traceWeight_eq_of_projectionEquiv v.2 (ProjectionEquiv.refl _ hv.1 hv.2.1)).symm

/-- At an odd level the rotation identifies the kernels of the highest Jones projections. -/
theorem forall_dual_e_mul_rotation_iff (hst : L.IsStandard) {k : ℕ} (hk : Odd k) {p : 𝔄}
    (hp : p ∈ L.alg 0 k) (hps : star p = p) {P : L.dualCarrier} (hP : (P : 𝔄) = rotation L k p) :
    (∀ z ∈ L.dual.alg 0 k, L.dual.e (k - 1) * z * P = 0) ↔
      ∀ z ∈ L.alg 0 k, L.e (k - 1) * z * p = 0 := by
  have hk1 := Nat.odd_iff.1 hk
  rcases k with _ | _ | m
  · omega
  · simp [L.e_zero, L.dual.e_zero]
  · rw [forall_e_mul_mul_eq_zero_iff (L := L.dual) (j := m + 1 + 1 - 1) (by omega) (by omega),
      show m + 1 + 1 - 1 = m + 1 from rfl, ← forall_e_mul_rotation_iff hst hp hps, hk1,
      show m % 2 + 1 = 2 by omega, Nat.add_comm 1 (m + 1 + 1), ← hP]
    have he : ((L.dual.e 1 : L.dualCarrier) : 𝔄) = L.e 2 := L.dual_e le_rfl
    constructor
    · intro h z hz
      obtain ⟨y, hy, rfl⟩ := L.exists_dualCarrier_eq (i := 0) (j := m + 1 + 1) hz
      have := congrArg (fun z : L.dualCarrier => (z : 𝔄)) (h y hy)
      simpa [he] using this
    · intro h y hy
      refine Subtype.ext ?_
      simpa [he] using h (y : 𝔄) hy

/-- At an odd level the rotation of a minimal projection outside the basic ideal is one of the
dual lattice, and conversely. -/
theorem rotation_isMinimalProjection_iff_of_odd (hst : L.IsStandard) {k : ℕ} (hk : Odd k)
    {p : 𝔄} (hp : p ∈ L.alg 0 k) {P : L.dualCarrier} (hP : (P : 𝔄) = rotation L k p) :
    (IsMinimalProjection (L.dual.alg 0 k) P ∧ P ∉ L.dual.basicIdeal k) ↔
      (IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k) := by
  have hmin : IsMinimalProjection (L.dual.alg 0 k) P ↔ IsMinimalProjection (L.alg 0 k) p := by
    rw [← isMinimalProjection_rotation_iff hst hp, Nat.odd_iff.1 hk, Nat.add_comm 1 k, ← hP,
      isMinimalProjection_coe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := hmin.1 h1
    exact ⟨h1', (notMem_basicIdeal_iff h1').2
      ((forall_dual_e_mul_rotation_iff hst hk hp h1'.2.1.isSelfAdjoint.star_eq hP).1
        ((notMem_basicIdeal_iff h1).1 h2))⟩
  · rintro ⟨h1, h2⟩
    have h1' := hmin.2 h1
    exact ⟨h1', (notMem_basicIdeal_iff h1').2
      ((forall_dual_e_mul_rotation_iff hst hk hp h1.2.1.isSelfAdjoint.star_eq hP).2
        ((notMem_basicIdeal_iff h1).1 h2))⟩

/-- The rotation preserves and reflects equivalence at an odd level. -/
theorem projectionEquiv_dual_iff_of_odd (hst : L.IsStandard) {k : ℕ} (hk : Odd k) {p q : 𝔄}
    (hp : p ∈ L.alg 0 k) (hq : q ∈ L.alg 0 k) {P Q : L.dualCarrier}
    (hP : (P : 𝔄) = rotation L k p) (hQ : (Q : 𝔄) = rotation L k q) :
    ProjectionEquiv (L.dual.alg 0 k) P Q ↔ ProjectionEquiv (L.alg 0 k) p q := by
  rw [← projectionEquiv_coe_iff, hP, hQ, ← projectionEquiv_rotation_iff hst hp hq,
    Nat.odd_iff.1 hk, Nat.add_comm 1 k]

variable (L) in
/-- The rotation of an element at an odd level, as an element of the dual lattice. -/
noncomputable def oddRotation {k : ℕ} (hk : Odd k) (x : 𝔄) : L.dualCarrier :=
  ⟨rotation L k x, L.alg_succ_le_dualCarrier 0 k (rotation_mem_of_odd hk x)⟩

variable (L) in
/-- The map from the vertices of an odd depth to those of the dual graph. -/
noncomputable def oddDualMap (hst : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.PrincipalVertex // v.1 = k}) : {v : L.dual.PrincipalVertex // v.1 = k} :=
  vertexClass L.dual k (oddRotation L hk v.1.2.out.1)
    ((rotation_isMinimalProjection_iff_of_odd hst hk (L.isMinimalProjection_out v.1 v.2).1.1 rfl).2
      (L.isMinimalProjection_out v.1 v.2)).1
    ((rotation_isMinimalProjection_iff_of_odd hst hk (L.isMinimalProjection_out v.1 v.2).1.1 rfl).2
      (L.isMinimalProjection_out v.1 v.2)).2

/-- The rotation of the representative of a vertex of odd depth is equivalent to the
representative of the dual vertex. -/
theorem projectionEquiv_oddDualMap (hst : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.PrincipalVertex // v.1 = k}) :
    ProjectionEquiv (L.dual.alg 0 k) (oddRotation L hk v.1.2.out.1)
      (oddDualMap L hst hk v).1.2.out.1 :=
  projectionEquiv_vertexClass _ _

/-- Duality at an odd depth is bijective. -/
theorem oddDualMap_bijective (hst : L.IsStandard) {k : ℕ} (hk : Odd k) :
    Function.Bijective (oddDualMap L hst hk) := by
  refine ⟨fun v w h => Subtype.ext ?_, fun u => ?_⟩
  · have hv := projectionEquiv_oddDualMap hst hk v
    rw [h] at hv
    have hv1 := L.isMinimalProjection_out v.1 v.2
    have hw1 := L.isMinimalProjection_out w.1 w.2
    refine L.eq_of_projectionEquiv_out v.2 w.2
      ((projectionEquiv_dual_iff_of_odd hst hk hv1.1.1 hw1.1.1
        (P := oddRotation L hk v.1.2.out.1) (Q := oddRotation L hk w.1.2.out.1) rfl rfl).1 ?_)
    exact hv.trans
      ((rotation_isMinimalProjection_iff_of_odd hst hk hv1.1.1 rfl).2 hv1).1.2.1.isIdempotentElem
      ((rotation_isMinimalProjection_iff_of_odd hst hk hw1.1.1 rfl).2 hw1).1.2.1.isIdempotentElem
      (projectionEquiv_oddDualMap hst hk w).symm
  · have hu := L.dual.isMinimalProjection_out u.1 u.2
    have hmem : ((u.1.2.out.1 : L.dualCarrier) : 𝔄) ∈ L.alg (k % 2) (k % 2 + k) := by
      rw [Nat.odd_iff.1 hk, Nat.add_comm 1 k]
      exact hu.1.1
    obtain ⟨x, hx, hxu⟩ := exists_rotation_eq hmem
    have hxm := (rotation_isMinimalProjection_iff_of_odd hst hk hx
      (P := u.1.2.out.1) hxu.symm).1 hu
    refine ⟨vertexClass L k x hxm.1 hxm.2, vertexClass_eq ?_⟩
    have hv := L.isMinimalProjection_out (vertexClass L k x hxm.1 hxm.2).1 rfl
    exact ((projectionEquiv_dual_iff_of_odd hst hk hx hv.1.1 (P := u.1.2.out.1)
      (Q := oddRotation L hk _) hxu.symm rfl).2 (projectionEquiv_vertexClass hxm.1 hxm.2)).symm

variable (L) in
/-- The bijection between the vertices of an odd depth of the graph and of the dual graph. -/
noncomputable def oddDual (hst : L.IsStandard) {k : ℕ} (hk : Odd k) :
    {v : L.PrincipalVertex // v.1 = k} ≃ {v : L.dual.PrincipalVertex // v.1 = k} :=
  Equiv.ofBijective (oddDualMap L hst hk) (oddDualMap_bijective hst hk)

/-- Duality at an odd depth preserves the weights. -/
theorem traceWeight_oddDual (hst : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.PrincipalVertex // v.1 = k}) :
    L.dual.traceWeight (oddDual L hst hk v).1 = L.traceWeight v.1 := by
  have hv := (L.isMinimalProjection_out v.1 v.2).1
  change L.dual.traceWeight (oddDualMap L hst hk v).1 = _
  rw [traceWeight_eq_of_projectionEquiv (L := L.dual) (oddDualMap L hst hk v).2
    (projectionEquiv_oddDualMap hst hk v),
    traceWeight_eq_of_projectionEquiv v.2 (ProjectionEquiv.refl _ hv.1 hv.2.1)]
  change L.modulus ^ k * (L.tr (rotation L k v.1.2.out.1)).re = _
  rw [tr_rotation hv.1]

end SmallIndexSubfactors
