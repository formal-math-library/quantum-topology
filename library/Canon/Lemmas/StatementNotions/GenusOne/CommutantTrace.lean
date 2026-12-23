/-
Derivatives of a matrix and the matrices that commute with it.
-/
import Canon.Lemmas.Lie.TraceRigidity
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Derivatives of a matrix with constant eigenvalues

Lemmas only: if a derivation of an algebraically closed field kills the eigenvalues of a matrix, the
derivative of the matrix is orthogonal to all matrices that commute with it.

## Main results

* `StatementNotions.GenusOne.trace_commutator_mul_eq_zero`
-/

open Module

namespace StatementNotions.GenusOne

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Two commuting endomorphisms have a common eigenvector. -/
theorem exists_common_eigenvector [Nontrivial V] {X w : End K V} (h : Commute X w) :
    ∃ v : V, v ≠ 0 ∧ ∃ a b : K, X v = a • v ∧ w v = b • v := by
  obtain ⟨a, ha⟩ := End.exists_eigenvalue X
  have hw : ∀ v ∈ X.eigenspace a, w v ∈ X.eigenspace a := fun v hv => by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [← End.mul_apply, h.eq, End.mul_apply, hv, map_smul]
  have : Nontrivial (X.eigenspace a) := Submodule.nontrivial_iff_ne_bot.2 ha
  obtain ⟨b, hb⟩ := End.exists_eigenvalue (w.restrict hw)
  obtain ⟨v, hv, hv0⟩ := hb.exists_hasEigenvector
  exact ⟨v, fun h => hv0 (Subtype.ext h), a, b, End.mem_eigenspace_iff.1 v.2,
    congrArg Subtype.val (End.mem_eigenspace_iff.1 hv)⟩

/-- The commutator of an endomorphism and of a connection that kills its eigenvalues is orthogonal
to the endomorphisms that commute with it. -/
theorem trace_commutator_mul_eq_zero (D : K → K) (n : V →+ V)
    (hn : ∀ a v, n (a • v) = D a • v + a • n v) {X w B : End K V} (hXw : Commute X w)
    {p : Polynomial K} (hp : Polynomial.aeval X p = 0) (hD : ∀ a, p.IsRoot a → D a = 0)
    (hB : ∀ v, B v = n (X v) - X (n v)) : LinearMap.trace K V (B * w) = 0 := by
  induction hN : finrank K V using Nat.strong_induction_on generalizing V with
  | _ N ih =>
  obtain hV | hV := subsingleton_or_nontrivial V
  · rw [Subsingleton.elim (B * w) 0, map_zero]
  obtain ⟨v, hv, a, b, ha, hb⟩ := exists_common_eigenvector hXw
  have hpa : p.IsRoot a := by
    have h := LinearMap.congr_fun hp v
    rw [End.aeval_apply_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 ha, hv⟩,
      LinearMap.zero_apply, smul_eq_zero] at h
    exact h.resolve_right hv
  obtain ⟨φ, hφ⟩ := (LinearMap.toSpanSingleton K V v).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton K hv)
  have hφv : φ v = 1 := by simpa using LinearMap.congr_fun hφ 1
  let A : End K V := φ.smulRight (n v)
  let n' : V →+ V := n - A.toAddMonoidHom
  have hn' (c : K) (u : V) : n' (c • u) = D c • u + c • n' u := by
    simp [n', hn, smul_sub, add_sub_assoc]
  have hn'v : n' v = 0 := by simp [n', A, hφv]
  let B' : End K V := B - (A * X - X * A)
  have hB' (u : V) : B' u = n' (X u) - X (n' u) := by
    simp only [B', n', hB, LinearMap.sub_apply, End.mul_apply, AddMonoidHom.sub_apply,
      LinearMap.toAddMonoidHom_coe, map_sub]
    abel
  have htr : LinearMap.trace K V (B * w) = LinearMap.trace K V (B' * w) := by
    have h : LinearMap.trace K V ((A * X - X * A) * w) = 0 := by
      rw [sub_mul, map_sub, mul_assoc, hXw.eq, ← mul_assoc, mul_assoc X, LinearMap.trace_mul_comm,
        sub_self]
    rw [sub_mul, map_sub, h, sub_zero]
  have hB'v : B' v = 0 := by
    rw [hB', ha, hn', hn'v, map_zero, smul_zero, hD a hpa, zero_smul, add_zero, sub_zero]
  let L : Submodule K V := K ∙ v
  have hL {f : End K V} {c : K} (hf : f v = c • v) : ∀ u ∈ L, f u ∈ L := fun u hu => by
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, hf]
    exact L.smul_mem _ (L.smul_mem _ (Submodule.mem_span_singleton_self v))
  have hL' : ∀ u ∈ L, n' u ∈ L := fun u hu => by
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [hn', hn'v, smul_zero, add_zero]
    exact L.smul_mem _ (Submodule.mem_span_singleton_self v)
  have hBL := hL (f := B') (c := 0) (by rw [hB'v, zero_smul])
  have hBwL : ∀ u ∈ L, (B' * w) u ∈ L := fun u hu => hBL _ (hL hb u hu)
  have h0 : (B' * w).restrict hBwL = 0 := LinearMap.ext fun ⟨u, hu⟩ => Subtype.ext (by
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hu
    simp [hb, hB'v])
  rw [htr, ← LinearMap.trace_restrict_add_trace_mapQ (B' * w) hBwL, h0, map_zero, zero_add]
  have hlt : finrank K (V ⧸ L) < N := by
    have h := L.finrank_quotient_add_finrank
    rw [finrank_span_singleton hv] at h
    omega
  let nL : V ⧸ L →+ V ⧸ L := QuotientAddGroup.map L.toAddSubgroup L.toAddSubgroup n' hL'
  have hw' : L.mapQ L (B' * w) hBwL = L.mapQ L B' hBL * L.mapQ L w (hL hb) :=
    Submodule.linearMap_qext _ (LinearMap.ext fun u => rfl)
  rw [hw']
  refine ih _ hlt nL (fun c u => ?_) (X := L.mapQ L X (hL ha)) ?_ ?_ (fun u => ?_) rfl
  · obtain ⟨u, rfl⟩ := L.mkQ_surjective u
    exact congrArg L.mkQ (hn' c u)
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun u => congrArg L.mkQ
      (LinearMap.congr_fun hXw.eq u))
  · have h (q : Polynomial K) (u : V) : Polynomial.aeval (L.mapQ L X (hL ha)) q (L.mkQ u) =
        L.mkQ (Polynomial.aeval X q u) := by
      induction q using Polynomial.induction_on' generalizing u with
      | add q r hq hr => simp only [map_add, LinearMap.add_apply, hq, hr]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Submodule.mapQ_pow]
        rfl
    exact Submodule.linearMap_qext _ (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, h, hp]
      rfl)
  · obtain ⟨u, rfl⟩ := L.mkQ_surjective u
    exact congrArg L.mkQ (hB' u)

end StatementNotions.GenusOne
