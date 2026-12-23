import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Basic
import Canon.Published3.QuantumGroup.Truncation

/-!
# The quantum group modulo a power of the parameter

The proofs divide the series over the symbols of the quantum group by the relators and `ℏ ^ N`.  For
a Cartan datum this is the official truncation `U_ℏ / ℏ ^ N U_ℏ`, with the official quotient map and
the official counit.

## Main definitions and results

* `truncationEquiv`: the isomorphism of the truncations.
* `truncationEquiv_truncProj`, `truncationCounit_truncationEquiv`: the quotient map and the counit.
-/

noncomputable section

namespace Published3.Links.FormalTruncation

open PowerSeries QuantumGroup Canon.FormalQuantumGroup FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I k : Type*} [CommRing k] [Algebra ℚ k]

section Kernel

variable {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

/-- The projection to the truncation is linear over the series of scalars. -/
theorem truncProj_smul (r : k⟦X⟧) (x : Canon.FormalQuantumGroup a d) :
    truncProj a d N (r • x) = (Ideal.Quotient.mk _ r : TruncScalar k N) • truncProj a d N x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

/-- The classes that vanish modulo `ℏ ^ N` are the multiples of `ℏ ^ N`. -/
theorem truncProj_eq_zero_iff {x : Canon.FormalQuantumGroup a d} :
    truncProj a d N x = 0 ↔ ∃ y, (X : k⟦X⟧) ^ N • y = x := by
  obtain ⟨u, rfl⟩ : ∃ u, mk a d u = x := Quotient.exists_rep x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_smul_eq_of_mem_truncIdeal (sub_zero u ▸ truncMk_eq_iff.1
      ((truncProj_mk u).symm.trans (h.trans (map_zero (truncMk a d N)).symm)))
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, hy⟩
    rw [← hy, truncProj_smul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      zero_smul (TruncScalar k N) (truncProj a d N y)]

end Kernel

variable (C : CartanDatum I) (d : I → kˣ) (hd : ∀ i, (d i : k) = C.d i) (N : ℕ)

/-- The map of the official truncation to that of the proofs. -/
def truncationHom : DrinfeldJimbo.Truncation k C (halfParameter k) N →ₐ[TruncScalar k N]
    Canon.FormalQuantumGroup.Truncation C.toOther.a d N where
  __ := Ideal.Quotient.lift (Hadic.powIdeal k (UhB k C (halfParameter k)) N)
    ((truncProj C.toOther.a d N).toRingHom.comp (equiv C d hd).symm.toRingEquiv.toRingHom)
    fun x hx => by
      obtain ⟨y, rfl⟩ := (Hadic.mem_powIdeal k _).1 hx
      exact truncProj_eq_zero_iff.2 ⟨(equiv C d hd).symm y, (map_smul (equiv C d hd).symm _ y).symm⟩
  commutes' r := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact congrArg (truncProj C.toOther.a d N) ((equiv C d hd).symm.commutes r)

/-- The map of the truncations on the class of an element. -/
theorem truncationHom_truncate (x : Canon.FormalQuantumGroup C.toOther.a d) :
    truncationHom C d hd N (DrinfeldJimbo.truncate k C (halfParameter k) N (equiv C d hd x)) =
      truncProj C.toOther.a d N x :=
  congrArg (truncProj C.toOther.a d N) ((equiv C d hd).symm_apply_apply x)

/-- The two truncations have the same elements. -/
theorem truncationHom_bijective : Function.Bijective (truncationHom C d hd N) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Hadic.Truncation.mk_surjective k _ N x
    obtain ⟨y, hy⟩ := truncProj_eq_zero_iff.1 hx
    refine (Hadic.Truncation.mk_eq_zero_iff k).2 ⟨equiv C d hd y, ?_⟩
    rw [← map_smul, hy]
    exact (equiv C d hd).apply_symm_apply x
  · intro y
    obtain ⟨u, rfl⟩ := truncMk_surjective y
    exact ⟨_, truncationHom_truncate C d hd N (mk C.toOther.a d u)⟩

/-- **The truncation.** -/
def truncationEquiv : Canon.FormalQuantumGroup.Truncation C.toOther.a d N ≃ₐ[TruncScalar k N]
    DrinfeldJimbo.Truncation k C (halfParameter k) N :=
  (AlgEquiv.ofBijective (truncationHom C d hd N) (truncationHom_bijective C d hd N)).symm

/-- **The quotient map.** -/
theorem truncationEquiv_truncProj (x : Canon.FormalQuantumGroup C.toOther.a d) :
    truncationEquiv C d hd N (truncProj C.toOther.a d N x) =
      DrinfeldJimbo.truncate k C (halfParameter k) N (equiv C d hd x) :=
  (AlgEquiv.symm_apply_eq _).2 (truncationHom_truncate C d hd N x).symm

/-- **The counit.** -/
theorem truncationCounit_truncationEquiv
    (x : Canon.FormalQuantumGroup.Truncation C.toOther.a d N) :
    DrinfeldJimbo.truncationCounit k C (halfParameter k) N (truncationEquiv C d hd N x) =
      truncCounit C.toOther.a d N x := by
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  rw [← truncProj_mk, truncationEquiv_truncProj]
  refine (congrArg (algebraMap k⟦X⟧ (TruncScalar k N)) (counit_equiv hd u)).trans
    (Eq.trans ?_ (truncEval_mapAlgHom (Algebra.ofId k (TruncScalar k N)) (counit I k) u))
  exact (truncEval_scalarSeries (N := N) (Algebra.ofId k (TruncScalar k N)) _).symm.trans
    (congrArg _ (congrFun PowerSeries.map_id _))

end Published3.Links.FormalTruncation
