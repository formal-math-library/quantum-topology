/-
The quantum group of a root datum with orthogonal idempotents adjoined.
-/
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The quantum group with idempotents adjoined

Let `U` be the quantum group of a root datum with weights `X`, simple roots `α i` in `X`, coweights
`Y` and simple coroots in `Y`.  Elements `p lam` of an algebra over `U`, for `lam` in `X`, behave as
the idempotents `1_lam` when they satisfy `QuantumGroup.Uq.AdjoinsIdempotents`.  The algebra
`QuantumGroup.Uq.WithIdempotents` is obtained from `U` by adjoining such elements freely.

## Main definitions and results

* `QuantumGroup.Uq.rootDatumLattice`: the lattice data of the quantum group of a root datum.
* `QuantumGroup.Uq.AdjoinsIdempotents`: the relations of the idempotents `1_lam`.
* `QuantumGroup.Uq.WithIdempotents`: the algebra with the idempotents adjoined.
* `QuantumGroup.Uq.WithIdempotents.existsUnique`: its universal property.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} (C : CartanDatum I) {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (α : I → X) (coroot : I → Y) (pair : Y →+ X →+ ℤ)
  (hα : ∀ i j, pair (coroot i) (α j) = C.cartan i j) (k : Type*) [Field k] (q : kˣ)

/-- The lattice data of the quantum group `U` of a root datum with weights `X` and coweights `Y`:
the elements `K_μ` are indexed by the coweights `μ`, the element in the commutator of `E_i` and
`F_i` is that of `d i` times the simple coroot, and `K_μ E_i = q ^ ⟨μ, α_i⟩ E_i K_μ`. -/
def rootDatumLattice : LatticeDatum C Y :=
  LatticeDatum.mk (fun i => (C.d i : ℤ) • coroot i)
    (fun j => (AddMonoidHom.eval (α j)).comp pair) fun i j => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.eval_apply_apply, map_zsmul,
        AddMonoidHom.smul_apply, hα, smul_eq_mul]

/-- The coweight of the element `K̃_i` is `d i` times the simple coroot. -/
@[simp]
theorem rootDatumLattice_root (i : I) :
    (rootDatumLattice C α coroot pair hα).root i = (C.d i : ℤ) • coroot i :=
  rfl

/-- The pairing of a coweight with the simple root `α_j`. -/
@[simp]
theorem rootDatumLattice_pairing (j : I) (μ : Y) :
    (rootDatumLattice C α coroot pair hα).pairing j μ = pair μ (α j) :=
  rfl

variable {C α coroot pair hα k q}

/-- The elements `p lam` of an algebra `A` with a map `φ` from the quantum group `U` satisfy the
relations of the idempotents `1_lam`: they are orthogonal idempotents,
`K_μ 1_lam = 1_lam K_μ = q ^ ⟨μ, lam⟩ 1_lam`, `E_i 1_lam = 1_(lam + α_i) E_i` and
`F_i 1_lam = 1_(lam - α_i) F_i`. -/
structure AdjoinsIdempotents {A : Type*} [Ring A] [Algebra k A]
    (φ : Uq k q (rootDatumLattice C α coroot pair hα) →ₐ[k] A) (p : X → A) : Prop where
  /-- The elements are idempotent. -/
  mul_self (lam : X) : p lam * p lam = p lam
  /-- They are orthogonal. -/
  mul_of_ne (lam mu : X) (hne : lam ≠ mu) : p lam * p mu = 0
  /-- `K_μ 1_lam = q ^ ⟨μ, lam⟩ 1_lam`. -/
  K_mul (μ : Y) (lam : X) : φ (K k q _ μ) * p lam = ((q ^ pair μ lam : kˣ) : k) • p lam
  /-- `1_lam K_μ = q ^ ⟨μ, lam⟩ 1_lam`. -/
  mul_K (μ : Y) (lam : X) : p lam * φ (K k q _ μ) = ((q ^ pair μ lam : kˣ) : k) • p lam
  /-- `E_i 1_lam = 1_(lam + α_i) E_i`. -/
  E_mul (i : I) (lam : X) : φ (E k q _ i) * p lam = p (lam + α i) * φ (E k q _ i)
  /-- `F_i 1_lam = 1_(lam - α_i) F_i`. -/
  F_mul (i : I) (lam : X) : φ (F k q _ i) * p lam = p (lam - α i) * φ (F k q _ i)

variable (C α coroot pair hα k q)

open FreeAlgebra (ι) in
/-- The relations of the algebra `U` with idempotents adjoined, on the free algebra on the
elements `Sum.inl u` for `u` in `U` and the symbols `Sum.inr lam` for `1_lam`: those which make
`u ↦ Sum.inl u` a map of algebras, and those of `AdjoinsIdempotents`. -/
inductive IdempotentRel : FreeAlgebra k (Uq k q (rootDatumLattice C α coroot pair hα) ⊕ X) →
    FreeAlgebra k (Uq k q (rootDatumLattice C α coroot pair hα) ⊕ X) → Prop
  | one : IdempotentRel (ι k (Sum.inl 1)) 1
  | add (u v) : IdempotentRel (ι k (Sum.inl (u + v))) (ι k (Sum.inl u) + ι k (Sum.inl v))
  | mul (u v) : IdempotentRel (ι k (Sum.inl (u * v))) (ι k (Sum.inl u) * ι k (Sum.inl v))
  | smul (c : k) (u) : IdempotentRel (ι k (Sum.inl (c • u))) (c • ι k (Sum.inl u))
  | mul_self (lam : X) : IdempotentRel (ι k (Sum.inr lam) * ι k (Sum.inr lam)) (ι k (Sum.inr lam))
  | mul_of_ne (lam mu : X) (hne : lam ≠ mu) :
      IdempotentRel (ι k (Sum.inr lam) * ι k (Sum.inr mu)) 0
  | K_mul (μ : Y) (lam : X) : IdempotentRel (ι k (Sum.inl (K k q _ μ)) * ι k (Sum.inr lam))
      (((q ^ pair μ lam : kˣ) : k) • ι k (Sum.inr lam))
  | mul_K (μ : Y) (lam : X) : IdempotentRel (ι k (Sum.inr lam) * ι k (Sum.inl (K k q _ μ)))
      (((q ^ pair μ lam : kˣ) : k) • ι k (Sum.inr lam))
  | E_mul (i : I) (lam : X) : IdempotentRel (ι k (Sum.inl (E k q _ i)) * ι k (Sum.inr lam))
      (ι k (Sum.inr (lam + α i)) * ι k (Sum.inl (E k q _ i)))
  | F_mul (i : I) (lam : X) : IdempotentRel (ι k (Sum.inl (F k q _ i)) * ι k (Sum.inr lam))
      (ι k (Sum.inr (lam - α i)) * ι k (Sum.inl (F k q _ i)))

/-- The algebra obtained from the quantum group `U` of a root datum by adjoining orthogonal
idempotents `1_lam`, one for each weight, with the relations of `AdjoinsIdempotents`. -/
def WithIdempotents : Type _ :=
  RingQuot (IdempotentRel C α coroot pair hα k q)
deriving Ring, Algebra k

namespace WithIdempotents

variable {C α coroot pair hα k q}

/-- The map from the quantum group `U` to the algebra with the idempotents adjoined. -/
noncomputable def ofUq : Uq k q (rootDatumLattice C α coroot pair hα) →ₐ[k]
    WithIdempotents C α coroot pair hα k q :=
  AlgHom.ofLinearMap
    { toFun := fun u => RingQuot.mkAlgHom k (IdempotentRel C α coroot pair hα k q)
        (FreeAlgebra.ι k (Sum.inl u))
      map_add' := fun u v => (RingQuot.mkAlgHom_rel k (.add u v)).trans (map_add _ _ _)
      map_smul' := fun c u => (RingQuot.mkAlgHom_rel k (.smul c u)).trans (map_smul _ _ _) }
    ((RingQuot.mkAlgHom_rel k .one).trans (map_one _))
    fun u v => (RingQuot.mkAlgHom_rel k (.mul u v)).trans (map_mul _ _ _)

/-- The adjoined idempotent `1_lam`. -/
noncomputable def idem (lam : X) : WithIdempotents C α coroot pair hα k q :=
  RingQuot.mkAlgHom k (IdempotentRel C α coroot pair hα k q) (FreeAlgebra.ι k (Sum.inr lam))

/-- The adjoined elements satisfy the relations of the idempotents. -/
theorem adjoinsIdempotents : AdjoinsIdempotents
    (ofUq : _ →ₐ[k] WithIdempotents C α coroot pair hα k q) idem where
  mul_self lam := (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.mul_self lam))
  mul_of_ne lam mu hne :=
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.mul_of_ne lam mu hne))).trans
      (map_zero _)
  K_mul μ lam :=
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.K_mul μ lam))).trans (map_smul _ _ _)
  mul_K μ lam :=
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.mul_K μ lam))).trans (map_smul _ _ _)
  E_mul i lam :=
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.E_mul i lam))).trans (map_mul _ _ _)
  F_mul i lam :=
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel k (.F_mul i lam))).trans (map_mul _ _ _)

/-- A property that holds for the elements of `U` and the idempotents and is stable under sums
and products holds for every element. -/
theorem induction_on {P : WithIdempotents C α coroot pair hα k q → Prop}
    (x : WithIdempotents C α coroot pair hα k q) (of : ∀ u, P (ofUq u))
    (idem : ∀ lam, P (idem lam)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) : P x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (IdempotentRel C α coroot pair hα k q) x
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    have h1 := of (algebraMap k _ c)
    rw [AlgHom.commutes] at h1
    rw [AlgHom.commutes]
    exact h1
  | grade1 x =>
    rcases x with u | lam
    · exact of u
    · exact idem lam
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

variable {B : Type*} [Ring B] [Algebra k B]
  {ψ : Uq k q (rootDatumLattice C α coroot pair hα) →ₐ[k] B} {r : X → B}

/-- The map to another algebra with elements that satisfy the relations of the idempotents. -/
noncomputable def lift (hr : AdjoinsIdempotents ψ r) :
    WithIdempotents C α coroot pair hα k q →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim ψ r), fun x y hxy => by
    cases hxy with
    | one => simp
    | add u v => simp
    | mul u v => simp
    | smul c u => simp
    | mul_self lam => simpa using hr.mul_self lam
    | mul_of_ne lam mu hne => simpa using hr.mul_of_ne lam mu hne
    | K_mul μ lam => simpa using hr.K_mul μ lam
    | mul_K μ lam => simpa using hr.mul_K μ lam
    | E_mul i lam => simpa using hr.E_mul i lam
    | F_mul i lam => simpa using hr.F_mul i lam⟩

/-- The map to another algebra extends the given map from `U`. -/
@[simp]
theorem lift_ofUq (hr : AdjoinsIdempotents ψ r)
    (u : Uq k q (rootDatumLattice C α coroot pair hα)) : lift hr (ofUq u) = ψ u :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- The map to another algebra sends the idempotents to the given elements. -/
@[simp]
theorem lift_idem (hr : AdjoinsIdempotents ψ r) (lam : X) : lift hr (idem lam) = r lam :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (by simp)

/-- **The universal property.**  If the elements `r lam` of an algebra `B` with a map `ψ : U → B`
satisfy the relations of the idempotents, then exactly one map from the algebra with the
idempotents adjoined to `B` extends `ψ` and sends `1_lam` to `r lam`. -/
theorem existsUnique (hr : AdjoinsIdempotents ψ r) :
    ∃! f : WithIdempotents C α coroot pair hα k q →ₐ[k] B,
      f.comp ofUq = ψ ∧ ∀ lam, f (idem lam) = r lam := by
  refine ⟨lift hr, ⟨AlgHom.ext (lift_ofUq hr), lift_idem hr⟩, fun f hf => AlgHom.ext fun x => ?_⟩
  induction x using induction_on with
  | of u => exact (DFunLike.congr_fun hf.1 u).trans (lift_ofUq hr u).symm
  | idem lam => rw [hf.2, lift_idem]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

end WithIdempotents

end Uq

end QuantumGroup
