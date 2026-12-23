import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair
import Canon.TensorCat.VecG

/-!
# Permutations of the basis of a tensor power

A tensor power of a graded vector space has the tuples of basis vectors as a basis. If all degrees
are trivial, every permutation of this basis is an automorphism.

## Main definitions

* `StatementNotions.factors`: the factors of a basis vector.
* `StatementNotions.permute`: the automorphism of a permutation of the basis.

## Main results

* `StatementNotions.mat_atFactor`, `StatementNotions.mat_atPair`: the entries of a permutation of the
  basis in one factor and in two neighbouring factors.
-/

open CategoryTheory MonoidalCategory BraidRep TensorCat TensorCat.VecG Function

universe v u

noncomputable section

namespace StatementNotions

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (X : VecG k ω)

/-- The factors of the basis vectors of a tensor power. -/
def factors : ∀ n, (tensorPow X n).ι ≃ (Fin n → X.ι)
  | 0 => Equiv.ofUnique PUnit _
  | n + 1 => ((Equiv.refl X.ι).prodCongr (factors n)).trans (Fin.consEquiv fun _ => X.ι)

/-- The first factor comes first. -/
theorem factors_succ (n : ℕ) (x : X.ι) (p : (tensorPow X n).ι) :
    factors X (n + 1) (x, p) = Fin.cons x (factors X n p) := rfl

variable {X}

/-- All degrees of the tensor powers are trivial. -/
theorem deg_tensorPow (hX : ∀ x, X.deg x = 1) : ∀ (n : ℕ) (p : (tensorPow X n).ι),
    (tensorPow X n).deg p = 1
  | 0, _ => rfl
  | n + 1, (x, p) => by
    change X.deg x * (tensorPow X n).deg p = 1
    rw [hX, deg_tensorPow hX n p, one_mul]

/-- Every permutation of the basis preserves the degrees. -/
theorem degPreserving_tensorPow (hX : ∀ x, X.deg x = 1) {n : ℕ}
    (e : (tensorPow X n).ι ≃ (tensorPow X n).ι) :
    Obj.DegPreserving (tensorPow X n) (tensorPow X n) e :=
  fun p => (deg_tensorPow hX n _).trans (deg_tensorPow hX n p).symm

/-- The automorphism of a tensor power that permutes its basis. -/
def permute (hX : ∀ x, X.deg x = 1) {n : ℕ} (σ : Equiv.Perm (tensorPow X n).ι) :
    tensorPow X n ≅ tensorPow X n :=
  monoIso σ (degPreserving_tensorPow hX σ) fun _ => 1

/-- The permutations multiply in the opposite order. -/
theorem permute_mul (hX : ∀ x, X.deg x = 1) {n : ℕ} (σ τ : Equiv.Perm (tensorPow X n).ι) :
    permute hX (σ * τ) = permute hX τ ≪≫ permute hX σ := by
  ext1
  rw [Iso.trans_hom, permute, permute, permute, monoIso_hom, monoIso_hom, monoIso_hom,
    mono_comp_mono]
  exact mono_congr (fun p => rfl) fun _ => by simp

/-- An automorphism with the entries of a permutation of the basis. -/
theorem eq_permute (hX : ∀ x, X.deg x = 1) {n : ℕ} {σ : Equiv.Perm (tensorPow X n).ι}
    {f : tensorPow X n ≅ tensorPow X n}
    (hf : ∀ p q, mat f.hom p q = if factors X n q = factors X n (σ p) then 1 else 0) :
    f = permute hX σ := by
  ext1
  refine hom_ext fun p q => (hf p q).trans ?_
  refine if_congr ?_ Units.val_one.symm rfl
  rw [(factors X n).injective.eq_iff, eq_comm]

/-- A permutation of the basis in one factor. -/
theorem mat_atFactor {f : X ≅ X} {τ : X.ι → X.ι}
    (hf : ∀ x y, mat f.hom x y = if y = τ x then 1 else 0) : ∀ (n : ℕ) (j : Fin n) (p q),
      mat (atFactor f n j).hom p q = if factors X n q =
        update (factors X n p) j (τ (factors X n p j)) then 1 else 0
  | n + 1, j, (x, p), (y, q) => by
    refine Fin.cases ?_ (fun i => ?_) j
    · refine (mat_whiskerRight _ _ _ _).trans ?_
      rw [factors_succ, factors_succ, Fin.cons_zero, Fin.update_cons_zero, hf, ← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Fin.cons_inj, (factors X n).injective.eq_iff, and_comm, eq_comm (a := p)]
    · refine (mat_whiskerLeft _ _ _ _).trans ?_
      rw [factors_succ, factors_succ, Fin.cons_succ, ← Fin.cons_update, mat_atFactor hf n i,
        ← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Fin.cons_inj, eq_comm (a := x)]

/-- A permutation of the basis in two neighbouring factors. -/
theorem mat_atPair (hX : ∀ x, X.deg x = 1) {f : X ⊗ X ≅ X ⊗ X} {τ : X.ι × X.ι → X.ι × X.ι}
    (hf : ∀ x y : X.ι × X.ι, mat f.hom x y = if y = τ x then 1 else 0) :
    ∀ (n : ℕ) (j : Fin n) (p q), mat (atPair f n j).hom p q =
      let t := τ (factors X (n + 1) p j.castSucc, factors X (n + 1) p j.succ)
      if factors X (n + 1) q = update (update (factors X (n + 1) p) j.castSucc t.1) j.succ t.2
        then 1 else 0
  | n + 1, j, (x, p), (x', q) => by
    rw [factors_succ, factors_succ]
    refine Fin.cases ?_ (fun i => ?_) j
    · obtain ⟨y, p⟩ := p
      obtain ⟨y', q⟩ := q
      change mat ((α_ X X (tensorPow X n)).inv ≫ f.hom ▷ tensorPow X n ≫
        (α_ X X (tensorPow X n)).hom) (x, y, p) (x', y', q) =
          if (Fin.cons x' (Fin.cons y' (factors X n q)) : Fin (n + 2) → X.ι) =
            update (update (Fin.cons x (Fin.cons y (factors X n p)) :
              Fin (n + 2) → X.ι) 0 (τ (x, y)).1) (Fin.succ 0) (τ (x, y)).2 then 1 else 0
      rw [associator_inv_eq, associator_hom_eq, mat_mono_comp, mat_comp_mono, mat_whiskerRight]
      change (((ω.1 (X.deg x) (X.deg y) ((tensorPow X n).deg p))⁻¹ : kˣ) : k) *
        ((if p = q then mat f.hom (x, y) (x', y') else 0) *
          (ω.1 (X.deg x') (X.deg y') ((tensorPow X n).deg q) : k)) = _
      rw [hX, hX, hX, hX, deg_tensorPow hX, deg_tensorPow hX, mul_left_comm, Units.inv_mul, mul_one,
        hf, ← ite_and, Fin.update_cons_zero, ← Fin.cons_update, Fin.update_cons_zero]
      refine if_congr ?_ rfl rfl
      rw [Fin.cons_inj, Fin.cons_inj, (factors X n).injective.eq_iff, Prod.ext_iff, and_comm,
        and_assoc, eq_comm (a := p)]
    · refine (mat_whiskerLeft _ _ _ _).trans ?_
      simp only [← Fin.succ_castSucc, Fin.cons_succ, ← Fin.cons_update, mat_atPair hX hf n i,
        ← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Fin.cons_inj, eq_comm (a := x)]

/-- An automorphism in one factor that permutes the basis. -/
theorem atFactor_eq_permute (hX : ∀ x, X.deg x = 1) {f : X ≅ X} {τ : X.ι → X.ι}
    (hf : ∀ x y, mat f.hom x y = if y = τ x then 1 else 0) {n : ℕ} {j : Fin n}
    {σ : Equiv.Perm (tensorPow X n).ι}
    (hσ : ∀ p, factors X n (σ p) = update (factors X n p) j (τ (factors X n p j))) :
    atFactor f n j = permute hX σ :=
  eq_permute hX fun p q => by rw [mat_atFactor hf, hσ]

/-- An automorphism in two neighbouring factors that permutes the basis. -/
theorem atPair_eq_permute (hX : ∀ x, X.deg x = 1) {f : X ⊗ X ≅ X ⊗ X}
    {τ : X.ι × X.ι → X.ι × X.ι} (hf : ∀ x y : X.ι × X.ι, mat f.hom x y = if y = τ x then 1 else 0)
    {n : ℕ} {j : Fin n} {σ : Equiv.Perm (tensorPow X (n + 1)).ι}
    (hσ : ∀ p, factors X (n + 1) (σ p) =
      let t := τ (factors X (n + 1) p j.castSucc, factors X (n + 1) p j.succ)
      update (update (factors X (n + 1) p) j.castSucc t.1) j.succ t.2) :
    atPair f n j = permute hX σ :=
  eq_permute hX fun p q => by rw [mat_atPair hX hf, hσ]

end StatementNotions
