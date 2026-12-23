/-
Reflection and cross relations of monodromy operators with an intertwining operator.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Relations of monodromy operators

Let `U` be a bialgebra with homomorphisms `π' : U → B'`, `π : U → B` and `σ : U → C` into algebras;
one thinks of the endomorphisms of two modules `V'`, `V` of a quantum group and of a module `M`. Let
`a, b ∈ B' ⊗ U` stand for the L-operators `(π' ⊗ id)(R)`, `(π' ⊗ id)(R₂₁)` of `V'`, and
`l ∈ B ⊗ U` for the L-operator `(π ⊗ id)(R)` of `V`, so that `(id ⊗ Δ) a = a₁₃ a₁₂`,
`(id ⊗ Δ) b = b₁₂ b₁₃`, and the monodromy `(π' ⊗ σ)(R₂₁ R) = (id ⊗ σ)(b a)` commutes with `Δ`.

* `QuantumDModule.monodromy_cross`: with `B₁ = (id ⊗ σ)(b a)` and `A₂ = P (id ⊗ σ) l`, where `P` intertwines the
  action on the last factor with the diagonal one, `R₂₁ B₁ R₁₂ A₂ R₂₁ = A₂ R₂₁ B₁`.

This is the relation between the two families of generators of the algebra of quantum
differential operators, in Jordan's semidirect product presentation.
-/

open TensorProduct

namespace QuantumDModule

variable {k U B' B C : Type*} [CommRing k] [Ring U] [Bialgebra k U] [Ring B'] [Algebra k B']
  [Ring B] [Algebra k B] [Ring C] [Algebra k C]

variable (k B' B C) in
/-- The embedding `x ⊗ z ↦ x ⊗ 1 ⊗ z` of the first and last factors. -/
def outerLeg : B' ⊗[k] C →ₐ[k] (B' ⊗[k] B) ⊗[k] C :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k C)

variable (k B' B C) in
/-- The embedding `y ⊗ z ↦ 1 ⊗ y ⊗ z` of the last two factors. -/
def lastLegs : B ⊗[k] C →ₐ[k] (B' ⊗[k] B) ⊗[k] C :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k C)

variable (k B' B C) in
/-- The embedding `x ⊗ y ↦ x ⊗ y ⊗ 1` of the first two factors. -/
def firstLegs : B' ⊗[k] B →ₐ[k] (B' ⊗[k] B) ⊗[k] C :=
  Algebra.TensorProduct.includeLeft

variable (π : U →ₐ[k] B) (σ : U →ₐ[k] C)

variable (k) in
/-- The diagonal action `x ↦ (π ⊗ σ)(Δ x)`. -/
noncomputable def diagHom : U →ₐ[k] B ⊗[k] C :=
  (Algebra.TensorProduct.map π σ).comp (Bialgebra.comulAlgHom k U)

variable (k B') in
/-- The map `(id ⊗ π ⊗ σ)(id ⊗ Δ)`. -/
noncomputable def spreadLeg : B' ⊗[k] U →ₐ[k] (B' ⊗[k] B) ⊗[k] C :=
  (Algebra.TensorProduct.assoc k k k B' B C).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k B') (diagHom k π σ))

/-- `spreadLeg` on a pure tensor. -/
theorem spreadLeg_tmul (x : B') (u : U) :
    spreadLeg k B' π σ (x ⊗ₜ[k] u) =
      (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] diagHom k π σ u) := rfl

private theorem assoc_symm_tmul_mul_lastLegs (x : B') (Y Z : B ⊗[k] C) :
    (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] Y) * lastLegs k B' B C Z =
      (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] (Y * Z)) := by
  have h : lastLegs k B' B C Z =
      (Algebra.TensorProduct.assoc k k k B' B C).symm ((1 : B') ⊗ₜ[k] Z) := by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => rfl
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  rw [h, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem lastLegs_mul_assoc_symm_tmul (x : B') (Y Z : B ⊗[k] C) :
    lastLegs k B' B C Z * (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] Y) =
      (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] (Z * Y)) := by
  have h : lastLegs k B' B C Z =
      (Algebra.TensorProduct.assoc k k k B' B C).symm ((1 : B') ⊗ₜ[k] Z) := by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => rfl
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  rw [h, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- An operator on the last two factors that commutes with the diagonal action commutes with
every spread two-tensor. -/
theorem commute_spreadLeg_lastLegs {Z : B ⊗[k] C}
    (hZ : ∀ u, Commute (diagHom k π σ u) Z) (z : B' ⊗[k] U) :
    Commute (spreadLeg k B' π σ z) (lastLegs k B' B C Z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    show _ * _ = _ * _
    rw [spreadLeg_tmul, assoc_symm_tmul_mul_lastLegs, lastLegs_mul_assoc_symm_tmul, (hZ u).eq]
  | add p q hp hq => simpa only [map_add] using hp.add_left hq

/-- An operator intertwining the action on the last factor with the diagonal one turns a spread
two-tensor into one on the outer factors. -/
theorem spreadLeg_mul_lastLegs {P : B ⊗[k] C}
    (hP : ∀ u, diagHom k π σ u * P = P * ((1 : B) ⊗ₜ[k] σ u)) (z : B' ⊗[k] U) :
    spreadLeg k B' π σ z * lastLegs k B' B C P =
      lastLegs k B' B C P *
        outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    have h : outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ (x ⊗ₜ[k] u)) =
        (Algebra.TensorProduct.assoc k k k B' B C).symm (x ⊗ₜ[k] ((1 : B) ⊗ₜ[k] σ u)) := rfl
    rw [spreadLeg_tmul, assoc_symm_tmul_mul_lastLegs, hP, h, lastLegs_mul_assoc_symm_tmul]
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

variable {π σ} {a b : B' ⊗[k] U}

/-- `(id ⊗ Δ)(b a)` as `b₁₂ (b a)₁₃ a₁₂`. -/
theorem spreadLeg_monodromy
    (ha : spreadLeg k B' π σ a =
      outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ a) *
        firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π a))
    (hb : spreadLeg k B' π σ b =
      firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) *
        outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ b)) :
    spreadLeg k B' π σ (b * a) =
      firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) *
          outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ (b * a)) *
        firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π a) := by
  simp only [map_mul, ha, hb, mul_assoc]

variable {π' : U →ₐ[k] B'} {l : B ⊗[k] U}

private theorem commute_outerLeg_map {Q : B' ⊗[k] C}
    (hQ : ∀ u, Commute (diagHom k π' σ u) Q) (z : B ⊗[k] U) :
    Commute (outerLeg k B' B C Q)
      (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k B B').toAlgHom (AlgHom.id k C)
        (spreadLeg k B π' σ z)) := by
  have h : ∀ W : B' ⊗[k] C, outerLeg k B' B C W =
      Algebra.TensorProduct.map (Algebra.TensorProduct.comm k B B').toAlgHom (AlgHom.id k C)
        (lastLegs k B B' C W) := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul x c => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [h]
  exact (commute_spreadLeg_lastLegs π' σ hQ z).symm.map _

/-- The cross relation `R₂₁ B₁ R₁₂ A₂ R₂₁ = A₂ R₂₁ B₁` for `A₂ = P (id ⊗ σ) l`, with `P`
intertwining the action on the last factor with the diagonal one. -/
theorem monodromy_cross
    (ha : spreadLeg k B' π σ a =
      outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ a) *
        firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π a))
    (hb : spreadLeg k B' π σ b =
      firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) *
        outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ b))
    (hl : spreadLeg k B π' σ l =
      outerLeg k B B' C (Algebra.TensorProduct.map (AlgHom.id k B) σ l) *
        firstLegs k B B' C (Algebra.TensorProduct.map (AlgHom.id k B) π' l))
    (hlb : Algebra.TensorProduct.comm k B B'
        (Algebra.TensorProduct.map (AlgHom.id k B) π' l) =
      Algebra.TensorProduct.map (AlgHom.id k B') π b)
    (hQ : ∀ u, Commute (diagHom k π' σ u)
      (Algebra.TensorProduct.map (AlgHom.id k B') σ (b * a)))
    {P : B ⊗[k] C} (hP : ∀ u, diagHom k π σ u * P = P * ((1 : B) ⊗ₜ[k] σ u)) :
    firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) *
          outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ (b * a)) *
          firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π a) *
        lastLegs k B' B C (P * Algebra.TensorProduct.map (AlgHom.id k B) σ l) *
        firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) =
      lastLegs k B' B C (P * Algebra.TensorProduct.map (AlgHom.id k B) σ l) *
        firstLegs k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') π b) *
        outerLeg k B' B C (Algebra.TensorProduct.map (AlgHom.id k B') σ (b * a)) := by
  set L := Algebra.TensorProduct.map (AlgHom.id k B) σ l
  have h1 : Algebra.TensorProduct.map (Algebra.TensorProduct.comm k B B').toAlgHom
        (AlgHom.id k C) (outerLeg k B B' C L) = lastLegs k B' B C L := by
    induction L using TensorProduct.induction_on with
    | zero => simp
    | tmul x c => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have h2 : ∀ W : B ⊗[k] B', Algebra.TensorProduct.map
        (Algebra.TensorProduct.comm k B B').toAlgHom (AlgHom.id k C) (firstLegs k B B' C W) =
      firstLegs k B' B C (Algebra.TensorProduct.comm k B B' W) := fun W => rfl
  have h := commute_outerLeg_map hQ l
  rw [hl, map_mul (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k B B').toAlgHom
    (AlgHom.id k C)), h1, h2, hlb] at h
  rw [← spreadLeg_monodromy ha hb, map_mul (lastLegs k B' B C), ← mul_assoc,
    spreadLeg_mul_lastLegs π σ hP, mul_assoc, mul_assoc, h.eq]
  simp only [mul_assoc]

end QuantumDModule
