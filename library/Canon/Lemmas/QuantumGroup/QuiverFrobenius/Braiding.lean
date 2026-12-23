/-
Braid forms of exchange relations between matrices at the vertices of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs

/-!
# Conjugation by reflection matrices that matrices of arrows move across

With `Ř = R P` every exchange relation of a quiver is one between products `P₁ Ř P'₁`.  Let `φ` be
invertible matrices, one at each vertex, satisfying reflection equations, and let the entries of
`P` pass `φ` as those of a smaller arrow pass a larger one.  Then `φ P φ⁻¹` satisfies the same
quadratic relations as `P`.

* `QuantumGroup.QuiverFrobenius.Braiding`: a braiding of the vertex spaces and its inverse.
* `QuantumGroup.QuiverFrobenius.Braiding.MovingMatrices`: the family `φ` with its inverse.
* `QuantumGroup.QuiverFrobenius.Braiding.MovingMatrices.gauge_mul_hom`, `gauge_mul_inv`: the
  transformation of the products.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {V : Type*} {d : V → ℕ}

/-- Invertible maps exchanging the two legs at any two vertices. -/
structure Braiding (B : Type*) [Ring B] {V : Type*} (d : V → ℕ) where
  /-- The exchange of the two legs. -/
  hom : ∀ v w, Matrix (Fin (d v) × Fin (d w)) (Fin (d w) × Fin (d v)) B
  /-- Its inverse. -/
  inv : ∀ v w, Matrix (Fin (d v) × Fin (d w)) (Fin (d w) × Fin (d v)) B
  hom_inv : ∀ v w, hom v w * inv w v = 1
  inv_hom : ∀ v w, inv v w * hom w v = 1

theorem legOne_mul {a b c n : ℕ} (A : Matrix (Fin a) (Fin b) B) (C : Matrix (Fin b) (Fin c) B) :
    legOne (A * C) n = legOne A n * legOne C n :=
  (kronecker_one_mul A C).symm

theorem legOne_one {a n : ℕ} : legOne (1 : Matrix (Fin a) (Fin a) B) n = 1 := one_kronecker_one

namespace Braiding

variable (β : Braiding B d)

/-- The braiding with the roles of the maps and their inverses exchanged. -/
def symm : Braiding B d := ⟨β.inv, β.hom, β.inv_hom, β.hom_inv⟩

theorem hom_inv_cancel {n : Type*} (v w : V) (Z : Matrix (Fin (d v) × Fin (d w)) n B) :
    β.hom v w * (β.inv w v * Z) = Z := by
  rw [← Matrix.mul_assoc, β.hom_inv, Matrix.one_mul]

theorem inv_hom_cancel {n : Type*} (v w : V) (Z : Matrix (Fin (d v) × Fin (d w)) n B) :
    β.inv v w * (β.hom w v * Z) = Z := by
  rw [← Matrix.mul_assoc, β.inv_hom, Matrix.one_mul]

/-- A matrix on the second leg, conjugated by the braiding. -/
def conj (v : V) {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    Matrix (Fin (d v) × Fin (d r)) (Fin (d v) × Fin (d c)) B :=
  β.hom v r * legOne P (d v) * β.inv c v

theorem conj_mul (v : V) {r c c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d c)) (Fin (d c')) B) : β.conj v (P * P') = β.conj v P * β.conj v P' := by
  rw [conj, legOne_mul]
  simp only [conj, Matrix.mul_assoc, inv_hom_cancel]

theorem conj_one (v w : V) : β.conj v (1 : Matrix (Fin (d w)) (Fin (d w)) B) = 1 := by
  rw [conj, legOne_one, Matrix.mul_one, β.hom_inv]

/-- The entries of `P` pass those of `P'` through the braiding. -/
def Passes {r c r' c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d r')) (Fin (d c')) B) : Prop :=
  β.conj r P' * legOne P (d c') = legOne P (d r') * β.conj c P'

variable {β}

theorem Passes.mul_left {r c c₂ r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P₂ : Matrix (Fin (d c)) (Fin (d c₂)) B} {P' : Matrix (Fin (d r')) (Fin (d c')) B}
    (h : β.Passes P P') (h₂ : β.Passes P₂ P') : β.Passes (P * P₂) P' := by
  unfold Passes at h h₂ ⊢
  rw [legOne_mul, legOne_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h₂,
    ← Matrix.mul_assoc]

theorem Passes.inv_right {r c r' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {φ ψ : Matrix (Fin (d r')) (Fin (d r')) B} (h : β.Passes P φ) (h₁ : φ * ψ = 1)
    (h₂ : ψ * φ = 1) : β.Passes P ψ := by
  unfold Passes at h ⊢
  calc β.conj r ψ * legOne P (d r')
      = β.conj r ψ * (legOne P (d r') * β.conj c φ) * β.conj c ψ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← conj_mul, h₁, conj_one, Matrix.mul_one]
    _ = legOne P (d r') * β.conj c ψ := by
        rw [← h, ← Matrix.mul_assoc, ← conj_mul, h₂, conj_one, Matrix.one_mul]

/-- The two sides of the exchange change places with the braiding inverted. -/
theorem Passes.flip {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : β.symm.Passes P P') : β.Passes P' P := by
  unfold Passes conj symm at h
  unfold Passes conj
  have e := congrArg (fun Z => β.hom r' r * Z * β.inv c c') h
  simp only [Matrix.mul_assoc, hom_inv_cancel, β.hom_inv, Matrix.mul_one] at e ⊢
  exact e.symm

/-- Invertible matrices at the vertices satisfying the reflection equations of the braiding. -/
structure MovingMatrices (β : Braiding B d) where
  /-- The matrices. -/
  mat : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B
  /-- Their inverses. -/
  matInv : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B
  mat_matInv : ∀ v, mat v * matInv v = 1
  matInv_mat : ∀ v, matInv v * mat v = 1
  reflection : ∀ v w, legOne (mat v) (d w) * β.hom v w * legOne (mat w) (d v) * β.hom w v =
    β.hom v w * legOne (mat w) (d v) * β.hom w v * legOne (mat v) (d w)

namespace MovingMatrices

variable (φ : MovingMatrices β)

/-- The entries of `P` pass all the matrices of the family. -/
def Moves {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) : Prop :=
  ∀ v, β.Passes P (φ.mat v)

/-- The transform `φ P φ⁻¹`. -/
def gauge {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) : Matrix (Fin (d r)) (Fin (d c)) B :=
  φ.mat r * P * φ.matInv c

/-- The action on a pair of legs. -/
def pair (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Fin (d v) × Fin (d w)) B :=
  legOne (φ.mat v) (d w) * β.conj v (φ.mat w)

/-- Its inverse. -/
def pairInv (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Fin (d v) × Fin (d w)) B :=
  β.conj v (φ.matInv w) * legOne (φ.matInv v) (d w)

theorem legOne_mat_matInv (v : V) (n : ℕ) : legOne (φ.mat v) n * legOne (φ.matInv v) n = 1 := by
  rw [← legOne_mul, φ.mat_matInv, legOne_one]

theorem legOne_matInv_mat (v : V) (n : ℕ) : legOne (φ.matInv v) n * legOne (φ.mat v) n = 1 := by
  rw [← legOne_mul, φ.matInv_mat, legOne_one]

theorem pair_mul_pairInv (v w : V) : φ.pair v w * φ.pairInv v w = 1 := by
  rw [pair, pairInv, Matrix.mul_assoc, ← Matrix.mul_assoc (β.conj v _), ← conj_mul, φ.mat_matInv,
    conj_one, Matrix.one_mul, legOne_mat_matInv]

theorem pairInv_mul_pair (v w : V) : φ.pairInv v w * φ.pair v w = 1 := by
  rw [pair, pairInv, Matrix.mul_assoc, ← Matrix.mul_assoc (legOne _ _), legOne_matInv_mat,
    Matrix.one_mul, ← conj_mul, φ.matInv_mat, conj_one]

/-- The braiding carries the action on one order of the legs to that on the other. -/
theorem hom_mul_pair (v w : V) : β.hom v w * φ.pair w v = φ.pair v w * β.hom v w := by
  have h := congrArg (· * β.inv v w) (φ.reflection v w)
  simp only [pair, conj, Matrix.mul_assoc, β.hom_inv, β.inv_hom, Matrix.mul_one] at h ⊢
  exact h.symm

theorem inv_mul_pair (v w : V) : β.inv v w * φ.pair w v = φ.pair v w * β.inv v w := by
  calc β.inv v w * φ.pair w v = β.inv v w * (φ.pair w v * β.hom w v) * β.inv v w := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, β.hom_inv, Matrix.mul_one]
    _ = φ.pair v w * β.inv v w := by
        rw [← φ.hom_mul_pair w v, ← Matrix.mul_assoc (β.inv v w), β.inv_hom, Matrix.one_mul]

theorem hom_mul_pairInv (v w : V) : β.hom v w * φ.pairInv w v = φ.pairInv v w * β.hom v w := by
  calc β.hom v w * φ.pairInv w v
      = φ.pairInv v w * (φ.pair v w * β.hom v w) * φ.pairInv w v := by
        rw [← Matrix.mul_assoc (φ.pairInv v w), pairInv_mul_pair, Matrix.one_mul]
    _ = φ.pairInv v w * β.hom v w := by
        rw [← φ.hom_mul_pair, Matrix.mul_assoc, Matrix.mul_assoc, pair_mul_pairInv,
          Matrix.mul_one]

theorem inv_mul_pairInv (v w : V) : β.inv v w * φ.pairInv w v = φ.pairInv v w * β.inv v w := by
  calc β.inv v w * φ.pairInv w v
      = φ.pairInv v w * (φ.pair v w * β.inv v w) * φ.pairInv w v := by
        rw [← Matrix.mul_assoc (φ.pairInv v w), pairInv_mul_pair, Matrix.one_mul]
    _ = φ.pairInv v w * β.inv v w := by
        rw [← φ.inv_mul_pair, Matrix.mul_assoc, Matrix.mul_assoc, pair_mul_pairInv,
          Matrix.mul_one]

/-- An inverse matrix moves right across the braiding and a matrix of the family. -/
theorem matInv_hom_mat (v w : V) :
    legOne (φ.matInv v) (d w) * β.hom v w * legOne (φ.mat w) (d v) =
      β.hom v w * legOne (φ.mat w) (d v) * β.hom w v * legOne (φ.matInv v) (d w) * β.inv v w := by
  set Z := β.hom v w * legOne (φ.mat w) (d v) * β.hom w v with hZ
  have h : legOne (φ.mat v) (d w) * Z = Z * legOne (φ.mat v) (d w) := by
    have := φ.reflection v w
    simpa only [hZ, Matrix.mul_assoc] using this
  have h' : legOne (φ.matInv v) (d w) * Z = Z * legOne (φ.matInv v) (d w) := by
    calc legOne (φ.matInv v) (d w) * Z
        = legOne (φ.matInv v) (d w) * (Z * legOne (φ.mat v) (d w)) *
            legOne (φ.matInv v) (d w) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, legOne_mat_matInv, Matrix.mul_one]
      _ = Z * legOne (φ.matInv v) (d w) := by
          rw [← h, ← Matrix.mul_assoc (legOne _ _), legOne_matInv_mat, Matrix.one_mul]
  rw [← h']
  simp only [hZ, Matrix.mul_assoc, β.hom_inv, Matrix.mul_one]

variable {φ} {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
  {P' : Matrix (Fin (d r')) (Fin (d c')) B}

theorem Moves.inv {v : V} (h : φ.Moves P) : β.Passes P (φ.matInv v) :=
  (h v).inv_right (φ.mat_matInv v) (φ.matInv_mat v)

/-- **A product through the braiding is transformed by the actions on the pairs of legs.** -/
theorem gauge_mul_hom (hP : φ.Moves P) (hP' : φ.Moves P') :
    legOne (φ.gauge P) (d r') * β.hom c r' * legOne (φ.gauge P') (d c) =
      φ.pair r r' * (legOne P (d r') * β.hom c r' * legOne P' (d c)) * φ.pairInv c' c := by
  have h1 : β.hom c r' * legOne (φ.mat r') (d c) * β.hom r' c =
      β.conj c (φ.mat r') * (β.hom c r' * β.hom r' c) := by
    simp only [conj, Matrix.mul_assoc, inv_hom_cancel]
  have h2 : β.hom r' c * legOne (φ.matInv c) (d r') * β.inv c r' = β.conj r' (φ.matInv c) := rfl
  have h3 : legOne P (d r') * β.conj c (φ.mat r') = β.conj r (φ.mat r') * legOne P (d r') :=
    (hP r').symm
  have h4 : β.conj r' (φ.matInv c) * legOne P' (d c) = legOne P' (d c) * β.conj c' (φ.matInv c) :=
    hP'.inv
  calc legOne (φ.gauge P) (d r') * β.hom c r' * legOne (φ.gauge P') (d c)
      = legOne (φ.mat r) (d r') * legOne P (d r') *
          (legOne (φ.matInv c) (d r') * β.hom c r' * legOne (φ.mat r') (d c)) *
          (legOne P' (d c) * legOne (φ.matInv c') (d c)) := by
        simp only [gauge, legOne_mul, Matrix.mul_assoc]
    _ = legOne (φ.mat r) (d r') * (legOne P (d r') * β.conj c (φ.mat r')) * β.hom c r' *
          (β.conj r' (φ.matInv c) * legOne P' (d c)) * legOne (φ.matInv c') (d c) := by
        rw [φ.matInv_hom_mat c r', h1, ← h2]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h3, h4, pair, pairInv]
        simp only [Matrix.mul_assoc]

/-- An ordinary product is transformed by the same actions. -/
theorem gauge_mul_leg {P' : Matrix (Fin (d c)) (Fin (d c')) B} (hP : φ.Moves P)
    (hP' : φ.Moves P') :
    legOne (φ.gauge P) (d c) * legOne (φ.gauge P') (d c) =
      φ.pair r c * (legOne P (d c) * legOne P' (d c)) * φ.pairInv c' c := by
  have h : β.conj r (φ.mat c) * legOne (P * P') (d c) =
      legOne (P * P') (d c) * β.conj c' (φ.mat c) := (hP c).mul_left (hP' c)
  rw [← legOne_mul, ← legOne_mul, pair, pairInv, gauge, gauge]
  calc legOne (φ.mat r * P * φ.matInv c * (φ.mat c * P' * φ.matInv c')) (d c)
      = legOne (φ.mat r) (d c) * legOne (P * P') (d c) *
          (β.conj c' (φ.mat c) * β.conj c' (φ.matInv c)) * legOne (φ.matInv c') (d c) := by
        rw [← conj_mul, φ.mat_matInv, conj_one, Matrix.mul_one, ← legOne_mul, ← legOne_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (φ.matInv c), φ.matInv_mat, Matrix.one_mul]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (β.conj r (φ.mat c)), h]
        simp only [Matrix.mul_assoc]

/-- A product through the inverse braiding is transformed likewise, if at two different vertices
this is the braiding and at one it differs from it by a scalar. -/
theorem gauge_mul_inv (hne : c ≠ r' → β.inv c r' = β.hom c r') {a : k}
    (heq : ∀ v, β.inv v v = β.hom v v + a • 1) (hP : φ.Moves P) (hP' : φ.Moves P') :
    legOne (φ.gauge P) (d r') * β.inv c r' * legOne (φ.gauge P') (d c) =
      φ.pair r r' * (legOne P (d r') * β.inv c r' * legOne P' (d c)) * φ.pairInv c' c := by
  by_cases h : c = r'
  · subst h
    simp only [heq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, gauge_mul_hom hP hP', gauge_mul_leg hP hP']
  · rw [hne h]
    exact gauge_mul_hom hP hP'

variable (φ) in
/-- The inverse matrices, for the inverse braiding. -/
def flip : β.symm.MovingMatrices where
  mat := φ.matInv
  matInv := φ.mat
  mat_matInv := φ.matInv_mat
  matInv_mat := φ.mat_matInv
  reflection v w := by
    have h := φ.reflection v w
    set L := legOne (φ.mat v) (d w) * β.hom v w * legOne (φ.mat w) (d v) * β.hom w v
    have h1 : β.inv v w * legOne (φ.matInv w) (d v) * β.inv w v * legOne (φ.matInv v) (d w) * L =
        1 := by
      simp only [L, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (legOne (φ.matInv v) _) (legOne (φ.mat v) _),
        ← Matrix.mul_assoc (legOne (φ.matInv w) _) (legOne (φ.mat w) _), legOne_matInv_mat,
        Matrix.one_mul, inv_hom_cancel, β.inv_hom]
    have h2 : L * (legOne (φ.matInv v) (d w) * β.inv v w * legOne (φ.matInv w) (d v) *
        β.inv w v) = 1 := by
      rw [h]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (legOne (φ.mat v) _) (legOne (φ.matInv v) _),
        ← Matrix.mul_assoc (legOne (φ.mat w) _) (legOne (φ.matInv w) _), legOne_mat_matInv,
        Matrix.one_mul, hom_inv_cancel, β.hom_inv]
    exact (left_inv_eq_right_inv h1 h2).symm

/-- A matrix that crosses the family is exchanged with a transform in the opposite order. -/
theorem passes_gauge (hcross : ∀ v, legOne (φ.mat v) (d r') * β.conj v P' =
      β.symm.conj v P' * legOne (φ.mat v) (d c')) (h : β.Passes P P') :
    β.symm.Passes (φ.gauge P) P' := by
  have hc : β.conj c P' * legOne (φ.matInv c) (d c') =
      legOne (φ.matInv c) (d r') * β.symm.conj c P' := by
    calc β.conj c P' * legOne (φ.matInv c) (d c')
        = legOne (φ.matInv c) (d r') * (legOne (φ.mat c) (d r') * β.conj c P') *
            legOne (φ.matInv c) (d c') := by
          rw [← Matrix.mul_assoc (legOne _ _), legOne_matInv_mat, Matrix.one_mul]
      _ = _ := by
          rw [hcross, Matrix.mul_assoc, Matrix.mul_assoc, legOne_mat_matInv, Matrix.mul_one]
  unfold Passes at h ⊢
  simp only [gauge, legOne_mul, ← Matrix.mul_assoc, ← hcross]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (β.conj r P'), h]
  simp only [Matrix.mul_assoc, hc]

end MovingMatrices

end Braiding

end QuantumGroup.QuiverFrobenius

end
