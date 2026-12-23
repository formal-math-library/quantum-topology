import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The colouring matrix of a state

Edges are indexed by the visit at which they end. The row of an upper visit says that the colour
does not change, that of a lower visit at a crossing of sign `ε` says that the colour of the edge
that arrives is `t ^ (-ε)` times that of the edge that leaves plus `1 - t ^ (-ε)` times that of
the upper edge; these are the abelianised Wirtinger relations. For `t = u²` the minor at one visit,
times `u` to the power of the writhe, satisfies the skein relation of the Conway polynomial in
`z = u - u⁻¹`.
-/

noncomputable section

namespace Canon

/-- The determinant is affine in a shift of two rows by opposite vectors. -/
lemma det_updateRow_add_updateRow_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (N : Matrix n n R) {i j : n} (h : i ≠ j) (a b d : n → R) :
    ((N.updateRow i (a + d)).updateRow j (b - d)).det =
      ((N.updateRow i (a + d)).updateRow j b).det + ((N.updateRow i a).updateRow j (b - d)).det -
        ((N.updateRow i a).updateRow j b).det := by
  have hd : ((N.updateRow i d).updateRow j d).det = 0 :=
    Matrix.det_zero_of_row_eq h (by simp [Matrix.updateRow_ne h])
  have hlin : ∀ a' c : n → R, ((N.updateRow i (a + a')).updateRow j c).det =
      ((N.updateRow i a).updateRow j c).det + ((N.updateRow i a').updateRow j c).det :=
    fun a' c => by
    rw [Matrix.updateRow_comm _ h, Matrix.det_updateRow_add, ← Matrix.updateRow_comm _ h,
      ← Matrix.updateRow_comm _ h]
  have hsub : ∀ a' : n → R, ((N.updateRow i a').updateRow j (b - d)).det =
      ((N.updateRow i a').updateRow j b).det - ((N.updateRow i a').updateRow j d).det :=
    fun a' => by
    rw [sub_eq_add_neg, Matrix.det_updateRow_add, ← neg_one_smul R d, Matrix.det_updateRow_smul]
    ring
  rw [hlin, hlin, hsub, hsub, hd]
  ring

namespace SkeinState

variable {X : Type*} [DecidableEq X] {R : Type*} [CommRing R]

/-- The sign of a crossing: it is positive if the strand that runs east is the upper one. -/
def crossingSign (o : X → Bool) (x : X) : ℤ := if o x then -1 else 1

/-- The writhe of a state. -/
def stateWrithe (S : Finset X) (o : X → Bool) : ℤ := ∑ x ∈ S, crossingSign o x

/-- The colours that make up the colour of the edge which ends at a visit. -/
def colourMix (t : Rˣ) (σ : Equiv.Perm (X × Bool)) (S : Finset X) (o : X → Bool) (v : X × Bool) :
    X × Bool → R :=
  if v.1 ∈ S ∧ v.2 ≠ o v.1 then
    ((t ^ (-crossingSign o v.1) : Rˣ) : R) • Pi.single (σ v) 1 +
      (1 - ((t ^ (-crossingSign o v.1) : Rˣ) : R)) • Pi.single (σ (v.1, !v.2)) 1
  else Pi.single (σ v) 1

/-- The colouring matrix, with a row for each visit and a column for each edge. -/
def colourMatrix (t : Rˣ) (σ : Equiv.Perm (X × Bool)) (S : Finset X) (o : X → Bool) :
    Matrix (X × Bool) (X × Bool) R :=
  Matrix.of fun v => Pi.single v 1 - colourMix t σ S o v

/-- The colouring matrix with the edge that ends at `v₀` cut: off the diagonal, its column is
zero. Its determinant is the minor of the colouring matrix at `(v₀, v₀)`. -/
def cutMatrix (t : Rˣ) (v₀ : X × Bool) (σ : Equiv.Perm (X × Bool)) (S : Finset X)
    (o : X → Bool) : Matrix (X × Bool) (X × Bool) R :=
  Matrix.of fun v => Pi.single v 1 - Function.update (colourMix t σ S o v) v₀ 0

variable (t u : Rˣ) (v₀ : X × Bool) {σ : Equiv.Perm (X × Bool)} {S : Finset X} {o : X → Bool}

lemma cutMatrix_row (v : X × Bool) :
    cutMatrix t v₀ σ S o v = Pi.single v 1 - Function.update (colourMix t σ S o v) v₀ 0 := rfl

lemma cutMatrix_eq_updateCol :
    cutMatrix t v₀ σ S o = (colourMatrix t σ S o).updateCol v₀ (Pi.single v₀ 1) := by
  ext v e
  rcases eq_or_ne e v₀ with rfl | h
  · simp [cutMatrix, Pi.single_apply, eq_comm]
  · simp [cutMatrix, colourMatrix, h]

/-- A ring map applies to the cut matrix through its effect on `t`. -/
lemma map_cutMatrix {R' : Type*} [CommRing R'] (f : R →+* R') :
    (cutMatrix t v₀ σ S o).map f = cutMatrix (Units.map (f : R →* R') t) v₀ σ S o := by
  ext v e
  have hf : ∀ k : ℤ, f ↑(t ^ k) = ↑(Units.map (f : R →* R') t ^ k) := fun k => by
    rw [← map_zpow]; rfl
  simp only [Matrix.map_apply, cutMatrix_row, Pi.sub_apply, map_sub, colourMix,
    Function.update_apply]
  split_ifs <;> simp [Pi.single_apply, apply_ite f, -zpow_neg, hf]

/-- The determinant of the cut matrix at `t = u²`, with its power of `u`. -/
def cutDet [Fintype X] (σ : Equiv.Perm (X × Bool)) (S : Finset X) (o : X → Bool) : R :=
  ↑(u ^ stateWrithe S o) * (cutMatrix (u ^ 2) v₀ σ S o).det

variable [Fintype X]

/-- The determinant of the cut matrix satisfies the skein relation of the Conway polynomial. -/
theorem solvesSkein_cutDet {z : R} (hz : z = (u : R) - ↑u⁻¹) :
    SolvesSkein (1 : Rˣ) (-1) S (smoothTerm z (cutDet u v₀) σ S) (cutDet u v₀ σ S) := by
  intro x hx o hox
  set i : X × Bool := (x, false)
  set j : X × Bool := (x, true)
  have hij : i ≠ j := by simp [i, j]
  have hji : j ≠ i := hij.symm
  let e : X × Bool → X × Bool → R := fun v => Pi.single v 1
  let π : (X × Bool → R) → X × Bool → R := fun r => Function.update r v₀ 0
  have hπ : ∀ (a b : R) (r r' : X × Bool → R), π (a • r + b • r') = a • π r + b • π r' := by
    intro a b r r'
    ext w
    rcases eq_or_ne w v₀ with rfl | h <;> simp [π, *]
  set N := cutMatrix (u ^ 2) v₀ σ S o
  set A : X × Bool → R := e i - π (e (σ i))
  set B : X × Bool → R := e j - π (e (σ j))
  set d : X × Bool → R := π (e (σ i)) - π (e (σ j))
  have hout : ∀ (v : X × Bool), v.1 ≠ x → ∀ (o' : X → Bool) (σ' : Equiv.Perm (X × Bool))
      (S' : Finset X), o' v.1 = o v.1 → (v.1 ∈ S' ↔ v.1 ∈ S) → σ' v = σ v →
      σ' (v.1, !v.2) = σ (v.1, !v.2) → cutMatrix (u ^ 2) v₀ σ' S' o' v = N v := by
    intro v _ o' σ' S' ho hS hσ hσ'
    simp [N, cutMatrix_row, colourMix, crossingSign, ho, hS, hσ, hσ']
  have hrows : ∀ (o' : X → Bool) (σ' : Equiv.Perm (X × Bool)) (S' : Finset X) (a b : X × Bool → R),
      (∀ y, y ≠ x → o' y = o y) → (∀ y, y ≠ x → (y ∈ S' ↔ y ∈ S)) →
      (∀ v : X × Bool, v.1 ≠ x → σ' v = σ v) →
      cutMatrix (u ^ 2) v₀ σ' S' o' i = a → cutMatrix (u ^ 2) v₀ σ' S' o' j = b →
      cutMatrix (u ^ 2) v₀ σ' S' o' = (N.updateRow i a).updateRow j b := by
    intro o' σ' S' a b ho hS hσ ha hb
    funext v
    rcases eq_or_ne v j with rfl | hvj
    · rw [hb, Matrix.updateRow_self]
    rcases eq_or_ne v i with rfl | hvi
    · rw [ha, Matrix.updateRow_ne hvj, Matrix.updateRow_self]
    have hv : v.1 ≠ x := by
      obtain ⟨y, b'⟩ := v
      rintro (rfl : y = x)
      cases b' <;> simp_all [i, j]
    rw [Matrix.updateRow_ne hvj, Matrix.updateRow_ne hvi]
    exact hout v hv o' σ' S' (ho _ hv) (hS _ hv) (hσ v hv) (hσ _ hv)
  set p : R := ↑((u ^ 2) ^ (-1 : ℤ))
  set q : R := ↑((u ^ 2) ^ (1 : ℤ))
  have hp : cutMatrix (u ^ 2) v₀ σ S o =
      (N.updateRow i A).updateRow j (p • B + (1 - p) • (B - d)) :=
    hrows o σ S _ _ (fun _ _ => rfl) (fun _ _ => .rfl) (fun _ _ => rfl)
      (by simp [cutMatrix_row, colourMix, A, e, π, i, hox])
      (by
        show (Pi.single j 1 - π (colourMix (u ^ 2) σ S o j) : X × Bool → R) = _
        rw [show colourMix (u ^ 2) σ S o j = p • e (σ j) + (1 - p) • e (σ i) by
          simp [colourMix, crossingSign, i, j, e, p, hox, hx], hπ]
        simp only [B, d, e]
        module)
  have hm : cutMatrix (u ^ 2) v₀ σ S (switchAt o x) =
      (N.updateRow i (q • A + (1 - q) • (A + d))).updateRow j B :=
    hrows _ σ S _ _ (fun y hy => switchAt_apply_of_ne hy) (fun _ _ => .rfl) (fun _ _ => rfl)
      (by
        show (Pi.single i 1 - π (colourMix (u ^ 2) σ S (switchAt o x) i) : X × Bool → R) = _
        rw [show colourMix (u ^ 2) σ S (switchAt o x) i = q • e (σ i) + (1 - q) • e (σ j) by
          simp [colourMix, crossingSign, i, j, e, q, hox, hx], hπ]
        simp only [A, d, e]
        module)
      (by simp [cutMatrix_row, colourMix, B, e, π, j, hox])
  have h₀ : cutMatrix (u ^ 2) v₀ (smoothPerm σ x) (S.erase x) o =
      (N.updateRow i (A + d)).updateRow j (B - d) :=
    hrows o _ _ _ _ (fun _ _ => rfl) (fun y hy => by simp [hy])
      (fun v hv => smoothPerm_apply_of_ne hv)
      (by simp [cutMatrix_row, colourMix, A, d, e, π, i, j])
      (by simp [cutMatrix_row, colourMix, B, d, e, π, i, j])
  have hlinj : ∀ (M : Matrix (X × Bool) (X × Bool) R) (a b : R) (r r' : X × Bool → R),
      (M.updateRow j (a • r + b • r')).det =
        a * (M.updateRow j r).det + b * (M.updateRow j r').det :=
    fun M a b r r' => by rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.det_updateRow_smul]
  have hlini : ∀ (a b : R) (r r' c : X × Bool → R),
      ((N.updateRow i (a • r + b • r')).updateRow j c).det =
        a * ((N.updateRow i r).updateRow j c).det + b * ((N.updateRow i r').updateRow j c).det := by
    intro a b r r' c
    simp only [Matrix.updateRow_comm N hij]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have hw : ∀ o' : X → Bool, (∀ y, y ≠ x → o' y = o y) →
      stateWrithe S o' = crossingSign o' x + stateWrithe (S.erase x) o := by
    intro o' ho'
    rw [stateWrithe, ← Finset.add_sum_erase S _ hx, stateWrithe]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by
      simp [crossingSign, ho' y (Finset.mem_erase.1 hy).1]
  simp only [smoothTerm, cutDet, hp, hm, h₀, hw o (fun _ _ => rfl),
    hw (switchAt o x) (fun y hy => switchAt_apply_of_ne hy), hlinj, hlini,
    det_updateRow_add_updateRow_sub N hij, crossingSign, switchAt_apply_self, hox,
    Bool.not_false, if_true, if_false, Bool.false_eq_true, zpow_add, zpow_one, zpow_neg,
    Units.val_mul, Units.val_one, Units.val_neg, hz]
  have hp' : p = (↑u⁻¹ : R) * ↑u⁻¹ := by
    simp only [p, ← Units.val_mul]
    congr 1
    group
  have hq' : q = (u : R) * u := by
    simp only [q, ← Units.val_mul, zpow_one, sq]
  rw [hp', hq']
  set E := (↑(u ^ stateWrithe (S.erase x) o) : R)
  set P := ((N.updateRow i A).updateRow j B).det
  set Q := ((N.updateRow i (A + d)).updateRow j B).det
  set P' := ((N.updateRow i A).updateRow j (B - d)).det
  linear_combination (E * (↑u⁻¹ * P - ↑u⁻¹ * P' - ↑u * P + ↑u * Q)) * u.mul_inv

end SkeinState

end Canon
