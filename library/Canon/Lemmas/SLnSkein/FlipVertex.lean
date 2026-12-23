/-
A vertex at a wall is carried by the pairings to the vertex of the opposite directions.
-/
import Canon.Lemmas.SLnSkein.FlipPairing
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# A vertex passes through the pairings

The pairing of the parallel strands at a vertex with the opposite strands is computed through the
eigen vectors of the crossings: it multiplies them by a power of the eigenvalue and by the wall
constants of the letters and reverses the letters and their order.  The sign coefficients are kept
by this reversal, so a vertex is flippable.

## Main definitions

* `SLnSkein.VectorCat.flipPowIso`: the opposite of equal colours is the word of the other colour.

## Main results

* `SLnSkein.IsEigenWord.snoc`: the front part of an eigen vector is one.
* `SLnSkein.VectorCat.isFlippable_vertexInHom`: a vertex is flippable.
-/

open CategoryTheory MonoidalCategory
open QuantumGroup (inversions)
open QuantumGroup.FRT (signCoeff)

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The eigenvalue of a crossing on the eigen vectors, as a unit. -/
def eigenUnit (n : ℕ) (v : Rˣ) : Rˣ := -(v⁻¹ ^ 2 * (qParam n v)⁻¹)

/-- The value of the eigenvalue. -/
theorem eigenUnit_coe (v : Rˣ) :
    (eigenUnit n v : R) = -(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) := rfl

/-- The word read backwards with conjugate letters. -/
def revWord {k : ℕ} (f : Fin k → Fin n) : Fin k → Fin n := fun i => (f i.rev).rev

/-- Reading backwards twice gives the word back. -/
@[simp]
theorem revWord_revWord {k : ℕ} (f : Fin k → Fin n) : revWord (revWord f) = f := by
  funext i; simp [revWord]

/-- The first letter becomes the last one. -/
theorem revWord_cons {k : ℕ} (a : Fin n) (f : Fin k → Fin n) :
    revWord (Fin.cons a f : Fin (k + 1) → Fin n) = Fin.snoc (revWord f) a.rev := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [revWord]
  · simp [revWord, Fin.rev_castSucc]

/-- The front part of an eigen vector before a last letter is an eigen vector. -/
theorem IsEigenWord.snoc {v : Rˣ} {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R}
    (hφ : IsEigenWord v φ) (a : Fin n) : IsEigenWord v fun w => φ (Fin.snoc w a) := by
  intro i j hij w
  have h := hφ i.castSucc j.castSucc (by simp [hij]) (Fin.snoc w a)
  have e : (Fin.snoc w a : Fin (k + 1) → Fin n) ∘ Equiv.swap i.castSucc j.castSucc =
      Fin.snoc (w ∘ Equiv.swap i j) a := by
    funext p
    refine Fin.lastCases ?_ (fun p => ?_) p
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
        (Fin.castSucc_ne_last j).symm]
      simp
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      rw [(Fin.castSucc_injective k).swap_apply, Fin.snoc_castSucc]
  simpa [e] using h

/-- Reading backwards with conjugate letters keeps the eigen vectors. -/
theorem IsEigenWord.comp_revWord {v : Rˣ} {k : ℕ} {φ : (Fin k → Fin n) → R}
    (hφ : IsEigenWord v φ) : IsEigenWord v fun w => φ (revWord w) := by
  intro i j hij w
  have hi := i.isLt
  have hj := j.isLt
  have h := hφ j.rev i.rev (by simp only [Fin.val_rev]; omega) (revWord w)
  have e : revWord w ∘ Equiv.swap j.rev i.rev = revWord (w ∘ Equiv.swap i j) := by
    funext p
    simp only [revWord, Function.comp_apply]
    rw [Equiv.swap_comm j.rev i.rev, ← Fin.rev_injective.swap_apply]
    simp only [Fin.rev_rev]
  simpa [e, revWord, posSwap, posStay, Fin.rev_lt_rev, eq_comm] using h

/-- A product over the letters keeps the eigen vectors. -/
theorem IsEigenWord.prod_mul {v : Rˣ} {k : ℕ} {φ : (Fin k → Fin n) → R}
    (hφ : IsEigenWord v φ) (c : Fin n → R) :
    IsEigenWord v fun w => (∏ i, c (w i)) * φ w := by
  intro i j hij w
  have h := hφ i j hij w
  have e : ∏ p, c ((w ∘ Equiv.swap i j) p) = ∏ p, c (w p) :=
    Equiv.prod_comp (Equiv.swap i j) fun p => c (w p)
  simp only [e]
  linear_combination (∏ p, c (w p)) * h

/-- The sign coefficients do not change when the word is read backwards with conjugate
letters. -/
theorem signCoeff_revWord (v : Rˣ) (f : Fin n → Fin n) :
    signCoeff (qParam n v) (revWord f) = (signCoeff (qParam n v) f : R) := by
  classical
  by_cases hf : Function.Injective f
  · have hr : Function.Injective (revWord f) :=
      Fin.rev_injective.comp (hf.comp Fin.rev_injective)
    rw [QuantumGroup.FRT.signCoeff_of_injective _ hf, QuantumGroup.FRT.signCoeff_of_injective _ hr]
    congr 1
    simp only [inversions]
    refine Finset.card_equiv ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr Fin.revPerm Fin.revPerm)) fun p => ?_
    simp [revWord]
  · rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hf,
      QuantumGroup.FRT.signCoeff_of_not_injective _ fun h => hf fun a b e => by
        have := h (show revWord f a.rev = revWord f b.rev by simp [revWord, e])
        exact Fin.rev_injective this]

namespace VectorCat

variable (v : Rˣ) (x : Bool)

/-- The opposite of the word of equal colours is the word of the other colour. -/
def flipPowIso : ∀ k : ℕ, (⟨(genPow x k).flip⟩ : VectorCat R n v) ≅ ⟨genPow (!x) k⟩
  | 0 => Iso.refl _
  | k + 1 => whiskerLeftIso (⟨.gen !x⟩ : VectorCat R n v) (flipPowIso k)

/-- The states are the same along this isomorphism. -/
theorem mat_flipPowIso_inv : ∀ (k : ℕ) (p) (q),
    mat (flipPowIso (R := R) (n := n) v x k).inv p q =
      if powStates v (!x) k p = powStates v x k (flipState v (genPow x k) q) then 1 else 0
  | 0, p, q => by
    show (1 : Matrix PUnit.{1} PUnit.{1} R) p q = _
    obtain ⟨⟩ := p
    obtain ⟨⟩ := q
    exact (Matrix.one_apply_eq _).trans (if_pos (Subsingleton.elim _ _)).symm
  | k + 1, p, q => by
    refine (RMat.whiskerLeft_apply _ _ p q).trans ?_
    refine (if_congr Iff.rfl (mat_flipPowIso_inv k _ _) rfl).trans ?_
    obtain ⟨a, p⟩ := p
    obtain ⟨b, q⟩ := q
    have key : ∀ (a b : Fin n) (f g : Fin k → Fin n), (if a = b then if f = g then (1 : R) else 0
        else 0) = if (Fin.cons a f : Fin (k + 1) → Fin n) = Fin.cons b g then 1 else 0 :=
      fun a b f g => by simp only [Fin.cons_inj, ite_and]
    exact key a b _ _

/-- The states of the opposite word as words of letters. -/
def flipPowStates (k : ℕ) :
    ((vectorBraiding (R := R) n v).val (genPow x k).flip).ι ≃ (Fin k → Fin n) :=
  (flipState v (genPow x k)).trans (powStates v x k)

/-- A row on the opposite word. -/
def flipRow (k : ℕ) (φ : (Fin k → Fin n) → R) :
    𝟙_ (RMat R) ⟶ (vectorBraiding n v).val (genPow x k).flip :=
  fun _ q => φ (flipPowStates v x k q)

/-- A row of the word of the other colour, read on the opposite word. -/
theorem rowVec_comp_flipPowIso (k : ℕ) (φ : (Fin k → Fin n) → R) :
    rowVec v (!x) k φ ≫ mat (flipPowIso (R := R) (n := n) v x k).inv = flipRow v x k φ := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply]
  simp only [mat_flipPowIso_inv, rowVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((powStates v (!x) k).symm (flipPowStates v x k q))
    (fun j _ hj => if_neg fun e => hj ?_) (by simp)]
  · rw [if_pos (by simp [flipPowStates]), Equiv.apply_symm_apply]
    rfl
  · rw [Equiv.eq_symm_apply]
    exact e

/-- A row on the word and the last strand, read on the opposite word. -/
theorem rowVec_comp_braidR {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R} (hφ : IsEigenWord v φ) :
    rowVecSnoc v (!x) k φ ≫
        ((vectorBraiding n v).braidR (genPow (!x) k) (!x)).hom =
      ((eigenUnit n v : R) ^ k) • rowVec v (!x) (k + 1) φ := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
  simp only [braidR_genPow_apply, rowVec, rowVecSnoc]
  rw [powStates_succ, eigenUnit_coe, ← hφ.sum_chainUp q.1 (powStates v (!x) k q.2)]
  exact sum_powStates v (!x)
    (fun f => ∑ a, φ (Fin.snoc f a) * chainUp v k f a q.1 (powStates v (!x) k q.2))

/-- A column on the word and the first strand, crossed from the right. -/
theorem braidR_comp_colVec {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R} (hφ : IsEigenWord v φ) :
    ((vectorBraiding n v).braidR (genPow x k) x).hom ≫ colVec v x (k + 1) φ =
      ((eigenUnit n v : R) ^ k) • colVecSnoc v x k φ := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
  simp only [braidR_genPow_apply, colVec, colVecSnoc]
  rw [eigenUnit_coe, ← hφ.sum_chainDown (powStates v x k p.1) p.2]
  simp only [chainUp_eq_chainDown, mul_comm (φ _)]
  exact Finset.sum_congr rfl fun d _ => sum_powStates v x
    (fun g => chainDown v k d g (powStates v x k p.1) p.2 * φ (Fin.cons d g))

/-- The entries of nested pairings, the inner one of two strands. -/
theorem mat_nestPair_gen {a a' : Bool} {r r' : Word Bool}
    (e : (⟨.gen a'⟩ : VectorCat R n v) ⊗ ⟨.gen a⟩ ⟶ 𝟙_ _)
    (e' : (⟨r'⟩ : VectorCat R n v) ⊗ ⟨r⟩ ⟶ 𝟙_ _)
    (p : ((vectorBraiding (R := R) n v).val r').ι) (p₀ q₀ : Fin n)
    (q : ((vectorBraiding (R := R) n v).val r).ι) :
    mat (nestPair e e') ((p, p₀), (q₀, q)) PUnit.unit =
      mat e (p₀, q₀) PUnit.unit * mat e' (p, q) PUnit.unit := by
  rw [nestPair_eq]
  show ((α_ ((vectorBraiding (R := R) n v).val r') (strandObj R n)
      (strandObj R n ⊗ (vectorBraiding n v).val r)).hom ≫
    (vectorBraiding n v).val r' ◁ ((α_ (strandObj R n) (strandObj R n) _).inv ≫
      mat e ▷ (vectorBraiding n v).val r ≫ (λ_ _).hom) ≫ mat e')
        ((p, p₀), (q₀, q)) PUnit.unit = _
  refine (RMat.associator_comp_apply _ _ _).trans
    ((RMat.whiskerLeft_comp_apply _ _ _ _ _).trans ?_)
  have hin : ∀ y, ((α_ (strandObj R n) (strandObj R n) ((vectorBraiding n v).val r)).inv ≫
      mat e ▷ (vectorBraiding n v).val r ≫ (λ_ _).hom) (p₀, q₀, q) y =
      mat e (p₀, q₀) PUnit.unit * if q = y then (1 : R) else 0 := fun y => by
    refine ((RMat.associator_inv_comp_apply _ _ _).trans
      (RMat.whiskerRight_comp_apply _ _ _ _ _)).trans ((RMat.sum_unitObj _).trans ?_)
    rw [RMat.leftUnitor_hom]
    rfl
  refine (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hin y)).trans ?_
  rw [Finset.sum_eq_single q (fun y _ hy => by simp [Ne.symm hy]) (by simp), if_pos rfl, mul_one]

/-- **The pairing of parallel strands from the left on an eigen vector.** -/
theorem sum_pairLeft_genPow : ∀ (k : ℕ) (φ : (Fin k → Fin n) → R), IsEigenWord v φ → ∀ q,
    ∑ p, flipRow v x k φ PUnit.unit p * mat (pairLeft v (genPow x k)) (p, q) PUnit.unit =
      (↑((eigenUnit n v)⁻¹) : R) ^ (k * (k - 1) / 2) *
        ((∏ i, (↑(wallConst v (powStates v x k q i))⁻¹ : R)) *
          φ (revWord (powStates v x k q)))
  | 0, φ, _, q => by
    obtain ⟨⟩ := q
    refine (RMat.sum_unitObj _).trans ?_
    have he : mat (pairLeft (R := R) (n := n) v (genPow x 0)) (PUnit.unit, PUnit.unit) PUnit.unit =
        1 := (congrFun (congrFun (RMat.leftUnitor_hom (𝟙_ (RMat R)))
          ((PUnit.unit, PUnit.unit) : PUnit.{1} × PUnit.{1})) PUnit.unit).trans (if_pos rfl)
    refine ((congrArg (_ * ·) he).trans (mul_one _)).trans ?_
    simp [flipRow, Subsingleton.elim (α := Fin 0 → Fin n) _ Fin.elim0]
  | k + 1, φ, hφ, q => by
    have hslide : rowVec v (!x) (k + 1) φ ≫
        ((vectorBraiding n v).braidR (genPow (!x) k) (!x)).inv =
        ((↑((eigenUnit n v)⁻¹) : R) ^ k) • rowVecSnoc v (!x) k φ := by
      rw [Iso.comp_inv_eq, Linear.smul_comp, rowVec_comp_braidR v x hφ, smul_smul, ← mul_pow,
        Units.inv_mul, one_pow, one_smul]
    have hrow : flipRow v x (k + 1) φ ≫
        mat (β_ (⟨(genPow x k).flip⟩ : VectorCat R n v) ⟨.gen !x⟩).inv =
        ((↑((eigenUnit n v)⁻¹) : R) ^ k) •
          (rowVecSnoc v (!x) k φ ≫ mat (flipPowIso v x k).inv ▷ strandObj R n) := by
      have hn : (⟨.gen !x⟩ : VectorCat R n v) ◁ (flipPowIso v x k).inv ≫
          (β_ (⟨(genPow x k).flip⟩ : VectorCat R n v) ⟨.gen !x⟩).inv =
          (β_ (⟨genPow (!x) k⟩ : VectorCat R n v) ⟨.gen !x⟩).inv ≫
            (flipPowIso v x k).inv ▷ (⟨.gen !x⟩ : VectorCat R n v) := by
        rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality_left,
          Iso.inv_hom_id_assoc]
      rw [← rowVec_comp_flipPowIso]
      refine (Category.assoc _ _ _).trans
        ((congrArg (rowVec v (!x) (k + 1) φ ≫ ·) (congrArg mat hn)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hslide).trans (Linear.smul_comp _ _ _ _ _ _))
    obtain ⟨q₀, q⟩ := q
    rw [pairLeft, pairTensor_eq_nestPair]
    let ψ : (Fin k → Fin n) → R := fun w => φ (Fin.snoc w q₀.rev)
    have ih := sum_pairLeft_genPow k ψ (hφ.snoc q₀.rev) q
    refine (Finset.sum_congr rfl fun p _ => congrArg (_ * ·)
      (RMat.whiskerRight_comp_apply _ _ _ _ _)).trans ?_
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm.trans
      (congrArg (· * _) ((RMat.comp_apply _ _ _ _).symm.trans
        (congrFun (congrFun hrow PUnit.unit) y)))).trans ?_
    refine (RMat.sum_tensorObj _).trans ?_
    have hA : ∀ (a : ((vectorBraiding (R := R) n v).val (genPow x k).flip).ι) (b : Fin n),
        ((((↑(eigenUnit n v)⁻¹ : R) ^ k) • (rowVecSnoc v (!x) k φ ≫
          mat (flipPowIso v x k).inv ▷ strandObj R n) : 𝟙_ (RMat R) ⟶ _)) PUnit.unit (a, b) =
        (↑(eigenUnit n v)⁻¹ : R) ^ k *
          flipRow v x k (fun w => φ (Fin.snoc w b)) PUnit.unit a := fun a b => by
      rw [RMat.smul_apply, ← rowVec_comp_flipPowIso, RMat.comp_apply _ _ _ a]
      exact congrArg _ (RMat.comp_whiskerRight_apply _ _ _ _)
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg₂ (· * ·) (hA a b) (mat_nestPair_gen v (cap v x) (pairLeft v (genPow x k)) a b q₀ q)).trans ?_
    have hexp : (k + 1) * (k + 1 - 1) / 2 = k + k * (k - 1) / 2 := by
      rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right]
    have hcol : ∀ a : ((vectorBraiding (R := R) n v).val (genPow x k).flip).ι,
        ∑ b : Fin n, (↑(eigenUnit n v)⁻¹ : R) ^ k *
          flipRow v x k (fun w => φ (Fin.snoc w b)) PUnit.unit a *
            (mat (cap v x) (b, q₀) PUnit.unit * mat (pairLeft v (genPow x k)) (a, q) PUnit.unit) =
        (↑(eigenUnit n v)⁻¹ : R) ^ k * (↑(wallConst v (q₀ : Fin n))⁻¹ : R) *
          (flipRow v x k ψ PUnit.unit a * mat (pairLeft v (genPow x k)) (a, q) PUnit.unit) := by
      intro a
      rw [Finset.sum_eq_single (Fin.rev (q₀ : Fin n)) (fun b _ hb => ?_) (by simp)]
      · show _ * (capMat v ((q₀ : Fin n).rev, (q₀ : Fin n)) PUnit.unit * _) = _
        simp only [capMat, if_true, ψ]
        ring
      · show _ * (capMat v (b, (q₀ : Fin n)) PUnit.unit * _) = 0
        simp only [capMat, if_neg hb, zero_mul, mul_zero]
    refine (Finset.sum_congr rfl fun a _ => hcol a).trans ?_
    rw [← Finset.mul_sum, ih, hexp, pow_add, powStates_succ, Fin.prod_univ_succ, revWord_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, ψ]
    ring

/-- **The pairing of parallel strands from the right on an eigen vector.** -/
theorem sum_pairRight_genPow : ∀ (k : ℕ) (φ : (Fin k → Fin n) → R), IsEigenWord v φ → ∀ q,
    ∑ p, mat (pairRight v (genPow x k)) (q, p) PUnit.unit * flipRow v x k φ PUnit.unit p =
      (↑((eigenUnit n v)⁻¹) : R) ^ (k * (k - 1) / 2) *
        ((∏ i, (↑(wallConst v (powStates v x k q i).rev)⁻¹ : R)) *
          φ (revWord (powStates v x k q)))
  | 0, φ, _, q => by
    obtain ⟨⟩ := q
    refine (RMat.sum_unitObj _).trans ?_
    have he : mat (pairRight (R := R) (n := n) v (genPow x 0)) (PUnit.unit, PUnit.unit) PUnit.unit =
        1 := (congrFun (congrFun (RMat.leftUnitor_hom (𝟙_ (RMat R)))
          ((PUnit.unit, PUnit.unit) : PUnit.{1} × PUnit.{1})) PUnit.unit).trans (if_pos rfl)
    refine ((congrArg (· * _) he).trans (one_mul _)).trans ?_
    simp [flipRow, Subsingleton.elim (α := Fin 0 → Fin n) _ Fin.elim0]
  | k + 1, φ, hφ, q => by
    let G : (Fin (k + 1) → Fin n) → R :=
      fun w => (∏ i, (↑(wallConst v (w i).rev)⁻¹ : R)) * φ (revWord w)
    have hG : IsEigenWord v G :=
      hφ.comp_revWord.prod_mul fun i => (↑(wallConst v i.rev)⁻¹ : R)
    have hslide : ((vectorBraiding n v).braidR (genPow x k) x).inv ≫ colVecSnoc v x k G =
        ((↑((eigenUnit n v)⁻¹) : R) ^ k) • colVec v x (k + 1) G := by
      rw [Iso.inv_comp_eq, Linear.comp_smul, braidR_comp_colVec v x hG, smul_smul, ← mul_pow,
        Units.inv_mul, one_pow, one_smul]
    obtain ⟨q₀, q⟩ := q
    rw [pairRight, pairTensor_eq_nestPair]
    refine (Finset.sum_congr rfl fun p _ => congrArg (· * _)
      (RMat.whiskerRight_comp_apply _ _ _ _ _)).trans ?_
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hin : ∀ y : ((vectorBraiding (R := R) n v).val (genPow x k) ⊗ strandObj R n).ι,
        ∑ p, mat (nestPair (pairRight v (.gen x)) (pairRight v (genPow x k))) (y, p) PUnit.unit *
          flipRow v x (k + 1) φ PUnit.unit p =
        (↑((eigenUnit n v)⁻¹) : R) ^ (k * (k - 1) / 2) * colVecSnoc v x k G y PUnit.unit := by
      rintro ⟨a, b⟩
      let ψ : (Fin k → Fin n) → R := fun w => φ (Fin.cons (Fin.rev (b : Fin n)) w)
      have ih := sum_pairRight_genPow k ψ (hφ.cons _) a
      refine (RMat.sum_tensorObj _).trans ?_
      refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg (· * _)
        (mat_nestPair_gen v (pairRight v (.gen x)) (pairRight v (genPow x k)) a b c d)).trans ?_
      rw [mat_pairRight_gen]
      refine (Finset.sum_eq_single (Fin.rev (b : Fin n)) (fun c _ hc => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      swap
      · simp only [mul_assoc, ← Finset.mul_sum]
        have hrow : ∀ d, flipRow v x (k + 1) φ PUnit.unit (Fin.rev (b : Fin n), d) =
            flipRow v x k ψ PUnit.unit d := fun _ => rfl
        simp only [hrow]
        rw [ih]
        simp only [capMat, Fin.rev_rev, if_true, colVecSnoc, G, ψ, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        have hr : revWord (Fin.snoc (powStates v x k a) b : Fin (k + 1) → Fin n) =
            Fin.cons (Fin.rev (b : Fin n)) (revWord (powStates v x k a)) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i <;> simp [revWord, Fin.rev_succ]
        rw [hr]
        ring
      · refine Finset.sum_eq_zero fun d _ => ?_
        show capMat v ((b : Fin n), (c : Fin n)) PUnit.unit * _ * _ = 0
        simp only [capMat]
        rw [if_neg fun e => hc (by rw [e, Fin.rev_rev]), zero_mul, zero_mul]
    refine (Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm.trans
      (congrArg (_ * ·) (hin y))).trans ?_
    have h := congrFun (congrFun hslide (q₀, q)) PUnit.unit
    rw [RMat.comp_apply, RMat.smul_apply] at h
    simp only [mul_left_comm _ ((↑((eigenUnit n v)⁻¹) : R) ^ (k * (k - 1) / 2)), ← Finset.mul_sum]
    refine (congrArg (_ * ·) h).trans ?_
    have hexp : (k + 1) * (k + 1 - 1) / 2 = k + k * (k - 1) / 2 := by
      rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hexp, pow_add]
    simp only [colVec, G]
    ring

/-- The eigenvalues and the wall constants at a vertex cancel. -/
theorem eigenUnit_pow_mul_prod_wallConst :
    eigenUnit n v ^ (n * (n - 1) / 2) * ∏ i : Fin n, wallConst v i = 1 := by
  have he : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
  have h : eigenUnit n v = v⁻¹ ^ 2 * (-qParam n v)⁻¹ := by
    rw [eigenUnit, inv_neg, mul_neg]
  rw [prod_wallConst, h, mul_pow, ← pow_mul, he, inv_pow, inv_pow, mul_mul_mul_comm,
    inv_mul_cancel, inv_mul_cancel, one_mul]

/-- At the sign coefficients the products over the letters are the product over all letters. -/
theorem prod_mul_vertexIn (c : Fin n → R) (f : Fin n → Fin n) :
    (∏ i, c (f i)) * vertexIn v f = (∏ i, c i) * vertexIn v f := by
  by_cases hf : Function.Injective f
  · rw [(Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)).prod_comp c |>.symm]
    rfl
  · simp [vertexIn, vertexOut, QuantumGroup.FRT.signCoeff_of_not_injective _ hf]

/-- The weights of a vertex are kept by the pairings. -/
theorem eigenUnit_inv_pow_mul_vertexIn (f g : Fin n → Fin n)
    (hg : signCoeff (qParam n v) g = (signCoeff (qParam n v) f : R)) (c : Fin n → Fin n)
    (hc : Function.Bijective c) :
    (↑((eigenUnit n v)⁻¹) : R) ^ (n * (n - 1) / 2) *
      ((∏ i, (↑(wallConst v (c (f i)))⁻¹ : R)) * vertexIn v g) = vertexIn v f := by
  have hv : vertexIn v g = (vertexIn v f : R) := by simp [vertexIn, vertexOut, hg]
  have h := congrArg (fun u : Rˣ => (↑u⁻¹ : R)) (eigenUnit_pow_mul_prod_wallConst (R := R) (n := n) v)
  simp only [mul_inv, ← inv_pow, ← Finset.prod_inv_distrib, Units.val_mul, Units.coe_prod,
    Units.val_pow_eq_pow_val, inv_one, Units.val_one] at h
  rw [hv, prod_mul_vertexIn v (fun i => (↑(wallConst v (c i))⁻¹ : R)), ← mul_assoc,
    hc.prod_comp fun i => (↑(wallConst v i)⁻¹ : R), h, one_mul]

/-- **A vertex at a wall is flippable.** -/
theorem isFlippable_vertexInHom :
    IsFlippable (u := genPow x n) (w := .unit) (vertexInHom (R := R) (n := n) v x) := by
  let f' : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨(genPow x n).flip⟩ :=
    (∏ i : Fin n, (wallConst v i : R)) • (vertexOutHom v (!x) ≫ (flipPowIso v x n).inv)
  have hm : mat f' = flipRow v x n (vertexIn v) := by
    show (∏ i : Fin n, (wallConst v i : R)) •
      (rowVec v (!x) n (vertexOut v) ≫ mat (flipPowIso v x n).inv) = _
    rw [rowVec_comp_flipPowIso]
    rfl
  have hφ : IsEigenWord v (vertexIn v : (Fin n → Fin n) → R) := by
    intro i j hij w
    have h := isEigenWord_signCoeff (n := n) v i j hij w
    simp only [vertexIn, vertexOut]
    linear_combination ((∏ i : Fin n, (wallConst v i : R)) * ↑(vertexConst n v) *
      (-(qParam n v : R)) ^ (n * (n - 1) / 2)) * h
  refine ⟨f', GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_),
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_), hm.trans ?_⟩
  · show (vectorBraiding (R := R) n v).val .unit ◁ vertexInMat v x ≫ (λ_ (𝟙_ (RMat R))).hom =
      mat f' ▷ _ ≫ mat (pairLeft v (genPow x n))
    ext ⟨⟨⟩, q⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine (RMat.sum_unitObj _).trans ?_
    rw [hm, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one]
    exact ((sum_pairLeft_genPow v x n _ hφ q).trans (eigenUnit_inv_pow_mul_vertexIn v
      (powStates v x n q) _ (signCoeff_revWord v _) id Function.bijective_id)).symm
  · show (vectorBraiding (R := R) n v).val (genPow x n) ◁ mat f' ≫
        mat (pairRight v (genPow x n)) = vertexInMat v x ▷ _ ≫ (λ_ (𝟙_ (RMat R))).hom
    ext ⟨q, ⟨⟩⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine Eq.trans ?_ (RMat.sum_unitObj _).symm
    rw [hm, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one]
    refine (Finset.sum_congr rfl fun p _ => mul_comm _ _).trans ?_
    exact (sum_pairRight_genPow v x n _ hφ q).trans (eigenUnit_inv_pow_mul_vertexIn v
      (powStates v x n q) _ (signCoeff_revWord v _) Fin.rev Fin.rev_bijective)
  · refine RMat.hom_ext fun p q => ?_
    rfl

end VectorCat

end SLnSkein
