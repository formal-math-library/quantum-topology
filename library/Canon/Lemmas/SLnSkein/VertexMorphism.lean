/-
The vertices as morphisms of the category of strands coloured by the vector representation.
-/
import Canon.Lemmas.SLnSkein.VectorCategory
import Canon.Lemmas.SLnSkein.VertexChain

/-!
# The vertices as morphisms of the category of coloured strands

A source or a sink of `n` strands of one direction is a morphism between the unit and the word of
`n` equal colours: it is natural for the crossings and commutes with the twist.

## Main definitions

* `SLnSkein.genPow`: the word of `k` equal colours.
* `SLnSkein.powMat`: the matrix on `k` strands of an operator on words.
* `SLnSkein.VectorCat.vertexOutHom`, `SLnSkein.VectorCat.vertexInHom`: the vertices.

## Main results

* `SLnSkein.isNatural_powMat_adjWord`: the operators of words in the crossings are natural.
* `SLnSkein.isNatural_vertexOutMat`, `SLnSkein.isNatural_vertexInMat`: a strand slides across a
  vertex.
* `SLnSkein.vertexInMat_comp_vertexOutMat`: a sink joined to a source.
* `SLnSkein.vertexOut_cons`: the invariance of a vertex under rotation.
-/

open CategoryTheory MonoidalCategory
open HeckeAlgebraB.TensorRep (bas posL posR)
open QuantumGroup (inversions)
open QuantumGroup.FRT (signCoeff)

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The word of `k` copies of one colour. -/
@[reducible] def genPow (x : Bool) : ℕ → Word Bool
  | 0 => .unit
  | k + 1 => .tensor (.gen x) (genPow x k)

variable (v : Rˣ) (x : Bool)

/-- The states of `k` strands of one colour are the words of `k` letters, from top to bottom. -/
def powStates : ∀ k : ℕ, ((vectorBraiding n v).val (genPow x k)).ι ≃ (Fin k → Fin n)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun i => i.elim0 }
  | k + 1 => (Equiv.prodCongr (Equiv.refl _) (powStates k)).trans (Fin.consEquiv fun _ => Fin n)

/-- The states of one strand more. -/
theorem powStates_succ (k : ℕ) (p : ((vectorBraiding n v).val (genPow x (k + 1))).ι) :
    powStates v x (k + 1) p = Fin.cons p.1 (powStates v x k p.2) := rfl

/-- A sum over the states is a sum over words. -/
theorem sum_powStates {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin k → Fin n) → M) :
    ∑ j, F (powStates v x k j) = ∑ f, F f :=
  Equiv.sum_comp (powStates v x k) F

/-- The crossing of parallel strands weighs `rPos`. -/
theorem crossing_same_hom : (crossing v x x).hom = pairMat (n := n) (rPos v) := by
  simp [crossing, crossWeight]

/-- A strand that crosses `k` parallel strands from below. -/
theorem braidR_genPow_apply : ∀ (k : ℕ)
    (p : ((vectorBraiding n v).val (genPow x k) ⊗ strandObj R n).ι)
    (q : (strandObj R n ⊗ (vectorBraiding n v).val (genPow x k)).ι),
    ((vectorBraiding n v).braidR (genPow x k) x).hom p q =
      chainUp v k (powStates v x k p.1) p.2 q.1 (powStates v x k q.2)
  | 0, p, q => by
    simp only [genPow, GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom]
    rw [RMat.leftUnitor_comp_apply, RMat.rightUnitor_inv_apply]
    rfl
  | k + 1, p, q => by
    simp only [genPow, GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [RMat.associator_comp_apply, RMat.whiskerLeft_comp_apply, RMat.sum_tensorObj, chainUp]
    simp only [RMat.associator_inv_comp_apply, RMat.comp_associator_apply,
      RMat.whiskerRight_apply, braidR_genPow_apply k]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single q.2.2 (fun b _ hb => by simp [hb]) (by simp)]
    rw [powStates_succ, powStates_succ]
    simp [crossing_same_hom, pairMat]

/-- A strand that crosses `k` parallel strands from above. -/
theorem braidL_genPow_apply : ∀ (k : ℕ)
    (p : (strandObj R n ⊗ (vectorBraiding n v).val (genPow x k)).ι)
    (q : ((vectorBraiding n v).val (genPow x k) ⊗ strandObj R n).ι),
    ((vectorBraiding n v).braidL x (genPow x k)).hom p q =
      chainDown v k p.1 (powStates v x k p.2) (powStates v x k q.1) q.2
  | 0, p, q => by
    simp only [genPow, GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom]
    rw [RMat.rightUnitor_comp_apply, RMat.leftUnitor_inv_apply]
    rfl
  | k + 1, p, q => by
    simp only [genPow, GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [RMat.associator_inv_comp_apply, RMat.whiskerRight_comp_apply, RMat.sum_tensorObj,
      chainDown, Finset.sum_eq_single q.1.1 (fun b _ hb => Finset.sum_eq_zero fun c _ => by
        simp [RMat.associator_comp_apply, RMat.comp_associator_inv_apply,
          RMat.whiskerLeft_apply, hb]) (by simp)]
    simp only [RMat.associator_comp_apply, RMat.comp_associator_inv_apply,
      RMat.whiskerLeft_apply, if_true, braidL_genPow_apply k]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [powStates_succ, powStates_succ]
    simp [crossing_same_hom, pairMat]

/-- The matrix on `k` strands of one colour of an operator on words. -/
def powMat (k : ℕ) (P : Module.End R ((Fin k → Fin n) →₀ R)) :
    (vectorBraiding n v).val (genPow x k) ⟶ (vectorBraiding n v).val (genPow x k) :=
  fun p q => P (bas (powStates v x k q)) (powStates v x k p)

/-- The matrix of the identity operator. -/
theorem powMat_one (k : ℕ) : powMat v x k (1 : Module.End R ((Fin k → Fin n) →₀ R)) = 𝟙 _ := by
  classical
  refine RMat.hom_ext fun p q => ?_
  simp [powMat, RMat.id_apply, bas, Finsupp.single_apply, eq_comm]

/-- The matrix of a product is the composite of the matrices. -/
theorem powMat_mul (k : ℕ) (P Q : Module.End R ((Fin k → Fin n) →₀ R)) :
    powMat v x k (P * Q) = powMat v x k P ≫ powMat v x k Q := by
  classical
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply]
  have h : Q (bas (powStates v x k q)) = ∑ h, Q (bas (powStates v x k q)) h • bas h := by
    refine Finsupp.ext fun g => ?_
    simp [bas]
  simp only [powMat, Module.End.mul_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [← sum_powStates v x]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The crossing of the first two strands. -/
theorem powMat_posOp_zero (k : ℕ) :
    powMat v x (k + 2) (posOp v 0 1) = (α_ _ _ _).inv ≫
      (crossing v x x).hom ▷ (vectorBraiding n v).val (genPow x k) ≫ (α_ _ _ _).hom := by
  classical
  refine RMat.hom_ext fun p q => ?_
  rw [crossing_same_hom]
  obtain ⟨a, b, r⟩ := p
  obtain ⟨c, d, s⟩ := q
  rw [RMat.associator_inv_comp_apply, RMat.comp_associator_apply, RMat.whiskerRight_apply]
  have e : (Fin.cons a (Fin.cons b (powStates v x k r)) : Fin (k + 2) → Fin n) ∘
      Equiv.swap 0 1 = Fin.cons b (Fin.cons a (powStates v x k r)) := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by simp [Fin.ext_iff])]
      simp
  have hs : ∀ a b r, powStates v x (k + 2) (a, (b, r)) =
      Fin.cons a (Fin.cons b (powStates (n := n) v x k r)) := fun _ _ _ => rfl
  rw [powMat, hs, hs, posOp_apply, e]
  simp only [bas, Finsupp.single_apply, Fin.cons_zero,
    Fin.cons_one, Fin.cons_inj, EmbeddingLike.apply_eq_iff_eq, pairMat, rPos]
  split_ifs <;> grind

/-- A crossing below the first strand. -/
theorem powMat_posOp_succ (k : ℕ) (i j : Fin k) :
    powMat v x (k + 1) (posOp v i.succ j.succ) =
      strandObj R n ◁ powMat v x k (posOp v i j) := by
  classical
  refine RMat.hom_ext fun p q => ?_
  obtain ⟨a, r⟩ := p
  obtain ⟨c, s⟩ := q
  rw [RMat.whiskerLeft_apply]
  have e : (Fin.cons a (powStates v x k r) : Fin (k + 1) → Fin n) ∘ Equiv.swap i.succ j.succ =
      Fin.cons a (powStates v x k r ∘ Equiv.swap i j) := by
    funext p
    refine Fin.cases ?_ (fun p => ?_) p
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
        (Fin.succ_ne_zero j).symm]
      simp
    · simp only [Function.comp_apply, Fin.cons_succ]
      rw [(Fin.succ_injective k).swap_apply, Fin.cons_succ]
  have hs : ∀ a r, powStates v x (k + 1) (a, r) =
      Fin.cons a (powStates (n := n) v x k r) := fun _ _ => rfl
  rw [powMat, hs, hs, posOp_apply, e]
  simp only [powMat, posOp_apply, bas, Finsupp.single_apply, Fin.cons_succ,
    Fin.cons_inj, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : a = c
  · simp [h]
  · simp [h, Ne.symm h]

/-- A crossing of two neighbours is natural. -/
theorem isNatural_powMat_posOp : ∀ (k : ℕ) (i j : Fin k), j.val = i.val + 1 →
    (vectorBraiding n v).IsNatural (powMat v x k (posOp v i j))
  | 0, i, _, _ => i.elim0
  | 1, i, j, h => absurd h (by omega)
  | k + 2, i, j, h => by
    have hj : j ≠ 0 := fun e => by simp [e] at h
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · have hj0 : j = 0 := Fin.ext (by simpa using h)
      subst hj0
      rw [show (Fin.succ 0 : Fin (k + 2)) = 1 from rfl, powMat_posOp_zero]
      exact (GenBraiding.IsNatural.associator_inv (.gen x) (.gen x) (genPow x k)).comp
        (((isNatural_crossing_same v x).whiskerRight (genPow x k)).comp
          (GenBraiding.IsNatural.associator (.gen x) (.gen x) (genPow x k)))
    · rw [powMat_posOp_succ]
      exact (isNatural_powMat_posOp (k + 1) i j (by simpa using h)).whiskerLeft (.gen x)

/-- **The operators of words in the crossings are natural.** -/
theorem isNatural_powMat_adjWord (k : ℕ) : ∀ L : List (Fin (k - 1)),
    (vectorBraiding n v).IsNatural (powMat v x k (adjWord (qParam n v : R) L))
  | [] => by
    rw [adjWord_nil, powMat_one]
    exact GenBraiding.IsNatural.id _
  | i :: L => by
    have h : HeckeAlgebraB.TensorRep.op ((qParam n v : R) ^ 2) (qParam n v : R)
        (fun _ : Fin n => (qParam n v : R) ^ 2) (posL i) (posR i) =
        ((v ^ 2 * qParam n v : Rˣ) : R) • posOp v (posL i) (posR i) := by
      rw [posOp, smul_smul]
      simp only [← Units.val_mul]
      rw [show v ^ 2 * qParam n v * (v⁻¹ ^ 2 * (qParam n v)⁻¹) = 1 by
        rw [inv_pow, mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul], Units.val_one,
        one_smul]
    rw [adjWord_cons, h, powMat_mul]
    exact ((isNatural_powMat_posOp v x k (posL i) (posR i) rfl).smul (k := R) _).comp
      (isNatural_powMat_adjWord k L)

/-- The matrix of the product of two sign coefficients. -/
def signKernel : (vectorBraiding (R := R) n v).val (genPow x n) ⟶
    (vectorBraiding (R := R) n v).val (genPow x n) :=
  fun p q => signCoeff (qParam n v) (powStates v x n p) * signCoeff (qParam n v) (powStates v x n q)

/-- The kernel of the signed sum of the braids of all permutations is natural. -/
theorem isNatural_signKernel :
    (vectorBraiding (R := R) n v).IsNatural (signKernel v x) := by
  classical
  choose L hperm hlen using exists_adjPerm_eq (n := n)
  have key : ∀ s : Finset (Equiv.Perm (Fin n)), (vectorBraiding n v).IsNatural
      (powMat v x n (∑ σ ∈ s, ((-(↑(qParam n v)⁻¹ : R)) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length •
        adjWord (qParam n v : R) (L σ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : powMat v x n (0 : Module.End R ((Fin n → Fin n) →₀ R)) = 0 := rfl
      rw [Finset.sum_empty, h]
      exact GenBraiding.IsNatural.zero _ _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((isNatural_powMat_adjWord v x n (L a)).smul (k := R) _).add ih
  have heq : signKernel (R := R) (n := n) v x = powMat v x n (∑ σ ∈ Finset.univ,
      ((-(↑(qParam n v)⁻¹ : R)) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length •
        adjWord (qParam n v : R) (L σ)) :=
    RMat.hom_ext fun p q => (sum_smul_adjWord_apply (qParam n v) hperm hlen _ _).symm
  rw [heq]
  exact key Finset.univ

/-- The strand that keeps its letter is the only one to cross a vertex. -/
theorem sum_chainUp_id (a d : Fin n) :
    ∑ h, chainUp v n id a d h * signCoeff (qParam n v) h = if d = a then (1 : R) else 0 := by
  classical
  by_cases hd : d = a
  · subst hd
    simp only [chainUp_self, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      id, (prod_posSwap v d).1, QuantumGroup.FRT.signCoeff_id, one_mul]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_contra hne
    have hinj : Function.Injective h := by
      by_contra hh
      exact hne (by rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hh, mul_zero])
    have h1 := (of_chainUp_ne_zero v n id a d h (left_ne_zero_of_mul hne)).2
    have h2 : ∑ i, (h i).val = ∑ i : Fin n, i.val :=
      (Equiv.ofBijective h (Finite.injective_iff_bijective.1 hinj)).sum_comp fun i => i.val
    simp only [id] at h1
    exact hd (Fin.ext (by omega))

/-- The strand that keeps its letter is the only one to cross a vertex, moving down. -/
theorem sum_chainDown_id (a d : Fin n) :
    ∑ h, chainDown v n a id h d * signCoeff (qParam n v) h = if d = a then (1 : R) else 0 := by
  classical
  by_cases hd : d = a
  · subst hd
    simp only [chainDown_self, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      id, (prod_posSwap v d).2, QuantumGroup.FRT.signCoeff_id, one_mul]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_contra hne
    have hinj : Function.Injective h := by
      by_contra hh
      exact hne (by rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hh, mul_zero])
    have h1 := (of_chainDown_ne_zero v n a id h d (left_ne_zero_of_mul hne)).2
    have h2 : ∑ i, (h i).val = ∑ i : Fin n, i.val :=
      (Equiv.ofBijective h (Finite.injective_iff_bijective.1 hinj)).sum_comp fun i => i.val
    simp only [id] at h1
    exact hd (Fin.ext (by omega))

/-- The sign coefficients commute with a strand that crosses from below. -/
theorem signCoeff_chainUp (f g : Fin n → Fin n) (a d : Fin n) :
    (signCoeff (qParam n v) f : R) * (∑ e, signCoeff (qParam n v) e * chainUp v n e a d g) =
      (∑ h, chainUp v n f a d h * signCoeff (qParam n v) h) * signCoeff (qParam n v) g := by
  have h := congrFun (congrFun ((isNatural_signKernel (n := n) v false).right false)
    ((powStates v false n).symm f, a)) (d, (powStates v false n).symm g)
  rw [RMat.whiskerRight_comp_apply, RMat.comp_whiskerLeft_apply] at h
  simp only [braidR_genPow_apply, signKernel, Equiv.apply_symm_apply] at h
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_powStates v false, ← sum_powStates v false]
  exact (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm).trans
    (h.trans (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm))

/-- The sign coefficients commute with a strand that crosses from above. -/
theorem signCoeff_chainDown (f g : Fin n → Fin n) (a d : Fin n) :
    (signCoeff (qParam n v) f : R) * (∑ e, signCoeff (qParam n v) e * chainDown v n a e g d) =
      (∑ h, chainDown v n a f h d * signCoeff (qParam n v) h) * signCoeff (qParam n v) g := by
  have h := congrFun (congrFun ((isNatural_signKernel (n := n) v false).left false)
    (a, (powStates v false n).symm f)) ((powStates v false n).symm g, d)
  rw [RMat.whiskerLeft_comp_apply, RMat.comp_whiskerRight_apply] at h
  simp only [braidL_genPow_apply, signKernel, Equiv.apply_symm_apply] at h
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_powStates v false, ← sum_powStates v false]
  exact (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm).trans
    (h.trans (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm))

/-- A strand slides from below across the sign vector. -/
theorem sum_signCoeff_chainUp (g : Fin n → Fin n) (a d : Fin n) :
    ∑ e, signCoeff (qParam n v) e * chainUp v n e a d g =
      if d = a then (signCoeff (qParam n v) g : R) else 0 := by
  have h := signCoeff_chainUp v id g a d
  rw [QuantumGroup.FRT.signCoeff_id, one_mul, sum_chainUp_id, ite_mul, one_mul, zero_mul] at h
  exact h

/-- A strand slides from above across the sign vector. -/
theorem sum_signCoeff_chainDown (g : Fin n → Fin n) (a d : Fin n) :
    ∑ e, signCoeff (qParam n v) e * chainDown v n a e g d =
      if d = a then (signCoeff (qParam n v) g : R) else 0 := by
  have h := signCoeff_chainDown v id g a d
  rw [QuantumGroup.FRT.signCoeff_id, one_mul, sum_chainDown_id, ite_mul, one_mul, zero_mul] at h
  exact h

/-- A strand slides from below across the sign functional. -/
theorem sum_chainUp_signCoeff (f : Fin n → Fin n) (a d : Fin n) :
    ∑ h, chainUp v n f a d h * signCoeff (qParam n v) h =
      if d = a then (signCoeff (qParam n v) f : R) else 0 := by
  have h := signCoeff_chainUp v f id a d
  rw [sum_signCoeff_chainUp, QuantumGroup.FRT.signCoeff_id, mul_one, mul_ite, mul_one,
    mul_zero] at h
  exact h.symm

/-- A strand slides from above across the sign functional. -/
theorem sum_chainDown_signCoeff (f : Fin n → Fin n) (a d : Fin n) :
    ∑ h, chainDown v n a f h d * signCoeff (qParam n v) h =
      if d = a then (signCoeff (qParam n v) f : R) else 0 := by
  have h := signCoeff_chainDown v f id a d
  rw [sum_signCoeff_chainDown, QuantumGroup.FRT.signCoeff_id, mul_one, mul_ite, mul_one,
    mul_zero] at h
  exact h.symm

/-- A source of strands with their ends on the right. -/
def vertexOutMat : 𝟙_ (RMat R) ⟶ (vectorBraiding n v).val (genPow x n) :=
  fun _ q => vertexOut v (powStates v x n q)

/-- A sink of strands with their ends on the left. -/
def vertexInMat : (vectorBraiding n v).val (genPow x n) ⟶ 𝟙_ (RMat R) :=
  fun p _ => vertexIn v (powStates v x n p)

/-- **A strand slides across a vertex with its ends on the right.** -/
theorem isNatural_vertexOutMat :
    (vectorBraiding (R := R) n v).IsNatural (u := .unit) (w := genPow x n)
      (vertexOutMat v x) := by
  have hs : (∀ (g : Fin n → Fin n) a d, ∑ e, vertexOut v e * chainUp v n e a d g =
      if d = a then (vertexOut v g : R) else 0) ∧
      (∀ (g : Fin n → Fin n) a d, ∑ e, vertexOut v e * chainDown v n a e g d =
      if d = a then (vertexOut v g : R) else 0) := by
    constructor <;> intro g a d
    · simp only [vertexOut, mul_assoc, ← Finset.mul_sum, sum_signCoeff_chainUp, mul_ite, mul_zero]
    · simp only [vertexOut, mul_assoc, ← Finset.mul_sum, sum_signCoeff_chainDown, mul_ite,
        mul_zero]
  have hR : vertexOutMat (n := n) v x ▷ strandObj R n ≫
      ((vectorBraiding n v).braidR (genPow x n) x).hom =
        ((vectorBraiding n v).braidR .unit x).hom ≫ strandObj R n ◁ vertexOutMat v x := by
    ext ⟨⟨⟩, a⟩ ⟨d, g⟩
    simp only [GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [RMat.whiskerRight_comp_apply, RMat.leftUnitor_comp_apply, RMat.rightUnitor_inv,
      RMat.perm_comp_apply, RMat.whiskerLeft_apply]
    simp only [braidR_genPow_apply, vertexOutMat]
    rw [sum_powStates v x (fun e => vertexOut v e * chainUp v n e a d (powStates v x n g)),
      hs.1]
    exact if_congr eq_comm rfl rfl
  have hL : strandObj R n ◁ vertexOutMat (n := n) v x ≫
      ((vectorBraiding n v).braidL x (genPow x n)).hom =
        ((vectorBraiding n v).braidL x .unit).hom ≫ vertexOutMat v x ▷ strandObj R n := by
    ext ⟨a, ⟨⟩⟩ ⟨g, d⟩
    simp only [GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [RMat.whiskerLeft_comp_apply, RMat.rightUnitor_comp_apply, RMat.leftUnitor_inv,
      RMat.perm_comp_apply, RMat.whiskerRight_apply]
    simp only [braidL_genPow_apply, vertexOutMat]
    rw [sum_powStates v x (fun e => vertexOut v e * chainDown v n a e (powStates v x n g) d),
      hs.2]
    exact if_congr eq_comm rfl rfl
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact hR
    · exact GenBraiding.slide_right_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) (isNatural_cupMat v x) (cupMat_capMat v) hR
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact hL
    · have hη := isNatural_cupMat v (!x) (n := n)
      rw [Bool.not_not] at hη
      exact GenBraiding.slide_left_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) hη (capMat_cupMat v) hL

/-- **A strand slides across a vertex with its ends on the left.** -/
theorem isNatural_vertexInMat :
    (vectorBraiding (R := R) n v).IsNatural (u := genPow x n) (w := .unit)
      (vertexInMat v x) := by
  have hs : (∀ (f : Fin n → Fin n) a d, ∑ h, chainUp v n f a d h * vertexIn v h =
      if d = a then (vertexIn v f : R) else 0) ∧
      (∀ (f : Fin n → Fin n) a d, ∑ h, chainDown v n a f h d * vertexIn v h =
      if d = a then (vertexIn v f : R) else 0) := by
    constructor <;> intro f a d
    · simp only [vertexIn, vertexOut, ← mul_assoc (∏ i : Fin n, (wallConst v i : R)),
        mul_left_comm (chainUp v n f a d _), ← Finset.mul_sum, sum_chainUp_signCoeff, mul_ite,
        mul_zero]
    · simp only [vertexIn, vertexOut, ← mul_assoc (∏ i : Fin n, (wallConst v i : R)),
        mul_left_comm (chainDown v n a f _ d), ← Finset.mul_sum, sum_chainDown_signCoeff, mul_ite,
        mul_zero]
  have hR : vertexInMat (n := n) v x ▷ strandObj R n ≫
      ((vectorBraiding n v).braidR .unit x).hom =
        ((vectorBraiding n v).braidR (genPow x n) x).hom ≫ strandObj R n ◁ vertexInMat v x := by
    ext ⟨f, a⟩ ⟨d, ⟨⟩⟩
    simp only [GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom]
    rw [RMat.whiskerRight_comp_apply, RMat.comp_whiskerLeft_apply, RMat.sum_unitObj,
      RMat.leftUnitor_comp_apply, RMat.rightUnitor_inv_apply]
    simp only [braidR_genPow_apply, vertexInMat]
    rw [sum_powStates v x (fun h => chainUp v n (powStates v x n f) a d h * vertexIn v h), hs.1]
    simp [eq_comm]
  have hL : strandObj R n ◁ vertexInMat (n := n) v x ≫
      ((vectorBraiding n v).braidL x .unit).hom =
        ((vectorBraiding n v).braidL x (genPow x n)).hom ≫ vertexInMat v x ▷ strandObj R n := by
    ext ⟨a, f⟩ ⟨⟨⟩, d⟩
    simp only [GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom]
    rw [RMat.whiskerLeft_comp_apply, RMat.comp_whiskerRight_apply, RMat.sum_unitObj,
      RMat.rightUnitor_comp_apply, RMat.leftUnitor_inv_apply]
    simp only [braidL_genPow_apply, vertexInMat]
    rw [sum_powStates v x (fun h => chainDown v n a (powStates v x n f) h d * vertexIn v h), hs.2]
    simp [eq_comm]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact hR
    · exact GenBraiding.slide_right_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) (isNatural_cupMat v x) (cupMat_capMat v) hR
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact hL
    · have hη := isNatural_cupMat v (!x) (n := n)
      rw [Bool.not_not] at hη
      exact GenBraiding.slide_left_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) hη (capMat_cupMat v) hL

/-- The weight of moving down is the transposed weight of moving up. -/
theorem chainUp_eq_chainDown : ∀ (k : ℕ) (f : Fin k → Fin n) (a d : Fin n) (g : Fin k → Fin n),
    chainUp v k f a d g = chainDown v k d g f a
  | 0, f, a, d, g => if_congr eq_comm rfl rfl
  | k + 1, f, a, d, g => by
    simp only [chainUp, chainDown]
    exact Finset.sum_congr rfl fun c _ => by
      rw [chainUp_eq_chainDown k, rPos_comm, mul_comm]

/-- The scalar by which the twist acts on an eigen vector of `k` letters. -/
def twistScalar (k : ℕ) : R :=
  (curlConst n v : R) ^ k * (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ (k * (k - 1))

/-- The scalar of one letter more. -/
theorem twistScalar_succ (k : ℕ) : (twistScalar (n := n) v (k + 1) : R) =
    (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k * ((-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k *
      ((curlConst n v : R) * twistScalar (n := n) v k)) := by
  have e : (k + 1) * (k + 1 - 1) = k + k + k * (k - 1) := by
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [twistScalar, twistScalar, e, pow_succ, pow_add, pow_add]
  ring

/-- The scalar of the twist of a vertex is `1`. -/
theorem twistScalar_self : (twistScalar (n := n) v n : R) = 1 := by
  have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have h : (curlConst n v) ^ n * (-(v⁻¹ ^ 2 * (qParam n v)⁻¹)) ^ (n * (n - 1)) = 1 := by
    have e1 : ((-1 : Rˣ) ^ (n - 1)) ^ n = 1 := by
      rw [← pow_mul, mul_comm]; exact hev.neg_one_pow
    rw [hev.neg_pow, curlConst, mul_pow, e1, one_mul, qParam, inv_pow, ← mul_inv, ← pow_add,
      inv_pow, ← pow_mul, ← zpow_natCast (v ^ (2 * ((n : ℤ) ^ 2 - 1))) n, ← zpow_mul,
      ← zpow_natCast v ((2 + 2 * n) * (n * (n - 1))), ← zpow_neg, ← zpow_add]
    rcases n with _ | m
    · simp
    · convert zpow_zero v using 2
      push_cast
      ring
  simpa [twistScalar] using congrArg (fun u : Rˣ => (u : R)) h

/-- A function on words as a row. -/
def rowVec (k : ℕ) (φ : (Fin k → Fin n) → R) :
    𝟙_ (RMat R) ⟶ (vectorBraiding n v).val (genPow x k) :=
  fun _ q => φ (powStates v x k q)

/-- A function on words as a column. -/
def colVec (k : ℕ) (φ : (Fin k → Fin n) → R) :
    (vectorBraiding n v).val (genPow x k) ⟶ 𝟙_ (RMat R) :=
  fun p _ => φ (powStates v x k p)

/-- A function on words as a row, the last strand apart. -/
def rowVecSnoc (k : ℕ) (φ : (Fin (k + 1) → Fin n) → R) :
    𝟙_ (RMat R) ⟶ (vectorBraiding n v).val (genPow x k) ⊗ strandObj R n :=
  fun _ q => φ (Fin.snoc (powStates v x k q.1) q.2)

/-- A function on words as a column, the last strand apart. -/
def colVecSnoc (k : ℕ) (φ : (Fin (k + 1) → Fin n) → R) :
    (vectorBraiding n v).val (genPow x k) ⊗ strandObj R n ⟶ 𝟙_ (RMat R) :=
  fun p _ => φ (Fin.snoc (powStates v x k p.1) p.2)

/-- The twist multiplies an eigen vector by its scalar. -/
theorem sum_mul_twist : ∀ (k : ℕ) (φ : (Fin k → Fin n) → R), IsEigenWord v φ →
    rowVec v x k φ ≫ ((vectorBraiding n v).twist (genPow x k)).hom =
      twistScalar (n := n) v k • rowVec v x k φ ∧
    ((vectorBraiding n v).twist (genPow x k)).hom ≫ colVec v x k φ =
      twistScalar (n := n) v k • colVec v x k φ
  | 0, φ, _ => by
    simp only [twistScalar, pow_zero, mul_one, one_smul, Nat.zero_mul]
    exact ⟨Category.comp_id _, Category.id_comp _⟩
  | k + 1, φ, hφ => by
    have e : ((vectorBraiding n v).twist (genPow x (k + 1))).hom =
        ((vectorBraiding n v).braidL x (genPow x k)).hom ≫
          ((vectorBraiding n v).braidR (genPow x k) x).hom ≫
            ((curlConst n v : R) •
              (strandObj R n ◁ ((vectorBraiding n v).twist (genPow x k)).hom)) := by
      simp only [genPow, GenBraiding.twist, Iso.trans_hom, tensorIso_hom,
        GenBraiding.braid_gen_left, GenBraiding.braid_gen, scalarIso]
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Category.id_comp]
    constructor
    · have h1 : rowVec v x (k + 1) φ ≫ ((vectorBraiding n v).braidL x (genPow x k)).hom =
          (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k • rowVecSnoc v x k φ := by
        refine RMat.hom_ext fun p q => ?_
        rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
        simp only [braidL_genPow_apply, rowVec, rowVecSnoc]
        rw [← hφ.sum_chainDown (powStates v x k q.1) q.2]
        exact Finset.sum_congr rfl fun a _ => sum_powStates v x
          (fun f => φ (Fin.cons a f) * chainDown v k a f (powStates v x k q.1) q.2)
      have h2 : rowVecSnoc v x k φ ≫ ((vectorBraiding n v).braidR (genPow x k) x).hom =
          (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k • rowVec v x (k + 1) φ := by
        refine RMat.hom_ext fun p q => ?_
        rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
        simp only [braidR_genPow_apply, rowVec, rowVecSnoc]
        rw [powStates_succ, ← hφ.sum_chainUp q.1 (powStates v x k q.2)]
        exact sum_powStates v x
          (fun f => ∑ a, φ (Fin.snoc f a) * chainUp v k f a q.1 (powStates v x k q.2))
      have h3 : rowVec v x (k + 1) φ ≫
          strandObj R n ◁ ((vectorBraiding n v).twist (genPow x k)).hom =
          twistScalar (n := n) v k • rowVec v x (k + 1) φ := by
        refine RMat.hom_ext fun p q => ?_
        have ih := congrFun (congrFun (sum_mul_twist k _ (hφ.cons q.1)).1 PUnit.unit) q.2
        rw [RMat.comp_apply] at ih
        rw [RMat.comp_whiskerLeft_apply, RMat.smul_apply]
        exact ih
      rw [e, ← Category.assoc, h1, Linear.smul_comp, ← Category.assoc, h2, Linear.smul_comp,
        Linear.comp_smul, h3, smul_smul, smul_smul, smul_smul, twistScalar_succ]
      congr 1
      ring
    · have h1 : ((vectorBraiding n v).braidL x (genPow x k)).hom ≫ colVecSnoc v x k φ =
          (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k • colVec v x (k + 1) φ := by
        refine RMat.hom_ext fun p q => ?_
        rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
        simp only [braidL_genPow_apply, colVec, colVecSnoc]
        rw [powStates_succ, ← hφ.sum_chainUp p.1 (powStates v x k p.2)]
        simp only [chainUp_eq_chainDown, mul_comm (φ _)]
        exact sum_powStates v x
          (fun g => ∑ a, chainDown v k p.1 (powStates v x k p.2) g a * φ (Fin.snoc g a))
      have h2 : ((vectorBraiding n v).braidR (genPow x k) x).hom ≫ colVec v x (k + 1) φ =
          (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k • colVecSnoc v x k φ := by
        refine RMat.hom_ext fun p q => ?_
        rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
        simp only [braidR_genPow_apply, colVec, colVecSnoc]
        rw [← hφ.sum_chainDown (powStates v x k p.1) p.2]
        simp only [chainUp_eq_chainDown, mul_comm (φ _)]
        exact Finset.sum_congr rfl fun d _ => sum_powStates v x
          (fun g => chainDown v k d g (powStates v x k p.1) p.2 * φ (Fin.cons d g))
      have h3 : strandObj R n ◁ ((vectorBraiding n v).twist (genPow x k)).hom ≫
          colVec v x (k + 1) φ = twistScalar (n := n) v k • colVec v x (k + 1) φ := by
        refine RMat.hom_ext fun p q => ?_
        have ih := congrFun (congrFun (sum_mul_twist k _ (hφ.cons p.1)).2 p.2) PUnit.unit
        rw [RMat.comp_apply] at ih
        rw [RMat.whiskerLeft_comp_apply, RMat.smul_apply]
        exact ih
      rw [e, Category.assoc, Category.assoc, Linear.smul_comp, h3, smul_smul, Linear.comp_smul, h2,
        smul_smul, Linear.comp_smul, h1, smul_smul, twistScalar_succ]
      congr 1
      ring

/-- A vertex with its ends on the right commutes with the twist. -/
theorem vertexOutMat_twist :
    vertexOutMat v x ≫ ((vectorBraiding (R := R) n v).twist (genPow x n)).hom =
      vertexOutMat v x := by
  have hφ : IsEigenWord v (vertexOut v : (Fin n → Fin n) → R) := by
    intro i j hij w
    have h := isEigenWord_signCoeff (n := n) v i j hij w
    simp only [vertexOut]
    linear_combination (↑(vertexConst n v) * (-(qParam n v : R)) ^ (n * (n - 1) / 2)) * h
  have h := (sum_mul_twist v x n _ hφ).1
  rw [twistScalar_self, one_smul] at h
  exact h

/-- A vertex with its ends on the left commutes with the twist. -/
theorem twist_vertexInMat :
    ((vectorBraiding (R := R) n v).twist (genPow x n)).hom ≫ vertexInMat v x =
      vertexInMat v x := by
  have hφ : IsEigenWord v (vertexIn v : (Fin n → Fin n) → R) := by
    intro i j hij w
    have h := isEigenWord_signCoeff (n := n) v i j hij w
    simp only [vertexIn, vertexOut]
    linear_combination ((∏ i : Fin n, (wallConst v i : R)) * ↑(vertexConst n v) *
      (-(qParam n v : R)) ^ (n * (n - 1) / 2)) * h
  have h := (sum_mul_twist v x n _ hφ).2
  rw [twistScalar_self, one_smul] at h
  exact h

/-- **A sink joined to a source** is the signed sum of the braids of the permutations. -/
theorem vertexInMat_comp_vertexOutMat {L : Equiv.Perm (Fin n) → List (Fin (n - 1))}
    (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions σ) :
    vertexInMat v x ≫ vertexOutMat v x = powMat v x n
      ((-(qParam n v : R)) ^ (n * (n - 1) / 2) •
        ∑ σ : Equiv.Perm (Fin n), ((-(↑(v ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ inversions σ *
          (↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length) •
            adjWord (qParam n v : R) (L σ)) := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply, RMat.sum_unitObj]
  simp only [vertexInMat, vertexOutMat, powMat, LinearMap.smul_apply, LinearMap.sum_apply,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  have h := vertexOut_mul_vertexIn v hperm hlen (powStates v x n p) (powStates v x n q)
  have hsymm : vertexIn v (powStates v x n p) * vertexOut v (powStates v x n q) =
      vertexOut v (powStates v x n p) * (vertexIn v (powStates v x n q) : R) := by
    simp only [vertexIn]
    ring
  rw [hsymm, h]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => by ring)

/-- **The invariance of a vertex under rotation**: the last strand bent around to the front takes
the weight of a turn. -/
theorem vertexOut_cons {m : ℕ} (v : Rˣ) (d : Fin (m + 1)) (g : Fin m → Fin (m + 1)) :
    vertexOut v (Fin.cons d g : Fin (m + 1) → Fin (m + 1)) =
      (loopWeight v d : R) * vertexOut v (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) := by
  simp only [vertexOut, signCoeff_cons_eq]
  ring

namespace VectorCat

/-- A source of strands as a morphism. -/
def vertexOutHom : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨genPow x n⟩ :=
  ⟨⟨vertexOutMat v x, isNatural_vertexOutMat v x⟩,
    GenBraiding.NatObj.hom_ext ((Category.id_comp _).trans (vertexOutMat_twist v x).symm)⟩

/-- A sink of strands as a morphism. -/
def vertexInHom : (⟨genPow x n⟩ : VectorCat R n v) ⟶ ⟨.unit⟩ :=
  ⟨⟨vertexInMat v x, isNatural_vertexInMat v x⟩,
    GenBraiding.NatObj.hom_ext ((twist_vertexInMat v x).trans (Category.comp_id _).symm)⟩

end VectorCat

end SLnSkein
