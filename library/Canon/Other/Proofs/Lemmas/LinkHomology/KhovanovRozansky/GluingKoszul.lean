import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Gluing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Koszul
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Gluing Koszul factorizations

The vectors of two glued Koszul factorizations are assembled into those of the rows of both, one
set after the other, in the internal variables of the gluing and of the two factors: the product
of two vectors goes to their product coordinate by coordinate, bases to bases and the glued
differential to the Koszul differential of all rows.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace Gluing

section JoinSets

variable {m₁ m₂ : ℕ}

/-- The members among the first rows of a set of rows. -/
def leftPart (T : Finset (Fin (m₁ + m₂))) : Finset (Fin m₁) :=
  Finset.univ.filter fun i => Fin.castAdd m₂ i ∈ T

/-- The members among the last rows of a set of rows. -/
def rightPart (T : Finset (Fin (m₁ + m₂))) : Finset (Fin m₂) :=
  Finset.univ.filter fun i => Fin.natAdd m₁ i ∈ T

lemma mem_leftPart {T : Finset (Fin (m₁ + m₂))} {i : Fin m₁} :
    i ∈ leftPart T ↔ Fin.castAdd m₂ i ∈ T := by
  simp [leftPart]

lemma mem_rightPart {T : Finset (Fin (m₁ + m₂))} {i : Fin m₂} :
    i ∈ rightPart T ↔ Fin.natAdd m₁ i ∈ T := by
  simp [rightPart]

/-- A set of the first rows and a set of the last rows as one set of rows, and back. -/
def joinSets : Finset (Fin m₁) × Finset (Fin m₂) ≃ Finset (Fin (m₁ + m₂)) where
  toFun S := (S.1.disjSum S.2).map finSumFinEquiv.toEmbedding
  invFun T := (leftPart T, rightPart T)
  left_inv S := by
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_) <;>
      simp [leftPart, rightPart, Finset.mem_map_equiv]
  right_inv T := by
    ext r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;>
      simp [leftPart, rightPart, Finset.mem_map_equiv]

lemma leftPart_joinSets (S : Finset (Fin m₁) × Finset (Fin m₂)) : leftPart (joinSets S) = S.1 :=
  congrArg Prod.fst (joinSets.left_inv S)

lemma rightPart_joinSets (S : Finset (Fin m₁) × Finset (Fin m₂)) : rightPart (joinSets S) = S.2 :=
  congrArg Prod.snd (joinSets.left_inv S)

lemma card_joinSets (S : Finset (Fin m₁) × Finset (Fin m₂)) :
    (joinSets S).card = S.1.card + S.2.card := by
  simp [joinSets]

lemma sum_joinSets (S : Finset (Fin m₁) × Finset (Fin m₂)) (u : Fin m₁ → ℤ) (v : Fin m₂ → ℤ) :
    ∑ r ∈ joinSets S, Fin.append u v r = ∑ i ∈ S.1, u i + ∑ i ∈ S.2, v i := by
  simp [joinSets, Finset.sum_map, Finset.sum_disjSum]

lemma card_filter_castAdd_lt (T : Finset (Fin (m₁ + m₂))) (i : Fin m₁) :
    (T.filter fun r => Fin.castAdd m₂ i < r).card =
      ((leftPart T).filter fun r => i < r).card + (rightPart T).card := by
  have h : T.filter (fun r => Fin.castAdd m₂ i < r) =
      joinSets ((leftPart T).filter fun r => i < r, rightPart T) := by
    ext r
    refine Fin.addCases (fun j => ?_) (fun j => ?_) r <;>
      simp [joinSets, leftPart, rightPart, Finset.mem_map_equiv, ← Fin.val_fin_lt]
    intro _
    omega
  rw [h, card_joinSets]

lemma card_filter_natAdd_lt (T : Finset (Fin (m₁ + m₂))) (i : Fin m₂) :
    (T.filter fun r => Fin.natAdd m₁ i < r).card =
      ((rightPart T).filter fun r => i < r).card := by
  have h : T.filter (fun r => Fin.natAdd m₁ i < r) =
      joinSets (∅, (rightPart T).filter fun r => i < r) := by
    ext r
    refine Fin.addCases (fun j => ?_) (fun j => ?_) r <;>
      simp [joinSets, rightPart, Finset.mem_map_equiv, ← Fin.val_fin_lt]
    intro _
    omega
  rw [h, card_joinSets, Finset.card_empty, Nat.zero_add]

lemma leftPart_symmDiff_castAdd (T : Finset (Fin (m₁ + m₂))) (i : Fin m₁) :
    leftPart (symmDiff T {Fin.castAdd m₂ i}) = symmDiff (leftPart T) {i} := by
  ext j
  simp [leftPart, Finset.mem_symmDiff]

lemma rightPart_symmDiff_castAdd (T : Finset (Fin (m₁ + m₂))) (i : Fin m₁) :
    rightPart (symmDiff T {Fin.castAdd m₂ i}) = rightPart T := by
  ext j
  have : Fin.natAdd m₁ j ≠ Fin.castAdd m₂ i := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [rightPart, Finset.mem_symmDiff, this]

lemma leftPart_symmDiff_natAdd (T : Finset (Fin (m₁ + m₂))) (i : Fin m₂) :
    leftPart (symmDiff T {Fin.natAdd m₁ i}) = leftPart T := by
  ext j
  have : Fin.castAdd m₂ j ≠ Fin.natAdd m₁ i := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [leftPart, Finset.mem_symmDiff, this]

lemma rightPart_symmDiff_natAdd (T : Finset (Fin (m₁ + m₂))) (i : Fin m₂) :
    rightPart (symmDiff T {Fin.natAdd m₁ i}) = symmDiff (rightPart T) {i} := by
  ext j
  simp [rightPart, Finset.mem_symmDiff]

end JoinSets

variable {n : ℕ} {σ₁ σ₂ ι ι₁ ι₂ σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {m₁ m₂ : ℕ}

/-- The ring of the glued rows: the polynomials in all three kinds of internal variables. -/
abbrev GluedRing (ι ι₁ ι₂ σ : Type) : Type := MvPolynomial (ι ⊕ ι₁ ⊕ ι₂) (MvPolynomial σ ℚ)

/-- The variables of the gluing among all internal variables. -/
def inclusion : MvPolynomial ι (MvPolynomial σ ℚ) →+* GluedRing ι ι₁ ι₂ σ :=
  (rename Sum.inl).toRingHom

/-- The ring of the first factor mapped into that of the glued rows. -/
def extendLeft : MvPolynomial ι₁ (MvPolynomial σ₁ ℚ) →+* GluedRing ι ι₁ ι₂ σ :=
  eval₂Hom (subst fun i => inclusion (Φ.left i)) fun i => X (.inr (.inl i))

/-- The ring of the second factor mapped into that of the glued rows. -/
def extendRight : MvPolynomial ι₂ (MvPolynomial σ₂ ℚ) →+* GluedRing ι ι₁ ι₂ σ :=
  eval₂Hom (subst fun i => inclusion (Φ.right i)) fun i => X (.inr (.inr i))

lemma inclusion_subst_left (p : MvPolynomial σ₁ ℚ) :
    inclusion (ι₁ := ι₁) (ι₂ := ι₂) (subst Φ.left p) =
      subst (fun i => inclusion (ι₁ := ι₁) (ι₂ := ι₂) (Φ.left i)) p := by
  have h : (inclusion (ι₁ := ι₁) (ι₂ := ι₂)).comp (subst Φ.left) =
      subst fun i => inclusion (ι₁ := ι₁) (ι₂ := ι₂) (Φ.left i) :=
    MvPolynomial.ringHom_ext (fun q => by simp [inclusion, subst])
      (fun i => by simp [inclusion, subst])
  exact RingHom.congr_fun h p

lemma extendLeft_C (p : MvPolynomial σ₁ ℚ) :
    extendLeft (ι₁ := ι₁) (ι₂ := ι₂) Φ (C p) = inclusion (subst Φ.left p) := by
  rw [inclusion_subst_left]
  exact eval₂_C _ _ _

lemma inclusion_subst_right (p : MvPolynomial σ₂ ℚ) :
    inclusion (ι₁ := ι₁) (ι₂ := ι₂) (subst Φ.right p) =
      subst (fun i => inclusion (ι₁ := ι₁) (ι₂ := ι₂) (Φ.right i)) p := by
  have h : (inclusion (ι₁ := ι₁) (ι₂ := ι₂)).comp (subst Φ.right) =
      subst fun i => inclusion (ι₁ := ι₁) (ι₂ := ι₂) (Φ.right i) :=
    MvPolynomial.ringHom_ext (fun q => by simp [inclusion, subst])
      (fun i => by simp [inclusion, subst])
  exact RingHom.congr_fun h p

lemma extendRight_C (p : MvPolynomial σ₂ ℚ) :
    extendRight (ι₁ := ι₁) (ι₂ := ι₂) Φ (C p) = inclusion (subst Φ.right p) := by
  rw [inclusion_subst_right]
  exact eval₂_C _ _ _

/-- The product of two vectors of Koszul factorizations, coordinate by coordinate. -/
def productVec (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    Finset (Fin (m₁ + m₂)) → GluedRing ι ι₁ ι₂ σ :=
  fun T => extendLeft Φ (v₁ (leftPart T)) * extendRight Φ (v₂ (rightPart T))

variable {a₁ b₁ : Fin m₁ → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ)}
  {a₂ b₂ : Fin m₂ → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s₁ : Fin m₁ → ℤ} {s₂ : Fin m₂ → ℤ}
  {o₁ o₂ : ℤ}

/-- The glued differential on a product of vectors. -/
lemma koszulDifferential_productVec (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    koszulDifferential (Fin.append (fun i => extendLeft Φ (a₁ i)) fun i => extendRight Φ (a₂ i))
        (Fin.append (fun i => extendLeft Φ (b₁ i)) fun i => extendRight Φ (b₂ i))
        (productVec Φ v₁ v₂) =
      productVec Φ (koszulDifferential a₁ b₁ v₁) (fun S => (-1) ^ S.card * v₂ S) +
        productVec Φ v₁ (koszulDifferential a₂ b₂ v₂) := by
  funext T
  simp only [koszulDifferential_eq_sum, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_apply,
    Pi.add_apply,
    productVec, Fin.sum_univ_add, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (fun u v : GluedRing ι ι₁ ι₂ σ => u + v) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign, card_filter_castAdd_lt,
      leftPart_symmDiff_castAdd, rightPart_symmDiff_castAdd, productVec, Fin.append_left,
      map_mul, map_pow, map_neg, map_one, mem_leftPart, pow_add]
    split_ifs <;> ring
  · simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign, card_filter_natAdd_lt,
      leftPart_symmDiff_natAdd, rightPart_symmDiff_natAdd, productVec, Fin.append_right,
      map_mul, map_pow, map_neg, map_one, mem_rightPart]
    split_ifs <;> ring

variable (hw₁ : ∑ i, a₁ i * b₁ i = C w₁) (ha₁ : ∀ i, HasTotalDegree (a₁ i) (n + 1 - s₁ i))
  (hb₁ : ∀ i, HasTotalDegree (b₁ i) (n + 1 + s₁ i)) (hw₂ : ∑ i, a₂ i * b₂ i = C w₂)
  (ha₂ : ∀ i, HasTotalDegree (a₂ i) (n + 1 - s₂ i))
  (hb₂ : ∀ i, HasTotalDegree (b₂ i) (n + 1 + s₂ i))

/-- The index of the glued basis that belongs to a pair of monomials on pairs of sets. -/
def basisEquiv : (Σ _ : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ),
      ι →₀ ℕ) ≃ Σ _ : Finset (Fin (m₁ + m₂)), (ι ⊕ ι₁ ⊕ ι₂) →₀ ℕ where
  toFun x := ⟨joinSets (x.1.1.1, x.1.2.1),
    Finsupp.sumFinsuppEquivProdFinsupp.symm
      (x.2, Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1.2, x.1.2.2))⟩
  invFun y := ⟨(⟨leftPart y.1, (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.sumFinsuppEquivProdFinsupp y.2).2).1⟩,
      ⟨rightPart y.1, (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.sumFinsuppEquivProdFinsupp y.2).2).2⟩),
      (Finsupp.sumFinsuppEquivProdFinsupp y.2).1⟩
  left_inv := fun ⟨(⟨S₁, e₁⟩, ⟨S₂, e₂⟩), a⟩ => by
    simp [leftPart_joinSets, rightPart_joinSets]
  right_inv := fun ⟨T, e⟩ => by
    simp [show joinSets (leftPart T, rightPart T) = T from joinSets.right_inv T]

lemma productVec_add_left (u v : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    productVec Φ (u + v) v₂ = productVec Φ u v₂ + productVec Φ v v₂ :=
  funext fun T => by simp [productVec, add_mul]

lemma productVec_add_right (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (u v : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    productVec Φ v₁ (u + v) = productVec Φ v₁ u + productVec Φ v₁ v :=
  funext fun T => by simp [productVec, mul_add]

/-- The unit vector of a monomial on a set of rows. -/
def monomialVec {τ ν : Type} {m : ℕ} (x : Σ _ : Finset (Fin m), ν →₀ ℕ) :
    Finset (Fin m) → MvPolynomial ν (MvPolynomial τ ℚ) :=
  Pi.single x.1 (monomial x.2 1)

lemma productVec_smul_monomialVec (p : MvPolynomial σ₁ ℚ) (q : MvPolynomial σ₂ ℚ)
    (x : Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) (y : Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) :
    productVec Φ (p • monomialVec x) (q • monomialVec y) =
      inclusion (ι₁ := ι₁) (ι₂ := ι₂) (subst Φ.left p * subst Φ.right q) •
        productVec Φ (monomialVec x) (monomialVec y) :=
  funext fun T => by
    simp only [productVec, Pi.smul_apply, smul_eq_C_mul, map_mul, extendLeft_C, extendRight_C,
      smul_eq_mul]
    ring

/-- The vector of the glued rows of a vector of the glued factorizations. -/
def assemble : ((Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial σ ℚ)) →+ (Finset (Fin (m₁ + m₂)) → GluedRing ι ι₁ ι₂ σ) :=
  Finsupp.liftAddHom fun x => AddMonoidHom.mk'
    (fun c => inclusion (ι₁ := ι₁) (ι₂ := ι₂) c •
      productVec Φ (monomialVec x.1) (monomialVec x.2))
    fun c d => funext fun T => by
      simp only [map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul]

lemma assemble_single (x : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ))
    (c : MvPolynomial ι (MvPolynomial σ ℚ)) :
    assemble Φ (Finsupp.single x c) =
      inclusion (ι₁ := ι₁) (ι₂ := ι₂) c • productVec Φ (monomialVec x.1) (monomialVec x.2) :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma assemble_smul (c : MvPolynomial ι (MvPolynomial σ ℚ))
    (v : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial σ ℚ)) :
    assemble Φ (c • v) = inclusion (ι₁ := ι₁) (ι₂ := ι₂) c • assemble Φ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x a => simp [assemble_single, mul_smul]

lemma assemble_smul_external (r : MvPolynomial σ ℚ)
    (v : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial σ ℚ)) :
    assemble Φ (r • v) = r • assemble Φ v := by
  have h : r • v = (C r : MvPolynomial ι (MvPolynomial σ ℚ)) • v :=
    Finsupp.ext fun x => by simp [smul_eq_C_mul]
  rw [h, assemble_smul]
  exact funext fun T => by simp [inclusion, smul_eq_C_mul]

/-- Assembling matches the bases of monomials. -/
lemma assemble_basis (x : Σ _ : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ),
      ι →₀ ℕ) :
    assemble Φ ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) x) =
      (Pi.basis fun _ => basisMonomials (ι ⊕ ι₁ ⊕ ι₂) (MvPolynomial σ ℚ)) (basisEquiv x) := by
  obtain ⟨⟨⟨S₁, e₁⟩, ⟨S₂, e₂⟩⟩, a⟩ := x
  rw [Finsupp.coe_basis, Pi.basis_apply]
  simp only [coe_basisMonomials, assemble_single]
  funext T
  simp only [basisEquiv, Equiv.coe_fn_mk, Pi.smul_apply, productVec, monomialVec, smul_eq_mul]
  by_cases hT : joinSets (S₁, S₂) = T
  · subst hT
    have e : ∀ (α β : Type) (f : α → β) (g : α →₀ ℕ),
        (g.prod fun i k => (X (f i) : MvPolynomial β (MvPolynomial σ ℚ)) ^ k) =
          monomial (g.mapDomain f) 1 := fun α β f g => by
      classical
      induction g using Finsupp.induction with
      | zero => simp
      | single_add i k g hi hk ih =>
        rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), ih,
          Finsupp.prod_single_index (by simp), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          X_pow_eq_monomial, monomial_mul, one_mul]
    simp only [Pi.single_eq_same, leftPart_joinSets, rightPart_joinSets, inclusion, extendLeft,
      extendRight, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial, coe_eval₂Hom,
      eval₂_monomial, map_one, one_mul]
    rw [e ι₁ _ (fun i => Sum.inr (Sum.inl i)), e ι₂ _ (fun i => Sum.inr (Sum.inr i)),
      monomial_mul, monomial_mul, one_mul, one_mul]
    refine congrArg (fun u => monomial u (1 : MvPolynomial σ ℚ)) ?_
    classical
    refine Finsupp.ext fun z => ?_
    rcases z with i | i | i
    · simp [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_apply Sum.inl_injective]
    · have h := Finsupp.mapDomain_apply (M := ℕ) (f := fun i => (Sum.inr (Sum.inl i) : ι ⊕ ι₁ ⊕ ι₂))
        (Sum.inr_injective.comp Sum.inl_injective) e₁ i
      rw [Finsupp.add_apply, Finsupp.add_apply, h]
      simp [Finsupp.mapDomain_of_notMem_range]
    · have h := Finsupp.mapDomain_apply (M := ℕ) (f := fun i => (Sum.inr (Sum.inr i) : ι ⊕ ι₁ ⊕ ι₂))
        (Sum.inr_injective.comp Sum.inr_injective) e₂ i
      rw [Finsupp.add_apply, Finsupp.add_apply, h]
      simp [Finsupp.mapDomain_of_notMem_range]
  · rw [Pi.single_eq_of_ne (Ne.symm hT)]
    by_cases h₁ : leftPart T = S₁
    · have h₂ : rightPart T ≠ S₂ := fun h₂ =>
        hT (h₁ ▸ h₂ ▸ joinSets.right_inv T)
      rw [Pi.single_eq_of_ne h₂, map_zero, mul_zero, mul_zero]
    · rw [Pi.single_eq_of_ne h₁, map_zero, zero_mul, mul_zero]

/-- Assembling takes the product of two coordinate vectors to the product of the vectors. -/
lemma assemble_tensorVec (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    assemble Φ (tensorVec _ _ _
      (((Pi.basis fun _ => basisMonomials ι₁ (MvPolynomial σ₁ ℚ)).repr v₁).mapRange
        (subst Φ.left) (map_zero _))
      (((Pi.basis fun _ => basisMonomials ι₂ (MvPolynomial σ₂ ℚ)).repr v₂).mapRange
        (subst Φ.right) (map_zero _))) = productVec Φ v₁ v₂ := by
  let B : Module.Basis (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) (MvPolynomial σ₁ ℚ)
      (Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ)) :=
    Pi.basis fun _ => basisMonomials ι₁ (MvPolynomial σ₁ ℚ)
  let B' : Module.Basis (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) (MvPolynomial σ₂ ℚ)
      (Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :=
    Pi.basis fun _ => basisMonomials ι₂ (MvPolynomial σ₂ ℚ)
  have hb : ∀ x, B x = monomialVec x := fun x => by
    simp only [B, Pi.basis_apply, coe_basisMonomials]
    rfl
  have hb' : ∀ y, B' y = monomialVec y := fun y => by
    simp only [B', Pi.basis_apply, coe_basisMonomials]
    rfl
  obtain ⟨u, rfl⟩ := B.repr.symm.surjective v₁
  obtain ⟨u', rfl⟩ := B'.repr.symm.surjective v₂
  show assemble Φ (tensorVec _ _ _ ((B.repr (B.repr.symm u)).mapRange (subst Φ.left) (map_zero _))
      ((B'.repr (B'.repr.symm u')).mapRange (subst Φ.right) (map_zero _))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  induction u using Finsupp.induction_linear with
  | zero => exact funext fun T => by simp [productVec]
  | add u u₀ hu hu₀ =>
    rw [Finsupp.mapRange_add (map_add _), map_add, LinearMap.add_apply, map_add, hu, hu₀, map_add,
      productVec_add_left]
  | single x p =>
    induction u' using Finsupp.induction_linear with
    | zero => exact funext fun T => by simp [productVec]
    | add u' u₀ hu hu₀ =>
      rw [Finsupp.mapRange_add (map_add _), map_add, map_add, hu, hu₀, map_add,
        productVec_add_right]
    | single y q =>
      rw [Module.Basis.repr_symm_single, Module.Basis.repr_symm_single, Finsupp.mapRange_single,
        Finsupp.mapRange_single, tensorVec_single, assemble_single, hb, hb',
        productVec_smul_monomialVec]

/-- Glued maps of Koszul factorizations act on products factor by factor. -/
lemma assemble_tensorMap {deg₁ deg₁' : Finset (Fin m₁) → ℤ} {deg₂ deg₂' : Finset (Fin m₂) → ℤ}
    (F : (koszulModule ι₁ σ₁ deg₁).Carrier →ₗ[MvPolynomial σ₁ ℚ] (koszulModule ι₁ σ₁ deg₁').Carrier)
    (G : (koszulModule ι₂ σ₂ deg₂).Carrier →ₗ[MvPolynomial σ₂ ℚ] (koszulModule ι₂ σ₂ deg₂').Carrier)
    (x : Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) (y : Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) :
    assemble Φ (tensorMap Φ.left Φ.right F G (Finsupp.single (x, y) 1)) =
      productVec Φ (F (monomialVec x)) (G (monomialVec y)) := by
  have hb : (koszulModule ι₁ σ₁ deg₁).basis x = monomialVec x :=
    (Pi.basis_apply _ x).trans (congrArg _ (congrFun (coe_basisMonomials ι₁ _) x.2))
  have hb' : (koszulModule ι₂ σ₂ deg₂).basis y = monomialVec y :=
    (Pi.basis_apply _ y).trans (congrArg _ (congrFun (coe_basisMonomials ι₂ _) y.2))
  refine (congrArg (assemble Φ) (tensorMap_single Φ.left Φ.right F G x y)).trans ?_
  rw [hb, hb']
  exact assemble_tensorVec Φ _ _

/-- The sign of the parity of a Koszul factorization is that of the size of the set of rows. -/
lemma parityTwist_koszulFactorization {τ ν : Type} {m : ℕ}
    {a b : Fin m → MvPolynomial ν (MvPolynomial τ ℚ)}
    {u : MvPolynomial τ ℚ} {s : Fin m → ℤ} {o : ℤ} (hu : ∑ i, a i * b i = C u)
    (ha : ∀ i, HasTotalDegree (a i) (n + 1 - s i)) (hb : ∀ i, HasTotalDegree (b i) (n + 1 + s i))
    (v : Finset (Fin m) → MvPolynomial ν (MvPolynomial τ ℚ)) :
    MatrixFactorization.parityTwist (koszulFactorization a b s o hu ha hb) v =
      fun S => (-1) ^ S.card * v S := by
  refine (Pi.basis fun _ : Finset (Fin m) => basisMonomials ν (MvPolynomial τ ℚ)).repr.injective
    (Finsupp.ext fun ⟨S, e⟩ => ?_)
  refine (MatrixFactorization.repr_parityTwist (koszulFactorization a b s o hu ha hb)
      v ⟨S, e⟩).trans
    ?_
  show (-1) ^ ((S.card : ZMod 2)).val * (v S).coeff e = ((-1) ^ S.card * v S).coeff e
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  rw [show ((-1) ^ S.card : MvPolynomial ν (MvPolynomial τ ℚ)) = C ((-1) ^ S.card) by simp,
    coeff_C_mul]

/-- Assembling commutes with the differentials. -/
lemma assemble_glueDifferential
    (v : (Σ _ : Finset (Fin m₁), ι₁ →₀ ℕ) × (Σ _ : Finset (Fin m₂), ι₂ →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial σ ℚ)) :
    assemble Φ (glueDifferential Φ (koszulFactorization a₁ b₁ s₁ o₁ hw₁ ha₁ hb₁)
        (koszulFactorization a₂ b₂ s₂ o₂ hw₂ ha₂ hb₂) v) =
      koszulDifferential (Fin.append (fun i => extendLeft Φ (a₁ i)) fun i => extendRight Φ (a₂ i))
        (Fin.append (fun i => extendLeft Φ (b₁ i)) fun i => extendRight Φ (b₂ i))
        (assemble Φ v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    refine (congrArg (assemble Φ) (map_zero _)).trans ?_
    simp
  | add u v hu hv =>
    refine (congrArg (assemble Φ) (map_add _ u v)).trans ?_
    refine (map_add (assemble Φ) _ _).trans ((congrArg₂ (· + ·) hu hv).trans ?_)
    rw [map_add, map_add]
  | single z c =>
    obtain ⟨x, y⟩ := z
    rw [← mul_one c, ← Finsupp.smul_single']
    refine (congrArg (assemble Φ) (map_smul _ c _)).trans ?_
    rw [assemble_smul, assemble_smul, map_smul]
    refine congrArg _ ?_
    refine (congrArg (assemble Φ) (LinearMap.add_apply _ _ _)).trans ?_
    refine (map_add (assemble Φ) _ _).trans ?_
    rw [assemble_single, map_one, one_smul, koszulDifferential_productVec]
    refine congrArg₂ (· + ·) ((assemble_tensorMap Φ _ _ x y).trans ?_)
      (assemble_tensorMap Φ _ _ x y)
    exact congrArg (productVec Φ _) (parityTwist_koszulFactorization hw₂ ha₂ hb₂ _)

end Gluing

end Canon.LinkHomology.KhovanovRozansky
