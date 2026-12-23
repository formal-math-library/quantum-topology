/-
Signatures of a rational pairing twisted by local translations.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.EquivariantSignature

/-!
# A pairing with local translations

Let a finite commutative group act by isometries, let `d`, `φ`, `ψ` be local rational matrices
with `φ ψ φ` homotopic to `φ`, and let the chain maps `T g` move every position near its
translate.  If, up to local homotopies, `φ` is invariant under them and they compose inside `φ`
as the group does, then the means of `φ T g` and its adjoint form a hermitian pair over the group
algebra.  So multiplying a character by one trivial on the isotropy groups keeps the signature of
the mean of `φ` at the character.

## Main definitions

* `FarTopology.CG.IsShiftLocal`, `FarTopology.CG.IsShiftHomotopic`: locality up to a translation.
* `FarTopology.CG.IsTranslationFamily`: the hypotheses on the translations.
* `FarTopology.CG.translatedForm`: the mean of `φ T g` and its adjoint.
* `FarTopology.CG.liftAt`: a rational matrix at one element of the group algebra.

## Main results

* `FarTopology.CG.exists_radius_signature_translatedForm_eq`.
-/

open Matrix TopologicalFour.LTwo

noncomputable section

namespace FarTopology.CG

attribute [local instance] groupStarRing

variable {G : Type} [CommGroup G] {Y : Type*} [MetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y]
  {J : Type} [Fintype J] [DecidableEq J] {p : J → Y}

/-- Nonzero entries have the row within `r` of the translate of the column. -/
def IsShiftLocal (p : J → Y) (g : G) (r : ℝ) (M : Matrix J J ℚ) : Prop :=
  IsLocal p (fun j => g • p j) r M

omit [DecidableEq J] in
/-- The shifts and the radii of a product add up. -/
theorem IsShiftLocal.mul {g h : G} {r s : ℝ} {A B : Matrix J J ℚ} (hA : IsShiftLocal p g r A)
    (hB : IsShiftLocal p h s B) : IsShiftLocal p (g * h) (r + s) (A * B) :=
  IsLocal.mul hA fun j k hjk => by
    show dist (g • p j) ((g * h) • p k) ≤ s
    rw [mul_smul, dist_smul]
    exact hB j k hjk

omit [Fintype J] [DecidableEq J] in
/-- The transpose has the opposite shift. -/
theorem IsShiftLocal.transpose {g : G} {r : ℝ} {A : Matrix J J ℚ} (hA : IsShiftLocal p g r A) :
    IsShiftLocal p g⁻¹ r Aᵀ := fun i j hij => by
  show dist (p i) (g⁻¹ • p j) ≤ r
  rw [← dist_smul g, smul_inv_smul, dist_comm]
  exact hA j i hij

omit [IsIsometricSMul G Y] [Fintype J] [DecidableEq J] in
/-- Local matrices are those of shift one. -/
theorem isShiftLocal_one_iff {r : ℝ} {A : Matrix J J ℚ} :
    IsShiftLocal p (1 : G) r A ↔ IsLocal p p r A := by
  simp [IsShiftLocal]

/-- The difference of two maps to the dual is the boundary of a homotopy local up to a shift. -/
def IsShiftHomotopic (d : Matrix J J ℚ) (p : J → Y) (g : G) (r : ℝ) (A B : Matrix J J ℚ) : Prop :=
  ∃ H, IsShiftLocal p g r H ∧ A - B = dᵀ * H + H * d

namespace IsShiftHomotopic

variable {d : Matrix J J ℚ} {g h : G} {r s : ℝ} {A B C : Matrix J J ℚ}

omit [IsIsometricSMul G Y] [DecidableEq J] in
/-- Homotopies of a larger radius. -/
theorem mono (hAB : IsShiftHomotopic d p g r A B) (hrs : r ≤ s) :
    IsShiftHomotopic d p g s A B :=
  let ⟨H, hH, e⟩ := hAB
  ⟨H, hH.mono hrs, e⟩

omit [IsIsometricSMul G Y] [DecidableEq J] in
/-- Homotopy is symmetric. -/
theorem symm (hAB : IsShiftHomotopic d p g r A B) : IsShiftHomotopic d p g r B A :=
  let ⟨H, hH, e⟩ := hAB
  ⟨-H, hH.neg, by rw [← neg_sub, e, Matrix.mul_neg, Matrix.neg_mul, neg_add]⟩

omit [IsIsometricSMul G Y] [DecidableEq J] in
/-- Homotopy is transitive. -/
theorem trans (hAB : IsShiftHomotopic d p g r A B) (hBC : IsShiftHomotopic d p g r B C) :
    IsShiftHomotopic d p g r A C :=
  let ⟨H, hH, e⟩ := hAB
  let ⟨K, hK, e'⟩ := hBC
  ⟨H + K, hH.add hK, by
    rw [Matrix.mul_add, Matrix.add_mul, ← sub_add_sub_cancel A B C, e, e']
    abel⟩

omit [IsIsometricSMul G Y] [DecidableEq J] in
/-- Homotopy is compatible with means. -/
theorem mean {A' B' : Matrix J J ℚ} (hA : IsShiftHomotopic d p g r A B)
    (hA' : IsShiftHomotopic d p g r A' B') :
    IsShiftHomotopic d p g r ((1 / 2 : ℚ) • (A + A')) ((1 / 2 : ℚ) • (B + B')) :=
  let ⟨H, hH, e⟩ := hA
  let ⟨K, hK, e'⟩ := hA'
  ⟨(1 / 2 : ℚ) • (H + K), (hH.add hK).smul _, by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← smul_add, add_sub_add_comm, e, e',
      Matrix.mul_add, Matrix.add_mul]
    congr 1
    abel⟩

omit [DecidableEq J] in
/-- A chain map on the right. -/
theorem mul_right (hAB : IsShiftHomotopic d p g r A B) {R : Matrix J J ℚ}
    (hR : IsShiftLocal p h s R) (hd : d * R = R * d) :
    IsShiftHomotopic d p (g * h) (r + s) (A * R) (B * R) :=
  let ⟨H, hH, e⟩ := hAB
  ⟨H * R, hH.mul hR, by
    rw [← Matrix.sub_mul, e, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hd,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩

omit [DecidableEq J] in
/-- A chain map of the dual on the left. -/
theorem mul_left (hAB : IsShiftHomotopic d p g r A B) {R : Matrix J J ℚ}
    (hR : IsShiftLocal p h s R) (hd : dᵀ * R = R * dᵀ) :
    IsShiftHomotopic d p (h * g) (s + r) (R * A) (R * B) :=
  let ⟨H, hH, e⟩ := hAB
  ⟨R * H, hR.mul hH, by
    rw [← Matrix.mul_sub, e, Matrix.mul_add, ← Matrix.mul_assoc, ← hd, Matrix.mul_assoc,
      Matrix.mul_assoc]⟩

end IsShiftHomotopic

/-- Chain maps moving every position near its translate, which keep `φ` and compose inside it as
the group does, up to local homotopies. -/
structure IsTranslationFamily (p : J → Y) (r : ℝ) (d φ : Matrix J J ℚ) (T : G → Matrix J J ℚ) :
    Prop where
  /-- The translations are chain maps. -/
  chain : ∀ g, d * T g = T g * d
  /-- They move a position near its translate. -/
  isShiftLocal : ∀ g, IsShiftLocal p g r (T g)
  /-- They keep `φ`. -/
  invariant : ∀ g, IsShiftHomotopic d p g r (φ * T g) ((T g⁻¹)ᵀ * φ)
  /-- They compose as the group does. -/
  composes : ∀ a b, IsShiftHomotopic d p (a * b) r (φ * T a * T b) (φ * T (a * b))

/-- The mean of `φ T g` and the adjoint of `φ T g⁻¹`. -/
def translatedForm (φ : Matrix J J ℚ) (T : G → Matrix J J ℚ) (g : G) : Matrix J J ℚ :=
  (1 / 2 : ℚ) • (φ * T g + (T g⁻¹)ᵀ * φ)

section Lift

variable {g h : G}

/-- A rational matrix at one element of the group algebra. -/
def liftAt (g : G) : Matrix J J ℚ →+ Matrix J J (MonoidAlgebra ℂ G) :=
  ((MonoidAlgebra.singleAddHom g).comp (Rat.castHom ℂ).toAddMonoidHom).mapMatrix

omit [CommGroup G] [Fintype J] [DecidableEq J] in
/-- An entry at one element of the group algebra. -/
theorem liftAt_apply (g : G) (M : Matrix J J ℚ) (i j : J) :
    liftAt g M i j = MonoidAlgebra.single g (M i j : ℂ) := rfl

omit [DecidableEq J] in
/-- Lifts multiply by multiplying the elements. -/
theorem liftAt_mul (g h : G) (M N : Matrix J J ℚ) :
    liftAt g M * liftAt h N = liftAt (g * h) (M * N) := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, liftAt_apply, Matrix.mul_apply]
  push_cast
  rw [← MonoidAlgebra.singleAddHom_apply (g * h), map_sum]
  simp only [MonoidAlgebra.singleAddHom_apply, liftAt_apply, MonoidAlgebra.single_mul_single]

omit [Fintype J] [DecidableEq J] in
/-- The adjoint of a lift. -/
theorem star_liftAt (g : G) (M : Matrix J J ℚ) :
    star (liftAt g M) = liftAt g⁻¹ Mᵀ :=
  Matrix.ext fun i j => by
    show GroupRing.adjointElement (MonoidAlgebra.single g ((M j i : ℚ) : ℂ)) = _
    simp [GroupRing.adjointElement, liftAt_apply]

omit [IsIsometricSMul G Y] [Fintype J] [DecidableEq J] in
/-- A lift of a matrix local up to the shift is equivariantly local. -/
theorem isEquivariantlyLocal_liftAt {r : ℝ} {M : Matrix J J ℚ} (hM : IsShiftLocal p g r M) :
    IsEquivariantlyLocal p p r (liftAt g M) := fun i j k hk => by
  classical
  rw [liftAt_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hk
  split at hk
  · rename_i h
    subst h
    exact hM i j fun h0 => hk (by simp [h0])
  · exact (hk rfl).elim

omit [IsIsometricSMul G Y] [Fintype J] [DecidableEq J] in
/-- Sums of equivariantly local matrices. -/
theorem isEquivariantlyLocal_sum {r : ℝ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix J J (MonoidAlgebra ℂ G)) (h : ∀ i ∈ s, IsEquivariantlyLocal p p r (M i)) :
    IsEquivariantlyLocal p p r (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isEquivariantlyLocal_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A lift at a character. -/
theorem evalMatrix_liftAt (χ : G →* Circle) (g : G) (M : Matrix J J ℚ) :
    evalMatrix χ (liftAt g M) = (χ g : ℂ) • M.map (Rat.castHom ℂ) :=
  Matrix.ext fun i j => by
    show charEval χ (MonoidAlgebra.single g (M i j : ℂ)) = _
    rw [charEval_single, mul_comm]
    rfl

end Lift

variable {r : ℝ} {d φ ψ : Matrix J J ℚ} {T : G → Matrix J J ℚ}

omit [IsIsometricSMul G Y] [DecidableEq J] in
/-- The transposed translation is a chain map of the dual. -/
theorem IsTranslationFamily.chain_transpose (hT : IsTranslationFamily p r d φ T) (g : G) :
    dᵀ * (T g)ᵀ = (T g)ᵀ * dᵀ := by
  rw [← transpose_mul, ← transpose_mul, hT.chain]

/-- The translated forms multiply as the group does. -/
theorem IsTranslationFamily.isShiftHomotopic_mul (hT : IsTranslationFamily p r d φ T)
    (hr : 0 ≤ r) (hpair : HermitianPair d φ ψ) (lφ : IsLocal p p r φ) (lψ : IsLocal p p r ψ)
    (hhom : IsShiftHomotopic d p (1 : G) r (φ * ψ * φ) φ) (a b c : G) :
    IsShiftHomotopic d p (a * b * c) (16 * r)
      (translatedForm φ T a * ((1 / 2 : ℚ) • (T b * ψ + ψ * (T b⁻¹)ᵀ)) * translatedForm φ T c)
      (translatedForm φ T (a * b * c)) := by
  have hφd : dᵀ * φ = φ * d := by simpa [star_eq_conjTranspose] using hpair.chain_φ
  have hψd : d * ψ = ψ * dᵀ := by simpa [star_eq_conjTranspose] using hpair.chain_ψ
  have sφ : IsShiftLocal p (1 : G) r φ := isShiftLocal_one_iff.2 lφ
  have sψ : IsShiftLocal p (1 : G) r ψ := isShiftLocal_one_iff.2 lψ
  have sT := hT.isShiftLocal
  have sTt : ∀ g, IsShiftLocal p g r (T g⁻¹)ᵀ := fun g => by simpa using (sT g⁻¹).transpose
  -- every translated form is homotopic to `φ T g`
  have near : ∀ g, IsShiftHomotopic d p g r (translatedForm φ T g) (φ * T g) := fun g => by
    have h := (hT.invariant g).symm
    obtain ⟨H, hH, e⟩ := h
    refine ⟨(1 / 2 : ℚ) • H, hH.smul _, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← e, translatedForm]
    module
  have hφT : ∀ g, dᵀ * (φ * T g) = φ * T g * d := fun g => by
    rw [← Matrix.mul_assoc, hφd, Matrix.mul_assoc, hT.chain, ← Matrix.mul_assoc]
  have hTtφ : ∀ g, dᵀ * ((T g)ᵀ * φ) = (T g)ᵀ * φ * d := fun g => by
    rw [← Matrix.mul_assoc, hT.chain_transpose, Matrix.mul_assoc, hφd, Matrix.mul_assoc]
  have hform : ∀ g, dᵀ * translatedForm φ T g = translatedForm φ T g * d := fun g => by
    rw [translatedForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hφT,
      hTtφ]
  have hΨ : d * ((1 / 2 : ℚ) • (T b * ψ + ψ * (T b⁻¹)ᵀ)) =
      (1 / 2 : ℚ) • (T b * ψ + ψ * (T b⁻¹)ᵀ) * dᵀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
      hT.chain, Matrix.mul_assoc, hψd, ← Matrix.mul_assoc d, hψd, Matrix.mul_assoc ψ dᵀ,
      hT.chain_transpose, Matrix.mul_assoc, Matrix.mul_assoc ψ _ dᵀ]
  have lΨ : IsShiftLocal p b (2 * r) ((1 / 2 : ℚ) • (T b * ψ + ψ * (T b⁻¹)ᵀ)) := by
    refine IsLocal.smul (IsLocal.add ?_ ?_) _
    · have h := (sT b).mul sψ
      rw [mul_one] at h
      exact h.mono (by linarith)
    · have h := sψ.mul (sTt b)
      rw [one_mul] at h
      exact h.mono (by linarith)
  have lform : ∀ g, IsShiftLocal p g (2 * r) (translatedForm φ T g) := fun g => by
    refine IsLocal.smul (IsLocal.add ?_ ?_) _
    · have h := sφ.mul (sT g)
      rw [one_mul] at h
      exact h.mono (by linarith)
    · have h := (sTt g).mul sφ
      rw [mul_one] at h
      exact h.mono (by linarith)
  have lφT : ∀ g, IsShiftLocal p g (2 * r) (φ * T g) := fun g => by
    have h := sφ.mul (sT g)
    rw [one_mul] at h
    exact h.mono (by linarith)
  -- replace the outer factors
  have s1 := (near a).mul_right (lΨ.mul (lform c)) (by
    rw [← Matrix.mul_assoc, hΨ, Matrix.mul_assoc, hform, ← Matrix.mul_assoc])
  have s2 := (near c).mul_left ((lφT a).mul lΨ) (by
    rw [← Matrix.mul_assoc, hφT, Matrix.mul_assoc, hΨ, ← Matrix.mul_assoc])
  rw [← mul_assoc] at s1
  simp only [← Matrix.mul_assoc] at s1 s2
  -- the two halves of the middle factor
  have hψφT : ∀ g, d * (ψ * φ * T g) = ψ * φ * T g * d := fun g => by
    rw [Matrix.mul_assoc ψ, ← Matrix.mul_assoc d, hψd, Matrix.mul_assoc ψ dᵀ, hφT,
      ← Matrix.mul_assoc]
  have lψφT : IsShiftLocal p c (3 * r) (ψ * φ * T c) := by
    have h := (sψ.mul sφ).mul (sT c)
    rw [one_mul, one_mul] at h
    exact h.mono (by linarith)
  have h₁ : IsShiftHomotopic d p (a * b * c) (12 * r) (φ * T a * T b * ψ * φ * T c)
      (φ * T (a * b * c)) := by
    have k1 := (hT.composes a b).mul_right lψφT (hψφT c)
    have k2 := (hT.invariant (a * b)).mul_right lψφT (hψφT c)
    have k3 := (hhom.mul_left (sTt (a * b)) (hT.chain_transpose _)).mul_right (sT c) (hT.chain c)
    have k4 := (hT.invariant (a * b)).symm.mul_right (sT c) (hT.chain c)
    have k5 := hT.composes (a * b) c
    rw [mul_one] at k3
    simp only [← Matrix.mul_assoc] at k1 k2 k3 k4
    exact ((((k1.mono (by linarith)).trans (k2.mono (by linarith))).trans
      (k3.mono (by linarith))).trans (k4.mono (by linarith))).trans (k5.mono (by linarith))
  have lφTψ : IsShiftLocal p a (3 * r) (φ * T a * ψ) := by
    have h := (lφT a).mul sψ
    rw [mul_one] at h
    exact h.mono (by linarith)
  have hφTψ : dᵀ * (φ * T a * ψ) = φ * T a * ψ * dᵀ := by
    rw [← Matrix.mul_assoc, hφT, Matrix.mul_assoc, hψd, ← Matrix.mul_assoc]
  have h₂ : IsShiftHomotopic d p (a * b * c) (12 * r) (φ * T a * ψ * (T b⁻¹)ᵀ * φ * T c)
      (φ * T (a * b * c)) := by
    have k1 := ((hT.invariant b).symm.mul_right (sT c) (hT.chain c)).mul_left lφTψ hφTψ
    have k2 := (hT.composes b c).mul_left lφTψ hφTψ
    have k3 := (hT.invariant a).mul_right
      ((sψ.mul sφ).mul (sT (b * c))) (hψφT (b * c))
    have k4 := (hhom.mul_left (sTt a) (hT.chain_transpose _)).mul_right (sT (b * c))
      (hT.chain _)
    have k5 := (hT.invariant a).symm.mul_right (sT (b * c)) (hT.chain _)
    have k6 := hT.composes a (b * c)
    rw [one_mul, one_mul] at k3
    rw [mul_one] at k4
    rw [← mul_assoc] at k1 k2 k3 k4 k5 k6
    simp only [← Matrix.mul_assoc] at k1 k2 k3 k4 k5
    exact (((((k1.mono (by linarith)).trans (k2.mono (by linarith))).trans
      (k3.mono (by linarith))).trans (k4.mono (by linarith))).trans
        (k5.mono (by linarith))).trans (k6.mono (by linarith))
  have hmid := h₁.mean h₂
  rw [show (1 / 2 : ℚ) • (φ * T (a * b * c) + φ * T (a * b * c)) = φ * T (a * b * c) by module]
    at hmid
  rw [show φ * T a * ((1 / 2 : ℚ) • (T b * ψ + ψ * (T b⁻¹)ᵀ)) * φ * T c =
      (1 / 2 : ℚ) • (φ * T a * T b * ψ * φ * T c + φ * T a * ψ * (T b⁻¹)ᵀ * φ * T c) by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc]] at s2
  exact (((s1.mono (by linarith)).trans (s2.mono (by linarith))).trans
    (hmid.mono (by linarith))).trans ((near (a * b * c)).symm.mono (by linarith))

omit [IsIsometricSMul G Y] in
/-- The translated forms and the means of `T g ψ` and its adjoint form a hermitian pair. -/
theorem IsTranslationFamily.hermitianPair [Fintype G] (hT : IsTranslationFamily p r d φ T)
    (hpair : HermitianPair d φ ψ) (c₀ : ℚ) :
    HermitianPair (liftAt (1 : G) d) (∑ g, liftAt g (translatedForm φ T g))
      (∑ g, liftAt g (c₀ • (1 / 2 : ℚ) • (T g * ψ + ψ * (T g⁻¹)ᵀ))) := by
  have hφt : φᵀ = φ := by simpa [star_eq_conjTranspose] using hpair.star_φ
  have hψt : ψᵀ = ψ := by simpa [star_eq_conjTranspose] using hpair.star_ψ
  have hφd : dᵀ * φ = φ * d := by simpa [star_eq_conjTranspose] using hpair.chain_φ
  have hψd : d * ψ = ψ * dᵀ := by simpa [star_eq_conjTranspose] using hpair.chain_ψ
  have hstar : star (liftAt (1 : G) d) = liftAt (1 : G) dᵀ := by rw [star_liftAt, inv_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [liftAt_mul, hpair.mul_dd, map_zero]
  · rw [star_sum]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    rw [star_liftAt]
    simp [translatedForm, transpose_mul, hφt, add_comm]
  · rw [star_sum]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    rw [star_liftAt]
    simp [transpose_mul, hψt, add_comm]
  · rw [hstar, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [liftAt_mul, liftAt_mul, one_mul, mul_one]
    congr 1
    rw [translatedForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hφd, Matrix.mul_assoc, hT.chain, ← Matrix.mul_assoc dᵀ,
      hT.chain_transpose, Matrix.mul_assoc _ dᵀ, hφd, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [hstar, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [liftAt_mul, liftAt_mul, one_mul, mul_one]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rw [← Matrix.mul_assoc, hT.chain, Matrix.mul_assoc, hψd, ← Matrix.mul_assoc d, hψd,
      Matrix.mul_assoc ψ dᵀ, hT.chain_transpose, Matrix.mul_assoc, Matrix.mul_assoc ψ _ dᵀ]

omit [DecidableEq J] in
/-- A product of three sums of lifts. -/
theorem sum_liftAt_mul [Fintype G] (A B C : G → Matrix J J ℚ) :
    (∑ g, liftAt g (A g)) * (∑ g, liftAt g (B g)) * (∑ g, liftAt g (C g)) =
      ∑ a, ∑ b, ∑ c, liftAt (a * b * c) (A a * B b * C c) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, liftAt_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [Fintype J] [DecidableEq J] in
/-- A sum of lifts spread over three summations. -/
theorem sum_liftAt_eq_triple [Fintype G] (A : G → Matrix J J ℚ) :
    ∑ g, liftAt g (A g) = ∑ a : G, ∑ b : G, ∑ c : G,
      liftAt (a * b * c) (((Fintype.card G : ℚ) ^ 2)⁻¹ • A (a * b * c)) := by
  have hin : ∀ a b : G, ∑ c, liftAt (a * b * c) (((Fintype.card G : ℚ) ^ 2)⁻¹ • A (a * b * c)) =
      ∑ g, liftAt g (((Fintype.card G : ℚ) ^ 2)⁻¹ • A g) := fun a b =>
    Equiv.sum_comp (Equiv.mulLeft (a * b))
      fun g => liftAt g (((Fintype.card G : ℚ) ^ 2)⁻¹ • A g)
  simp only [hin, Finset.sum_const, Finset.card_univ, smul_smul, Finset.smul_sum, ← map_nsmul]
  refine Finset.sum_congr rfl fun g _ => congrArg (liftAt g) ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, ← sq, mul_inv_cancel₀, one_smul]
  exact pow_ne_zero 2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **Multiplying a character by one trivial on the isotropy groups keeps the signature of a
translated pairing.** -/
theorem exists_radius_signature_translatedForm_eq [Fintype G] [CompactSpace Y] (η : G →* Circle)
    (hη : ∀ (g : G) (x : Y), g • x = x → η g = 1) :
    ∃ r₀ > 0, ∀ (J : Type) [Fintype J] [DecidableEq J] (p : J → Y) (r : ℝ)
      (d φ ψ : Matrix J J ℚ) (T : G → Matrix J J ℚ), 0 ≤ r → r ≤ r₀ → IsLocal p p r d →
      IsLocal p p r φ → IsLocal p p r ψ → HermitianPair d φ ψ →
      IsShiftHomotopic d p (1 : G) r (φ * ψ * φ) φ → IsTranslationFamily p r d φ T →
      ∀ χ : G →* Circle,
        (realForm (∑ g, ((χ * η) g : ℂ) • (translatedForm φ T g).map (Rat.castHom ℂ))).signatureOn
            (cycles (d.map (Rat.castHom ℂ))) =
          (realForm (∑ g, (χ g : ℂ) • (translatedForm φ T g).map (Rat.castHom ℂ))).signatureOn
            (cycles (d.map (Rat.castHom ℂ))) := by
  obtain ⟨r₀, hr₀, hmain⟩ := exists_radius_signature_charEval_eq η hη
  refine ⟨r₀ / 16, by positivity, fun J _ _ p r d φ ψ T hr hrle ld lφ lψ hpair hhom hT χ => ?_⟩
  have sφ : IsShiftLocal p (1 : G) r φ := isShiftLocal_one_iff.2 lφ
  have sψ : IsShiftLocal p (1 : G) r ψ := isShiftLocal_one_iff.2 lψ
  have sTt : ∀ g, IsShiftLocal p g r (T g⁻¹)ᵀ := fun g => by
    simpa using (hT.isShiftLocal g⁻¹).transpose
  set Φ : G → Matrix J J ℚ := translatedForm φ T with hΦ
  set Ψ : G → Matrix J J ℚ := fun g => (1 / 2 : ℚ) • (T g * ψ + ψ * (T g⁻¹)ᵀ) with hΨ
  set c₀ : ℚ := ((Fintype.card G : ℚ) ^ 2)⁻¹ with hc₀
  choose H hH hHe using fun a b c : G => hT.isShiftHomotopic_mul hr hpair lφ lψ hhom a b c
  set dG := liftAt (1 : G) d
  set φG := ∑ g, liftAt g (Φ g)
  set ψG := ∑ g, liftAt g (c₀ • Ψ g)
  set HG := ∑ a, ∑ b, ∑ c, liftAt (a * b * c) (c₀ • H a b c)
  have two : ∀ {g : G} {A B : Matrix J J ℚ}, IsShiftLocal p g (r + r) A →
      IsShiftLocal p g (r + r) B → IsShiftLocal p g (16 * r) ((1 / 2 : ℚ) • (A + B)) :=
    fun hA hB => ((hA.add hB).smul _).mono (by linarith)
  have lφG : IsEquivariantlyLocal p p (16 * r) φG :=
    isEquivariantlyLocal_sum _ _ fun g _ => isEquivariantlyLocal_liftAt (two
      (by simpa using sφ.mul (hT.isShiftLocal g)) (by simpa using (sTt g).mul sφ))
  have lψG : IsEquivariantlyLocal p p (16 * r) ψG :=
    isEquivariantlyLocal_sum _ _ fun g _ => isEquivariantlyLocal_liftAt (IsLocal.smul (two
      (by simpa using (hT.isShiftLocal g).mul sψ) (by simpa using sψ.mul (sTt g))) _)
  have lHG : IsEquivariantlyLocal p p (16 * r) HG :=
    isEquivariantlyLocal_sum _ _ fun a _ => isEquivariantlyLocal_sum _ _ fun b _ =>
      isEquivariantlyLocal_sum _ _ fun c _ =>
        isEquivariantlyLocal_liftAt (IsLocal.smul (hH a b c) _)
  have ldG : IsEquivariantlyLocal p p (16 * r) dG :=
    isEquivariantlyLocal_liftAt ((isShiftLocal_one_iff.2 ld).mono (by linarith))
  have hstar : star dG = liftAt (1 : G) dᵀ := by rw [star_liftAt, inv_one]
  have hpairG : HermitianPair dG φG ψG :=
    hT.hermitianPair hpair c₀
  have hhomG : φG * ψG * φG - φG = star dG * HG + HG * dG := by
    simp only [φG, ψG]
    rw [sum_liftAt_mul]
    conv_lhs => arg 2; rw [sum_liftAt_eq_triple Φ]
    rw [hstar]
    simp only [HG, dG, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [liftAt_mul, liftAt_mul, one_mul, mul_one, ← map_sub, ← map_add]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hHe, Matrix.mul_smul, Matrix.smul_mul,
      smul_add]
  have key := hmain J p (16 * r) dG φG ψG HG (by linarith) (by linarith) ldG lφG lψG lHG hpairG
    hhomG χ
  have hev : ∀ χ : G →* Circle, evalMatrix χ φG = ∑ g, (χ g : ℂ) • (Φ g).map (Rat.castHom ℂ) :=
    fun χ => by simp only [φG, map_sum, evalMatrix_liftAt]
  have hed : ∀ χ : G →* Circle, evalMatrix χ dG = d.map (Rat.castHom ℂ) := fun χ => by
    rw [evalMatrix_liftAt, map_one, Circle.coe_one, one_smul]
  rwa [hev, hev, hed, hed] at key

end FarTopology.CG
