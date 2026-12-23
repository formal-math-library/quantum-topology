/-
The BV Laplacian in the coordinates of a frame along a reduction.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.GaussianStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Fibre

/-!
# The Laplacian along a reduction

The Laplacian is half the second derivative against the matrix of the pairing.  In a frame made of
the image of a reduction, isotropic lines and isotropic conjugates it is the Laplacian of the
smaller space plus the derivatives along the lines of the derivatives along the conjugates.

## Main definitions

* `QuantisationTheory.BVBFV.vectorInsertion`: the derivative along a vector of coordinates.
* `QuantisationTheory.BVBFV.pairingMatrix`: the matrix of the pairing.
* `QuantisationTheory.BVBFV.frameGram`, `QuantisationTheory.BVBFV.frameRows`: an adapted frame.

## Main results

* `QuantisationTheory.BVBFV.exists_pairingMatrix_frame`: the pairing in an adapted frame.
* `QuantisationTheory.BVBFV.exists_comap_residualLaplacian`: the Laplacian after restriction to
  the image and the lines.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Pairing

variable {ι ρ : Type} (n : ℕ) (deg : ρ → ℕ)

/-- The matrix of the pairing of coordinates. -/
def pairingMatrix : Matrix (Bool × ι × ρ) (Bool × ι × ρ) ℝ :=
  Matrix.of fun y z => if z = (!y.1, y.2) then pairingSign n (deg y.2.2) else 0

variable [Fintype ι] [Fintype ρ]

theorem pairingMatrix_apply_pairing (v w : Bool × ι × ρ → ℝ) :
    ∑ y, ∑ z, v y * w z * pairingMatrix n deg y z = coordinatePairing n deg v w := by
  simp only [pairingMatrix, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, coordinatePairing, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.not_true, Bool.not_false, pairingSign, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

theorem pairingMatrix_mul_self :
    pairingMatrix (ι := ι) n deg * pairingMatrix (ι := ι) n deg = 1 := by
  ext y z
  rw [Matrix.mul_apply, Finset.sum_eq_single (!y.1, y.2) (fun w _ hw => by
      simp [pairingMatrix, hw]) fun h => absurd (Finset.mem_univ _) h, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp [pairingMatrix, pairingSign_mul_self]
  · rw [if_neg h]
    simp only [pairingMatrix, Matrix.of_apply, Bool.not_not, Prod.mk.eta]
    rw [if_neg (Ne.symm h), mul_zero]

theorem coordinatePairing_comm (v w : Bool × ι × ρ → ℝ) :
    coordinatePairing n deg v w = coordinatePairing n deg w v := by
  simp only [coordinatePairing]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

theorem coordinatePairing_sub_sum {α : Type} [Fintype α] (v w : Bool × ι × ρ → ℝ) (c : α → ℝ)
    (u : α → Bool × ι × ρ → ℝ) :
    coordinatePairing n deg v (w - ∑ a, c a • u a) =
      coordinatePairing n deg v w - ∑ a, c a * coordinatePairing n deg v (u a) := by
  simp only [← pairingMatrix_apply_pairing, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => by ring

/-- Vectors of degrees that do not add up to `-1` are orthogonal. -/
theorem coordinatePairing_eq_zero {v w : Bool × ι × ρ → ℝ} {c d : ℤ} (hcd : c + d ≠ -1)
    (hv : ∀ y, coordinateDegree deg y ≠ c → v y = 0)
    (hw : ∀ y, coordinateDegree deg y ≠ d → w y = 0) : coordinatePairing n deg v w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  have h : ∀ k, v (k, i, r) * w (!k, i, r) = 0 := fun k => by
    by_cases h1 : coordinateDegree deg (k, i, r) = c
    · rw [hw _ fun h2 => hcd ?_, mul_zero]
      subst h1 h2
      cases k <;> simp [coordinateDegree]
    · rw [hv _ h1, zero_mul]
  simpa using congrArg₂ (fun a b : ℝ => koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg r : ℤ))) * (a + b))
    (h false) (h true)

/-- The sum over conjugate pairs is half the sum against the matrix of the pairing. -/
theorem sum_pairingSign_smul {A : Type} [AddCommGroup A] [Module ℝ A]
    (Φ : Bool × ι × ρ → Bool × ι × ρ → A)
    (hΦ : ∀ i r, Φ (true, i, r) (false, i, r) = Φ (false, i, r) (true, i, r)) :
    ∑ i, ∑ r, pairingSign n (deg r) • Φ (false, i, r) (true, i, r) =
      (2⁻¹ : ℝ) • ∑ y, ∑ z, pairingMatrix n deg y z • Φ y z := by
  simp only [pairingMatrix, Matrix.of_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true,
    Bool.not_false, hΦ, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]

/-- A sum against a congruent matrix. -/
theorem sum_smul_congruence {X Y A : Type} [Fintype X] [Fintype Y] [AddCommGroup A] [Module ℝ A]
    (B : Matrix X Y ℝ) (G : Matrix X X ℝ) (Φ : Y → Y → A) :
    ∑ y, ∑ z, (Bᵀ * G * B) y z • Φ y z =
      ∑ a, ∑ b, G a b • ∑ y, ∑ z, (B a y * B b z) • Φ y z := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun b _ => (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans
      Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
      rw [show G a b * (B a y * B b z) = B a y * G a b * B b z by ring]

end Pairing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × W.Res → ℝ}
  {F : List (W.gaugeData.variables ι).Point → StateRing}

/-- The derivative along a vector of residual coordinates. -/
def vectorInsertion (v : Bool × ι × W.Res → ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  ∑ y, algebraMap ℝ StateRing (v y) • insertion ⟨Sum.inl y, (1 : ℝ)⟩ F

theorem vectorInsertion_mem (v : Bool × ι × W.Res → ℝ)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    vectorInsertion v F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (insertion_mem hF _)

/-- The second derivative along two vectors. -/
theorem vectorInsertion_vectorInsertion (v w : Bool × ι × W.Res → ℝ)
    (k : List (W.gaugeData.variables ι).Point) :
    vectorInsertion w (vectorInsertion v F) k =
      ∑ y, ∑ z, (v y * w z) •
        F ((⟨Sum.inl y, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) ::
          ⟨Sum.inl z, (1 : ℝ)⟩ :: k) := by
  simp only [vectorInsertion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, insertion,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Algebra.smul_def, map_mul]
  ring

/-- The derivatives along two vectors of opposite parity commute. -/
theorem vectorInsertion_comm (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    {c : ℤ} {v w : Bool × ι × W.Res → ℝ} (hv : ∀ y, coordinateDegree W.deg y ≠ c → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ -1 - c → w y = 0)
    (k : List (W.gaugeData.variables ι).Point) :
    vectorInsertion v (vectorInsertion w F) k = vectorInsertion w (vectorInsertion v F) k := by
  rw [vectorInsertion_vectorInsertion, vectorInsertion_vectorInsertion, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hy : coordinateDegree W.deg y = c
  swap; · simp [hv y hy]
  by_cases hz : coordinateDegree W.deg z = -1 - c
  swap; · simp [hw z hz]
  rw [mul_comm (w z), show F ((⟨Sum.inl z, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) ::
      ⟨Sum.inl y, (1 : ℝ)⟩ :: k) = koszulSign StateRing (coordinateDegree W.deg z)
        (coordinateDegree W.deg y) * F (⟨Sum.inl y, (1 : ℝ)⟩ :: ⟨Sum.inl z, (1 : ℝ)⟩ :: k) from
      hF.2.2 [] k ⟨Sum.inl z, (1 : ℝ)⟩ ⟨Sum.inl y, (1 : ℝ)⟩,
    hy, hz, koszulSign, Int.negOnePow_even]
  · simp
  · rw [show (-1 - c) * c = -(c * (c + 1)) by ring, even_neg]
    exact Int.even_mul_succ_self c

/-- A sum over the images of a homogeneous vector is the derivative along it. -/
theorem sum_comap_insertion {G : GradedSpace.{0}} (L : GradedMap G (W.gaugeData.variables ι) 0)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) {c : ℤ}
    {v : Bool × ι × W.Res → ℝ} (hv : ∀ y, coordinateDegree W.deg y ≠ c → v y = 0)
    (k : List G.Point) :
    (((Finset.univ.filter fun y => coordinateDegree W.deg y = c).toList).map fun y =>
        comap L (insertion (⟨Sum.inl y, v y • (1 : ℝ)⟩ :
          (W.gaugeData.variables ι).Point) F) k).sum =
      comap L (vectorInsertion v F) k := by
  have h : ∀ y, insertion (⟨Sum.inl y, v y • (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) F =
      algebraMap ℝ StateRing (v y) • insertion ⟨Sum.inl y, (1 : ℝ)⟩ F := fun y =>
    funext fun l => (hF.2.1 [] l (Sum.inl y) (v y) (1 : ℝ)).trans (Algebra.smul_def _ _)
  have hc : ∀ y, comap L (insertion (⟨Sum.inl y, v y • (1 : ℝ)⟩ :
      (W.gaugeData.variables ι).Point) F) k =
        algebraMap ℝ StateRing (v y) * comap L (insertion ⟨Sum.inl y, (1 : ℝ)⟩ F) k := fun y => by
    rw [h, comap_smul]; rfl
  refine (congrArg List.sum (List.map_congr_left fun y _ => hc y)).trans ?_
  simp only [Finset.sum_map_toList, vectorInsertion]
  rw [Finset.sum_filter_of_ne fun y _ hy => by_contra fun h => hy (by simp [hv y h]),
    show comap L (∑ y, algebraMap ℝ StateRing (v y) •
        insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) F) =
      ∑ y, comap L (algebraMap ℝ StateRing (v y) • insertion ⟨Sum.inl y, (1 : ℝ)⟩ F) from
      map_sum (AddMonoidHom.mk' (comap L) (comap_add L)) _ _]
  simp only [Finset.sum_apply, comap_smul, Pi.smul_apply, smul_eq_mul]

variable (hM : IsResidualReduction W W' M)
  (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
  (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
    (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
  (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
    coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
  (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
    coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)

include hM in
/-- The pairing on the image of a reduction. -/
theorem coordinatePairing_image (x x' : Bool × ι × W'.Res) :
    coordinatePairing n W.deg (componentMatrix ι M x) (componentMatrix ι M x') =
      pairingMatrix n W'.deg x x' := by
  obtain ⟨k, i, t⟩ := x
  obtain ⟨k', j, t'⟩ := x'
  simp only [componentMatrix_eq, coordinatePairing_componentVector, pairingMatrix, Matrix.of_apply]
  rw [sum_pairingSign_mul (p := W'.deg t) fun r hr => hM.1 k t r hr]
  cases k <;> cases k' <;> simp only [Bool.not_true, Bool.not_false, Prod.mk.injEq,
    ne_eq, not_true, not_false_iff, false_and, true_and, if_false,
    Bool.false_eq_true, Bool.true_eq_false]
  · by_cases hij : i = j
    · subst hij
      simp only [if_true, true_and, mul_comm (M false t _), hM.2.1 t' t]
      by_cases ht : t' = t <;> simp [ht]
    · simp [hij, Ne.symm hij]
  · by_cases hij : i = j
    · subst hij
      simp only [if_true, true_and, hM.2.1 t t']
      by_cases ht : t = t' <;> simp [ht, eq_comm]
    · simp [hij, Ne.symm hij]

/-- The matrix of the pairing in a frame adapted to a reduction. -/
def frameGram (n : ℕ) {ι ρ' : Type} (deg' : ρ' → ℕ) (m : ℕ) :
    Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun x x' => match x, x' with
    | Sum.inl a, Sum.inl b => pairingMatrix n deg' a b
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inr s) => if r = s then 1 else 0
    | Sum.inr (Sum.inr r), Sum.inr (Sum.inl s) => if r = s then 1 else 0
    | _, _ => 0

/-- The rows of a frame. -/
def frameRows {κ : Type} {ρ : Type} (Mx : κ → ρ → ℝ) (e f : Fin m → ρ → ℝ) :
    Matrix (κ ⊕ Fin m ⊕ Fin m) ρ ℝ :=
  Matrix.of (Sum.elim Mx (Sum.elim e f))

include hM σ hdeg horth hdual in
/-- **The pairing in an adapted frame**: the conjugates can be corrected to be isotropic. -/
theorem exists_pairingMatrix_frame :
    ∃ f' : Fin m → Bool × ι × W.Res → ℝ,
      (∀ r y, coordinateDegree W.deg y ≠ -1 - de r → f' r y = 0) ∧
      pairingMatrix n W.deg = (frameRows (componentMatrix ι M) e f')ᵀ * frameGram n W'.deg m *
        frameRows (componentMatrix ι M) e f' := by
  let H : Fin m → Fin m → ℝ := fun r s => coordinatePairing n W.deg (f r) (f s)
  let f' : Fin m → Bool × ι × W.Res → ℝ := fun r => f r - ∑ s, (2⁻¹ * H r s) • e s
  have hdeg' : ∀ r y, coordinateDegree W.deg y ≠ -1 - de r → f' r y = 0 := fun r y hy => by
    simp only [f', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, (hdeg r y).2 hy,
      zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : de s = -1 - de r
    · rw [(hdeg s y).1 (hs ▸ hy), mul_zero]
    · rw [show H r s = 0 from coordinatePairing_eq_zero n W.deg (c := -1 - de r)
        (d := -1 - de s) (by omega) (fun y => (hdeg r y).2) (fun y => (hdeg s y).2)]
      simp
  set Mx := componentMatrix ι M
  let row : ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) → Bool × ι × W.Res → ℝ :=
    Sum.elim Mx (Sum.elim e f')
  let gram : Matrix ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m)
      ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) ℝ := frameGram n W'.deg m
  have hsub : ∀ v r, coordinatePairing n W.deg v (f' r) = coordinatePairing n W.deg v (f r) -
      ∑ s, (2⁻¹ * H r s) * coordinatePairing n W.deg v (e s) := fun v r =>
    coordinatePairing_sub_sum n W.deg v (f r) _ e
  have hef : ∀ r s, coordinatePairing n W.deg (e r) (f' s) = if r = s then 1 else 0 := fun r s => by
    simp [hsub, (hdual r s).2, fun t => (hdual r t).1]
  have hMf : ∀ x r, coordinatePairing n W.deg (Mx x) (f' r) = 0 := fun x r => by
    simp [hsub, coordinatePairing_comm n W.deg (Mx x), (horth r x).2, fun t => (horth t x).1]
  have hff : ∀ r s, coordinatePairing n W.deg (f' r) (f' s) = 0 := fun r s => by
    have h1 : ∀ a b, coordinatePairing n W.deg (f' a) (f b) = 2⁻¹ * H a b := fun a b => by
      rw [coordinatePairing_comm, hsub, coordinatePairing_comm n W.deg (f b)]
      simp [H, coordinatePairing_comm n W.deg (f b) (e _), fun t => (hdual t b).2]
      ring
    rw [hsub, h1]
    simp [coordinatePairing_comm n W.deg (f' r) (e _), hef, H, coordinatePairing_comm n W.deg (f r)]
  have hgram : ∀ x x', coordinatePairing n W.deg (row x) (row x') = gram x x' := by
    rintro (a | r | r) (b | s | s) <;> simp only [row, gram, frameGram, Sum.elim_inl, Sum.elim_inr,
      Matrix.of_apply]
    · exact coordinatePairing_image hM a b
    · rw [coordinatePairing_comm]; exact (horth s a).1
    · exact hMf a s
    · exact (horth r b).1
    · exact (hdual r s).1
    · exact hef r s
    · rw [coordinatePairing_comm]; exact hMf b r
    · rw [coordinatePairing_comm, hef]; exact if_congr eq_comm rfl rfl
    · exact hff r s
  let B : Matrix ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) (Bool × ι × W.Res) ℝ := Matrix.of row
  have hgram2 : gram * gram = 1 := by
    ext x z
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Matrix.one_apply]
    rcases x with a | r | r <;> rcases z with b | s | s <;>
      simp [gram, frameGram, Sum.inr.injEq, Sum.inl.injEq]
    have h := congrFun (congrFun (pairingMatrix_mul_self (ι := ι) n W'.deg) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hP : pairingMatrix n W.deg = Bᵀ * gram * B := by
    have h1 : B * (pairingMatrix n W.deg * Bᵀ) = gram := by
      ext x x'
      rw [← hgram, ← pairingMatrix_apply_pairing]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, B, Matrix.of_apply]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    let X : Matrix (Bool × ι × W.Res) ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) ℝ :=
      pairingMatrix n W.deg * Bᵀ
    have h2 : B * (X * gram) = 1 := by
      rw [← Matrix.mul_assoc, h1, hgram2]
    rw [Matrix.mul_eq_one_comm_of_equiv σ] at h2
    rw [← Matrix.one_mul (Bᵀ * gram * B), ← pairingMatrix_mul_self (ι := ι) n W.deg]
    simp only [X, Matrix.mul_assoc] at h2 ⊢
    rw [h2, Matrix.mul_one]
  exact ⟨f', hdeg', hP⟩

include hM σ hdeg horth hdual in
/-- **The Laplacian along a reduction.** -/
theorem exists_comap_residualLaplacian
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    ∃ f' : Fin m → Bool × ι × W.Res → ℝ,
      ∀ k : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point,
      comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (residualLaplacian W.gaugeData F) k =
        ∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) *
            comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) F
              (parameter de _ (residualPoint W'.gaugeData false i t) ::
                parameter de _ (residualPoint W'.gaugeData true i t) :: k) +
          ∑ r, comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
            (vectorInsertion (f' r) F) (unitLine de _ r :: k) := by
  obtain ⟨f', hdeg', hP⟩ := exists_pairingMatrix_frame hM σ hdeg horth hdual
  set Mx := componentMatrix ι M
  let row : ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) → Bool × ι × W.Res → ℝ :=
    Sum.elim Mx (Sum.elim e f')
  let gram := frameGram n (ι := ι) W'.deg m
  let B := frameRows Mx e f'
  have hΔ : ∀ l, residualLaplacian W.gaugeData F l =
      ∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) *
          vectorInsertion (Mx (true, i, t)) (vectorInsertion (Mx (false, i, t)) F) l +
        ∑ r, vectorInsertion (f' r) (vectorInsertion (e r) F) l := by
    intro l
    let Φ : Bool × ι × W.Res → Bool × ι × W.Res → StateRing := fun y z =>
      F ((⟨Sum.inl y, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) :: ⟨Sum.inl z, (1 : ℝ)⟩ :: l)
    let Ψ : ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) → ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) →
        StateRing := fun x x' => vectorInsertion (row x') (vectorInsertion (row x) F) l
    have hk : ∀ p : ℕ, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (p : ℤ))) =
        algebraMap ℝ StateRing (pairingSign n p) := fun p => by
      rw [pairingSign, koszulSign, koszulSign, map_intCast]
    have hΦ : ∀ i r, Φ (true, i, r) (false, i, r) = Φ (false, i, r) (true, i, r) := fun i r => by
      refine (hF.2.2 [] l ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ ⟨Sum.inl (false, i, r), (1 : ℝ)⟩).trans ?_
      rw [koszulSign, Int.negOnePow_even]
      · simp [Φ]
      · show Even ((1 - (W.deg r : ℤ)) * ((W.deg r : ℤ) - 2))
        rw [show (1 - (W.deg r : ℤ)) * ((W.deg r : ℤ) - 2) =
          -(((W.deg r : ℤ) - 2) * ((W.deg r : ℤ) - 2 + 1)) by ring, even_neg]
        exact Int.even_mul_succ_self _
    have hMM : ∀ i t, vectorInsertion (Mx (false, i, t)) (vectorInsertion (Mx (true, i, t)) F) l =
        vectorInsertion (Mx (true, i, t)) (vectorInsertion (Mx (false, i, t)) F) l := fun i t => by
      have h : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → Mx x y = 0 :=
        fun x y hy => by
          simp only [Mx, componentMatrix_eq]
          exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
      refine (vectorInsertion_comm hF (h (true, i, t)) (fun y hy => h (false, i, t) y ?_) l).symm
      simpa [coordinateDegree, show -1 - (1 - (W'.deg t : ℤ)) = (W'.deg t : ℤ) - 2 by ring] using hy
    calc residualLaplacian W.gaugeData F l
        = ∑ i, ∑ r, pairingSign n (W.deg r) • Φ (false, i, r) (true, i, r) := by
          simp only [residualLaplacian, hk, Algebra.smul_def]
          rfl
      _ = (2⁻¹ : ℝ) • ∑ y, ∑ z, pairingMatrix n W.deg y z • Φ y z :=
          sum_pairingSign_smul n W.deg Φ hΦ
      _ = (2⁻¹ : ℝ) • ∑ x, ∑ x', gram x x' • Ψ x x' := by
          refine congrArg _ ?_
          simp only [hP, Ψ, vectorInsertion_vectorInsertion]
          exact sum_smul_congruence B gram Φ
      _ = _ := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Fintype.sum_sum_type, gram, frameGram, Matrix.of_apply, zero_smul,
            Finset.sum_const_zero,
            add_zero, zero_add, ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Ψ, row, Sum.elim_inl, Sum.elim_inr, smul_add]
          rw [← sum_pairingSign_smul n W'.deg (fun a b =>
            vectorInsertion (Mx b) (vectorInsertion (Mx a) F) l) hMM]
          simp only [hk, Algebra.smul_def]
          refine congrArg _ ?_
          have hc : ∀ r, vectorInsertion (e r) (vectorInsertion (f' r) F) l =
              vectorInsertion (f' r) (vectorInsertion (e r) F) l := fun r =>
            vectorInsertion_comm hF (fun y => (hdeg r y).1) (hdeg' r) l
          rw [Finset.sum_congr rfl fun r _ => hc r, ← mul_add, ← two_mul, ← mul_assoc,
            ← map_ofNat (algebraMap ℝ StateRing) 2, ← map_mul]
          norm_num
  refine ⟨f', fun k => ?_⟩
  set L := fibreMap n P.aPart W.deg W'.deg de e Mx
  have hline : ∀ (G : List (W.gaugeData.variables ι).Point → StateRing),
      G ∈ formalFunctionals (W.gaugeData.variables ι) StateRing → ∀ r k,
      comap L G (unitLine de _ r :: k) = comap L (vectorInsertion (e r) G) k := by
    intro G hG r k
    rw [← sum_comap_insertion L hG (fun y => (hdeg r y).1) k, comap_cons]
    simp only [GradedMap.apply, L, fibreMap, List.map_map, Function.comp_def]
    rfl
  have hpar : ∀ (G : List (W.gaugeData.variables ι).Point → StateRing),
      G ∈ formalFunctionals (W.gaugeData.variables ι) StateRing → ∀ b i t k,
      comap L G (parameter de _ (residualPoint W'.gaugeData b i t) :: k) =
        comap L (vectorInsertion (Mx (b, i, t)) G) k := by
    intro G hG b i t k
    rw [← sum_comap_insertion L hG (c := coordinateDegree W'.deg (b, i, t)) (fun y hy => by
      simp only [Mx, componentMatrix_eq]
      exact componentVector_eq_zero b i (fun r hr => hM.1 b t r hr) y hy) k, comap_cons]
    simp only [GradedMap.apply, L, fibreMap, residualPoint]
    exact congrArg List.sum (List.map_map.trans List.map_map)
  rw [show residualLaplacian W.gaugeData F = _ from funext hΔ]
  have hsum : ∀ {α : Type} [Fintype α] (p : α → List (W.gaugeData.variables ι).Point → StateRing),
      comap L (∑ a, p a) = ∑ a, comap L (p a) := fun p =>
    map_sum (AddMonoidHom.mk' (comap L) (comap_add L)) _ _
  rw [show (fun l => ∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) *
      vectorInsertion (Mx (true, i, t)) (vectorInsertion (Mx (false, i, t)) F) l +
        ∑ r, vectorInsertion (f' r) (vectorInsertion (e r) F) l) =
      (∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) •
        vectorInsertion (Mx (true, i, t)) (vectorInsertion (Mx (false, i, t)) F)) +
      ∑ r, vectorInsertion (f' r) (vectorInsertion (e r) F) from
      funext fun l => by simp [Finset.sum_apply]]
  simp only [comap_add, hsum, comap_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)
  · rw [hpar F hF, hpar _ (vectorInsertion_mem _ hF)]
  · rw [hline _ (vectorInsertion_mem _ hF)]
    exact congrFun (congrArg (comap L) (funext fun l =>
      (vectorInsertion_comm hF (fun y => (hdeg r y).1) (hdeg' r) l).symm)) k

end QuantisationTheory.BVBFV
