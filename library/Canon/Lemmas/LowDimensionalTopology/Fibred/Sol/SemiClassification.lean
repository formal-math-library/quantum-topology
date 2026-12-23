/-
When two semi-bundle groups of Sol type are isomorphic.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.SemiBundle

/-!
# Classification of semi-bundle groups of Sol type

An isomorphism keeps the lattice and permutes the two classes of reflections of the infinite
dihedral quotient, so after an inner change its matrix intertwines the two pairs of reflections.
Hence the gluings, or one and the inverse of the other, differ by signs of rows and columns, and
conversely such changes of signs are isomorphisms.

## Main definitions

* `LowDimensionalTopology.Sol.semiTest`: the test.

## Main results

* `LowDimensionalTopology.Sol.nonempty_semi_iso_iff`: the classification.
* `LowDimensionalTopology.Sol.isEmpty_bundle_semi_iso`: bundles and semi-bundles differ.
-/

open Matrix Multiplicative NormalSurfaces.Conjugacy DihedralGroup

namespace LowDimensionalTopology.Sol

/-- A diagonal matrix of signs. -/
def IsSignMatrix (D : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ e f : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ D = !![e, 0; 0, f]

/-- An invertible matrix commuting with a reflection of the axes is a matrix of signs. -/
theorem isSignMatrix_of_commute {D : Matrix (Fin 2) (Fin 2) ℤ} (hd : IsUnit D.det)
    (h : D * reflMat = reflMat * D) : IsSignMatrix D := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [reflMat, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have e01 : D 0 1 = 0 := by omega
  have e10 : D 1 0 = 0 := by omega
  rw [det_fin_two, e01, e10, mul_zero, sub_zero, IsUnit.mul_iff, Int.isUnit_iff,
    Int.isUnit_iff] at hd
  exact ⟨D 0 0, D 1 1, hd.1, hd.2, (eta_fin_two D).trans (by rw [e01, e10])⟩

/-- A matrix of signs is an involution. -/
theorem IsSignMatrix.sq {D : Matrix (Fin 2) (Fin 2) ℤ} (h : IsSignMatrix D) : D * D = 1 := by
  obtain ⟨e, f, he, hf, rfl⟩ := h
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> decide

/-- The negative of a matrix of signs is one. -/
theorem IsSignMatrix.det_smul {D : Matrix (Fin 2) (Fin 2) ℤ} (h : IsSignMatrix D) {c : ℤ}
    (hc : c = 1 ∨ c = -1) : IsSignMatrix (c • D) := by
  obtain ⟨e, f, he, hf, rfl⟩ := h
  refine ⟨c * e, c * f, ?_, ?_, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> simp
  · rcases hc with rfl | rfl <;> rcases hf with rfl | rfl <;> simp

/-- The sixteen changes of the signs of rows and columns. -/
def signVariants (a : Quad) : List Quad :=
  ([1, -1] : List ℤ).flatMap fun e₁ => ([1, -1] : List ℤ).flatMap fun f₁ =>
    ([1, -1] : List ℤ).flatMap fun e₂ => ([1, -1] : List ℤ).map fun f₂ =>
      (e₁ * a.1 * e₂, e₁ * a.2.1 * f₂, f₁ * a.2.2.1 * e₂, f₁ * a.2.2.2 * f₂)

/-- Membership among the changes of signs. -/
theorem mem_signVariants {a b : Quad} : b ∈ signVariants a ↔
    ∃ D₁ D₂, IsSignMatrix D₁ ∧ IsSignMatrix D₂ ∧ matrixOf b = D₁ * matrixOf a * D₂ := by
  have key : ∀ e₁ f₁ e₂ f₂ : ℤ, !![e₁, 0; 0, f₁] * matrixOf a * !![e₂, 0; 0, f₂] =
      matrixOf (e₁ * a.1 * e₂, e₁ * a.2.1 * f₂, f₁ * a.2.2.1 * e₂, f₁ * a.2.2.2 * f₂) :=
    fun e₁ f₁ e₂ f₂ => by simp [matrixOf]
  simp only [signVariants, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨e₁, he₁, f₁, hf₁, e₂, he₂, f₂, hf₂, rfl⟩
    exact ⟨_, _, ⟨e₁, f₁, he₁, hf₁, rfl⟩, ⟨e₂, f₂, he₂, hf₂, rfl⟩, (key e₁ f₁ e₂ f₂).symm⟩
  · rintro ⟨_, _, ⟨e₁, f₁, he₁, hf₁, rfl⟩, ⟨e₂, f₂, he₂, hf₂, rfl⟩, h⟩
    rw [key] at h
    refine ⟨e₁, he₁, f₁, hf₁, e₂, he₂, f₂, hf₂, ?_⟩
    have e := congrArg entriesOf h
    simpa [entriesOf, matrixOf] using e.symm

/-- Whether two gluings give isomorphic groups. -/
def semiTest (p : Quad × Quad) : Bool :=
  decide (p.2 ∈ signVariants p.1 ∨
    p.2 ∈ signVariants (p.1.2.2.2, -p.1.2.1, -p.1.2.2.1, p.1.1))

/-- The test in terms of matrices. -/
theorem semiTest_iff {a b : Quad} (ha : (matrixOf a).det = 1 ∨ (matrixOf a).det = -1) :
    semiTest (a, b) = true ↔ ∃ D₁ D₂, IsSignMatrix D₁ ∧ IsSignMatrix D₂ ∧
      (matrixOf b = D₁ * matrixOf a * D₂ ∨
        matrixOf b = D₁ * signedInverse (matrixOf a) * D₂) := by
  have hc : (matrixOf a).det * (matrixOf a).det = 1 := by rcases ha with h | h <;> simp [h]
  rw [semiTest, decide_eq_true_eq, mem_signVariants, mem_signVariants, matrixOf_adjugate]
  constructor
  · rintro (⟨D₁, D₂, h1, h2, h⟩ | ⟨D₁, D₂, h1, h2, h⟩)
    · exact ⟨D₁, D₂, h1, h2, Or.inl h⟩
    · refine ⟨(matrixOf a).det • D₁, D₂, h1.det_smul ha, h2, Or.inr ?_⟩
      rw [h, signedInverse, smul_mul_smul_comm, hc, one_smul]
  · rintro ⟨D₁, D₂, h1, h2, h | h⟩
    · exact Or.inl ⟨D₁, D₂, h1, h2, h⟩
    · refine Or.inr ⟨(matrixOf a).det • D₁, D₂, h1.det_smul ha, h2, ?_⟩
      rw [h, signedInverse, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]

variable {H : Type*} [Group H] {φ ψ : Matrix (Fin 2) (Fin 2) ℤ} {x y u w : H}

/-- A Klein bottle relation with the signs changed. -/
theorem klein_signs {x y : H} (h : x * y * x⁻¹ = y⁻¹) {e f : ℤ} (he : e = 1 ∨ e = -1)
    (hf : f = 1 ∨ f = -1) : x ^ e * y ^ f * (x ^ e)⁻¹ = (y ^ f)⁻¹ := by
  have h' : x⁻¹ * y * x = y⁻¹ := by
    rw [← _root_.inv_inj, inv_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h]
    group
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      simp only [_root_.zpow_one, zpow_neg, inv_inv]
  · exact h
  · rw [← conj_inv, h, inv_inv]
  · exact h'
  · rw [show x⁻¹ * y⁻¹ * x = (x⁻¹ * y * x)⁻¹ by group, h', inv_inv]

/-- The squares of a Klein bottle relation commute with the fibre. -/
theorem klein_commute {x y : H} (h : x * y * x⁻¹ = y⁻¹) : Commute (x * x) y := by
  refine mul_inv_eq_iff_eq_mul.1 ?_
  rw [show x * x * y * (x * x)⁻¹ = x * (x * y * x⁻¹) * x⁻¹ by group, h, ← conj_inv, h, inv_inv]

/-- Changes of signs keep the relations. -/
theorem SemiRelations.signs (h : SemiRelations ψ x y u w) {e₁ f₁ e₂ f₂ : ℤ}
    (he₁ : e₁ = 1 ∨ e₁ = -1) (hf₁ : f₁ = 1 ∨ f₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (hf₂ : f₂ = 1 ∨ f₂ = -1) (hm : !![e₁, 0; 0, f₁] * φ = ψ * !![e₂, 0; 0, f₂]) :
    SemiRelations φ (x ^ e₁) (y ^ f₁) (u ^ e₂) (w ^ f₂) := by
  have m00 := congrFun (congrFun hm 0) 0
  have m01 := congrFun (congrFun hm 0) 1
  have m10 := congrFun (congrFun hm 1) 0
  have m11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at m00 m01 m10 m11
  have hc := klein_commute h.left
  refine ⟨klein_signs h.left he₁ hf₁, klein_signs h.right he₂ hf₂, ?_, ?_⟩
  · rw [← (Commute.refl u).mul_zpow, h.square, (hc.zpow_zpow _ _).mul_zpow,
      ← (Commute.refl x).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, m00, m10]
  · rw [h.side, (hc.zpow_zpow _ _).mul_zpow,
      ← (Commute.refl x).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, m01, m11]

/-- Exchanging the two Klein bottles inverts the gluing. -/
theorem SemiRelations.swap (h : SemiRelations ψ x y u w) (hm : ψ * φ = 1) :
    SemiRelations φ u w x y := by
  have m00 := congrFun (congrFun hm 0) 0
  have m01 := congrFun (congrFun hm 0) 1
  have m10 := congrFun (congrFun hm 1) 0
  have m11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at m00 m01 m10 m11
  have hc := klein_commute h.left
  refine ⟨h.right, h.left, ?_, ?_⟩
  all_goals
    rw [h.square, h.side, (hc.zpow_zpow _ _).mul_zpow, (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_assoc, ← mul_assoc _ _ (y ^ _),
      ((hc.zpow_zpow _ _).symm).eq, mul_assoc, ← zpow_add, ← mul_assoc, ← zpow_add]
  · rw [m00, m10, _root_.zpow_one, zpow_zero, mul_one]
  · rw [m01, m11, _root_.zpow_one, zpow_zero, one_mul]

/-- Changing signs gives an isomorphism. -/
theorem nonempty_iso_of_signs {a b : Quad} {D₁ D₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : IsSignMatrix D₁) (h₂ : IsSignMatrix D₂) (hm : matrixOf b = D₁ * matrixOf a * D₂) :
    Nonempty (listedGroup (semiPresentation a) ≃* listedGroup (semiPresentation b)) := by
  have hm1 : D₁ * matrixOf a = matrixOf b * D₂ := by rw [hm, mul_assoc _ D₂, h₂.sq, mul_one]
  have hm2 : D₁ * matrixOf b = matrixOf a * D₂ := by
    rw [hm, ← mul_assoc, ← mul_assoc, h₁.sq, one_mul]
  obtain ⟨e₁, f₁, he₁, hf₁, rfl⟩ := h₁
  obtain ⟨e₂, f₂, he₂, hf₂, rfl⟩ := h₂
  obtain ⟨F, hF0, hF1, hF2, hF3⟩ := exists_semiHom (a := a)
    ((semiRelations_gen (a := b)).signs he₁ hf₁ he₂ hf₂ hm1)
  obtain ⟨K, hK0, hK1, hK2, hK3⟩ := exists_semiHom (a := b)
    ((semiRelations_gen (a := a)).signs he₁ hf₁ he₂ hf₂ hm2)
  have sq : ∀ {G : Type} [Group G] (g : G) {e : ℤ}, e = 1 ∨ e = -1 → (g ^ e) ^ e = g := by
    intro G _ g e he
    rcases he with rfl | rfl <;> simp [zpow_neg]
  refine ⟨MonoidHom.toMulEquiv F K (hom_ext_gen fun k hk => ?_) (hom_ext_gen fun k hk => ?_)⟩
  all_goals
    have hk4 : k < 4 := hk
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    interval_cases k
  · rw [hF0, map_zpow, hK0, sq _ he₁]
  · rw [hF1, map_zpow, hK1, sq _ hf₁]
  · rw [hF2, map_zpow, hK2, sq _ he₂]
  · rw [hF3, map_zpow, hK3, sq _ hf₂]
  · rw [hK0, map_zpow, hF0, sq _ he₁]
  · rw [hK1, map_zpow, hF1, sq _ hf₁]
  · rw [hK2, map_zpow, hF2, sq _ he₂]
  · rw [hK3, map_zpow, hF3, sq _ hf₂]

/-- Exchanging the two sides gives an isomorphism. -/
theorem nonempty_iso_of_inverse {a b : Quad} (hm : matrixOf b * matrixOf a = 1)
    (hm' : matrixOf a * matrixOf b = 1) :
    Nonempty (listedGroup (semiPresentation a) ≃* listedGroup (semiPresentation b)) := by
  obtain ⟨F, hF0, hF1, hF2, hF3⟩ := exists_semiHom (a := a)
    ((semiRelations_gen (a := b)).swap hm)
  obtain ⟨K, hK0, hK1, hK2, hK3⟩ := exists_semiHom (a := b)
    ((semiRelations_gen (a := a)).swap hm')
  refine ⟨MonoidHom.toMulEquiv F K (hom_ext_gen fun k hk => ?_) (hom_ext_gen fun k hk => ?_)⟩
  all_goals
    have hk4 : k < 4 := hk
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    interval_cases k
  exacts [by rw [hF0, hK2], by rw [hF1, hK3], by rw [hF2, hK0], by rw [hF3, hK1],
    by rw [hK0, hF2], by rw [hK1, hF3], by rw [hK2, hF0], by rw [hK3, hF1]]

/-- An automorphism of the infinite dihedral group keeps or exchanges the two reflections, up to
conjugation. -/
theorem exists_conj_reflections (qe : DihedralGroup 0 ≃* DihedralGroup 0) :
    ∃ x : DihedralGroup 0,
      (x * qe (sr 0) * x⁻¹ = sr 0 ∧ x * qe (sr 1) * x⁻¹ = sr 1) ∨
        (x * qe (sr 0) * x⁻¹ = sr 1 ∧ x * qe (sr 1) * x⁻¹ = sr 0) := by
  have hrefl : ∀ k : ZMod 0, ∃ i : ℤ, qe (sr k) = sr (Int.cast i : ZMod 0) := fun k => by
    cases hq : qe (sr k) with
    | sr i => exact ⟨i, rfl⟩
    | r i =>
      exfalso
      have e : qe (sr k * sr k) = r i * r i := by rw [map_mul, hq]
      rw [sr_mul_self, map_one, r_mul_r] at e
      have hi : i + i = 0 := (DihedralGroup.r.inj (e.trans rfl)).symm
      change ℤ at i
      have hi0 : i = 0 := by
        have : i + i = (0 : ℤ) := hi
        omega
      subst hi0
      exact absurd (qe.injective (hq.trans (map_one qe).symm)) (fun h => by cases h)
  obtain ⟨i, hi⟩ := hrefl 0
  obtain ⟨j, hj⟩ := hrefl 1
  have hr : qe (r 1) = r (Int.cast (j - i : ℤ) : ZMod 0) := by
    rw [show (r 1 : DihedralGroup 0) = sr 0 * sr 1 by simp, map_mul, hi, hj, sr_mul_sr,
      Int.cast_sub]
  have hunit : j - i = 1 ∨ j - i = -1 := by
    cases hq : qe.symm (r 1) with
    | sr m =>
      exfalso
      have e := congrArg qe.symm (r_mul_r (1 : ZMod 0) 1)
      rw [map_mul, hq, sr_mul_self] at e
      have e' : qe.symm (r (1 + 1)) = qe.symm 1 := by rw [← e, map_one]
      have := DihedralGroup.r.inj (qe.symm.injective e')
      exact absurd this (by decide)
    | r m =>
      have e : qe (r m) = r 1 := by rw [← hq, qe.apply_symm_apply]
      rw [show (r m : DihedralGroup 0) = r 1 ^ (show ℤ from m) by rw [r_one_zpow]; rfl,
        map_zpow, hr] at e
      have : (show ℤ from m) * (j - i) = 1 := by
        have e2 := DihedralGroup.r.inj ((r_zpow _ _).symm.trans e)
        simp at e2
        rw [mul_comm]
        exact e2
      exact (Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at this))
  have conjr : ∀ k l : ℤ, r (Int.cast k : ZMod 0) * sr (Int.cast l : ZMod 0)
      * (r (Int.cast k : ZMod 0))⁻¹ =
      sr (Int.cast (l - 2 * k : ℤ) : ZMod 0) := fun k l => by
    rw [inv_r, r_mul_sr, sr_mul_r]
    push_cast
    congr 1
    ring
  have conjs : ∀ l : ℤ, sr (0 : ZMod 0) * sr (Int.cast l : ZMod 0) * (sr (0 : ZMod 0))⁻¹ =
      sr (Int.cast (-l : ℤ) : ZMod 0) := fun l => by
    rw [inv_sr, sr_mul_sr, r_mul_sr]
    push_cast
    congr 1
    ring
  have both : ∀ k l : ℤ, (sr (0 : ZMod 0) * r (Int.cast k : ZMod 0)) * sr (Int.cast l : ZMod 0) *
      (sr (0 : ZMod 0) * r (Int.cast k : ZMod 0))⁻¹ = sr (Int.cast (-(l - 2 * k) : ℤ) : ZMod 0)
          := fun k l => by
    rw [← conjs, ← conjr, _root_.mul_inv_rev]
    simp only [mul_assoc]
  rw [hi, hj]
  rcases Int.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hunit with hu | hu
  · exact ⟨r (Int.cast k : ZMod 0),
      Or.inl ⟨by rw [conjr, show i - 2 * k = 0 by omega, Int.cast_zero],
      by rw [conjr, show j - 2 * k = 1 by omega, Int.cast_one]⟩⟩
  · exact ⟨sr 0 * r (Int.cast k : ZMod 0),
      Or.inl ⟨by rw [both, show -(i - 2 * k) = 0 by omega, Int.cast_zero],
      by rw [both, show -(j - 2 * k) = 1 by omega, Int.cast_one]⟩⟩
  · exact ⟨sr 0 * r (Int.cast (k + 1 : ℤ) : ZMod 0), Or.inr
      ⟨by rw [both, show -(i - 2 * (k + 1)) = 1 by omega, Int.cast_one],
        by rw [both, show -(j - 2 * (k + 1)) = 0 by omega, Int.cast_zero]⟩⟩
  · exact ⟨r (Int.cast k : ZMod 0),
      Or.inr ⟨by rw [conjr, show i - 2 * k = 1 by omega, Int.cast_one],
      by rw [conjr, show j - 2 * k = 0 by omega, Int.cast_zero]⟩⟩

/-- **Two semi-bundle groups of Sol type are isomorphic exactly when the test accepts.** -/
theorem nonempty_semi_iso_iff {a b : Quad} (ha : IsSemiData a) (hb : IsSemiData b) :
    Nonempty (listedGroup (semiPresentation a) ≃* listedGroup (semiPresentation b)) ↔
      semiTest (a, b) = true := by
  rw [semiTest_iff ha.1]
  obtain ⟨hi1, hi2⟩ := signedInverse_spec ha.1
  obtain ⟨hj1, hj2⟩ := signedInverse_spec hb.1
  constructor
  · rintro ⟨e⟩
    obtain ⟨ι, π, act, h, hA, hA', -, -⟩ := exists_semiExtension ha
    obtain ⟨ι', π', act', h', hB, hB', -, -⟩ := exists_semiExtension hb
    obtain ⟨M, qe, hdet, -, -, hint⟩ := h.exists_intertwiner h' e
    obtain ⟨x, hx⟩ := exists_conj_reflections qe
    have hcx : act' x⁻¹ * act' x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hint' : ∀ q, act' x * M * act q = act' (x * qe q * x⁻¹) * (act' x * M) := fun q => by
      rw [mul_assoc, hint, map_mul, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (act' x⁻¹), hcx, one_mul]
    set M' := act' x * M
    have hu : IsUnit M'.det := by
      rw [det_mul]
      exact (isUnit_det_act act' x).mul (Int.isUnit_iff.2 hdet)
    have h0 := hint' (sr 0)
    have h1 := hint' (sr 1)
    rw [hA] at h0
    rw [hA'] at h1
    have hua : IsUnit (matrixOf a).det := Int.isUnit_iff.2 ha.1
    have hub : IsUnit (signedInverse (matrixOf b)).det :=
      (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hj1)
    rcases hx with ⟨x0, x1⟩ | ⟨x0, x1⟩
    · rw [x0, hB] at h0
      rw [x1, hB'] at h1
      have s1 : IsSignMatrix M' := isSignMatrix_of_commute hu h0
      have s2 : IsSignMatrix (signedInverse (matrixOf b) * M' * matrixOf a) := by
        refine isSignMatrix_of_commute ?_ ?_
        · rw [det_mul, det_mul]; exact (hub.mul hu).mul hua
        · calc _ = signedInverse (matrixOf b) * (M' * secondRefl (matrixOf a)) * matrixOf a := by
                simp only [secondRefl, mul_assoc, hi1, mul_one]
            _ = _ := by
                rw [h1]; simp only [secondRefl, ← mul_assoc, hj1, one_mul]
      refine ⟨M', _, s1, s2, Or.inl ?_⟩
      calc matrixOf b = matrixOf b * ((signedInverse (matrixOf b) * M' * matrixOf a) *
            (signedInverse (matrixOf b) * M' * matrixOf a)) := by rw [s2.sq, mul_one]
        _ = _ := by simp only [← mul_assoc, hj2, one_mul]
    · rw [x0, hB'] at h0
      rw [x1, hB] at h1
      have s1 : IsSignMatrix (signedInverse (matrixOf b) * M') := by
        refine isSignMatrix_of_commute ?_ ?_
        · rw [det_mul]; exact hub.mul hu
        · rw [mul_assoc, h0]; simp only [secondRefl, ← mul_assoc, hj1, one_mul]
      have s2 : IsSignMatrix (M' * matrixOf a) := by
        refine isSignMatrix_of_commute ?_ ?_
        · rw [det_mul]; exact hu.mul hua
        · calc M' * matrixOf a * reflMat = M' * secondRefl (matrixOf a) * matrixOf a := by
                simp only [secondRefl, mul_assoc, hi1, mul_one]
            _ = _ := by rw [h1, mul_assoc]
      refine ⟨M' * matrixOf a, signedInverse (matrixOf b) * M', s2, s1, Or.inr ?_⟩
      calc matrixOf b = matrixOf b * ((signedInverse (matrixOf b) * M') *
            (signedInverse (matrixOf b) * M')) := by rw [s1.sq, mul_one]
        _ = M' * (signedInverse (matrixOf b) * M') := by simp only [← mul_assoc, hj2, one_mul]
        _ = _ := by rw [mul_assoc M' (matrixOf a), hi2, mul_one]
  · rintro ⟨D₁, D₂, h₁, h₂, hm | hm⟩
    · exact nonempty_iso_of_signs h₁ h₂ hm
    · let c : Quad := entriesOf (signedInverse (matrixOf a))
      have hc : matrixOf c = signedInverse (matrixOf a) := matrixOf_entriesOf _
      obtain ⟨e₁⟩ := nonempty_iso_of_inverse (a := a) (b := c) (by rw [hc, hi1]) (by rw [hc, hi2])
      obtain ⟨e₂⟩ := nonempty_iso_of_signs (a := c) (b := b) h₁ h₂ (by rw [hm, hc])
      exact ⟨e₁.trans e₂⟩

/-- **A bundle group and a semi-bundle group of Sol type are not isomorphic.** -/
theorem isEmpty_bundle_semi_iso {a b : Quad} (ha : IsBundleData a) (hb : IsSemiData b) :
    IsEmpty (listedGroup (bundlePresentation a) ≃* listedGroup (semiPresentation b)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ι, π, act, h, -⟩ := exists_bundleExtension ha
  obtain ⟨ι', π', act', h', -⟩ := exists_semiExtension hb
  obtain ⟨-, qe, -⟩ := h.exists_intertwiner h' e
  have hc := (Commute.all (qe.symm (sr 0)) (qe.symm (sr 1))).map qe.toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hc
  have := hc.eq
  simp at this

end LowDimensionalTopology.Sol
