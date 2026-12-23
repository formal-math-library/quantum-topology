import Canon.Other.Proofs.Lemmas.Category.Center.CyclotomicEntries
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.SlideTrace
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.RotationTrace
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.RotationTwist
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SwapShear

/-!
# Indicators in the cyclotomic field of the exponent

For a spherical fusion category `C` over `ℂ` with Frobenius–Schur exponent `N`, the dimension of
`C` lies in every subfield with the `N`-th roots of unity, complex conjugation fixes it and
dualises one index of the double braidings of the centre, and these are orthogonal.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsSpherical C] [IsFusionCategory ℂ C] [IsFusionCategory ℂ (DrinfeldCenter C)]
  [Finite (SimpleClass (DrinfeldCenter C))]

omit [Finite (SimpleClass (DrinfeldCenter C))] in
/-- The dimension of the category is not zero and complex conjugation fixes it. -/
theorem globalDim_ne_zero_and_conj :
    globalDim ℂ C ≠ 0 ∧ (starRingEnd ℂ) (globalDim ℂ C) = globalDim ℂ C := by
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  obtain ⟨r, hr, h⟩ := exists_pos_map_sum_qdim_sq (k := ℂ) (C := DrinfeldCenter C)
    (RingHom.id ℂ) (RingHom.id ℂ) (fun W => qdim ℂ W.rep) (fun W => by rw [hP]; exact rfl)
  refine ⟨globalDim_ne_zero_of_charZero ℂ (C := C), Complex.conj_eq_iff_im.2 ?_⟩
  have h1 : globalDim ℂ C ^ 2 = (r : ℂ) := by
    rw [← globalDim_eq_sq, globalDim_eq_sum_qdim_sq (k := ℂ) (C := DrinfeldCenter C), ← h,
      RingHom.id_apply]
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h1
  rw [sq, Complex.mul_im, Complex.ofReal_im] at him
  rw [sq, Complex.mul_re, Complex.ofReal_re] at hre
  by_contra hne
  obtain h | h := mul_eq_zero.1 (show (globalDim ℂ C).re * (globalDim ℂ C).im = 0 by linarith)
  · rw [h, zero_mul, zero_sub] at hre
    nlinarith [mul_self_nonneg (globalDim ℂ C).im]
  · exact hne h

/-- The matrix of the traces of the double braidings of the centre is invertible. -/
theorem isUnit_hopfLinkScalar_matrix :
    IsUnit (Matrix.of fun X Y : SimpleClass (DrinfeldCenter C) =>
      hopfLinkScalar ℂ X.rep Y.rep) := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have h := isUnit_sMatrix_center (C := C)
  rw [hP] at h
  exact h

/-- Complex conjugation dualises one index of the double braidings of the centre. -/
theorem conj_hopfLinkScalar_rep (X Y : SimpleClass (DrinfeldCenter C)) :
    (starRingEnd ℂ) (hopfLinkScalar ℂ X.rep Y.rep) =
      hopfLinkScalar ℂ X.rep (GrothendieckRing.dualClass ℂ Y).rep := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have h := map_sMatrix_conj (k := ℂ) (C := DrinfeldCenter C) (RingHom.id ℂ) (RingHom.id ℂ)
    (sMatrix ℂ (DrinfeldCenter C)) (fun X Y => by rw [hP]; exact rfl) X Y
  exact h

/-- The double braidings of the centre, with one index dualised, are orthogonal. -/
theorem sum_hopfLinkScalar_dualClass_mul
    (X Z : SimpleClass (DrinfeldCenter C)) [Decidable (X = Z)] :
    ∑ Y : SimpleClass (DrinfeldCenter C),
      hopfLinkScalar ℂ X.rep (GrothendieckRing.dualClass ℂ Y).rep *
        hopfLinkScalar ℂ Y.rep Z.rep = if X = Z then globalDim ℂ C ^ 2 else 0 := by
  classical
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hS : IsUnit (sMatrix ℂ (DrinfeldCenter C)) := by
    exact isUnit_hopfLinkScalar_matrix (C := C)
  have hS' : IsUnit (letI P := RibbonCategory.pivotalCategory (C := DrinfeldCenter C)
      sMatrix ℂ (DrinfeldCenter C)) := by
    rw [hP]; exact hS
  have h := sMatrix_mul_self_apply hS' (GrothendieckRing.dualClass ℂ X) Z
  have hd := sMatrix_dualClass_left (k := ℂ) (C := DrinfeldCenter C) hS'
  rw [hP] at h hd
  rw [Matrix.mul_apply, globalDim_eq_sq, GrothendieckRing.dualClass_dualClass] at h
  have e : ∀ Y, hopfLinkScalar ℂ X.rep (GrothendieckRing.dualClass ℂ Y).rep =
      sMatrix ℂ (DrinfeldCenter C) (GrothendieckRing.dualClass ℂ X) Y := fun Y => by
    rw [hd]
    exact rfl
  simp only [e]
  exact h.trans (by split <;> simp_all)

variable {K : Subfield ℂ} (hK : ∀ μ : ℂ, μ ^ fsExponent ℂ C = 1 → μ ∈ K)

include hK in
/-- The dimension of the category lies in the field of the roots of unity of the exponent. -/
theorem globalDim_mem : globalDim ℂ C ∈ K := by
  rw [← sum_inv_balancing_mul_qdim_sq]
  exact sum_mem fun W _ => mul_mem (inv_mem (endScalar_balancing_mem_of_fsExponent K hK W))
    (pow_mem (qdim_fst_mem_of_fsExponent K hK W) 2)

end Canon.DrinfeldCenter

namespace Canon.FSRotation

universe w v u

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (DrinfeldCenter C)]

omit [IsAlgClosed k] [IsSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (DrinfeldCenter C)] [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategory C] [Linear k C] [MonoidalLinear k C] in
/-- The inverse of the shift is the shift with the two lengths exchanged. -/
theorem shiftIso_inv_eq (V : C) (m l : ℕ) : (shiftIso V m l).inv = (shiftIso V l m).hom := by
  rw [← cancel_epi (shiftIso V m l).hom, Iso.hom_inv_id, shiftIso_eq V m l rfl,
    shiftIso_eq V l m (c := m + l) (Nat.add_comm l m)]
  simp

omit [IsSpherical C] [IsFusionCategory k C] [IsFusionCategory k (DrinfeldCenter C)]
  [IsAlgClosed k] in
/-- The trace of a rotation depends only on the isomorphism class of the object of the centre. -/
theorem trace_rotationPow_congr {X Y : DrinfeldCenter C} (e : X ≅ Y) (V : C) (n : ℕ) (l : ℤ) :
    LinearMap.trace k _ (rotationPow k X V n l) = LinearMap.trace k _ (rotationPow k Y V n l) := by
  have hi : e.inv.f ≫ e.hom.f = 𝟙 Y.1 := congrArg (fun f => f.f) e.inv_hom_id
  have hi' : e.hom.f ≫ e.inv.f = 𝟙 X.1 := congrArg (fun f => f.f) e.hom_inv_id
  let E : (Y.1 ⟶ tensorPow V n) ≃ₗ[k] (X.1 ⟶ tensorPow V n) :=
    LinearEquiv.ofLinearMap (Linear.leftComp k _ e.hom.f) (Linear.leftComp k _ e.inv.f)
      (LinearMap.ext fun f => by simp [← Category.assoc, hi'])
      (LinearMap.ext fun f => by simp [← Category.assoc, hi])
  rw [← LinearMap.trace_conj' (rotationPow k Y V n l) E]
  congr 1
  refine LinearMap.ext fun f => ?_
  rw [LinearEquiv.conj_apply_apply]
  obtain ⟨g, rfl⟩ := E.surjective f
  rw [LinearEquiv.symm_apply_apply]
  exact rotationPow_naturality k e.hom V n l g

omit [IsSpherical C] [IsFusionCategory k C] in
/-- A full turn multiplies the trace at a simple object of the centre by its inverse balancing. -/
theorem trace_rotationPow_add_self (W : SimpleClass (DrinfeldCenter C)) (V : C) {m : ℕ}
    (hm : 0 < m) (l : ℤ) :
    LinearMap.trace k _ (rotationPow k W.rep V m (l + m)) =
      (endScalar k (DrinfeldCenter.balancing W.rep).hom)⁻¹ *
        LinearMap.trace k _ (rotationPow k W.rep V m l) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set t := endScalar k (DrinfeldCenter.balancing W.rep).hom
  have hinv : (DrinfeldCenter.balancing W.rep).inv.f = t⁻¹ • 𝟙 W.rep.1 := by
    have h : (DrinfeldCenter.balancing W.rep).hom = t • 𝟙 W.rep := (endScalar_smul_id _).symm
    have ht : t ≠ 0 := fun h0 => id_nonzero W.rep (by
      rw [← (DrinfeldCenter.balancing W.rep).hom_inv_id, h, h0, zero_smul, Limits.zero_comp])
    have h' : (DrinfeldCenter.balancing W.rep).inv = t⁻¹ • 𝟙 W.rep := by
      rw [← cancel_epi (DrinfeldCenter.balancing W.rep).hom, Iso.hom_inv_id, h, Linear.smul_comp,
        Category.id_comp, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [h']
    rfl
  have hturn : rotationPow k W.rep V (n + 1) ((n + 1 : ℕ) : ℤ) = t⁻¹ • LinearMap.id :=
    LinearMap.ext fun f => by
      change (rotateForward k W.rep V (n + 1) ^ (n + 1)) f = _
      rw [rotateForward_pow_self_apply, selfLoop_eq_balancing_inv, hinv, Linear.smul_comp,
        Category.id_comp]
      rfl
  rw [rotationPow_add, hturn, mul_smul_comm, map_smul, smul_eq_mul]
  rfl

/-- The double braidings exchange the rotations by `(m, -l)` and `(l, m)`. -/
theorem sum_trace_rotationPow_mul_hopfLinkScalar [Finite (SimpleClass (DrinfeldCenter C))]
    (V : C) (m l : ℕ) (Y : SimpleClass (DrinfeldCenter C)) :
    ∑ W : SimpleClass (DrinfeldCenter C),
        LinearMap.trace k _ (rotationPow k W.rep V m (-(l : ℤ))) *
          hopfLinkScalar k W.rep Y.rep =
      globalDim k C * LinearMap.trace k _
        (rotationPow k (GrothendieckRing.dualClass k Y).rep V l (m : ℤ)) := by
  have hb : ∀ W : DrinfeldCenter C, rotationPow k W V m (-(l : ℤ)) =
      DrinfeldCenter.blockBackward k W (shiftIso V m l).inv := fun W => by
    rw [← rotateBackward_pow_eq_blockBackward]
    rcases l with _ | l
    · exact (pow_zero (rotateForward k W V m)).trans (pow_zero _).symm
    · rfl
  have h := DrinfeldCenter.sum_hopfLinkScalar_mul_trace_blockBackward (k := k) Y.rep
    (shiftIso V m l).inv
  rw [shiftIso_inv_eq V m l, ← rotateForward_pow_eq_blockForward] at h
  obtain ⟨e⟩ := (GrothendieckRing.dualClass_eq_iff k Y (GrothendieckRing.dualClass k Y)).1 rfl
  rw [← trace_rotationPow_congr e]
  refine Eq.trans (Finset.sum_congr rfl fun W _ => ?_) h
  rw [hb, shiftIso_inv_eq, mul_comm]

end General

section Complex

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsSpherical C] [IsFusionCategory ℂ C] [IsFusionCategory ℂ (DrinfeldCenter C)]
  [Finite (SimpleClass (DrinfeldCenter C))]

/-- The traces of the rotations at the simple objects of the centre lie in every subfield with
the roots of unity of the order of the Frobenius–Schur exponent. -/
theorem trace_rotationPow_mem {K : Subfield ℂ}
    (hK : ∀ μ : ℂ, μ ^ fsExponent ℂ C = 1 → μ ∈ K) (W : SimpleClass (DrinfeldCenter C)) (V : C)
    (m : ℕ) (l : ℤ) : LinearMap.trace ℂ _ (rotationPow ℂ W.rep V m l) ∈ K := by
  classical
  refine mem_subfield_of_swap_shear K DrinfeldCenter.isUnit_hopfLinkScalar_matrix
    (DrinfeldCenter.hopfLinkScalar_mem_of_fsExponent K hK) (DrinfeldCenter.globalDim_mem hK)
    (globalDim_ne_zero_of_charZero ℂ)
    (Function.Involutive.toPerm (GrothendieckRing.dualClass ℂ (C := DrinfeldCenter C))
      (GrothendieckRing.dualClass_dualClass ℂ))
    (θ := fun W => (endScalar ℂ (DrinfeldCenter.balancing W.rep).hom)⁻¹)
    (fun W => inv_mem (DrinfeldCenter.endScalar_balancing_mem_of_fsExponent K hK W))
    (fun W => inv_ne_zero fun h0 => by
      have h := DrinfeldCenter.endScalar_balancing_pow_fsExponent W
      rw [h0, zero_pow DrinfeldCenter.fsExponent_pos.ne'] at h
      exact zero_ne_one h)
    (fun m l W => LinearMap.trace ℂ _ (rotationPow ℂ W.rep V m l))
    (fun m l Y => sum_trace_rotationPow_mul_hopfLinkScalar V m l Y)
    (fun m l W hm => trace_rotationPow_add_self W V hm l) (fun m W => ?_) m l W
  change LinearMap.trace ℂ _ (rotateForward ℂ W.rep V m ^ 0) ∈ K
  rw [pow_zero, Module.End.one_eq_id, LinearMap.trace_id]
  exact natCast_mem K _

/-- At the empty power complex conjugation reverses the steps. -/
theorem conj_trace_rotationPow_zero_simple (W : SimpleClass (DrinfeldCenter C)) (V : C) (j : ℕ) :
    (starRingEnd ℂ) (LinearMap.trace ℂ _ (rotationPow ℂ W.rep V 0 j)) =
      LinearMap.trace ℂ _ (rotationPow ℂ W.rep V 0 (-j : ℤ)) := by
  classical
  obtain ⟨h0, hreal⟩ := DrinfeldCenter.globalDim_ne_zero_and_conj (C := C)
  refine conj_swap_zero DrinfeldCenter.isUnit_hopfLinkScalar_matrix h0 hreal
    (Function.Involutive.toPerm (GrothendieckRing.dualClass ℂ (C := DrinfeldCenter C))
      (GrothendieckRing.dualClass_dualClass ℂ))
    (fun s => GrothendieckRing.dualClass_dualClass ℂ s) DrinfeldCenter.conj_hopfLinkScalar_rep
    (fun X Z => DrinfeldCenter.sum_hopfLinkScalar_dualClass_mul X Z)
    (fun m l W => LinearMap.trace ℂ _ (rotationPow ℂ W.rep V m l))
    (fun m l Y => sum_trace_rotationPow_mul_hopfLinkScalar V m l Y) (fun m W => ?_) j W
  change (starRingEnd ℂ) (LinearMap.trace ℂ _ (rotateForward ℂ W.rep V m ^ 0)) =
    LinearMap.trace ℂ _ (rotateForward ℂ W.rep V m ^ 0)
  rw [pow_zero, Module.End.one_eq_id, LinearMap.trace_id, map_natCast]

end Complex

end Canon.FSRotation
