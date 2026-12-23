import Canon.Lemmas.QuantumAffine.CategoryO.NormalForm
import Canon.Lemmas.QuantumAffine.CategoryO.Triangular
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples
import Canon.Lemmas.QuantumAffine.LoopExistence.SeedExists
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.Lemmas.QuantumAffine.TensorTriangular

/-!
# The Drinfeld modes in the Borel algebra

A subspace that is stable under raising and contains the top vector of a path contains all
lowerings `y ↦ f_l y - k_l⁻¹ y k_l f_l` of the `x⁻_{i,1}`.  A subalgebra that contains these and
is stable under the brackets with the `h_{a,1}` contains all negative vectors.  So the Borel
algebra contains these, the `x⁺_{i,r}`, `r ≥ 0`, the `h_{i,r}`, `r ≥ 1`, and the `φ⁺_{i,m}`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.lowersInto_xNeg`: the lowerings of the `x⁻_{i,1}`.
* `QuantumGroup.QuantumAffine.CategoryO.negative_le_of_lowersInto`: the negative vectors.
* `QuantumGroup.QuantumAffine.CategoryO.borelModes`: they do so in finite type.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The Borel algebra contains the modes of nonnegative degree. -/
structure BorelModes : Prop where
  /-- It contains the negative vectors. -/
  negative_le : negative (toLoop C q) ≤ Subalgebra.toSubmodule (borel C q)
  /-- It contains the `x⁺_{i,r}`, `r ≥ 0`. -/
  x_mem : ∀ (i : I) (r : ℕ), toLoop C q (x C q 1 i (r : ℤ)) ∈ borel C q
  /-- It contains the `h_{i,r}`, `r ≥ 1`. -/
  h_mem : ∀ (i : I) (r : ℕ), toLoop C q (h C q i ⟨((r + 1 : ℕ) : ℤ), by omega⟩) ∈ borel C q
  /-- It contains the `φ⁺_{i,m}`. -/
  phi_mem : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q

variable {C q}

/-- The images of the `k_i^{±1}` lie in the Borel algebra. -/
theorem toLoop_k_mem (s : ℤˣ) (i : I) :
    toLoop C q (k C q s i) ∈ borel C q :=
  (Borel.k C q s i).2

/-- A word of lowering operators. -/
noncomputable def lowerWord (w : List I) : End ℂ (QuantumLoop C q) :=
  (w.map fun l => adLower (toLoop C q (x C q (-1) l 0)) (kImage (toLoop C q) l)).prod

/-- All lowerings of a vector lie in a subspace. -/
def LowersInto (S : Submodule ℂ (QuantumLoop C q)) (y : QuantumLoop C q) : Prop :=
  ∀ w : List I, lowerWord w y ∈ S

omit [Fintype I] [DecidableEq I] in
/-- The last letter of a word acts first. -/
theorem lowerWord_concat (w : List I) (l : I) (y : QuantumLoop C q) :
    lowerWord (w ++ [l]) y =
      lowerWord w (adLower (toLoop C q (x C q (-1) l 0)) (kImage (toLoop C q) l) y) := by
  simp [lowerWord]

omit [Fintype I] [DecidableEq I] in
/-- Lowering keeps the property. -/
theorem LowersInto.lower {S : Submodule ℂ (QuantumLoop C q)} {y : QuantumLoop C q}
    (hy : LowersInto S y) (l : I) :
    LowersInto S (adLower (toLoop C q (x C q (-1) l 0)) (kImage (toLoop C q) l) y) :=
  fun w => lowerWord_concat w l y ▸ hy (w ++ [l])

omit [Fintype I] [DecidableEq I] in
/-- Scalar multiples keep the property. -/
theorem LowersInto.smul {S : Submodule ℂ (QuantumLoop C q)} {y : QuantumLoop C q}
    (hy : LowersInto S y) (c : ℂ) : LowersInto S (c • y) :=
  fun w => by rw [map_smul]; exact S.smul_mem c (hy w)

/-- Products of weight vectors keep the property. -/
theorem LowersInto.mul {S : Subalgebra ℂ (QuantumLoop C q)} {μ ν : I → ℤ} {y z : QuantumLoop C q}
    (hμ : y ∈ adWeight C (qPow C q) (kImage (toLoop C q)) μ)
    (hν : z ∈ adWeight C (qPow C q) (kImage (toLoop C q)) ν)
    (hy : LowersInto (Subalgebra.toSubmodule S) y) (hz : LowersInto (Subalgebra.toSubmodule S) z) :
    LowersInto (Subalgebra.toSubmodule S) (y * z) := by
  intro w
  induction w using List.reverseRecOn generalizing y z μ ν with
  | nil => exact mul_mem (s := S) (hy []) (hz [])
  | append_singleton w l ih =>
    rw [lowerWord_concat, adLower_mul, adCartan_apply, inv_inv, inv_conj_of_mem_adWeight hμ l,
      smul_mul_assoc, map_add, map_smul]
    refine add_mem (ih ((chevalleyTriples (toLoop C q)).adLower_mem l hμ) hν (hy.lower l) hz) ?_
    exact Submodule.smul_mem _ _
      (ih hμ ((chevalleyTriples (toLoop C q)).adLower_mem l hν) hy (hz.lower l))

/-- Brackets with an `h_{a,1}` keep the property. -/
theorem LowersInto.h_bracket {S : Subalgebra ℂ (QuantumLoop C q)} (a : I)
    (ha : ∀ z ∈ S, toLoop C q (h C q a ⟨1, one_ne_zero⟩) * z -
      z * toLoop C q (h C q a ⟨1, one_ne_zero⟩) ∈ S)
    (hX : ∀ i, LowersInto (Subalgebra.toSubmodule S) (toLoop C q (x C q (-1) i 1))) {μ : I → ℤ}
    {y : QuantumLoop C q} (hμ : y ∈ adWeight C (qPow C q) (kImage (toLoop C q)) μ)
    (hy : LowersInto (Subalgebra.toSubmodule S) y) :
    LowersInto (Subalgebra.toSubmodule S) (toLoop C q (h C q a ⟨1, one_ne_zero⟩) * y -
      y * toLoop C q (h C q a ⟨1, one_ne_zero⟩)) := by
  have hπ := toLoop_cHalf_one C q
  intro w
  induction w using List.reverseRecOn generalizing y μ with
  | nil => exact ha _ (hy [])
  | append_singleton w l ih =>
    set H := toLoop C q (h C q a ⟨1, one_ne_zero⟩) with hH
    set f := toLoop C q (x C q (-1) l 0) with hf
    set K := kImage (toLoop C q) l with hK
    set c : ℂ := ((-1 : ℤˣ) : ℤ) * ((1 : ℤ) : ℂ)⁻¹ * qInt (qPow C q a) (1 * C.cartan a l) with hc
    have hHf : H * f - f * H = c • toLoop C q (x C q (-1) l 1) := by
      rw [hH, hf, map_h_commutator_x hπ, add_zero]
    have hkH : Commute H (K : QuantumLoop C q) := by
      rw [hH, hK, kImage_val, Commute, SemiconjBy, ← map_mul, ← map_mul, k_mul_h_comm]
    have e1 : ∀ z, H * (((K⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) * z) =
        ((K⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) * (H * z) := fun z => by
      rw [← mul_assoc, hkH.units_inv_right.eq, mul_assoc]
    have e2 : ∀ z, H * ((K : QuantumLoop C q) * z) = (K : QuantumLoop C q) * (H * z) := fun z => by
      rw [← mul_assoc, hkH.eq, mul_assoc]
    have key : adLower f K (H * y - y * H) = H * adLower f K y - adLower f K y * H -
        ((H * f - f * H) * y -
          ((K⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) * y * (K : QuantumLoop C q) *
            (H * f - f * H)) := by
      simp only [adLower_apply, mul_sub, sub_mul, mul_assoc, e1, e2]
      abel
    have hxw : toLoop C q (x C q (-1) l 1) ∈
        adWeight C (qPow C q) (kImage (toLoop C q)) (-Pi.single l 1) := by
      simpa using map_x_mem_adWeight (toLoop C q) (-1) l 1
    rw [lowerWord_concat, key, map_sub, hHf, inv_conj_of_mem_adWeight hμ l]
    simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul]
    refine sub_mem (by
      rw [← map_sub]; exact ih ((chevalleyTriples (toLoop C q)).adLower_mem l hμ) (hy.lower l))
      (sub_mem ?_ ?_)
    · exact Submodule.smul_mem _ _ (LowersInto.mul hxw hμ (hX l) hy w)
    · exact Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (LowersInto.mul hμ hxw hy (hX l) w))

variable (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hq

/-- **A subalgebra with the lowerings of the `x⁻_{i,1}` and stable under the brackets with the
`h_{a,1}` contains the negative vectors.** -/
theorem negative_le_of_lowersInto {S : Subalgebra ℂ (QuantumLoop C q)}
    (hX : ∀ i, LowersInto (Subalgebra.toSubmodule S) (toLoop C q (x C q (-1) i 1)))
    (hS : ∀ a, ∀ z ∈ S, toLoop C q (h C q a ⟨1, one_ne_zero⟩) * z -
      z * toLoop C q (h C q a ⟨1, one_ne_zero⟩) ∈ S) :
    negative (toLoop C q) ≤ Subalgebra.toSubmodule S := by
  have hπ := toLoop_cHalf_one C q
  have hgen : ∀ (i : I) (m : ℕ),
      LowersInto (Subalgebra.toSubmodule S) (toLoop C q (x C q (-1) i ((m + 1 : ℕ) : ℤ))) := by
    intro i m
    induction m with
    | zero => simpa using hX i
    | succ m ih =>
      have hb := LowersInto.h_bracket i (hS i) hX
        (map_x_mem_adWeight (toLoop C q) (-1) i _) ih
      rw [map_h_commutator_x hπ] at hb
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_one, mul_one,
        neg_mul, one_mul, C.cartan_diag] at hb
      rw [show ((m + 1 + 1 : ℕ) : ℤ) = 1 + ((m + 1 : ℕ) : ℤ) by omega,
        ← inv_smul_smul₀ (neg_ne_zero.2 (qInt_two_ne_zero (hq i)))
          (toLoop C q (x C q (-1) i (1 + ((m + 1 : ℕ) : ℤ))))]
      exact hb.smul _
  suffices hneg : ∀ {β : I → ℕ} {n : ℕ} {y : QuantumLoop C q},
      NegMonomial (toLoop C q) β n y → LowersInto (Subalgebra.toSubmodule S) y from
    Submodule.span_le.2 fun y ⟨β, n, hy⟩ => hneg hy []
  intro β n y hy
  induction hy with
  | one =>
    intro w
    induction w using List.reverseRecOn with
    | nil => exact one_mem S
    | append_singleton w l _ =>
      rw [lowerWord_concat, adLower_one, map_zero]
      exact zero_mem _
  | gen i m => exact hgen i m
  | down l _ ih => exact ih.lower l
  | mul h h' ih ih' => exact LowersInto.mul h.mem_adWeight h'.mem_adWeight ih ih'

omit hq in
/-- **All lowerings of the `x⁻_{i,1}` lie in a subspace that is stable under raising and contains
the top vectors of the paths.** -/
theorem lowersInto_xNeg (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {S : Submodule ℂ (QuantumLoop C q)}
    (hS : ∀ i, ∀ y ∈ S, adRaise (toLoop C q (x C q 1 i 0)) (kImage (toLoop C q) i) y ∈ S)
    (hZ : ∀ l j, IsHighestRootPath C l j →
      toLoop C q (eZero C q l j * kTheta C q l j 1) ∈ S) (i : I) :
    LowersInto S (toLoop C q (x C q (-1) i 1)) := by
  have hπ := toLoop_cHalf_one C q
  obtain ⟨l, j, _, -, hpath, -⟩ := exists_path_commutator.{0} hC hind hq
  obtain ⟨hfold, hZw, hlow⟩ := top_lowering (π := toLoop C q) hπ hC hind hq hpath
  set H := chevalleyTriples (C := C) (q := q) (toLoop C q)
  let R : Submodule ℂ (QuantumLoop C q) :=
    { carrier := {y | LowersInto S y}
      add_mem' := fun ha hb w => by rw [map_add]; exact add_mem (ha w) (hb w)
      zero_mem' := fun w => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun c _ ha => LowersInto.smul ha c }
  set W := fun μ => R ⊓ adWeight C (qPow C q) (kImage (toLoop C q)) μ
  have hup : ∀ a, ∀ y ∈ ⨆ μ, W μ,
      adRaise (toLoop C q (x C q 1 a 0)) (kImage (toLoop C q) a) y ∈ ⨆ μ, W μ := fun a => by
    refine (iSup_le fun μ y hy => ?_ : (⨆ μ, W μ) ≤ (⨆ μ, W μ).comap _)
    refine Submodule.mem_iSup_of_mem (μ + Pi.single a 1) ⟨?_, H.adRaise_mem a hy.2⟩
    show LowersInto S (adRaise (toLoop C q (x C q 1 a 0)) (kImage (toLoop C q) a) y)
    intro w
    induction w using List.reverseRecOn generalizing y μ with
    | nil => exact hS a y (hy.1 [])
    | append_singleton w b ih =>
      have hlower := ih (adLower (toLoop C q (x C q (-1) b 0)) (kImage (toLoop C q) b) y)
        (μ := μ - Pi.single b 1) ⟨LowersInto.lower hy.1 b, H.adLower_mem b hy.2⟩
      rw [lowerWord_concat]
      rcases eq_or_ne a b with rfl | hab
      · rw [← sub_sub_cancel (adRaise (toLoop C q (x C q 1 a 0)) (kImage (toLoop C q) a)
          (adLower (toLoop C q (x C q (-1) a 0)) (kImage (toLoop C q) a) y)) (adLower _ _ _),
          H.comm_adjoint hq a hy.2, map_sub, map_smul]
        exact sub_mem hlower (S.smul_mem _ (hy.1 w))
      · rw [← H.comm_adjoint_ne hab]
        exact hlower
  have hmem : toLoop C q (x C q (-1) i 1) ∈ ⨆ μ, W μ := by
    refine exists_preimage_lowering hπ hq hC hind hpath hup ?_ i
    rw [← hfold]
    refine Submodule.mem_iSup_of_mem _ ⟨?_, hZw⟩
    intro w
    rcases List.eq_nil_or_concat w with rfl | ⟨w, b, rfl⟩
    · exact hZ l j hpath
    · rw [List.concat_eq_append, lowerWord_concat, hlow, map_zero]
      exact zero_mem _
  exact (iSup_le fun μ => inf_le_left : (⨆ μ, W μ) ≤ R) hmem

/-- **The modes in the Borel algebra.** -/
theorem borelModes_of_lowersInto
    (hX : ∀ i, LowersInto (Subalgebra.toSubmodule (borel C q)) (toLoop C q (x C q (-1) i 1))) :
    BorelModes C q := by
  have hπ := toLoop_cHalf_one C q
  have hh1 : ∀ i, toLoop C q (h C q i ⟨1, one_ne_zero⟩) ∈ borel C q := fun i => by
    rw [← adRaise_lowering hπ hq i, adRaise_apply]
    have hX' : toLoop C q (x C q (-1) i 1) ∈ borel C q := hX i []
    exact mul_mem (sub_mem (mul_mem (Borel.e C q i).2 hX') (mul_mem hX' (Borel.e C q i).2))
      (Borel.k C q (-1) i).2
  have hx : ∀ (i : I) (r : ℕ), toLoop C q (x C q 1 i (r : ℤ)) ∈ borel C q := by
    intro i r
    induction r with
    | zero => rw [Nat.cast_zero]; exact (Borel.e C q i).2
    | succ r ih =>
      have h := map_h_commutator_x hπ 1 i i ⟨1, one_ne_zero⟩ (r : ℤ)
      simp only [Units.val_one, Int.cast_one, inv_one, mul_one, one_mul, C.cartan_diag] at h
      rw [show ((r + 1 : ℕ) : ℤ) = 1 + (r : ℤ) by omega,
        ← inv_smul_smul₀ (qInt_two_ne_zero (hq i)) (toLoop C q (x C q 1 i (1 + (r : ℤ)))), ← h]
      exact Subalgebra.smul_mem _ (sub_mem (mul_mem (hh1 i) ih) (mul_mem ih (hh1 i))) _
  have hnegle := negative_le_of_lowersInto hq hX fun a z hz =>
    sub_mem (mul_mem (hh1 a) hz) (mul_mem hz (hh1 a))
  have hgen : ∀ (i : I) (m : ℕ),
      toLoop C q (x C q (-1) i ((m + 1 : ℕ) : ℤ)) ∈ borel C q := fun i m =>
    hnegle (Submodule.subset_span ⟨_, _, NegMonomial.gen i m⟩)
  have hphi : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q := by
    intro i m
    rcases m with - | m
    · rw [Nat.cast_zero, phi_zero]; exact (Borel.k C q 1 i).2
    · have hw : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
      have h := map_x_commutator hπ i 0 ((m + 1 : ℕ) : ℤ)
      rw [zero_add, phi_eq_zero i (s := -1) (n := ((m + 1 : ℕ) : ℤ)) (by simp; omega), map_zero,
        sub_zero] at h
      rw [← smul_inv_smul₀ hw (toLoop C q (phi C q 1 i ((m + 1 : ℕ) : ℤ))), ← h]
      exact Subalgebra.smul_mem _ (sub_mem (mul_mem (Borel.e C q i).2 (hgen i m))
        (mul_mem (hgen i m) (Borel.e C q i).2)) _
  refine ⟨hnegle,
    hx, fun i r => ?_, hphi⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hrec := map_phi_recursion hπ i r
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, phi_zero] at hrec
    have hne : ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * ((r + 1 : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (by rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i))
        (Nat.cast_ne_zero.2 r.succ_ne_zero)
    have hmem : toLoop C q (h C q i ⟨((r + 1 : ℕ) : ℤ), by omega⟩) * toLoop C q (k C q 1 i) ∈
        borel C q := by
      rw [← inv_smul_smul₀ hne (_ * _)]
      refine Subalgebra.smul_mem _ ?_ _
      rw [eq_sub_iff_add_eq'.2 hrec.symm]
      refine sub_mem (Subalgebra.smul_mem _ (hphi i (r + 1)) _) (sum_mem fun t ht => ?_)
      exact Subalgebra.smul_mem _ (mul_mem (ih t (Finset.mem_range.1 ht)) (hphi i (r - t))) _
    have h2 := mul_mem hmem (Borel.k C q (-1) i).2
    rw [mul_assoc] at h2
    change _ * (toLoop C q (k C q 1 i) * toLoop C q (k C q (-1) i)) ∈ _ at h2
    rwa [← map_mul, k_mul_k_neg, map_one, mul_one] at h2

/-- **The Borel algebra of finite type contains the modes of nonnegative degree.** -/
theorem borelModes (hC : C.IsFiniteType) (hind : C.IsIndecomposable) : BorelModes C q := by
  refine borelModes_of_lowersInto hq (lowersInto_xNeg hC hind hq
    (fun i y hy => ?_) fun l j hpath => ?_)
  · rw [adRaise_apply]
    exact mul_mem (s := borel C q) (sub_mem (mul_mem (Borel.e C q i).2 hy)
      (mul_mem hy (Borel.e C q i).2)) (Borel.k C q (-1) i).2
  · rw [map_mul]
    exact mul_mem (s := borel C q) (Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩)))
      (map_kMonomial_mem _ toLoop_k_mem _)

end QuantumGroup.QuantumAffine.CategoryO
