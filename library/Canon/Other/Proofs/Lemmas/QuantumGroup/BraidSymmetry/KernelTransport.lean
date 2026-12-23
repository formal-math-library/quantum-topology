import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Kernel
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Strings
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.SkewStable

/-!
# The symmetries and the kernels of the skew derivations on `f`

For any Cartan datum, `f` maps semilinearly onto the positive half at `q` by bar followed by
`θ_j ↦ θ_j`, and this intertwines the skew derivations and the reversals. So what
`Canon.QuantumGroup.exists_braidEquiv_posHom_eq` says of the positive half holds of `f`: `T_i`
carries the kernel of `e'_i` onto that of its reversal.

## Main definitions

* `Canon.NegativeHalf.barPos`: bar followed by the map to the positive half.

## Main statements

* `Canon.NegativeHalf.exists_isBraidImage_of_skewDerivation_eq_zero`: every element of the kernel
  of `e'_i` has an image, killed by the reversed derivation.
-/

noncomputable section

open Finsupp (single)

namespace Canon.NegativeHalf

open QuantumGroup RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I}

variable (D) in
/-- Bar followed by the map to the positive half that fixes the generators. -/
def barPos : NegativeHalf D →+* Pos D qVar :=
  (lift (RootDatum.TriangularModel.theta D qVar)
    fun _ _ h => RootDatum.TriangularModel.quantumSerre_theta _ h).toRingHom.comp bar

/-- `barPos` unfolded. -/
lemma barPos_apply (x : NegativeHalf D) : barPos D x = lift (RootDatum.TriangularModel.theta D qVar)
    (fun _ _ h => RootDatum.TriangularModel.quantumSerre_theta _ h) (bar x) := rfl

/-- `barPos` sends generators to generators. -/
@[simp] lemma barPos_theta (i : I) :
    barPos D (theta i) = RootDatum.TriangularModel.theta D qVar i := by
  simp [barPos_apply]

/-- `barPos` is semilinear for bar on the scalars. -/
lemma barPos_smul (c : RatFunc ℚ) (x : NegativeHalf D) :
    barPos D (c • x) = barQ c • barPos D x := by
  simp [barPos_apply, bar_smul]

/-- `barEmbedding` factors through `barPos`. -/
lemma barEmbedding_eq_posHom (x : NegativeHalf D) :
    barEmbedding D x = (posHom D qVar (barPos D x) : QuantumGroup D.rootLattice qVar) :=
  lift_E_eq_posHom (bar x)

/-- `barPos` is injective. -/
lemma barPos_injective : Function.Injective (barPos D) := fun x y h =>
  barEmbedding_injective (by rw [barEmbedding_eq_posHom, barEmbedding_eq_posHom, h])

/-- `barPos` is surjective. -/
lemma barPos_surjective : Function.Surjective (barPos D) := by
  intro y
  induction y using Pos.induction with
  | algebraMap r => exact ⟨algebraMap _ _ (barQ r), by simp [barPos_apply]⟩
  | theta i => exact ⟨theta i, barPos_theta i⟩
  | mul a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u * v, map_mul _ u v⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ u v⟩

/-- `barPos` intertwines the twists. -/
lemma barPos_twist (i : I) (x : NegativeHalf D) :
    barPos D (twist i x) = Pos.twist D qVar (single i 1) (barPos D x) := by
  induction x using induction with
  | algebraMap r => simp [barPos_apply, Algebra.algebraMap_eq_smul_one, bar_smul]
  | theta l => simp [barPos_smul, D.form_single]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- `barPos` intertwines `e'_i` with the left derivation. -/
lemma barPos_skewDerivation (i : I) (x : NegativeHalf D) :
    barPos D (skewDerivation i x) = Pos.leftDeriv D qVar i (barPos D x) := by
  classical
  induction x using induction with
  | algebraMap r => simp [barPos_apply, Algebra.algebraMap_eq_smul_one, bar_smul]
  | theta l => by_cases h : l = i <;> simp [Pos.leftDeriv_theta, h]
  | mul a b ha hb =>
    simp only [skewDerivation_mul, map_add, map_mul, ha, hb, barPos_twist, Pos.leftDeriv_mul]
  | add a b ha hb => simp [ha, hb]

/-- `barPos` intertwines the reversals. -/
lemma barPos_rev (x : NegativeHalf D) :
    barPos D (rev D x) = Pos.rev D qVar (barPos D x) := by
  induction x using induction with
  | algebraMap r => simp [barPos_apply, Algebra.algebraMap_eq_smul_one, bar_smul]
  | theta l => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- `e'_i` kills the reversal of `x` exactly when the right derivation kills the image of `x`. -/
lemma skewDerivation_rev_eq_zero_iff {i : I} {x : NegativeHalf D} :
    skewDerivation i (rev D x) = 0 ↔ Pos.rightDeriv D qVar i (barPos D x) = 0 := by
  rw [← barPos_injective.eq_iff, map_zero, barPos_skewDerivation, barPos_rev, Pos.rightDeriv,
    LinearMap.comp_apply, LinearMap.comp_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => by simpa using congrArg (Pos.rev D qVar) h⟩

/-- For a property of the kernel of a skew derivation on the positive half it is enough to treat
the elements of one degree. -/
lemma leftDeriv_kernel_induction {i : I} {P : Pos D qVar → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (h : ∀ ν, ∀ x ∈ Pos.degreePart D qVar ν, Pos.leftDeriv D qVar i x = 0 → P x)
    {x : Pos D qVar} (hx : Pos.leftDeriv D qVar i x = 0) : P x := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1
    (by rw [Pos.iSup_degreePart]; trivial : x ∈ ⨆ ν, Pos.degreePart D qVar ν)
  have hν : ∀ ν, Pos.leftDeriv D qVar i (f ν : Pos D qVar) = 0 := fun ν => by
    have e : Pos.degreeProj D qVar ν x = f ν := by
      rw [← hf, DFinsupp.sum, map_sum, Finset.sum_eq_single ν
        (fun μ _ hne => Pos.degreeProj_of_mem_ne (f μ).2 hne) (fun hn => by simp_all),
        Pos.degreeProj_of_mem (f ν).2]
    rw [← e, ← Pos.degreeProj_leftDeriv, hx, map_zero]
  rw [← hf, DFinsupp.sum]
  exact Finset.sum_induction _ P hadd h0 fun ν _ => h ν _ (f ν).2 (hν ν)

/-- `T_i` carries every element killed by `e'_i` to one killed by the reversed derivation. -/
theorem exists_isBraidImage_of_skewDerivation_eq_zero {i : I} {x : NegativeHalf D}
    (hx : skewDerivation i x = 0) :
    ∃ y, IsBraidImage D i x y ∧ skewDerivation i (rev D y) = 0 := by
  suffices ∀ u, Pos.leftDeriv D qVar i u = 0 → ∃ y, skewDerivation i (rev D y) = 0 ∧
      braidEquiv D qVar_pow_ne_one i (posHom D qVar u) = barEmbedding D y by
    obtain ⟨y, hy, e⟩ := this (barPos D x) (by rw [← barPos_skewDerivation, hx, map_zero])
    exact ⟨y, by rwa [IsBraidImage, barEmbedding_eq_posHom], hy⟩
  refine fun u hu => leftDeriv_kernel_induction (P := fun u => ∃ y,
    skewDerivation i (rev D y) = 0 ∧
      braidEquiv D qVar_pow_ne_one i (posHom D qVar u) = barEmbedding D y)
    ⟨0, by simp⟩ (fun a b ha hb => ?_) (fun ν u hu h => ?_) hu
  · obtain ⟨y, hy, e⟩ := ha
    obtain ⟨z, hz, e'⟩ := hb
    exact ⟨y + z, by simp [hy, hz], by simp [e, e']⟩
  · obtain ⟨v, -, hv, e⟩ := exists_braidEquiv_posHom_eq qVar_pow_ne_one hu h
    obtain ⟨y, rfl⟩ := barPos_surjective v
    exact ⟨y, skewDerivation_rev_eq_zero_iff.2 hv, by rw [e, barEmbedding_eq_posHom]⟩

/-- An element whose image under `T_i` lies in the upper half is killed by `e'_i`, for any
datum. -/
theorem IsBraidImage.skewDerivation_eq_zero {i : I} {x y : NegativeHalf D}
    (h : IsBraidImage D i x y) : skewDerivation i x = 0 := by
  classical
  obtain ⟨N, -, hx⟩ := exists_sum_kerComponent (i := i) x
  have hu : ∀ a, ∃ v, IsBraidImage D i (kerComponent D i a x) v := fun a =>
    (exists_isBraidImage_of_skewDerivation_eq_zero (skewDerivation_kerComponent a x)).imp
      fun _ h => h.1
  choose v hv using hu
  let π := lift (D := D) (RootDatum.TriangularModel.theta D qVar)
    fun _ _ h => RootDatum.TriangularModel.quantumSerre_theta _ h
  have hpow : ∀ t : ℕ, ∃ c : RatFunc ℚ, c ≠ 0 ∧
      braidEquiv D qVar_pow_ne_one i (barEmbedding D (dividedPower i t)) =
        c • (F i ^ t * K ((t : ℤ) • single i 1)) := by
    intro t
    have hT : braidEquiv D qVar_pow_ne_one i (barEmbedding D (theta i)) =
        -(F i * K (single i 1)) := by
      rw [barEmbedding_theta, braidEquiv_E, braidE_self]
    have hKF : ∀ t : ℕ, ∃ c : RatFunc ℚ, c ≠ 0 ∧
        (-(F i * K (single i 1)) : QuantumGroup D.rootLattice qVar) ^ t =
          c • (F i ^ t * K ((t : ℤ) • single i 1)) := by
      intro t
      induction t with
      | zero => exact ⟨1, one_ne_zero, by simp⟩
      | succ t ih =>
        obtain ⟨c, hc, e⟩ := ih
        refine ⟨-(c * ((qVar ^ (-(D.d i : ℤ) *
          D.rootLattice.coroot i ((t : ℤ) • single i 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)),
          neg_ne_zero.2 (mul_ne_zero hc (Units.ne_zero _)), ?_⟩
        rw [pow_succ, e, mul_neg, smul_mul_assoc, mul_assoc (F i ^ t),
          ← mul_assoc (K _ : QuantumGroup D.rootLattice qVar) (F i), K_mul_F, smul_mul_assoc,
          mul_assoc (F i), K_mul_K, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, neg_smul,
          neg_mul, show ((t + 1 : ℕ) : ℤ) • single i (1 : ℤ) = (t : ℤ) • single i 1 + single i 1 by
            push_cast; rw [add_smul, one_smul]]
    obtain ⟨c, hc, e⟩ := hKF t
    refine ⟨barQ (qFactorial (qVar ^ D.d i) t)⁻¹ * c,
      mul_ne_zero (by simpa using qFactorial_qVar_pow_ne_zero i t) hc, ?_⟩
    rw [dividedPower, barEmbedding_smul, map_pow, map_smul, map_pow, hT, e, smul_smul]
  choose c hc0 hc using hpow
  let a : ℕ × (I →₀ ℤ) → RootDatum.TriangularModel.Pos D qVar := fun p =>
    (if p.1 < N then c p.1 • π (bar (v p.1)) else 0) - if p.1 = 0 then π (bar y) else 0
  let g : ℕ → ℕ × (I →₀ ℤ) := fun t => (t, (t : ℤ) • single i 1)
  have h0 := eq_zero_of_sum_F_pow_K_posToPart D.rootLattice qVar i
    ((insert 0 (Finset.range N)).image g) a ?_
  · have hvan : ∀ t, t ≠ 0 → t < N → kerComponent D i t x = 0 := by
      intro t ht0 htN
      have := h0 (g t) (Finset.mem_image_of_mem _ (by simp [htN]))
      simp only [a, g, htN, if_true, ht0, if_false, sub_zero, smul_eq_zero, hc0 t, false_or] at this
      have h1 : barEmbedding D (v t) = 0 := by
        rw [barEmbedding_apply, lift_E_eq_posHom]
        simp only [π] at this
        rw [this, map_zero]
      have h2 := (hv t).trans h1
      exact barEmbedding_injective (by simpa using h2)
    rw [← hx, Finset.sum_eq_single 0 (fun t ht ht0 => by
      rw [hvan t ht0 (Finset.mem_range.1 ht), mul_zero]) (fun h0 => ?_), dividedPower_zero, one_mul]
    · exact skewDerivation_kerComponent 0 x
    · rw [Finset.mem_range, not_lt, Nat.le_zero] at h0
      subst h0
      simp at hx
      simp [← hx]
  rw [Finset.sum_image fun u _ v _ h => congrArg Prod.fst h]
  have hval : ∀ t, F i ^ (g t).1 * K (g t).2 *
      (posToPart D.rootLattice qVar (a (g t)) :
        QuantumGroup D.rootLattice qVar) =
      (if t < N then braidEquiv D qVar_pow_ne_one i
        (barEmbedding D (dividedPower i t * kerComponent D i t x)) else 0) -
        if t = 0 then barEmbedding D y else 0 := by
    intro t
    rw [← posHom_eq_posToPart]
    simp only [a, g, map_sub, mul_sub]
    congr 1
    · split_ifs
      · rw [map_smul, show posHom D qVar (π (bar (v t))) = barEmbedding D (v t) from
          (lift_E_eq_posHom (bar (v t))).symm, map_mul, map_mul, hc, hv t, mul_smul_comm,
          smul_mul_assoc]
      · simp
    · split_ifs with h0
      · subst h0
        rw [show posHom D qVar (π (bar y)) = barEmbedding D y from
          (lift_E_eq_posHom (bar y)).symm]
        simp
      · simp
  simp only [hval]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_insert_self _ _),
    ← Finset.sum_subset (Finset.subset_insert 0 (Finset.range N))
      (fun t _ ht => if_neg (by simpa using ht)),
    Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.1 ht)), ← map_sum, ← map_sum, hx,
    h, sub_self]

end Canon.NegativeHalf

end
