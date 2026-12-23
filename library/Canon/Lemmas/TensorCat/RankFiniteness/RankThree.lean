/-
Finitely many fusion categories of rank three with a pivotal structure.
-/
import Canon.Lemmas.ModularData.RankThreeBound
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.RankFiniteness.RankThreeFacts
import Canon.TensorCat.PivotalStructure
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finitely many pivotal fusion categories of rank three

Let `C` be a fusion category over `ℂ` of rank three with a pivotal structure.  Unless its
Frobenius–Perron dimension is an integer, and then it is bounded in terms of the rank, all
simple objects are self-dual, the structure is spherical and some automorphism `σ` of the field
of algebraic numbers carries the dimensions to the Frobenius–Perron dimensions: three labels
leave no room for four characters, so otherwise one of the two characters would be rational.
Applied to the formula for the first two Frobenius–Schur indicators through the twists of the
Drinfeld centre, `σ` gives equations with positive weights, which bound the dimension by `24`
(`ModularData.sum_le_twentyfour_of_twist_eqs`).  Ocneanu rigidity then leaves finitely many
categories.

Ostrik, *Pivotal fusion categories of rank 3*, works with the same centre, twists and
indicators, but goes through the formal codegrees and a classification of the possible rings;
only finiteness is proved here, and no ring is classified.

* `TensorCat.exists_FPdimCat_le_of_rank_three_pivotal`: the dimensions are bounded.
* `TensorCat.exists_bound_fusion_of_rank_three_pivotal`: finitely many up to tensor equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- A spherical fusion category over `ℂ` of rank three with self-dual simple objects has
integer Frobenius–Perron dimension or dimension at most `24`. -/
theorem exists_int_FPdimCat_eq_or_le_of_rank_three (hC : rank C = 3)
    (hdual : ∀ a : SimpleClass C, SimpleClass.dual ℂ a = a) :
    (∃ n : ℤ, FPdimCat ℂ C = n) ∨ FPdimCat ℂ C ≤ 24 := by
  classical
  have hF : IsFusion ℂ C := inferInstance
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hF hdim
  have hmod := DrinfeldCenter.isModular_pivotalTwist ℂ hF hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f
  have hcard : Fintype.card (SimpleClass C) = 3 := by rw [← Nat.card_eq_fintype_card]; exact hC
  set d := fun x : SimpleClass C => PivotalCategoryB.scalarDim ℂ x.out with hd
  set e := SimpleClass.unit ℂ C
  set N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out with hN
  have hd1 : d e = 1 := scalarDim_unit_out
  have hdmul : ∀ x y, d x * d y = ∑ z, (N x y z : ℂ) * d z := scalarDim_out_mul_out ℂ
  -- the field of algebraic numbers
  let K := algebraicClosure ℚ ℂ
  have hmem : ∀ {x : ℂ}, IsIntegral ℤ x → x ∈ K := fun {x} hx =>
    mem_algebraicClosure_iff.2 (hx.tower_top.isAlgebraic)
  have hdint : ∀ x, IsIntegral ℤ (d x) := ModularData.isIntegral_of_mul_eq_sum hdmul
    (fun h => one_ne_zero (hd1.symm.trans (congrFun h e)))
  have hfint : ∀ x : SimpleClass C, IsIntegral ℤ ((FPdim x.out : ℝ) : ℂ) := fun x =>
    (isIntegral_FPdim ℂ x.out).algebraMap
  let χd : SimpleClass C → K := fun x => ⟨d x, hmem (hdint x)⟩
  let χf : SimpleClass C → K := fun x => ⟨((FPdim x.out : ℝ) : ℂ), hmem (hfint x)⟩
  have hχd : ∀ x y, χd x * χd y = ∑ z, (N x y z : K) * χd z := fun x y => by
    apply Subtype.ext
    push_cast
    exact hdmul x y
  have hχf : ∀ x y, χf x * χf y = ∑ z, (N x y z : K) * χf z := fun x y => by
    apply Subtype.ext
    push_cast
    have h := congrArg Complex.ofReal (FrobeniusPerron.FPdim_out_mul_out ℂ x y)
    push_cast at h
    exact h
  have hχd1 : χd e = 1 := Subtype.ext hd1
  have hχf1 : χf e = 1 := Subtype.ext (by simp [χf, e, FrobeniusPerron.FPdim_unit_out ℂ])
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K :=
    { to_normal := IsAlgClosure.normal ℚ K }
  have hrat : ∀ χ : SimpleClass C → K, (∀ (σ : K ≃ₐ[ℚ] K) x, σ (χ x) = χ x) →
      ∀ x, ∃ q : ℚ, (χ x : ℂ) = q := fun χ h x => by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1
      ((InfiniteGalois.mem_bot_iff_fixed (χ x)).2 fun σ => h σ x)
    exact ⟨q, by rw [← hq]; simp⟩
  by_cases hσ : ∃ σ : K ≃ₐ[ℚ] K, (fun x => σ (χd x)) = χf
  swap
  · push Not at hσ
    left
    by_cases hf : ∀ (σ : K ≃ₐ[ℚ] K) x, σ (χf x) = χf x
    · have : ∀ x : SimpleClass C, ∃ n : ℤ, FPdim x.out = n := fun x => by
        obtain ⟨q, hq⟩ := hrat χf hf x
        refine exists_eq_intCast_of_isIntegral_of_eq_ratCast (q := q) (isIntegral_FPdim ℂ x.out) ?_
        apply Complex.ofReal_injective
        rw [Complex.ofReal_ratCast]
        exact hq
      choose n hn using this
      refine ⟨∑ x, n x ^ 2, ?_⟩
      rw [FPdimCat, finsum_eq_sum_of_fintype]
      push_cast
      exact Finset.sum_congr rfl fun x _ => by rw [hn x]
    by_cases hd' : ∀ (σ : K ≃ₐ[ℚ] K) x, σ (χd x) = χd x
    · refine exists_int_FPdimCat_eq_of_scalarDim_eq_intCast fun x => ?_
      obtain ⟨q, hq⟩ := hrat χd hd' x
      have hq' : IsIntegral ℤ q := by
        rw [← isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective, eq_ratCast, ← hq]
        exact hdint x
      obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq'
      exact ⟨n, hq.trans (by rw [← hn]; simp)⟩
    obtain ⟨σ, x, hx⟩ := not_forall.1 hf |>.imp fun σ h => not_forall.1 h
    obtain ⟨τ, y, hy⟩ := not_forall.1 hd' |>.imp fun σ h => not_forall.1 h
    exfalso
    let f : Fin 4 → SimpleClass C → K := ![χd, χf, fun z => τ (χd z), fun z => σ (χf z)]
    have hinj : Function.Injective f := by
      have h01 : χd ≠ χf := hσ AlgEquiv.refl
      have h02 : χd ≠ fun z => τ (χd z) := fun h => hy (congrFun h y).symm
      have h03 : χd ≠ fun z => σ (χf z) := fun h => hσ σ.symm (funext fun z => by
        simp [congrFun h z])
      have h12 : χf ≠ fun z => τ (χd z) := fun h => hσ τ h.symm
      have h13 : χf ≠ fun z => σ (χf z) := fun h => hx (congrFun h x).symm
      have h23 : (fun z => τ (χd z)) ≠ fun z => σ (χf z) := fun h => hσ (τ.trans σ.symm)
        (funext fun z => by simp [congrFun h z])
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl | exact absurd hij h01 | exact absurd hij h01.symm
        | exact absurd hij h02 | exact absurd hij h02.symm
        | exact absurd hij h03 | exact absurd hij h03.symm
        | exact absurd hij h12 | exact absurd hij h12.symm
        | exact absurd hij h13 | exact absurd hij h13.symm
        | exact absurd hij h23 | exact absurd hij h23.symm
    have h := ModularData.card_le_card_of_mul_eq_sum (N := N) (one := e) f hinj
      (fun i x y => by
        fin_cases i
        · exact hχd x y
        · exact hχf x y
        · simpa [f] using congrArg τ (hχd x y)
        · simpa [f] using congrArg σ (hχf x y))
      (fun i => by fin_cases i <;> simp [f, hχd1, hχf1])
    rw [Fintype.card_fin, hcard] at h
    omega
  right
  obtain ⟨σ, hσ⟩ := hσ
  -- the embedding that carries the dimensions to the Frobenius–Perron dimensions
  let φ : K →+* ℂ := (K.val.toRingHom).comp (σ : K →+* K)
  have hφd : ∀ x, φ (χd x) = ((FPdim x.out : ℝ) : ℂ) := fun x =>
    congrArg Subtype.val (congrFun hσ x)
  set θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality with hθ
  choose ord hord0 hord using hmod.exists_twistScalar_pow_eq_one ℂ
  let t : SimpleClass (DrinfeldCenter C) → K := fun z => ⟨twistScalar ℂ θ z.out,
    hmem (IsIntegral.of_pow (hord0 z) (by rw [hord z]; exact isIntegral_one))⟩
  have ht : ∀ z, ‖φ (t z)‖ = 1 := fun z => by
    refine Complex.norm_eq_one_of_pow_eq_one (n := ord z) ?_ (hord0 z).ne'
    rw [← map_pow, show t z ^ ord z = 1 from Subtype.ext (by push_cast; exact hord z), map_one]
  let m := CenterInduction.forgetMult ℂ (C := C)
  have hm : ∀ (z : SimpleClass (DrinfeldCenter C)) x,
      Module.finrank ℂ ((DrinfeldCenter.forget C).obj z.out ⟶ x.out) = m z x := fun z x =>
    finrank_hom_symm_of_split ℂ hsplit _ _
  let dZ : SimpleClass (DrinfeldCenter C) → K := fun z => ∑ x, (m z x : K) * χd x
  have hdZ : ∀ z : SimpleClass (DrinfeldCenter C),
      (dZ z : ℂ) = PivotalCategoryB.scalarDim ℂ z.out := fun z => by
    rw [DrinfeldCenter.scalarDim_out_eq_sum_finrank_forget_hom ℂ hF]
    simp only [dZ]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [hm]
  -- the Frobenius–Perron dimension on the centre
  have hG : ∀ z : SimpleClass (DrinfeldCenter C),
      FPdim z.out = ∑ x : SimpleClass C, (m z x : ℝ) * FPdim x.out := by
    intro z
    let _ := IsLocallyFinite.toAbelian ℂ C
    have := preservesFiniteLimits_of_isSemisimple ℂ (DrinfeldCenter.forget C)
    have := preservesFiniteColimits_of_isSemisimple ℂ (DrinfeldCenter.forget C)
    rw [← FrobeniusPerron.FPdim_map_obj ℂ ℂ (DrinfeldCenter.forget C) z.out,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ]
    rfl
  have hφdZ : ∀ z, φ (dZ z) = ((FPdim z.out : ℝ) : ℂ) := fun z => by
    rw [hG z]
    simp only [dZ, map_sum, map_mul, map_natCast, hφd]
    push_cast
    rfl
  set F := FPdimCat ℂ C
  have hFsum : F = ∑ x : SimpleClass C, FPdim x.out ^ 2 := by
    simp only [F, FPdimCat, finsum_eq_sum_of_fintype]
  -- the indicator formula, carried along the embedding
  have key : ∀ (x : SimpleClass C) (n : ℕ), 0 < n → ∀ ν : ℤ,
      FrobeniusSchur.indicator ℂ n x.out = ν →
      ∑ z : SimpleClass (DrinfeldCenter C),
        ((FPdim z.out : ℝ) : ℂ) * φ (t z) ^ n * (m z x : ℂ) = (F : ℂ) * (ν : ℂ) := by
    intro x n hn ν hν
    have h := FrobeniusSchur.categoryDim_mul_indicator hF x.out n hn
    rw [hν] at h
    unfold PivotalCategoryB.categoryDim at h
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
    have hK : (∑ y, χd y ^ 2) * (ν : K) = ∑ z, dZ z * t z ^ n * (m z x : K) := by
      apply Subtype.ext
      push_cast
      simp only [hdZ, ← hm]
      exact h
    have h' := congrArg φ hK
    simp only [map_mul, map_sum, map_pow, map_natCast, map_intCast, hφd, hφdZ] at h'
    rw [← h', hFsum]
    push_cast
    rfl
  have hind : ∀ x : SimpleClass C,
      ∑ z : SimpleClass (DrinfeldCenter C), FPdim z.out * (m z x : ℝ) = F * FPdim x.out := by
    intro x
    have h1 := FrobeniusPerron.FPdim_out_mul_out ℂ (C := C)
    calc ∑ z : SimpleClass (DrinfeldCenter C), FPdim z.out * (m z x : ℝ)
        = ∑ y : SimpleClass C, (∑ z, (m z x : ℝ) * (m z y : ℝ)) * FPdim y.out := by
          simp_rw [hG, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y : SimpleClass C, ∑ t, ∑ s, (N (SimpleClass.dual ℂ t) x s : ℝ) * N s t y
            * FPdim y.out := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h2 := congrArg (Nat.cast : ℕ → ℝ)
            (CenterInduction.sum_forgetMult_mul_forgetMult' ℂ (C := C) x y)
          push_cast at h2
          rw [h2, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_mul _ _ _
      _ = ∑ t : SimpleClass C, ∑ s, (N (SimpleClass.dual ℂ t) x s : ℝ) *
            (FPdim s.out * FPdim t.out) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
      _ = F * FPdim x.out := by
          rw [hFsum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          have h3 := h1 (SimpleClass.dual ℂ t) x
          rw [FrobeniusPerron.FPdim_dual_out ℂ] at h3
          rw [sq, mul_right_comm, h3, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
  have hunit : m (SimpleClass.unit ℂ (DrinfeldCenter C)) e = 1 := by
    simp [m, e, CenterInduction.forgetMult_unit ℂ]
  have hthree : ∑ z, m z e ^ 2 = 3 := by
    simp_rw [sq]
    rw [CenterInduction.sum_forgetMult_mul_forgetMult' ℂ]
    have hl := SimpleClass.fusionCoeff_unit_right ℂ hsplit (C := C)
    have hu := SimpleClass.fusionCoeff_unit_of_split ℂ hsplit (C := C)
    simp [hdual, e, hl, hu, hcard]
  refine ModularData.sum_le_twentyfour_of_twist_eqs (one := e)
    (oneJ := SimpleClass.unit ℂ (DrinfeldCenter C))
    (G := fun z => FPdim z.out) (w := fun z => φ (t z)) (f := fun x => FPdim x.out)
    hG (fun z => zero_lt_one.trans_le
      (FrobeniusPerron.one_le_FPdim ℂ z.out (Simple.not_isZero _)))
    (FrobeniusPerron.FPdim_unit_out ℂ) hunit (FrobeniusPerron.FPdim_unit_out ℂ)
    (fun x => zero_le_one.trans (FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero _)))
    hFsum ht hind ?_ (fun x hx => ?_) (fun x hx => ?_) hthree hcard
  · have h := key e 1 Nat.one_pos 1 (by rw [indicator_one_out, if_pos rfl, Int.cast_one])
    simpa using h
  · have h := key x 1 Nat.one_pos 0 (by rw [indicator_one_out, if_neg hx, Int.cast_zero])
    simpa using h
  · obtain ⟨ν, hν1, hν⟩ := exists_int_indicator_two_out x (hdual x)
    have hF0 : 0 ≤ F := hFsum ▸ Finset.sum_nonneg fun y _ => sq_nonneg _
    rw [key x 2 two_pos ν hν, norm_mul, Complex.norm_real, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_nonneg hF0]
    exact mul_le_of_le_one_right hF0 hν1

end Complex

section Bound

/-- The Frobenius–Perron dimensions of the fusion categories over `ℂ` of rank three that admit
a pivotal structure are bounded. -/
theorem exists_FPdimCat_le_of_rank_three_pivotal :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [RightRigidCategory C] [IsFusion ℂ C],
      Nonempty (PivotalStructure C) → rank C = 3 → FPdimCat ℂ C ≤ L := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank.{0, v, u} ℂ 3
  refine ⟨max 24 (L : ℝ), fun C _ _ _ _ _ _ hP hC => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨a⟩ := hP
  let _ : PivotalCategoryB C :=
    { pivotalIso := fun X => a.iso.app X
      pivotalIso_naturality := fun f => a.iso.hom.naturality f
      pivotalIso_tensor := a.tensor }
  by_cases hdual : ∀ x : SimpleClass C, SimpleClass.dual ℂ x = x
  swap
  · obtain ⟨x, hx⟩ := not_forall.1 hdual
    exact (hL C hC (exists_int_FPdimCat_eq_of_rank_three_of_dual_ne ℂ hC x hx)).trans
      (le_max_right _ _)
  let _ : LeftRigidCategory C :=
    { leftDual := fun X => { leftDual := (Xᘁ : C), exact := PivotalCategoryB.leftDualPairing X } }
  let _ : RigidCategory C := {}
  have : IsSpherical C := isSpherical_of_forall_dual_eq ℂ hdual
  rcases exists_int_FPdimCat_eq_or_le_of_rank_three hC hdual with hn | hle
  · exact (hL C hC hn).trans (le_max_right _ _)
  · exact hle.trans (le_max_left _ _)

/-- **Finitely many pivotal fusion categories of rank three.**  There is a bound `B` such that
among `B + 1` fusion categories over `ℂ` of rank three, each with a pivotal structure, two are
tensor equivalent. -/
theorem exists_bound_fusion_of_rank_three_pivotal :
    ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear ℂ (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, RightRigidCategory (D i)] [∀ i, IsFusion ℂ (D i)],
      (∀ i, Nonempty (PivotalStructure (D i))) → (∀ i, rank (D i) = 3) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (D i) (D j) := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_three_pivotal.{v, u}
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{0, v, u} ℂ 3 L
  exact ⟨B, fun D _ _ _ _ _ _ hP hD => hB D hD fun i => hL (D i) (hP i) (hD i)⟩

end Bound

end TensorCat
