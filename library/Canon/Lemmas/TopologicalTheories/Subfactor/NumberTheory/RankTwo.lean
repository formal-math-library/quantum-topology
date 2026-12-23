/-
The second simple object of a unitary fusion category of rank two.
-/
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.RankFiniteness.RankThreeFacts
import Canon.Lemmas.TensorCat.RankFiniteness.RankTwo
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist

/-!
# Fusion categories of rank two with positive dimensions

Let `C` be a spherical fusion category with two simple objects `1`, `x` of dimensions `1`, `w`
equal to their Frobenius–Perron dimensions, and `x ⊗ x = 1 + n x`. A simple object of the centre
lies over `a + b x` and has dimension `a + b w`, and `∑ a² = 2`, `∑ a b = n`, `∑ b² = n² + 2`.
The first indicator of `1` makes the twists of the objects with `a ≠ 0` trivial, and that of `x`
gives `0 = ∑ θ b (a + b w)`. The objects with `a = 0` have `∑ b² ≤ 2`, so
`0 ≥ n + (n² - 2) w` and `n ≤ 1` (Ostrik, *Fusion categories of rank 2*, by another route).

## Main results

* `FarTopology.Subfactor.fusionCoeff_self_le_one_of_rank_eq_two`
* `FarTopology.Subfactor.FPdim_lt_two_of_rank_eq_two`: in a C*-fusion category.
* `FarTopology.Subfactor.FPdim_lt_two_of_isTensorEquivalent`: in a category equivalent to one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v v₂ u u₂

namespace FarTopology.Subfactor

/-- The inequality between the twisted sums: trivial twists where `a ≠ 0` and the norms at most
one elsewhere. -/
private theorem le_one_of_twisted_sums {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) {n : ℕ}
    {w : ℝ} (hw : 1 ≤ w) (a b : ι → ℕ) (θ : ι → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (ha0 : a i₀ = 1) (hb0 : b i₀ = 0) (haa : ∑ i, (a i : ℝ) * a i = 2)
    (hab : ∑ i, (a i : ℝ) * b i = n) (hbb : ∑ i, (b i : ℝ) * b i = n ^ 2 + 2)
    (h1 : ∑ i, (((a i : ℝ) + b i * w : ℝ) : ℂ) * θ i * (a i : ℂ) = ((2 + n * w : ℝ) : ℂ))
    (h2 : ∑ i, (((a i : ℝ) + b i * w : ℝ) : ℂ) * θ i * (b i : ℂ) = 0) : n ≤ 1 := by
  have hre : ∀ i, (θ i).re ≤ 1 ∧ -1 ≤ (θ i).re := fun i => by
    have h := Complex.abs_re_le_norm (θ i)
    rw [hθ, abs_le] at h
    exact ⟨h.2, h.1⟩
  have hnn : ∀ i, 0 ≤ (a i : ℝ) + b i * w := fun i =>
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hw))
  have hsplit : ∀ c : ι → ℕ, ∑ i, ((a i : ℝ) + b i * w) * (θ i).re * c i =
      (∑ i, (((a i : ℝ) + b i * w : ℝ) : ℂ) * θ i * (c i : ℂ)).re := fun c => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofReal_mul]
  have e1 := hsplit a
  have e2 := hsplit b
  rw [h1, Complex.ofReal_re] at e1
  rw [h2, Complex.zero_re] at e2
  -- the twists over the unit are trivial
  have hsum1 : ∑ i, ((a i : ℝ) + b i * w) * (1 - (θ i).re) * a i = 0 := by
    have h : ∀ i, ((a i : ℝ) + b i * w) * (1 - (θ i).re) * a i =
        (a i : ℝ) * a i + w * ((a i : ℝ) * b i) - ((a i : ℝ) + b i * w) * (θ i).re * a i :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, e1, haa, hab]
    ring
  have hone : ∀ i, a i ≠ 0 → (θ i).re = 1 := fun i hi => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (mul_nonneg (hnn j)
      (sub_nonneg.2 (hre j).1)) (Nat.cast_nonneg _)).1 hsum1 i (Finset.mem_univ i)
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hbw : 0 ≤ (b i : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hw)
    rcases mul_eq_zero.1 h with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    · exact absurd h' (Nat.cast_ne_zero.2 hi)
  -- the weight away from the unit
  have hS : ∑ i, (if a i = 0 then (b i : ℝ) * b i else 0) ≤ 2 := by
    have h : ∑ i, ((n : ℝ) * a i - b i) ^ 2 = n ^ 2 + 2 := by
      have h' : ∀ i, ((n : ℝ) * a i - b i) ^ 2 = (n : ℝ) ^ 2 * ((a i : ℝ) * a i)
          - 2 * n * ((a i : ℝ) * b i) + (b i : ℝ) * b i := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => h' i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, haa, hab, hbb]
      ring
    have hle : ∀ i, (if a i = 0 then (b i : ℝ) * b i else 0) +
        (if i = i₀ then (n : ℝ) ^ 2 else 0) ≤ ((n : ℝ) * a i - b i) ^ 2 := fun i => by
      by_cases hi : i = i₀
      · subst hi
        simp [ha0, hb0]
      · by_cases ha : a i = 0
        · simp [hi, ha, sq]
        · simpa [hi, ha] using sq_nonneg ((n : ℝ) * a i - b i)
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), h] at this
    linarith
  -- the first indicator of the second object
  have hlow : ∀ i, (a i : ℝ) * b i + w * ((b i : ℝ) * b i) -
      2 * w * (if a i = 0 then (b i : ℝ) * b i else 0) ≤
        ((a i : ℝ) + b i * w) * (θ i).re * b i := fun i => by
    by_cases ha : a i = 0
    · have hp : 0 ≤ w * ((b i : ℝ) * b i) * (1 + (θ i).re) :=
        mul_nonneg (mul_nonneg (by linarith) (mul_self_nonneg _)) (by linarith [(hre i).2])
      simp only [ha, Nat.cast_zero, if_true]
      linarith
    · rw [if_neg ha, hone i ha]
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlow i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hab,
    hbb, e2] at h
  by_contra hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast Nat.lt_of_not_le hn
  nlinarith [mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ w by linarith),
    mul_le_mul_of_nonneg_left (mul_le_mul hn' hn' (by norm_num) (by linarith))
      (show (0 : ℝ) ≤ w by linarith)]

section Spherical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **A spherical fusion category of rank two with positive dimensions has `x ⊗ x ∈ {1, 1 + x}`
for its second simple object `x`.** -/
theorem fusionCoeff_self_le_one_of_rank_eq_two (hC : rank C = 2)
    (hpos : ∀ a : SimpleClass C, PivotalCategoryB.scalarDim ℂ a.out = (FPdim a.out : ℂ))
    {x : SimpleClass C} (hx : x ≠ SimpleClass.unit ℂ C) :
    fusionCoeff ℂ x.out x.out x.out ≤ 1 ∧
      FPdim x.out ^ 2 = 1 + fusionCoeff ℂ x.out x.out x.out * FPdim x.out := by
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
  set e := SimpleClass.unit ℂ C with he
  have huniv : (Finset.univ : Finset (SimpleClass C)) = {e, x} :=
    (Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair (Ne.symm hx), ← Nat.card_eq_fintype_card]; exact hC.symm)).symm
  have hcases : ∀ y : SimpleClass C, y = e ∨ y = x := fun y => by
    have := Finset.mem_univ y
    rwa [huniv, Finset.mem_insert, Finset.mem_singleton] at this
  have hde : SimpleClass.dual ℂ e = e := SimpleClass.dual_unit ℂ
  have hdx : SimpleClass.dual ℂ x = x := by
    rcases hcases (SimpleClass.dual ℂ x) with h | h
    · exact absurd ((SimpleClass.dual_involutive ℂ).injective (h.trans hde.symm)) hx
    · exact h
  have hl := SimpleClass.fusionCoeff_unit_left ℂ hsplit (C := C)
  have hr := SimpleClass.fusionCoeff_unit_right ℂ hsplit (C := C)
  have hxx : fusionCoeff ℂ x.out x.out e.out = 1 := by
    have := SimpleClass.fusionCoeff_dual_unit ℂ x
    rwa [hdx] at this
  set n := fusionCoeff ℂ x.out x.out x.out with hn
  set w := FPdim x.out with hw
  have hw1 : 1 ≤ w := FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero _)
  have he1 : FPdim e.out = 1 := FrobeniusPerron.FPdim_unit_out ℂ
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : SimpleClass C → M), ∑ y, f y = f e + f x :=
    fun f => by rw [huniv, Finset.sum_pair (Ne.symm hx)]
  have hsq : w ^ 2 = 1 + n * w := by
    rw [sq, hw, FrobeniusPerron.FPdim_out_mul_out ℂ, hsum, hxx, he1]
    simp [hn]
  refine ⟨?_, hsq⟩
  set θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality
  let m := CenterInduction.forgetMult ℂ (C := C)
  have hm : ∀ (z : SimpleClass (DrinfeldCenter C)) (y : SimpleClass C),
      Module.finrank ℂ ((DrinfeldCenter.forget C).obj z.out ⟶ y.out) = m z y := fun z y =>
    finrank_hom_symm_of_split ℂ hsplit _ _
  have hM : ∀ a b : SimpleClass C, ∑ z, m z a * m z b =
      ∑ t : SimpleClass C, ∑ s : SimpleClass C, fusionCoeff ℂ
          (SimpleClass.dual ℂ t).out a.out s.out *
        fusionCoeff ℂ s.out t.out b.out :=
    CenterInduction.sum_forgetMult_mul_forgetMult' ℂ
  have hee : ∑ z, (m z e : ℝ) * m z e = 2 := by
    have h : ∑ z, m z e * m z e = 2 := by
      rw [hM]; simp [hsum, e, hde, hdx, hl, hr, hx, Ne.symm hx, hxx]
    exact_mod_cast h
  have hex : ∑ z, (m z e : ℝ) * m z x = n := by
    have h : ∑ z, m z e * m z x = n := by
      rw [hM]; simp [hsum, e, hde, hdx, hl, hr, hx, Ne.symm hx, hn]
    exact_mod_cast h
  have hx2 : ∑ z, (m z x : ℝ) * m z x = (n : ℝ) ^ 2 + 2 := by
    have h : ∑ z, m z x * m z x = n ^ 2 + 2 := by
      rw [hM]; simp [hsum, e, hde, hdx, hl, hr, hxx, Ne.symm hx, hn]; ring
    exact_mod_cast h
  have hdZ : ∀ z : SimpleClass (DrinfeldCenter C),
      PivotalCategoryB.scalarDim ℂ z.out = (((m z e : ℝ) + m z x * w : ℝ) : ℂ) := fun z => by
    rw [DrinfeldCenter.scalarDim_out_eq_sum_finrank_forget_hom ℂ hF, hsum, hm, hm, hpos, hpos,
      he1, ← hw]
    push_cast
    ring
  choose ord hord0 hord using hmod.exists_twistScalar_pow_eq_one ℂ
  have key : ∀ y : SimpleClass C, ∀ ν : ℤ, FrobeniusSchur.indicator ℂ 1 y.out = ν →
      ∑ z, (((m z e : ℝ) + m z x * w : ℝ) : ℂ) * twistScalar ℂ θ z.out * (m z y : ℂ) =
        ((2 + n * w : ℝ) : ℂ) * (ν : ℂ) := by
    intro y ν hν
    have h := FrobeniusSchur.categoryDim_mul_indicator hF y.out 1 Nat.one_pos
    rw [hν] at h
    unfold PivotalCategoryB.categoryDim at h
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hsum, hpos, hpos, he1, ← hw] at h
    simp only [hdZ, hm, pow_one] at h
    rw [← h]
    congr 1
    have hsqC : (w : ℂ) ^ 2 = 1 + (n : ℂ) * w := by exact_mod_cast hsq
    push_cast
    linear_combination hsqC
  refine le_one_of_twisted_sums (SimpleClass.unit ℂ (DrinfeldCenter C)) hw1 (fun z => m z e)
    (fun z => m z x) (fun z => twistScalar ℂ θ z.out)
    (fun z => Complex.norm_eq_one_of_pow_eq_one (hord z) (hord0 z).ne')
    (by simp [m, e, CenterInduction.forgetMult_unit]) (by
      simp [m, CenterInduction.forgetMult_unit, hx, e]) hee hex hx2 ?_ ?_
  · simpa using key e 1 (by rw [indicator_one_out, if_pos rfl, Int.cast_one])
  · simpa using key x 0 (by rw [indicator_one_out, if_neg hx, Int.cast_zero])

end Spherical

section CStar

variable {U : Type u} [Category.{v} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [IsFusion ℂ U] [DaggerCategory U] [IsCStarFusion U]

/-- **The simple objects of a C*-fusion category of rank two have dimension below `2`.** -/
theorem FPdim_lt_two_of_rank_eq_two (hU : rank U = 2) (a : SimpleClass U) : FPdim a.out < 2 := by
  classical
  obtain ⟨r, P, hS, hd⟩ := exists_isSpherical_scalarDim_eq_FPdim_of_isCStarFusion (C := U)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := U)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := U)
  let _ := r
  let _ := P
  let _ : LeftRigidCategory U :=
    { leftDual := fun X => { leftDual := (Xᘁ : U), exact := PivotalCategoryB.leftDualPairing X } }
  let _ : RigidCategory U := {}
  by_cases ha : a = SimpleClass.unit ℂ U
  · rw [ha, FrobeniusPerron.FPdim_unit_out ℂ]
    norm_num
  have : IsSpherical U := hS
  obtain ⟨hn, hsq⟩ := fusionCoeff_self_le_one_of_rank_eq_two hU (fun b => hd b.out) ha
  have hn' : (fusionCoeff ℂ a.out a.out a.out : ℝ) ≤ 1 := by exact_mod_cast hn
  have h1 : 1 ≤ FPdim a.out := FrobeniusPerron.one_le_FPdim ℂ a.out (Simple.not_isZero _)
  nlinarith [mul_le_mul_of_nonneg_right hn' (zero_le_one.trans h1)]

/-- The simple objects of a fusion category of rank two equivalent to a C*-fusion category
have dimension below `2`. -/
theorem FPdim_lt_two_of_isTensorEquivalent {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [IsFusion ℂ D] (h : IsTensorEquivalent ℂ U D)
    (hD : rank D = 2) (a : D) [Simple a] : FPdim a < 2 := by
  obtain ⟨F, hF, hFt, hFe⟩ := h
  have := hFt.1
  have := hFt.2.1
  let b := F.inv.obj a
  let e : F.obj b ≅ a := F.asEquivalence.counitIso.app a
  have : Simple b := simple_obj F.inv a
  rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_map_obj ℂ ℂ F b]
  obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso b
  rw [← FrobeniusPerron.FPdim_eq_of_iso i]
  exact FPdim_lt_two_of_rank_eq_two ((rank_eq_of_equivalence F.asEquivalence).trans hD) _

end CStar

end FarTopology.Subfactor
