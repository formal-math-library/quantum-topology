import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.GradingOfCharacter
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.NumberTheory.PrimePowMul
import Canon.Lemmas.SphericalCover.PositiveLiftMugerCenter
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading

/-!
# Fusion categories of prime power dimension have a grading by a group of prime order

Let `C` be a fusion category over an algebraically closed field of characteristic zero with
`FPdim C = p ^ n`, `p` prime and `n ≠ 0`.

* `TensorCat.DrinfeldCenter.exists_isInvertible_forget_iso_unit_of_FPdimCat_eq_prime_pow`: if `C`
  is integral, its Drinfeld centre has an invertible object other than the unit that lies over
  the unit object, by the class equation `∑ [F z : 𝟙] FPdim z = FPdim C`, in which every
  dimension is a power of `p`;
* `TensorCat.exists_grading_prime_card_of_FPdimCat_eq_prime_pow`: `C` has a faithful grading by
  a group with `p` elements (Etingof–Gelaki–Nikshych–Ostrik, Proposition 9.14.1).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **The class equation of an integral fusion category of prime power dimension.** The Drinfeld
centre of an integral fusion category of dimension `p ^ n > 1` has an invertible object, other
than the unit object, whose underlying object is the unit object. -/
theorem DrinfeldCenter.exists_isInvertible_forget_iso_unit_of_FPdimCat_eq_prime_pow
    [MonoidalPreadditive C] [MonoidalLinear k C] (hC : IsIntegral k C)
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : FPdimCat k C = (p : ℝ) ^ n) :
    ∃ g : DrinfeldCenter C, IsInvertible g ∧ IsEmpty (g ≅ 𝟙_ (DrinfeldCenter C)) ∧
      Nonempty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C) := by
  classical
  obtain ⟨-, hint⟩ := hC
  have hCf : IsFusion k C := inferInstance
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hlim : PreservesFiniteLimits (DrinfeldCenter.forget C) :=
    preservesFiniteLimits_of_isSemisimple k _
  have hcolim : PreservesFiniteColimits (DrinfeldCenter.forget C) :=
    preservesFiniteColimits_of_isSemisimple k _
  have hmap : ∀ X : DrinfeldCenter C, FPdim ((DrinfeldCenter.forget C).obj X) = FPdim X :=
    fun X => FrobeniusPerron.FPdim_map_obj k k (DrinfeldCenter.forget C) X
  -- the dimensions of the classes of the centre are powers of `p`
  have hpow : ∀ z : SimpleClass (DrinfeldCenter C), ∃ i : ℕ, FPdim z.out = ((p ^ i : ℕ) : ℝ) := by
    intro z
    obtain ⟨m, hm, hdvd⟩ := exists_natDim_sq_dvd_of_hasTrivialMugerCenter k
      (fun X => by rw [← hmap X]; exact hint _)
      (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hCf) (N := p ^ (2 * n))
      (by rw [DrinfeldCenter.FPdimCat_eq_sq k, h]; push_cast; ring) z
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp ((dvd_pow_self m two_ne_zero).trans hdvd)
    exact ⟨i, hm⟩
  choose i hi using hpow
  -- the class equation
  let e := SimpleClass.unit k C
  have hclass : ∑ z, CenterInduction.forgetMult k z e * p ^ i z = p ^ n := by
    have h1 := ModularData.sum_mul_pushforward_eq
      (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
      (F := fun x => FPdim x.out) (Fm := CenterInduction.forgetMult k (C := C))
      (SimpleClass.fusionCoeff_unit_right k hsplit) (FrobeniusPerron.FPdim_out_mul_out k)
      (FrobeniusPerron.FPdim_dual_out k) (CenterInduction.sum_forgetMult_mul_forgetMult' k)
    have hG : ∀ z : SimpleClass (DrinfeldCenter C),
        ∑ x, (CenterInduction.forgetMult k z x : ℝ) * FPdim x.out = FPdim z.out := fun z => by
      rw [← hmap z.out, FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
      rfl
    simp only [hG, hi] at h1
    rw [FPdimCat, finsum_eq_sum_of_fintype] at h
    rw [h] at h1
    exact_mod_cast h1
  -- a class over the unit, other than the unit, of dimension one
  obtain ⟨z, hz, hm, hz0⟩ : ∃ z, z ≠ SimpleClass.unit k (DrinfeldCenter C) ∧
      CenterInduction.forgetMult k z e ≠ 0 ∧ i z = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : CenterInduction.forgetMult k (SimpleClass.unit k (DrinfeldCenter C)) e = 1 := by
      rw [CenterInduction.forgetMult_unit, if_pos rfl]
    have h2 : i (SimpleClass.unit k (DrinfeldCenter C)) = 0 := by
      have h := hi (SimpleClass.unit k (DrinfeldCenter C))
      rw [FrobeniusPerron.FPdim_unit_out k] at h
      have h' : p ^ i (SimpleClass.unit k (DrinfeldCenter C)) = 1 := by exact_mod_cast h.symm
      exact (pow_eq_one_iff.mp h').resolve_left hp.one_lt.ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (SimpleClass.unit k (DrinfeldCenter C))),
      h1, h2, pow_zero, one_mul] at hclass
    have hdvd : p ∣ ∑ z ∈ Finset.univ.erase (SimpleClass.unit k (DrinfeldCenter C)),
        CenterInduction.forgetMult k z e * p ^ i z := by
      refine Finset.dvd_sum fun z hz => ?_
      by_cases hm : CenterInduction.forgetMult k z e = 0
      · rw [hm, zero_mul]; exact dvd_zero p
      · exact (dvd_pow_self p (hcon z (Finset.ne_of_mem_erase hz) hm)).mul_left _
    have := (Nat.dvd_add_left hdvd).mp (hclass ▸ dvd_pow_self p hn)
    exact hp.not_dvd_one this
  have hinv : IsInvertible z.out := by
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hi, hz0, pow_zero, Nat.cast_one]
  have hFs : Simple ((DrinfeldCenter.forget C).obj z.out) :=
    (DrinfeldCenter.isInvertible_forget_obj hinv).simple k
  obtain ⟨f, hf⟩ : ∃ f : e.out ⟶ (DrinfeldCenter.forget C).obj z.out, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hm
    unfold CenterInduction.forgetMult
    have : Subsingleton (e.out ⟶ (DrinfeldCenter.forget C).obj z.out) :=
      ⟨fun a b => by rw [hcon a, hcon b]⟩
    exact Module.finrank_zero_of_subsingleton
  have hiso : IsIso f := isIso_of_hom_simple hf
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  refine ⟨z.out, hinv, ⟨fun j => hz ?_⟩, ⟨(asIso f).symm ≪≫ eu⟩⟩
  obtain ⟨eu'⟩ := SimpleClass.nonempty_unit_out_iso k (C := DrinfeldCenter C)
  exact SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ eu'.symm⟩

/-- **Prime power dimension gives a grading by a group of prime order.** A fusion category of
dimension `p ^ n > 1` has a faithful grading by a group with `p` elements, and then the
dimension of the trivial component is `p ^ (n - 1)`. -/
theorem exists_grading_prime_card_of_FPdimCat_eq_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : FPdimCat k C = (p : ℝ) ^ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G C), γ.IsFaithful ∧ Nat.card G = p ∧
      ∃ _ : IsFusion k (γ.component 1).FullSubcategory,
        FPdimCat k (γ.component 1).FullSubcategory = (p : ℝ) ^ (n - 1) := by
  have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨l, hl, G, hG₁, hG₂, γ, hγ, hG⟩ : ∃ (l : ℕ), l.Prime ∧ ∃ (G : Type) (_ : Group G)
      (_ : Finite G) (γ : Grading G C), γ.IsFaithful ∧ Nat.card G = l := by
    by_cases hint : IsIntegral k C
    · obtain ⟨g, hg, hg1, ⟨u⟩⟩ :=
        DrinfeldCenter.exists_isInvertible_forget_iso_unit_of_FPdimCat_eq_prime_pow k hint hp hn h
      have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
      obtain ⟨m, l, hl, hm, hm1, hml⟩ := exists_prime_order_tensorPow k hg hg1
      exact ⟨l, hl, exists_grading_of_forget_iso_unit k _ l hl hm hm1 hml
        (DrinfeldCenter.nonempty_forget_tensorPow_iso_unit u m)⟩
    · exact ⟨2, Nat.prime_two, exists_grading_card_two_of_not_isIntegral k
        ⟨p ^ n, by rw [h]; push_cast; rfl⟩ hint⟩
  have : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
  rw [hG, h] at hdim
  obtain ⟨r, s, hrs, hN⟩ := exists_prime_pow_mul_prime_pow_of_prime_mul_eq (isIntegral_FPdimCat k)
    hl hp hp (s := 0) (r := n) (by rw [hdim, pow_zero, mul_one])
  have hsum : r + s = n - 1 := by omega
  rw [hN, ← pow_add, hsum] at hdim
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [hpn] at hdim
  have hlp : l = p := Nat.cast_injective
    (mul_right_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hdim)
  exact ⟨G, hG₁, hG₂, γ, hγ, hG.trans hlp, this, by rw [hN, ← pow_add, hsum]⟩

end TensorCat
