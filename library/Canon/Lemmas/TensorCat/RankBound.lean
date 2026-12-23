import Canon.Lemmas.ModularData.PseudoUnitaryReal
import Canon.Lemmas.ModularData.RankBound
import Canon.Lemmas.NumberTheory.UnitFractions
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.CenterData
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Fusion categories of integral Frobenius–Perron dimension: the dimension is bounded by the rank

Let `k` be an algebraically closed field of characteristic zero.  For every `N` there is a
bound `L` such that every fusion category over `k` with `N` classes of simple objects whose
Frobenius–Perron dimension is an integer has Frobenius–Perron dimension at most `L`
(`TensorCat.exists_FPdimCat_le_of_rank`).  The fusion multiplicities of a fusion category are
bounded by its Frobenius–Perron dimension, so such categories have finitely many fusion rules.
This is the first half of the proof of Proposition 8.38 of Etingof, Nikshych and Ostrik, *On
fusion categories*.

The proof is the class equation of the spherical cover `D` of the category in its Drinfeld
centre `E`, a modular category (`TensorCat.natCast_FPdimCat_le_of_isSpherical`): the centre is
pseudo-unitary, so the quotients `FPdim(E) / FPdim(z)²` are algebraic integers; the simple
objects `z` of the centre that lie over the unit object have integral dimensions, which divide
`FPdim(D)`; and the class equation writes `1` as a sum of at most `rank D` unit fractions with
`1 / FPdim(D)` among them, so Landau's bound applies.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace FrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of an object of a fusion category is the sum over the
classes of simple objects of the multiplicity of the class in the object times the dimension
of the class. -/
theorem FPdim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (Y : C) :
    FPdim Y = ∑ x : SimpleClass C, (Module.finrank k (x.out ⟶ Y) : ℝ) * FPdim x.out := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  rw [← hχ, GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) (fun a : SimpleClass C => a.out)
      SimpleClass.homOrthogonal_out (fun Y hY => SimpleClass.exists_nonempty_iso_out Y hY) Y,
    map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]

omit [IsAlgClosed k] in
/-- The representative of the class of the unit object has Frobenius–Perron dimension `1`. -/
theorem FPdim_unit_out : FPdim (SimpleClass.unit k C).out = 1 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  rw [FPdim_eq_of_iso e, FPdim_unit k]

omit [IsAlgClosed k] in
/-- Dual classes of simple objects have the same Frobenius–Perron dimension. -/
theorem FPdim_dual_out (x : SimpleClass C) :
    FPdim (SimpleClass.dual k x).out = FPdim x.out := by
  let _ := IsMultitensor.rigidCategory k C
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x (x.outᘁ)
  rw [FPdim_eq_of_iso e]
  exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k x.out (x.outᘁ)

end FrobeniusPerron

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [RigidCategory D] [PivotalCategoryB D] [IsSpherical D] [IsFusion k D]

/-- **The class equation bounds the dimension of a spherical fusion category.** Let `k` be
algebraically closed of characteristic zero and `D` a fusion category over `k` with a spherical
structure, whose Frobenius–Perron dimension is a natural number `Δ`.  Let `L` bound the
denominators in every way of writing `1` as a sum of at most `rank D` unit fractions indexed by
the classes of simple objects of the Drinfeld centre of `D`.  Then `Δ ≤ L`. -/
theorem natCast_FPdimCat_le_of_isSpherical {Δ L : ℕ} (hΔ : FPdimCat k D = Δ)
    (hL : ∀ (s : Finset (SimpleClass (DrinfeldCenter D)))
      (m n : SimpleClass (DrinfeldCenter D) → ℕ), ∑ i ∈ s, m i ≤ rank D →
      (∀ i ∈ s, 0 < n i) → ∑ i ∈ s, (m i : ℚ) / (n i : ℚ) = 1 → ∀ i ∈ s, m i ≠ 0 → n i ≤ L) :
    Δ ≤ L := by
  classical
  have hD : IsFusion k D := inferInstance
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass D => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion k hD hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter D) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hD hdim
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter D)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (DrinfeldCenter D)) := Fintype.ofFinite _
  have hRZ : IsRibbon (pivotalTwist (DrinfeldCenter D) pivotalIso pivotalIso_naturality) := hmod.1.2
  have hsplit : ∀ X : D, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  -- the Frobenius–Perron dimensions of `D` and of its centre `E`
  have hFD := FrobeniusPerron.FPdim_out_mul_out k (C := D)
  have hFDpos : ∀ x : SimpleClass D, 0 < FPdim x.out := fun x =>
    zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _))
  have hFE := FrobeniusPerron.FPdim_out_mul_out k (C := DrinfeldCenter D)
  have hFEpos : ∀ z : SimpleClass (DrinfeldCenter D), 0 < FPdim z.out := fun z =>
    zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim k z.out (Simple.not_isZero _))
  have hΔ' : ∑ x : SimpleClass D, FPdim x.out ^ 2 = (Δ : ℝ) := by
    rw [← hΔ, FPdimCat, finsum_eq_sum_of_fintype]
  -- the forgetful functor preserves the Frobenius–Perron dimension
  have hG : ∀ z : SimpleClass (DrinfeldCenter D),
      FPdim z.out = ∑ x : SimpleClass D, (CenterInduction.forgetMult k z x : ℝ) * FPdim x.out := by
    intro z
    let _ := IsLocallyFinite.toAbelian k D
    have := preservesFiniteLimits_of_isSemisimple k (DrinfeldCenter.forget D)
    have := preservesFiniteColimits_of_isSemisimple k (DrinfeldCenter.forget D)
    rw [← FrobeniusPerron.FPdim_map_obj k k (DrinfeldCenter.forget D) z.out,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    rfl
  have hFind := CenterInduction.sum_forgetMult_mul_forgetMult' k (C := D)
  have hsumE : ∑ z : SimpleClass (DrinfeldCenter D), FPdim z.out ^ 2 = ((Δ ^ 2 : ℕ) : ℝ) := by
    simp_rw [hG]
    rw [ModularData.sum_pushforward_sq hFD (FrobeniusPerron.FPdim_dual_out k) hFind, hΔ']
    push_cast
    rfl
  -- the centre data of `E` and its pseudo-unitarity
  obtain ⟨J, _, _, M, dualJ, oneJ, S, dJ, Fm', g, hcd⟩ :=
    IsRibbon.exists_isCenterData k (C := DrinfeldCenter D) hRZ
  obtain ⟨K, φ, d₀, S₀, dJ₀, hd₀, -, -, hcd'⟩ := hcd.exists_complex
  have hpu := fun z => hcd'.sq_eq_ofReal_sq_complex hFE (FrobeniusPerron.FPdim_unit_out k) hFEpos
    (FrobeniusPerron.FPdim_dual_out k) hsumE z
  -- the integrality of the modular category `E`
  have hint : ∀ z : SimpleClass (DrinfeldCenter D),
      IsIntegral ℤ ((∑ w : SimpleClass (DrinfeldCenter D), ((FPdim w.out : ℝ) : ℂ) ^ 2) /
        ((FPdim z.out : ℝ) : ℂ) ^ 2) := by
    intro z
    have h1 := ModularData.isIntegral_sum_dim_sq_div_sq
      (N := fun x y z : SimpleClass (DrinfeldCenter D) => fusionCoeff k x.out y.out z.out)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit k (DrinfeldCenter D))
      (S := sMatrix k (pivotalTwist (DrinfeldCenter D) pivotalIso pivotalIso_naturality))
      (d := fun z => ribbonScalarDim k (pivotalTwist (DrinfeldCenter D)
        pivotalIso pivotalIso_naturality) z.out)
      (hmod.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
      (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z : SimpleClass (DrinfeldCenter D) => fusionCoeff_comm k x.out y.out z.out)
      (sMatrix_mul_sMatrix k _ hRZ.1)
      (sMatrix_symm k _) (sMatrix_unit_right k _) (hRZ.sMatrix_dual_dual k)
      (fun x : SimpleClass (DrinfeldCenter D) => ribbonScalarDim_ne_zero k _ x.out)
      (hRZ.ribbonScalarDim_dual_out k)
      (ribbonScalarDim_unit_out k _ hRZ.1) z
    have h2 : (∑ x : SimpleClass (DrinfeldCenter D),
        ribbonScalarDim k (pivotalTwist (DrinfeldCenter D)
          pivotalIso pivotalIso_naturality) x.out ^ 2) /
        ribbonScalarDim k (pivotalTwist (DrinfeldCenter D)
          pivotalIso pivotalIso_naturality) z.out ^ 2
          = algebraMap K k ((∑ x, d₀ x ^ 2) / d₀ z ^ 2) := by
      rw [map_div₀, map_sum, map_pow]
      simp only [map_pow]
      rw [← hd₀ z]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [← hd₀ x]; rfl
    rw [h2] at h1
    have h3 : IsIntegral ℤ ((∑ x, d₀ x ^ 2) / d₀ z ^ 2) :=
      (isIntegral_algebraMap_iff (algebraMap K k).injective).mp h1
    have h4 := map_isIntegral_int φ h3
    rw [map_div₀, map_sum, map_pow] at h4
    simp only [map_pow] at h4
    rw [hpu z] at h4
    convert h4 using 2
    exact Finset.sum_congr rfl fun w _ => (hpu w).symm
  -- the class equation
  refine ModularData.natCast_le_of_classEquation (I := SimpleClass D)
    (Z := SimpleClass (DrinfeldCenter D))
    (N := fun x y z => fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k D) (F := fun x => FPdim x.out)
    (Fm := CenterInduction.forgetMult k) (oneZ := SimpleClass.unit k (DrinfeldCenter D))
    (G := fun z => FPdim z.out) (fun m n hm hn hsum z hz => ?_)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_frobenius_of_split k hsplit)
    (SimpleClass.fusionCoeff_unit_right k hsplit)
    hFD hFDpos (FrobeniusPerron.FPdim_unit_out k) (FrobeniusPerron.FPdim_dual_out k) hΔ' hFind
    (fun x => ?_) hG hint
  · refine hL Finset.univ m n (hm.trans_eq ?_) (fun i _ => hn i) hsum z (Finset.mem_univ z) hz
    rw [rank, Nat.card_eq_fintype_card]
  · convert CenterInduction.forgetMult_unit k x

end Spherical

namespace SphericalCover

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

/-- **The Frobenius–Perron dimension of the spherical cover.** Let `C` be a fusion category
over an algebraically closed field in which `2` is invertible. The Frobenius–Perron dimension
of its spherical cover is twice that of `C`: the simple objects of the cover are the simple
objects of `C`, each with two structures. -/
theorem FPdimCat_eq_two_mul (h2 : (2 : k) ≠ 0) [IsFusion k (SphericalCover C)] :
    FPdimCat k (SphericalCover C) = 2 * FPdimCat k C := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := exists_simple_signObj k h2 (C := C)
  have hFP : ∀ A : SphericalCover C, FPdim A = FPdim A.obj := fun A => by
    let _ := IsLocallyFinite.toAbelian k C
    have := preservesFiniteLimits_of_isSemisimple k (forget C)
    have := preservesFiniteColimits_of_isSemisimple k (forget C)
    exact (FrobeniusPerron.FPdim_map_obj k k (forget C) A).symm
  rw [FPdimCat, @SimpleClass.finsum_out_eq_sum_of_complete _ _ _ _ _ _ _ (signObj hN) hsimple
    (signObj_injective hN h2) hsurj (fun A => FPdim A ^ 2)
    (fun X Y _ _ ⟨e⟩ => by rw [FrobeniusPerron.FPdim_eq_of_iso e]),
    FPdimCat, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, hFP, hFP]
  change FPdim a.out ^ 2 + FPdim a.out ^ 2 = 2 * FPdim a.out ^ 2
  ring

end SphericalCover

section Rank

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The Frobenius–Perron dimension is bounded by the rank.** Over an algebraically closed
field of characteristic zero, for every `N` there is a bound `L` such that every fusion
category with `N` classes of simple objects whose Frobenius–Perron dimension is an integer has
Frobenius–Perron dimension at most `L`. -/
theorem exists_FPdimCat_le_of_rank (N : ℕ) :
    ∃ L : ℕ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C], rank C = N → (∃ n : ℤ, FPdimCat k C = n) → FPdimCat k C ≤ L := by
  obtain ⟨L, hL⟩ := Nat.exists_bound_of_sum_div_eq_one.{max u v} (2 * N)
  refine ⟨L, fun C _ _ _ _ _ hrank ⟨n, hn⟩ => ?_⟩
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hE : IsFusion k (SphericalCover C) := SphericalCover.isFusion k h2
  have hrk := SphericalCover.rank_eq_two_mul k h2 (C := C)
  have hn0 : 0 ≤ n := by
    have h := FrobeniusPerron.FPdimCat_nonneg k (C := C)
    rw [hn] at h
    exact_mod_cast h
  have hnat : (n : ℝ) = (n.toNat : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hn0).symm
  have hΔ : FPdimCat k (SphericalCover C) = ((2 * n.toNat : ℕ) : ℝ) := by
    rw [SphericalCover.FPdimCat_eq_two_mul k h2, hn, hnat]
    push_cast
    rfl
  have key := natCast_FPdimCat_le_of_isSpherical k (D := SphericalCover C) hΔ
    fun s m n' hm hn' hs i hi hmi => hL s m n' (by rw [hrk, hrank] at hm; exact hm) hn' hs i hi hmi
  rw [hn, hnat]
  exact_mod_cast (Nat.le_mul_of_pos_left _ two_pos).trans key

end Rank

end TensorCat
