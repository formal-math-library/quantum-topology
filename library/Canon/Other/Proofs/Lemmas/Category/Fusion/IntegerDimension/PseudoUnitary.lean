import Canon.Other.Proofs.Lemmas.Category.BasedRing.ExtremalCharacter
import Canon.Other.Proofs.Lemmas.Category.Center.FPDim
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Modular.FormalCodegree
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

/-!
# Spherical fusion categories of integer Frobenius–Perron dimension

In a spherical fusion category of integer dimension `D` over an algebraically closed field of
characteristic zero the squared quantum dimensions are the squared Frobenius–Perron dimensions
and are rational. In the centre these squares are natural numbers which divide `D ^ 2`.

The formal codegree of the Frobenius–Perron character of the centre is `D ^ 2` and divides the
global dimension of the centre, so the global dimension of the category divided by `D` is an
algebraic integer; the bound on complex characters then forces all its conjugates to the extreme.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The dimensions of a pivotal fusion category are the values on the simple classes of a
character of its Grothendieck ring. -/
theorem exists_ringHom_qdim [PivotalCategory C] :
    ∃ φ : GrothendieckRing k C →+* k,
      ∀ s : SimpleClass C, φ (GrothendieckRing.basis k C s) = qdim k s.rep := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  let b := GrothendieckRing.basis k C
  let L : GrothendieckRing k C →ₗ[ℤ] k := b.constr ℤ fun s => qdim k s.rep
  have hL : ∀ X : C, L (GrothendieckRing.classOf k X) = qdim k X := fun X => by
    rw [(isSplittingFamily_simpleRep k).qdim_eq_sum_finrank X]
    refine (b.constr_apply_fintype ℤ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Module.Basis.equivFun_apply, GrothendieckRing.repr_classOf, multiplicity_eq_finrank_hom,
      zsmul_eq_mul, Int.cast_natCast]
  have htensor : ∀ X Y : C, qdim k (X ⊗ Y) = qdim k X * qdim k Y := fun X Y => by
    have hc : X ◁ catTrace (𝟙 Y) = (ρ_ X).hom ≫ (λ_ X).inv ≫ catTrace (𝟙 Y) ▷ X ≫
        (λ_ X).hom ≫ (ρ_ X).inv := by
      obtain ⟨c, hc⟩ : ∃ c : k, catTrace (𝟙 Y) = c • 𝟙 (𝟙_ C) :=
        ⟨_, (endScalar_smul_id _).symm⟩
      simp [hc]
    rw [qdim, qdim, qdim, ← catTrace_id, ← catTrace_id X, ← catTrace_id Y, ← id_tensorHom_id,
      catTrace_tensor _ _ hc, endScalar_comp, mul_comm]
  refine ⟨{ toFun := L
            map_one' := ?_
            map_mul' := fun x y => ?_
            map_zero' := map_zero L
            map_add' := map_add L }, fun s => b.constr_basis ℤ _ s⟩
  · rw [GrothendieckRing.one_eq_classOf, hL, qdim, catDim_unit, endScalar_id]
  · conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, b]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [GrothendieckRing.basis_mul_basis, hL, htensor]
    simp [L, b]

variable [CharZero k] [PivotalCategory C] [IsSpherical C]

/-- In a spherical fusion category of integer dimension `N` the squares of the quantum dimensions
are rational and are the squares of the Frobenius–Perron dimensions. -/
theorem exists_rat_qdim_sq_eq_fpDim_sq {N : ℕ} (hN : fpDimCategory k C = N) (s : SimpleClass C) :
    ∃ q : ℚ, qdim k s.rep ^ 2 = (q : k) ∧ fpDim k s.rep ^ 2 = (q : ℝ) := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have hdim : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  have hF := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero hdim
  have hFin := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  let R := DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  let b := GrothendieckRing.basis k (DrinfeldCenter C)
  have hb := GrothendieckRing.isFusionRing k (DrinfeldCenter C)
  have : Module.Finite ℤ (GrothendieckRing k (DrinfeldCenter C)) := Module.Finite.of_basis b
  let f : GrothendieckRing k (DrinfeldCenter C) →+* ℝ :=
    { toFun := BasedRing.fpDim b
      map_one' := BasedRing.fpDim_one hb
      map_mul' := BasedRing.fpDim_mul hb
      map_zero' := map_zero _
      map_add' := map_add _ }
  let M := algebraicClosure ℚ ℝ
  have : Algebra.IsAlgebraic ℚ M := algebraicClosure.isAlgebraic ℚ ℝ
  let g : M →ₐ[ℚ] k := IsAlgClosed.lift
  let fM := f.codRestrict M fun x => mem_algebraicClosure_iff.2
    (((IsIntegral.of_finite ℤ x).map f.toIntAlgHom).tower_top).isAlgebraic
  let χ : GrothendieckRing k (DrinfeldCenter C) →+* k := g.toRingHom.comp fM
  have hsum : ∑ W, χ (b W) * χ (b (GrothendieckRing.dualClass k W)) = ((N : k)) ^ 2 := by
    have h1 : ∑ W, fM (b W) * fM (b (GrothendieckRing.dualClass k W)) = (N : M) ^ 2 := by
      refine Subtype.ext ?_
      push_cast
      calc ∑ W, f (b W) * f (b (GrothendieckRing.dualClass k W))
          = fpDimCategory k (DrinfeldCenter C) := by
            rw [fpDimCategory, BasedRing.fpDimTotal_eq_sum]
            refine Finset.sum_congr rfl fun W _ => ?_
            change BasedRing.fpDim b (b W) * BasedRing.fpDim b (b _) = _
            rw [BasedRing.fpDim_dual (GrothendieckRing.isBasedInvolution_dualClass k), sq]
        _ = (N : ℝ) ^ 2 := by rw [DrinfeldCenter.fpDimCategory_eq_sq, hN]
    simpa [χ, map_sum] using congrArg g h1
  have hN0 : (0 : ℝ) < N := hN ▸ lt_of_lt_of_le
    (Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨unitClass k C⟩, inferInstance⟩))
    (simpleRank_le_fpDimCategory k)
  have hNk : (N : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.cast_pos.1 hN0).ne'
  have hdiv := isIntegral_sphericalDim_div_formalCodegree χ (by
    rw [hsum]; exact pow_ne_zero 2 hNk)
  rw [hsum, sphericalDim_eq_globalDim, DrinfeldCenter.globalDim_eq_sq, ← div_pow] at hdiv
  obtain ⟨φ, hφ⟩ := exists_ringHom_qdim k (C := C)
  have hΔ : ∑ t, φ (GrothendieckRing.basis k C t) ^ 2 = globalDim k C := by
    rw [globalDim_eq_sum_qdim_sq]
    exact Finset.sum_congr (by ext; simp) fun t _ => by rw [hφ]
  obtain ⟨q, hq, hq'⟩ := BasedRing.exists_rat_sq_eq (GrothendieckRing.isFusionRing k C) φ
    (by rw [← hN]; rfl) (by rw [hΔ]; exact hdim) (by rw [hΔ]; exact hdiv.of_pow two_pos) s
  exact ⟨q, by rw [← hφ]; exact hq, by rw [fpDim, GrothendieckRing.classOf_rep]; exact hq'⟩

/-- In a spherical fusion category of integer dimension `N` the global dimension is `N`. -/
theorem globalDim_eq_natCast {N : ℕ} (hN : fpDimCategory k C = N) : globalDim k C = N := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  choose q hq hq' using exists_rat_qdim_sq_eq_fpDim_sq k hN
  have hsum : ∑ s, q s = (N : ℚ) := by
    refine (Rat.cast_injective (α := ℝ)) ?_
    rw [Rat.cast_sum, Rat.cast_natCast, ← hN, fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun s _ => (hq' s).symm
  rw [globalDim_eq_sum_qdim_sq, ← Rat.cast_natCast, ← hsum, Rat.cast_sum]
  exact Finset.sum_congr (by ext; simp) fun s _ => hq s

/-- In the centre of a spherical fusion category of integer dimension `N` the squares of the
Frobenius–Perron dimensions of the simple objects are natural numbers dividing `N ^ 2`. -/
theorem exists_fpDim_sq_mul_eq [IsFusionCategory k (DrinfeldCenter C)] {N : ℕ}
    (hN : fpDimCategory k C = N) (W : SimpleClass (DrinfeldCenter C)) :
    ∃ m : ℕ, fpDim k W.rep ^ 2 * (m : ℝ) = (N : ℝ) ^ 2 := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have hFin := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  let R := DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  have hdim : globalDim k (DrinfeldCenter C) = (N : k) ^ 2 := by
    rw [DrinfeldCenter.globalDim_eq_sq, globalDim_eq_natCast k hN]
  have hN0 : (0 : ℝ) < N := hN ▸ lt_of_lt_of_le
    (Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨unitClass k C⟩, inferInstance⟩))
    (simpleRank_le_fpDimCategory k)
  have hNk : ((N ^ 2 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero 2 (Nat.cast_pos.1 hN0).ne')
  obtain ⟨φ, hφ⟩ := exists_ringHom_qdim k (C := DrinfeldCenter C)
  have hsumφ : ∑ t, φ (GrothendieckRing.basis k (DrinfeldCenter C) t) ^ 2 = ((N ^ 2 : ℕ) : k) := by
    rw [Nat.cast_pow, ← hdim, globalDim_eq_sum_qdim_sq]
    exact Finset.sum_congr (by ext; simp) fun t _ => by rw [hφ]
  obtain ⟨q, hq, hq'⟩ := BasedRing.exists_rat_sq_eq
    (GrothendieckRing.isFusionRing k (DrinfeldCenter C)) φ
    (N := N ^ 2) (by
      rw [show BasedRing.fpDimTotal (GrothendieckRing.basis k (DrinfeldCenter C)) =
        fpDimCategory k (DrinfeldCenter C) from rfl, DrinfeldCenter.fpDimCategory_eq_sq, hN]
      push_cast; rfl)
    (by rw [hsumφ]; exact hNk)
    (by rw [hsumφ, div_self hNk]; exact isIntegral_one) W
  rw [hφ] at hq
  have hS : IsUnit (sMatrix k (DrinfeldCenter C)) :=
    (isUnit_sMatrix_iff k).2 ⟨by rw [← globalDim_eq_sum_qdim_sq, hdim, ← Nat.cast_pow]; exact hNk,
      DrinfeldCenter.hasTrivialMuegerCentre (k := k)⟩
  have hint : IsIntegral ℤ (((N : ℚ) ^ 2 / q : ℚ) : k) := by
    have h0 := sMatrix_mul_self_apply hS W (GrothendieckRing.dualClass k W)
    rw [if_pos rfl, Matrix.mul_apply, hdim] at h0
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, ← hq, ← h0, Finset.sum_div]
    refine IsIntegral.sum _ fun Y _ => ?_
    rw [sq, mul_div_mul_comm]
    refine (isIntegral_sMatrix_div (k := k) W Y).mul ?_
    rw [sMatrix_comm Y, ← qdim_dualClass W]
    exact isIntegral_sMatrix_div (k := k) _ Y
  have hint' : IsIntegral ℤ ((N : ℚ) ^ 2 / q) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 (by simpa using hint)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  have hpos : 0 < fpDim k W.rep ^ 2 :=
    pow_pos (lt_of_lt_of_le one_pos (one_le_fpDim_of_simple k W.rep)) 2
  have hqW : fpDim k W.rep ^ 2 = (q : ℝ) := by
    rw [fpDim, GrothendieckRing.classOf_rep]; exact hq'
  have hq0 : (0 : ℝ) < q := hqW ▸ hpos
  have hz' : (z : ℝ) = (N : ℝ) ^ 2 / q := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hz
    simpa using this
  have hz0 : 0 ≤ z := by
    exact_mod_cast hz'.symm ▸ (div_nonneg (sq_nonneg _) hq0.le : (0 : ℝ) ≤ (N : ℝ) ^ 2 / q)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  refine ⟨m, ?_⟩
  rw [hqW, show (m : ℝ) = (N : ℝ) ^ 2 / q by exact_mod_cast hz', mul_comm,
    div_mul_cancel₀ _ hq0.ne']

end Canon
