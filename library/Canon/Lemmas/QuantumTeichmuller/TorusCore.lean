/-
A representation of the polynomial core of the torus with one puncture at a cube root of unity.
-/
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.QuantumTeichmuller.SquareShadow

/-!
# The torus with one puncture at a cube root of unity

At a primitive cube root of unity `ω` a diagonal operator, a cyclic shift and the product of
their inverses give the Chekhov–Fock algebra of the Farey triangulation of the torus with one
puncture an irreducible representation on `ℂ³` with cubes `1`, in which the element of the surface
acts by `1`.  It spreads to a representation of the polynomial core, cusped, with shadow the
inclusion of the group of the torus in `PSL(2, ℂ)`.

## Main results

* `FareySet.Modular.exists_torusCore`: the representation on `ℂ³`.
-/

open CentralFractionEval Hyperbolic Skein.QuantumTorus
open scoped MatrixGroups

noncomputable section

namespace FareySet

open IdealTriangulation

namespace Modular

/-- Multiplication of functions on `Fin 3` by `w`. -/
def diagonalOperator (w : Fin 3 → ℂ) : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := w * v
  map_add' := mul_add w
  map_smul' c v := mul_smul_comm c w v

/-- The cyclic shift of functions on `Fin 3` by `k`. -/
def shiftOperator (k : Fin 3) : Module.End ℂ (Fin 3 → ℂ) where
  toFun v i := v (i + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The diagonal operator of the powers of a primitive cube root of unity and the shift have no
common invariant subspace other than the two trivial ones. -/
theorem eq_bot_or_eq_top_of_diagonal_shift {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {W : Submodule ℂ (Fin 3 → ℂ)} (hA : ∀ v ∈ W, diagonalOperator (fun i => ω ^ (i : ℕ)) v ∈ W)
    (hB : ∀ v ∈ W, shiftOperator 1 v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have h1 := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using h1
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv0 (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
  let A := diagonalOperator fun i => ω ^ (i : ℕ)
  have hsingle : (Pi.single j 1 : Fin 3 → ℂ) ∈ W := by
    have hmem : v + (ω ^ (2 * (j : ℕ))) • A v + (ω ^ (j : ℕ)) • A (A v) ∈ W :=
      W.add_mem (W.add_mem hv (W.smul_mem _ (hA v hv))) (W.smul_mem _ (hA _ (hA v hv)))
    have he : v + (ω ^ (2 * (j : ℕ))) • A v + (ω ^ (j : ℕ)) • A (A v) =
        (3 * v j) • Pi.single j 1 := by
      funext i
      simp only [A, diagonalOperator, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases i <;> fin_cases j <;> simp <;> grind
    rw [he] at hmem
    have := W.smul_mem (3 * v j)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero three_ne_zero hj), one_smul] at this
  have hshift : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → ℂ) ∈ W →
      (Pi.single (i - 1) 1 : Fin 3 → ℂ) ∈ W := fun i hi => by
    have := hB _ hi
    rwa [show shiftOperator 1 (Pi.single i 1 : Fin 3 → ℂ) = Pi.single (i - 1) 1 from funext fun l =>
      by simp [shiftOperator, Pi.single_apply, eq_sub_iff_add_eq]] at this
  refine Or.inr (eq_top_iff.2 fun u _ => ?_)
  have hall : ∀ i, (Pi.single i 1 : Fin 3 → ℂ) ∈ W := fun i => by
    have h1 := hshift _ hsingle
    have h2 := hshift _ h1
    fin_cases i <;> fin_cases j <;> assumption
  rw [pi_eq_sum_univ u]
  exact W.sum_mem fun i _ => W.smul_mem _ (by
    convert hall i using 1
    funext l
    simp [Pi.single_apply, eq_comm])

/-- The inclusion of the cusps in the sphere at infinity has all parameters `1` along the Farey
triangulation of the torus. -/
theorem squareRatio_puncturedTorus_eq_one {z : Cusp → OnePoint ℂ}
    (hzi : z infty = OnePoint.infty) (hzq : ∀ q : ℚ, z (ofRat q) = ((q : ℂ) : OnePoint ℂ))
    {X : ModelTriangulation torusGroup Cusp (Fin 3) → Fin 3 → ℂ}
    (hX : ∀ T h v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
      X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) (i : Fin 3) :
    X puncturedTorus i = 1 := by
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_zero
      ((torusLabel_symm _ _).trans torusLabel_infty_zero), hzi, hzq, hzq, hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]
  · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_one torusLabel_zero_one, hzi, hzq, hzq, hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]
  · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_two
      ((torusLabel_symm _ _).trans torusLabel_infty_one), hzi, hzq, hzq, hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]

/-- At a primitive cube root of unity `ω` there are units `a`, `b`, `c` of the endomorphisms of
`ℂ³` with the relations of the three generators of the torus, cubes `1` and product `ω • 1`, of
which `a` and `b` do not commute and have no common invariant subspace but the trivial ones. -/
theorem exists_cubeRootOperators {ω : ℂˣ} (hω : IsPrimitiveRoot (ω : ℂ) 3) :
    ∃ a b c : (Module.End ℂ (Fin 3 → ℂ))ˣ,
      (a : Module.End ℂ (Fin 3 → ℂ)) * b = ((ω : ℂ) ^ 2) • ((b : Module.End ℂ (Fin 3 → ℂ)) * a) ∧
      (a : Module.End ℂ (Fin 3 → ℂ)) * c = (ω : ℂ) • ((c : Module.End ℂ (Fin 3 → ℂ)) * a) ∧
      (b : Module.End ℂ (Fin 3 → ℂ)) * c = ((ω : ℂ) ^ 2) • ((c : Module.End ℂ (Fin 3 → ℂ)) * b) ∧
      (a : Module.End ℂ (Fin 3 → ℂ)) ^ 3 = 1 ∧ (b : Module.End ℂ (Fin 3 → ℂ)) ^ 3 = 1 ∧
      (c : Module.End ℂ (Fin 3 → ℂ)) ^ 3 = 1 ∧
      (a : Module.End ℂ (Fin 3 → ℂ)) * b * c = (ω : ℂ) • 1 ∧
      (a : Module.End ℂ (Fin 3 → ℂ)) * b ≠ (b : Module.End ℂ (Fin 3 → ℂ)) * a ∧
      ∀ W : Submodule ℂ (Fin 3 → ℂ), (∀ v ∈ W, (a : Module.End ℂ (Fin 3 → ℂ)) v ∈ W) →
        (∀ v ∈ W, (b : Module.End ℂ (Fin 3 → ℂ)) v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  set w : ℂ := (ω : ℂ) with hw
  have h3 : w ^ 3 = 1 := hω.pow_eq_one
  let A : Module.End ℂ (Fin 3 → ℂ) := diagonalOperator fun i => w ^ (i : ℕ)
  let A' : Module.End ℂ (Fin 3 → ℂ) := diagonalOperator fun i => w ^ (2 * (i : ℕ))
  have hcube : ∀ i : Fin 3, w ^ (i : ℕ) * w ^ (2 * (i : ℕ)) = 1 := fun i => by
    rw [← pow_add, ← one_add_mul (2 : ℕ), pow_mul, show (1 + 2 : ℕ) = 3 from rfl, h3, one_pow]
  have e1 : A * A' = 1 := LinearMap.ext fun v => funext fun i => by
    change w ^ (i : ℕ) * (w ^ (2 * (i : ℕ)) * v i) = v i
    rw [← mul_assoc, hcube, one_mul]
  have e2 : A' * A = 1 := LinearMap.ext fun v => funext fun i => by
    change w ^ (2 * (i : ℕ)) * (w ^ (i : ℕ) * v i) = v i
    rw [← mul_assoc, mul_comm (w ^ (2 * (i : ℕ))), hcube, one_mul]
  have hBB : ∀ (j k : Fin 3), j + k = 0 → shiftOperator j * shiftOperator k = 1 := fun j k h =>
    LinearMap.ext fun v => funext fun i => by
      change v (i + j + k) = v i
      rw [add_assoc, h, add_zero]
  have hAB : A * shiftOperator 1 = (w ^ 2) • (shiftOperator 1 * A) :=
    LinearMap.ext fun v => funext fun i => by
      change w ^ (i : ℕ) * v (i + 1) = w ^ 2 * (w ^ ((i + 1 : Fin 3) : ℕ) * v (i + 1))
      fin_cases i <;> simp <;> grind
  let C : Module.End ℂ (Fin 3 → ℂ) :=
    diagonalOperator (fun i => w * w ^ (2 * ((i + 2 : Fin 3) : ℕ))) * shiftOperator 2
  have hAC : A * C = w • (C * A) := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [A, C, diagonalOperator, shiftOperator] <;> grind
  have hBC : shiftOperator 1 * C = (w ^ 2) • (C * shiftOperator 1) :=
    LinearMap.ext fun v => funext fun i => by
      fin_cases i <;> simp [C, diagonalOperator, shiftOperator] <;> grind
  have hA3 : A ^ 3 = 1 := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [A, pow_succ, diagonalOperator] <;> grind
  have hB3 : (shiftOperator 1) ^ 3 = 1 := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [pow_succ, shiftOperator]
  have hC3 : C ^ 3 = 1 := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [C, pow_succ, diagonalOperator, shiftOperator] <;> grind
  have hABC : A * shiftOperator 1 * C = w • 1 := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [A, C, diagonalOperator, shiftOperator] <;> grind
  refine ⟨⟨A, A', e1, e2⟩,
    ⟨shiftOperator 1, shiftOperator 2, hBB 1 2 (by decide), hBB 2 1 (by decide)⟩,
    ⟨C, C * C, by rw [← mul_assoc, ← pow_three', hC3], by rw [← pow_three', hC3]⟩,
    hAB, hAC, hBC, hA3, hB3, hC3, hABC, fun h => ?_,
    fun W hA hB => eq_bot_or_eq_top_of_diagonal_shift hω hA hB⟩
  have h' := congrFun (LinearMap.congr_fun h 1) 0
  simp [A, diagonalOperator, shiftOperator] at h'
  exact hω.ne_one (by norm_num) h'.symm

/-- **The torus with one puncture at a primitive cube root of unity**: an irreducible
representation of the polynomial core on `ℂ³`, cubes of whose generators act by the parameters
of the inclusion of the cusps, whose elements of the puncture and of the surface act by `1`, and
two of whose generators do not commute. -/
theorem exists_torusCore {ω : ℂˣ} (hω : IsPrimitiveRoot (ω : ℂ) 3) :
    ∃ (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ω (Fin 3 → ℂ))
      (z : Cusp → OnePoint ℂ)
      (r : torusGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∀ g : torusGroup, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ)))) ∧
      Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (r g) (z c)) ∧
      ρ.IsIrreducible ∧
      (∀ T i (hi : T.IsInnerEdge i) v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ →
        T.label s(v₂, v₄) = some i → ρ.hom T (InnerChekhovFock.gen ω T i hi) ^ 3 =
          shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) • 1) ∧
      (∀ T, (∀ c, ρ.hom T (T.cuspElement ω c) = 1) ∧ ρ.hom T (T.surfaceElement ω) = 1) ∧
      ∀ h0 h1, ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 0 h0) *
          ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 1 h1) ≠
        ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 1 h1) *
          ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 0 h0) := by
  classical
  obtain ⟨z, r, hinj, hz, hzi, hzq, hr⟩ := exists_cuspMap torusGroup
  have hin : ∀ (T : ModelTriangulation torusGroup Cusp (Fin 3)) i, T.IsInnerEdge i :=
    fun T i _ _ hab => exists_sbtw_of_ne (T.isEdge_of_label_eq_some hab).ne
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ℂ ω
  obtain ⟨X, hX, hX0, hflip, hre⟩ :=
    exists_squareRatio_family (p := modelProj torusGroup Cusp (Fin 3))
      (cusp := modelCusp torusGroup Cusp (Fin 3)) (ι := Fin 3)
      (shearBendRatio_smul_of_equivariant hz) hinj
  have hone := squareRatio_puncturedTorus_eq_one hzi hzq hX
  obtain ⟨A, B, C, hAB, hAC, hBC, hA3, hB3, hC3, hABC, hne, hirr₀⟩ := exists_cubeRootOperators hω
  have h3 : (ω : ℂ) ^ 3 = 1 := hω.pow_eq_one
  let u : {i : Fin 3 // puncturedTorus.IsInnerEdge i} → (Module.End ℂ (Fin 3 → ℂ))ˣ :=
    fun i => ![A, B, C] i.1
  have : Fintype {i : Fin 3 // puncturedTorus.IsInnerEdge i} := Fintype.ofFinite _
  obtain ⟨ρ₀, hρ₀⟩ := exists_algHom_single ω puncturedTorus.edgeFormInner
    (fun a b => puncturedTorus.edgeFormInner_swap a b) u (fun ⟨i, hi⟩ ⟨j, hj⟩ => by
      rw [edgeFormInner_apply, innerExtend_single, innerExtend_single, edgeForm_single_single,
        adjacency_puncturedTorus]
      have hm4 : (ω : ℂ) ^ (-4 : ℤ) = (ω : ℂ) ^ 2 := by
        rw [show (-4 : ℤ) = ((2 : ℕ) : ℤ) + 3 * (-2) by norm_num, zpow_add₀ ω.ne_zero,
          zpow_mul, zpow_natCast, zpow_ofNat, h3, one_zpow, mul_one]
      have h4 : (ω : ℂ) ^ (4 : ℤ) = (ω : ℂ) := by
        rw [zpow_ofNat, pow_succ, h3, one_mul]
      have hBA : (B : Module.End ℂ (Fin 3 → ℂ)) * A = (ω : ℂ) • ((A : Module.End ℂ (Fin 3 → ℂ)) * B) := by
        rw [hAB, smul_smul, ← pow_succ', h3, one_smul]
      have hCA : (C : Module.End ℂ (Fin 3 → ℂ)) * A =
          ((ω : ℂ) ^ 2) • ((A : Module.End ℂ (Fin 3 → ℂ)) * C) := by
        rw [hAC, smul_smul, ← pow_succ, h3, one_smul]
      have hCB : (C : Module.End ℂ (Fin 3 → ℂ)) * B = (ω : ℂ) • ((B : Module.End ℂ (Fin 3 → ℂ)) * C) := by
        rw [hBC, smul_smul, ← pow_succ', h3, one_smul]
      rw [Units.val_zpow_eq_zpow_val]
      fin_cases i <;> fin_cases j <;> simp [u, h4, hm4, ← hAB, ← hAC, ← hBC, ← hBA, ← hCA, ← hCB])
  have hg : ∀ i hi, ρ₀ (InnerChekhovFock.gen ω puncturedTorus i hi) = (u ⟨i, hi⟩ : _) :=
    fun i hi => hρ₀ ⟨i, hi⟩
  have hirr : ∀ W : Submodule ℂ (Fin 3 → ℂ), (∀ a, ∀ v ∈ W, ρ₀ a v ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun W hW => hirr₀ W
      (fun v hv => by
        have := hW (InnerChekhovFock.gen ω puncturedTorus 0 (hin _ 0)) v hv
        rwa [hg] at this)
      (fun v hv => by
        have := hW (InnerChekhovFock.gen ω puncturedTorus 1 (hin _ 1)) v hv
        rwa [hg] at this)
  have hpow : ∀ i hi, ρ₀ (InnerChekhovFock.gen ω puncturedTorus i hi) ^ 3 =
      X puncturedTorus i • 1 := fun i hi => by
    rw [hg, hone, one_smul]
    fin_cases i
    exacts [hA3, hB3, hC3]
  have hsq : IsPrimitiveRoot ((ω : ℂ) ^ 2) 3 := hω.pow_of_coprime 2 (by norm_num)
  obtain ⟨hom, h0, hgood, hcomp, -⟩ := hΘ.exists_compatible_family (N := 3) (k := ℂ)
    (V := Fin 3 → ℂ) hsq h3 (by decide) X hX0 hflip hre puncturedTorus ρ₀ hirr hpow
  have hirr' : ∀ U : Submodule ℂ (Fin 3 → ℂ),
      (∀ T X, ∀ v ∈ U, hom T X v ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU => (hgood puncturedTorus).1 U (hU puncturedTorus)
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, z, r, hr, hinj, hz, ⟨inferInstance, hirr'⟩, ?_,
    fun T => ?_, fun a b => ?_⟩
  · obtain ⟨a, c, -, hu, hx, hM⟩ := hcomp T T' (InnerChekhovFock.gen ω T' i hi)
    have hc : c ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (map_zero (hom T) ▸ hu)
    have hc' : toFractionField ω T.edgeFormInner c ≠ 0 := fun e =>
      hc (toFractionField_injective (e.trans (map_zero _).symm))
    refine ⟨a, c, hc, hu, ?_, ?_⟩
    · exact (mul_inv_cancel_right₀ hc' _).symm.trans (congrArg (· * _) hx)
    · rw [← hM, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · intro T i hi v₁ v₂ v₃ v₄ hq hl
    change hom T _ ^ 3 = _
    rw [← hX T i v₁ v₂ v₃ v₄ hq hl]
    exact (hgood T).2 i hi
  · have hH : ∀ T, hom T (T.surfaceElement ω) = 1 := fun T => by
      change hom T (e ω T.edgeFormInner 1) = 1
      rw [hΘ.map_one_weight_eq hcomp hin puncturedTorus T, h0]
      have he : e ω puncturedTorus.edgeFormInner 1 = ((ω ^ (2 : ℤ) : ℂˣ) : ℂ) •
          (InnerChekhovFock.gen ω puncturedTorus 0 (hin _ 0) *
            InnerChekhovFock.gen ω puncturedTorus 1 (hin _ 1) *
            InnerChekhovFock.gen ω puncturedTorus 2 (hin _ 2)) := by
        have e01 : puncturedTorus.adjacency 0 1 = -2 := by rw [adjacency_puncturedTorus]; decide
        have e02 : puncturedTorus.adjacency 0 2 = 2 := by rw [adjacency_puncturedTorus]; decide
        have e12 : puncturedTorus.adjacency 1 2 = -2 := by rw [adjacency_puncturedTorus]; decide
        simp only [InnerChekhovFock.gen, e_mul_e, smul_mul_assoc, smul_smul, ← Units.val_mul,
          ← zpow_add, map_add, AddMonoidHom.add_apply, edgeFormInner_apply, innerExtend_single,
          edgeForm_single_single, e01, e02, e12]
        norm_num
        congr 1
        funext ⟨i, hi⟩
        simp only [Pi.add_apply, Pi.single_apply, Subtype.mk.injEq, Pi.one_apply]
        fin_cases i <;> simp
      rw [he, map_smul, map_mul, map_mul, hg, hg, hg]
      change ((ω ^ (2 : ℤ) : ℂˣ) : ℂ) •
        ((A : Module.End ℂ (Fin 3 → ℂ)) * B * C) = 1
      rw [hABC, smul_smul, Units.val_zpow_eq_zpow_val, zpow_ofNat, ← pow_succ, h3, one_smul]
    refine ⟨fun c => ?_, hH T⟩
    change hom T (T.cuspElement ω c) = 1
    have hK : ∀ i, T.cuspEndCount c i = 2 := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ a b =>
        rw [T.cuspEndCount_eq c hs,
          if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c a)),
          if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c b))]
    have he : T.cuspElement ω c = T.surfaceElement ω * T.surfaceElement ω := by
      rw [IdealTriangulation.surfaceElement, e_mul_e, edgeFormInner_apply, T.edgeForm_self,
        zpow_zero, Units.val_one, one_smul]
      exact congrArg (e _ _) (funext fun i => by simp [hK i.1])
    rw [he, map_mul, hH, one_mul]
  · change hom puncturedTorus _ * hom puncturedTorus _ ≠ hom puncturedTorus _ * hom puncturedTorus _
    rw [h0, hg, hg]
    exact hne

end Modular

end FareySet

end
