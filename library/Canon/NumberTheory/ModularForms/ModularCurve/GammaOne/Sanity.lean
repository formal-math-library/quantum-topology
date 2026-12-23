import Canon.NumberTheory.ModularForms.ModularCurve.GammaOne
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral
import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.IndexNSmul

open CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable section

namespace ModularCurve

/-- `m • (ω₁ / N) ∈ L` exactly when `N ∣ m`. -/
theorem nsmul_mk_ω₁_div_eq_zero_iff (L : PeriodPair) (N : ℕ) [NeZero N] (m : ℕ) :
    m • (Submodule.Quotient.mk (L.ω₁ / N) : ℂ ⧸ L.lattice) = 0 ↔ N ∣ m := by
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    nsmul_eq_mul, show (m : ℂ) * (L.ω₁ / N) = ((m / N : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ by
      push_cast; ring, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice,
    Rat.den_div_natCast_eq_one_iff m N (NeZero.ne N)]
  simp only [Rat.den_ofNat, and_true]

/-- `ω₁ / N` has exact order `N` in `ℂ/L`. -/
theorem addOrderOf_mk_ω₁_div (L : PeriodPair) (N : ℕ) [NeZero N] :
    addOrderOf (Submodule.Quotient.mk (L.ω₁ / N) : ℂ ⧸ L.lattice) = N :=
  Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.2 ((nsmul_mk_ω₁_div_eq_zero_iff L N N).2 dvd_rfl))
    ((nsmul_mk_ω₁_div_eq_zero_iff L N _).1 (addOrderOf_nsmul_eq_zero _))

/-- Multiplication by `1` is the identity of `ℂ`. -/
theorem toLinearMap_one : DistribSMul.toLinearMap ℤ ℂ (1 : ℂ) = LinearMap.id :=
  LinearMap.ext fun z ↦ one_smul ℂ z

/-- Test (the source's moduli point): `(ℂ/L, ω₁/N)` is a `Γ₁(N)`-structure; for `L = ⟨1, τ⟩`
it is the structure `(ℂ/⟨1, τ⟩, 1/N)` attached to `Γ₁(N)τ`.
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
theorem GammaOneStructure.exists_periodPair (L : PeriodPair) (N : ℕ) [NeZero N] :
    ∃ s : GammaOneStructure N, s.lattice = L.lattice :=
  ⟨⟨L.lattice, _, addOrderOf_mk_ω₁_div L N⟩, rfl⟩

/-- Degenerate: the only `Γ₁(1)`-structure on `E` is `(E, 0)`.
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
theorem GammaOneStructure.point_eq_zero_of_one (s : GammaOneStructure 1) : s.point = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 s.addOrderOf_point

/-- Non-instance: `0` is not a point of exact order `2`.
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
theorem GammaOneStructure.point_ne_zero_of_two (s : GammaOneStructure 2) : s.point ≠ 0 := by
  intro h
  have := s.addOrderOf_point
  rw [h, addOrderOf_zero] at this
  omega

/-- Non-instance: `ℂ = ℂ/0` is not an elliptic curve, so carries no `Γ₁(N)`-structure (not even
`(ℂ, 0)` at `N = 1`).
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
theorem GammaOneStructure.lattice_ne_bot {N : ℕ} [NeZero N] (s : GammaOneStructure N) :
    s.lattice ≠ ⊥ := by
  intro h
  have := s.isZLattice.span_top
  rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at this
  exact bot_ne_top this

/-- Characterisation: `(E, P) ↦ (E, ⟨P⟩)` sends a `Γ₁(N)`-structure to a `Γ₀(N)`-structure.
Catalogue: nt-def-elliptic-curve-with-cyclic-n-isogeny-0-n-level-structure. -/
theorem GammaZeroStructure.exists_of_gammaOne {N : ℕ} [NeZero N] (s : GammaOneStructure N) :
    ∃ t : GammaZeroStructure N, t.lattice = s.lattice :=
  ⟨{ lattice := s.lattice, discreteTopology := s.discreteTopology, isZLattice := s.isZLattice,
     subgroup := AddSubgroup.zmultiples s.point, isAddCyclic := inferInstance,
     card_subgroup := by rw [Nat.card_zmultiples, s.addOrderOf_point] }, rfl⟩

/-- Characterisation: the subgroup `C` of a `Γ₀(N)`-structure has a generator, of order `N`.
Catalogue: nt-def-elliptic-curve-with-cyclic-n-isogeny-0-n-level-structure. -/
theorem GammaZeroStructure.exists_addOrderOf_eq {N : ℕ} [NeZero N] (s : GammaZeroStructure N) :
    ∃ P ∈ s.subgroup, addOrderOf P = N := by
  have := s.isAddCyclic
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := s.subgroup)
  exact ⟨g, g.2, by rw [AddSubgroup.addOrderOf_coe,
    addOrderOf_eq_card_of_forall_mem_zmultiples hg, s.card_subgroup]⟩

/-- Degenerate: the subgroup of a `Γ₀(1)`-structure is `0`.
Catalogue: nt-def-elliptic-curve-with-cyclic-n-isogeny-0-n-level-structure. -/
theorem GammaZeroStructure.subgroup_eq_bot_of_one (s : GammaZeroStructure 1) : s.subgroup = ⊥ :=
  AddSubgroup.eq_bot_of_card_eq (h := s.card_subgroup)

/-- The identity `z ↦ z` is a `1`-isogeny of a `Γ₁(N)`-structure to itself.
Catalogue: nt-def-isogeny-of-structures. -/
theorem GammaOneStructure.Isogeny.nonempty_refl {N : ℕ} [NeZero N] (s : GammaOneStructure N) :
    Nonempty (GammaOneStructure.Isogeny 1 s s) :=
  ⟨{ scalar := 1, scalar_ne_zero := one_ne_zero, map_le := fun z hz ↦ by
       simpa only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, smul_eq_mul, one_mul]
         using hz,
     relIndex_eq := by rw [toLinearMap_one, Submodule.map_id]; exact AddSubgroup.relIndex_self ..,
     map_point := by
       obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ s.point
       rw [← hz, Submodule.mapQ_apply, DistribSMul.toLinearMap_apply, one_smul] }⟩

/-- Non-instance: the identity of `ℂ/L` is not an isogeny of `Γ₁(3)`-structures
`(ℂ/L, ω₁/3) → (ℂ/L, -ω₁/3)`: it does not send the one point to the other.
Catalogue: nt-def-isogeny-of-structures. -/
theorem GammaOneStructure.Isogeny.scalar_ne_one_of_neg (L : PeriodPair) (n : ℕ)
    (φ : GammaOneStructure.Isogeny n
      ⟨L.lattice, Submodule.Quotient.mk (L.ω₁ / (3 : ℕ)), addOrderOf_mk_ω₁_div L 3⟩
      ⟨L.lattice, -Submodule.Quotient.mk (L.ω₁ / (3 : ℕ)),
        (addOrderOf_neg _).trans (addOrderOf_mk_ω₁_div L 3)⟩) :
    φ.scalar ≠ 1 := by
  obtain ⟨a, ha, hle, hidx, hpt⟩ := φ
  intro h
  subst h
  change Submodule.mapQ _ _ _ hle (Submodule.Quotient.mk (L.ω₁ / (3 : ℕ))) =
    -Submodule.Quotient.mk (L.ω₁ / (3 : ℕ)) at hpt
  rw [Submodule.mapQ_apply, DistribSMul.toLinearMap_apply, one_smul, eq_neg_iff_add_eq_zero,
    ← two_nsmul, nsmul_mk_ω₁_div_eq_zero_iff] at hpt
  omega

/-- The identity `z ↦ z` is a `1`-isogeny of a `Γ₀(N)`-structure to itself.
Catalogue: nt-def-isogeny-of-structures. -/
theorem GammaZeroStructure.Isogeny.nonempty_refl {N : ℕ} [NeZero N] (s : GammaZeroStructure N) :
    Nonempty (GammaZeroStructure.Isogeny 1 s s) := by
  have hle : s.lattice ≤ s.lattice.comap (DistribSMul.toLinearMap ℤ ℂ (1 : ℂ)) :=
    fun z hz ↦ by
      simpa only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, smul_eq_mul, one_mul]
        using hz
  have hid : s.lattice.mapQ s.lattice _ hle = LinearMap.id := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      DistribSMul.toLinearMap_apply, smul_eq_mul, one_mul, LinearMap.id_comp]
  exact ⟨{
    scalar := 1
    scalar_ne_zero := one_ne_zero
    map_le := hle
    relIndex_eq := by rw [toLinearMap_one, Submodule.map_id]; exact AddSubgroup.relIndex_self ..
    map_subgroup := by rw [hid]; exact AddSubgroup.map_id _ }⟩

/-- Non-instance: the identity is not a `2`-isogeny (its degree is `1`).
Catalogue: nt-def-isogeny-of-structures. -/
theorem GammaZeroStructure.Isogeny.scalar_ne_one_of_two {N : ℕ} [NeZero N]
    (s : GammaZeroStructure N) (φ : GammaZeroStructure.Isogeny 2 s s) : φ.scalar ≠ 1 := by
  obtain ⟨a, ha, hle, hidx, hmap⟩ := φ
  intro h
  subst h
  rw [toLinearMap_one, Submodule.map_id, AddSubgroup.relIndex_self] at hidx
  omega

/-- Degenerate: `⟨1⟩` fixes every `Γ₁(N)`-structure.
Catalogue: nt-con-diamond-operator. -/
theorem GammaOneStructure.diamond_one_point {N : ℕ} [NeZero N] (s : GammaOneStructure N) :
    (s.diamond 1).point = s.point := by
  have h := mod_addOrderOf_nsmul s.point 1
  rw [s.addOrderOf_point, one_nsmul] at h
  show ((1 : (ZMod N)ˣ) : ZMod N).val • s.point = s.point
  rw [Units.val_one, ZMod.val_one_eq_one_mod]
  exact h

/-- Computation: at level `5`, `⟨2⟩ (E, P) = (E, 2P)` (not `(E, 3P)`, `3 = 2⁻¹`).
Catalogue: nt-con-diamond-operator. -/
theorem GammaOneStructure.diamond_two_point_of_five (s : GammaOneStructure 5) :
    (s.diamond (ZMod.unitOfCoprime 2 (by decide))).point = 2 • s.point :=
  rfl

/-- Characterisation: `⟨a⟩⟨b⟩ = ⟨ab⟩` on `Γ₁(N)`-structures.
Catalogue: nt-con-diamond-operator. -/
theorem GammaOneStructure.diamond_mul {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ)
    (s : GammaOneStructure N) : (s.diamond b).diamond a = s.diamond (a * b) := by
  obtain ⟨L, P, hP⟩ := s
  have h := mod_addOrderOf_nsmul P ((a : ZMod N).val * (b : ZMod N).val)
  rw [hP] at h
  simp only [GammaOneStructure.diamond]
  congr 1
  rw [Units.val_mul, ZMod.val_mul, h, mul_smul]
  rfl

/-- Characterisation: `⟨γ⟩` is trivial for `γ ∈ Γ₁(N)`, so it factors through
`Γ₀(N)/Γ₁(N) ≅ (ℤ/Nℤ)ˣ`.
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOp_of_mem_gamma1 {N : ℕ} (k : ℤ) (γ : Gamma0 N)
    (hγ : (γ : SL(2, ℤ)) ∈ Gamma1 N) (f : CuspForm (Gamma1 N) k) :
    CuspForm.diamondOp k γ f = f :=
  CuspForm.ext fun τ ↦
    congrFun (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map.2 ⟨_, hγ, rfl⟩)) τ

/-- Characterisation: `⟨γδ⟩ = ⟨δ⟩ ∘ ⟨γ⟩` on `S_k(Γ₁(N))` (the slash is a right action).
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOp_mul {N : ℕ} (k : ℤ) (γ δ : Gamma0 N) :
    CuspForm.diamondOp k (γ * δ) = CuspForm.diamondOp k δ ∘ₗ CuspForm.diamondOp k γ :=
  LinearMap.ext fun f ↦ DFunLike.coe_injective <| by
    rw [LinearMap.comp_apply, CuspForm.coe_diamondOp, CuspForm.coe_diamondOp,
      CuspForm.coe_diamondOp, Subgroup.coe_mul, SlashAction.slash_mul]

/-- `-1 ∈ Γ₀(N)`. -/
theorem neg_one_mem_gamma0 (N : ℕ) : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp only [Fin.isValue, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    Int.cast_zero]

/-- `-1 ∈ Γ₀(N)` has image `-1` in `ℤ/Nℤ`. -/
theorem gamma0Map_neg_one (N : ℕ) : Gamma0Map N ⟨-1, neg_one_mem_gamma0 N⟩ = -1 := by
  show (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = -1
  simp only [Fin.isValue, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Int.reduceNeg, Int.cast_neg, Int.cast_one]

/-- Characterisation: `⟨-1⟩ = (-1)^k` on `S_k(Γ₁(N))`.
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOp_neg_one {N : ℕ} (k : ℤ) (f : CuspForm (Gamma1 N) k) :
    CuspForm.diamondOp k ⟨-1, neg_one_mem_gamma0 N⟩ f = (-1 : ℂ) ^ k • f :=
  DFunLike.coe_injective <| funext fun τ ↦ by
    rw [CuspForm.coe_diamondOp, ModularForm.SL_slash_apply]
    simp only [ModularGroup.SL_neg_smul, one_smul, UpperHalfPlane.denom,
      Matrix.SpecialLinearGroup.coe_int_neg, map_one, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, neg_zero, Complex.ofReal_zero, zero_mul, Matrix.one_apply_eq,
      Complex.ofReal_neg, Complex.ofReal_one, zero_add, zpow_neg]
    rw [smul_apply, smul_eq_mul, ← inv_zpow, inv_neg, inv_one, mul_comm]

/-- `⟨γ⟩` depends only on `γ₁₁ mod N`. -/
theorem _root_.CuspForm.diamondOp_congr {N : ℕ} (k : ℤ) {γ δ : Gamma0 N}
    (h : Gamma0Map N γ = Gamma0Map N δ) : CuspForm.diamondOp k γ = CuspForm.diamondOp k δ := by
  have hx : ((δ⁻¹ * γ : Gamma0 N) : SL(2, ℤ)) ∈ Gamma1 N :=
    Subgroup.mem_map.2 ⟨⟨_, (Gamma0Map N).eq_iff.1 h⟩, trivial, rfl⟩
  refine LinearMap.ext fun f ↦ ?_
  rw [show γ = δ * (δ⁻¹ * γ) by group, CuspForm.diamondOp_mul, LinearMap.comp_apply,
    CuspForm.diamondOp_of_mem_gamma1 k _ hx]

/-- Characterisation: the Bézout lift `γ_d` has image `d` in `ℤ/Nℤ`.
Catalogue: nt-con-diamond-operator. -/
theorem gamma0Map_diamondLift (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    Gamma0Map N (diamondLift N d) = d := by
  show (((d : ZMod N).val : ℤ) : ZMod N) = d
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Characterisation: the source's `⟨-1⟩`, taken at the Bézout lift `γ_{-1} = (a, -b; N, N - 1)`
(not the matrix `-1`), is `(-1)^k` on `S_k(Γ₁(N))`.
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOfUnit_neg_one {N : ℕ} [NeZero N] (k : ℤ)
    (f : CuspForm (Gamma1 N) k) : CuspForm.diamondOfUnit k (-1) f = (-1 : ℂ) ^ k • f := by
  rw [CuspForm.diamondOfUnit, CuspForm.diamondOp_congr k (δ := ⟨-1, neg_one_mem_gamma0 N⟩),
    CuspForm.diamondOp_neg_one]
  rw [gamma0Map_diamondLift, gamma0Map_neg_one, Units.val_neg, Units.val_one]

/-- Characterisation: `⟨γ⟩` is the identity of `Y₁(N)` for `γ ∈ Γ₁(N)`.
Catalogue: nt-con-diamond-operator. -/
theorem OpenCurve.diamond_of_mem_gamma1 {N : ℕ} (γ : Gamma0 N)
    (hγ : (γ : SL(2, ℤ)) ∈ Gamma1 N) (x : OpenCurve (Gamma1 N)) : OpenCurve.diamond γ x = x := by
  induction x using Quotient.inductionOn' with
  | h τ => exact Quotient.sound' ⟨⟨_, hγ⟩, rfl⟩

/-- Characterisation: `⟨γ⟩` is the identity of `X₁(N)` for `γ ∈ Γ₁(N)`, cusps included.
Catalogue: nt-con-diamond-operator. -/
theorem CompactCurve.diamond_of_mem_gamma1 {N : ℕ} (γ : Gamma0 N)
    (hγ : (γ : SL(2, ℤ)) ∈ Gamma1 N) (x : CompactCurve (Gamma1 N)) :
    CompactCurve.diamond γ x = x := by
  induction x using Quotient.inductionOn' with
  | h τ => exact Quotient.sound' ⟨⟨_, hγ⟩, rfl⟩

/-- Characterisation: `⟨γδ⟩ = ⟨γ⟩ ∘ ⟨δ⟩` on `Y₁(N)` (`Γ₀(N)` acts on the left).
Catalogue: nt-con-diamond-operator. -/
theorem OpenCurve.diamond_mul {N : ℕ} (γ δ : Gamma0 N) :
    OpenCurve.diamond (γ * δ) = OpenCurve.diamond γ ∘ OpenCurve.diamond δ := by
  funext x
  induction x using Quotient.inductionOn' with
  | h τ => exact congrArg (OpenCurve.mk _) (mul_smul (γ : SL(2, ℤ)) (δ : SL(2, ℤ)) τ)

/-- Degenerate: the Bézout lift `γ_1` of `1` lies in `Γ₁(N)`.
Catalogue: nt-con-diamond-operator. -/
theorem diamondLift_one_mem_gamma1 (N : ℕ) [NeZero N] :
    ((diamondLift N 1 : Gamma0 N) : SL(2, ℤ)) ∈ Gamma1 N := by
  rw [Gamma1_mem]
  have h := Int.gcd_eq_gcd_ab (((1 : (ZMod N)ˣ) : ZMod N).val) N
  rw [Int.gcd_natCast_natCast, ZMod.val_coe_unit_coprime 1, Nat.cast_one] at h
  refine ⟨?_, ?_, ?_⟩
  · show ((Int.gcdA (((1 : (ZMod N)ˣ) : ZMod N).val) N : ℤ) : ZMod N) = 1
    have h' := congrArg (fun z : ℤ ↦ (z : ZMod N)) h
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val, Units.val_one, one_mul] at h'
    exact h'.symm
  · show ((((1 : (ZMod N)ˣ) : ZMod N).val : ℤ) : ZMod N) = 1
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_one]
  · show (((N : ℤ)) : ZMod N) = 0
    rw [Int.cast_natCast, ZMod.natCast_self]

/-- Degenerate: the source's `⟨1⟩`, taken at the Bézout lift `γ_1`, is the identity of `Y₁(N)`.
Catalogue: nt-con-diamond-operator. -/
theorem OpenCurve.diamondOfUnit_one {N : ℕ} [NeZero N] (x : OpenCurve (Gamma1 N)) :
    OpenCurve.diamondOfUnit (1 : (ZMod N)ˣ) x = x :=
  OpenCurve.diamond_of_mem_gamma1 _ (diamondLift_one_mem_gamma1 N) x

/-- Degenerate: the source's `⟨1⟩`, taken at the Bézout lift `γ_1`, is the identity of `X₁(N)`.
Catalogue: nt-con-diamond-operator. -/
theorem CompactCurve.diamondOfUnit_one {N : ℕ} [NeZero N] (x : CompactCurve (Gamma1 N)) :
    CompactCurve.diamondOfUnit (1 : (ZMod N)ˣ) x = x :=
  CompactCurve.diamond_of_mem_gamma1 _ (diamondLift_one_mem_gamma1 N) x

/-- Characterisation: `⟨γδ⟩ = ⟨γ⟩ ∘ ⟨δ⟩` on `X₁(N)` (`Γ₀(N)` acts on the left), cusps included.
Catalogue: nt-con-diamond-operator. -/
theorem CompactCurve.diamond_mul {N : ℕ} (γ δ : Gamma0 N) :
    CompactCurve.diamond (γ * δ) = CompactCurve.diamond γ ∘ CompactCurve.diamond δ := by
  funext x
  induction x using Quotient.inductionOn' with
  | h τ => exact congrArg (CompactCurve.mk _) (mul_smul (γ : SL(2, ℤ)) (δ : SL(2, ℤ)) τ)

/-- The action of `γ` on `Y₁(N)` depends only on `γ₁₁ mod N`. -/
theorem OpenCurve.diamond_congr {N : ℕ} {γ δ : Gamma0 N} (h : Gamma0Map N γ = Gamma0Map N δ) :
    OpenCurve.diamond γ = OpenCurve.diamond δ := by
  have hx : ((δ⁻¹ * γ : Gamma0 N) : SL(2, ℤ)) ∈ Gamma1 N :=
    Subgroup.mem_map.2 ⟨⟨_, (Gamma0Map N).eq_iff.1 h⟩, trivial, rfl⟩
  funext x
  rw [show γ = δ * (δ⁻¹ * γ) by group, OpenCurve.diamond_mul, Function.comp_apply,
    OpenCurve.diamond_of_mem_gamma1 _ hx]

/-- The action of `γ` on `X₁(N)` depends only on `γ₁₁ mod N`. -/
theorem CompactCurve.diamond_congr {N : ℕ} {γ δ : Gamma0 N}
    (h : Gamma0Map N γ = Gamma0Map N δ) : CompactCurve.diamond γ = CompactCurve.diamond δ := by
  have hx : ((δ⁻¹ * γ : Gamma0 N) : SL(2, ℤ)) ∈ Gamma1 N :=
    Subgroup.mem_map.2 ⟨⟨_, (Gamma0Map N).eq_iff.1 h⟩, trivial, rfl⟩
  funext x
  rw [show γ = δ * (δ⁻¹ * γ) by group, CompactCurve.diamond_mul, Function.comp_apply,
    CompactCurve.diamond_of_mem_gamma1 _ hx]

/-- Characterisation: `⟨ab⟩ = ⟨a⟩ ∘ ⟨b⟩` for the source's `d`-indexed action on `Y₁(N)`, taken at
the Bézout lifts `γ_a`, `γ_b`, `γ_{ab}`.
Catalogue: nt-con-diamond-operator. -/
theorem OpenCurve.diamondOfUnit_mul {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    OpenCurve.diamondOfUnit (a * b) = OpenCurve.diamondOfUnit a ∘ OpenCurve.diamondOfUnit b := by
  rw [OpenCurve.diamondOfUnit, OpenCurve.diamondOfUnit, OpenCurve.diamondOfUnit,
    ← OpenCurve.diamond_mul]
  refine OpenCurve.diamond_congr ?_
  rw [map_mul, gamma0Map_diamondLift, gamma0Map_diamondLift, gamma0Map_diamondLift, Units.val_mul]

/-- Characterisation: `⟨ab⟩ = ⟨a⟩ ∘ ⟨b⟩` for the source's `d`-indexed action on `X₁(N)`, taken at
the Bézout lifts `γ_a`, `γ_b`, `γ_{ab}`.
Catalogue: nt-con-diamond-operator. -/
theorem CompactCurve.diamondOfUnit_mul {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    CompactCurve.diamondOfUnit (a * b) =
      CompactCurve.diamondOfUnit a ∘ CompactCurve.diamondOfUnit b := by
  rw [CompactCurve.diamondOfUnit, CompactCurve.diamondOfUnit, CompactCurve.diamondOfUnit,
    ← CompactCurve.diamond_mul]
  refine CompactCurve.diamond_congr ?_
  rw [map_mul, gamma0Map_diamondLift, gamma0Map_diamondLift, gamma0Map_diamondLift, Units.val_mul]

/-- Characterisation: `⟨ab⟩ = ⟨a⟩ ∘ ⟨b⟩` for the source's `d`-indexed operator on `S_k(Γ₁(N))`,
taken at the Bézout lifts `γ_a`, `γ_b`, `γ_{ab}`.
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOfUnit_mul {N : ℕ} [NeZero N] (k : ℤ) (a b : (ZMod N)ˣ) :
    CuspForm.diamondOfUnit k (a * b) =
      CuspForm.diamondOfUnit k a ∘ₗ CuspForm.diamondOfUnit k b := by
  rw [CuspForm.diamondOfUnit, CuspForm.diamondOfUnit, CuspForm.diamondOfUnit,
    ← CuspForm.diamondOp_mul]
  refine CuspForm.diamondOp_congr k ?_
  rw [map_mul, gamma0Map_diamondLift, gamma0Map_diamondLift, gamma0Map_diamondLift, Units.val_mul,
    mul_comm]

/-- Characterisation (reuse): the Bézout lift `γ_d` is `HeckeAlgebra.Integral`'s
`CuspForm.diamondMatrix N d`, entry for entry.
Catalogue: nt-con-diamond-operator. -/
theorem diamondLift_eq_diamondMatrix (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    ((diamondLift N d : Gamma0 N) : SL(2, ℤ)) = CuspForm.diamondMatrix N d :=
  rfl

open Matrix.SpecialLinearGroup in
/-- `γ_d` sent through `GL(2, ℚ)` to `GL(2, ℝ)` is its image under `mapGL ℝ`. -/
theorem mapGL_diamondMatrix (N : ℕ) (d : (ZMod N)ˣ) :
    (mapGL ℚ (CuspForm.diamondMatrix N d)).map (Rat.castHom ℝ) =
      mapGL ℝ (CuspForm.diamondMatrix N d) := by
  ext i j
  simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
    Int.coe_castRingHom, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, map_intCast]

open ConjAct Pointwise Matrix.SpecialLinearGroup in
/-- Characterisation (reuse): the source's `⟨d⟩ f = f ∣[k] γ_d` here is `HeckeAlgebra.Integral`'s
double coset `CuspForm.diamond Γ₁(N) k N d = [Γ₁(N) γ_d Γ₁(N)]`: `γ_d` normalises `Γ₁(N)`, so the
double coset is the single coset `γ_d Γ₁(N)`.
Catalogue: nt-con-diamond-operator. -/
theorem _root_.CuspForm.diamondOfUnit_eq_diamond {N : ℕ} [NeZero N] (k : ℤ) (d : (ZMod N)ˣ) :
    CuspForm.diamondOfUnit k d =
      CuspForm.diamond (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k N d := by
  have hg := mapGL_diamondMatrix N d
  have key : ∀ A ∈ Gamma1 N,
      (diamondLift N d : SL(2, ℤ)) * A * (diamondLift N d : SL(2, ℤ))⁻¹ ∈ Gamma1 N := by
    intro A hA
    rw [Gamma1, Subgroup.mem_map] at hA ⊢
    obtain ⟨A, -, rfl⟩ := hA
    exact ⟨⟨_, (Gamma0Map N).normal_ker.conj_mem _ A.2 (diamondLift N d)⟩, trivial, rfl⟩
  have hsub : Subsingleton ((Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct ((mapGL ℚ (CuspForm.diamondMatrix N d)).map (Rat.castHom ℝ))⁻¹ •
        (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf
          (Gamma1 N : Subgroup (GL (Fin 2) ℝ))) := by
    rw [Subgroup.subgroupOf_eq_top.2 fun x hx ↦ ?_]
    · exact QuotientGroup.subsingleton_quotient_top
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, smul_def,
      ofConjAct_toConjAct, hg]
    obtain ⟨B, hB, rfl⟩ := Subgroup.mem_map.1 hx
    refine Subgroup.mem_map.2 ⟨_, key B hB, ?_⟩
    rw [map_mul, map_mul, map_inv]
    rfl
  ext f τ
  simp only [CuspForm.diamond, CuspForm.doubleCoset, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CuspForm.coe_trace, Finset.sum_eq_single (QuotientGroup.mk 1)
    (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb)
    fun h ↦ absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h,
    SlashInvariantForm.quotientFunc_mk, OneMemClass.coe_one, inv_one, SlashAction.slash_one]
  change (⇑f ∣[k] (diamondLift N d : SL(2, ℤ))) τ =
    (⇑f ∣[k] ((mapGL ℚ (CuspForm.diamondMatrix N d)).map (Rat.castHom ℝ))) τ
  rw [hg]
  rfl

/-- Characterisation (the source's ⸢equivalently⸣): `f ∈ S_k(N, χ)` iff
`f ∣[k] γ = χ(d) f`, that is `f(γτ) = χ(d)(cτ + d)^k f(τ)`, for all `γ = (a b; c d) ∈ Γ₀(N)`.
Catalogue: nt-def-cusp-forms-with-nebentypus. -/
theorem _root_.CuspForm.mem_nebentypusSpace_iff {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) :
    f ∈ CuspForm.nebentypusSpace N k χ ↔
      ∀ γ ∈ Gamma0 N, ⇑f ∣[k] γ = χ ((γ 1 1 : ℤ) : ZMod N) • ⇑f := by
  rw [CuspForm.nebentypusSpace, Submodule.mem_iInf, Subtype.forall]
  refine forall₂_congr fun γ hγ ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← DFunLike.coe_fn_eq]
  exact Iff.rfl

/-- Degenerate (trivial character): `S_k(N, 1)` is the space of `Γ₀(N)`-invariant forms,
`S_k(Γ₀(N))`.
Catalogue: nt-def-cusp-forms-with-nebentypus. -/
theorem _root_.CuspForm.mem_nebentypusSpace_one_iff {N : ℕ} (k : ℤ) (f : CuspForm (Gamma1 N) k) :
    f ∈ CuspForm.nebentypusSpace N k 1 ↔ ∀ γ ∈ Gamma0 N, ⇑f ∣[k] γ = ⇑f := by
  rw [CuspForm.mem_nebentypusSpace_iff]
  refine forall₂_congr fun γ hγ ↦ ?_
  rw [show (1 : DirichletCharacter ℂ N) ((γ 1 1 : ℤ) : ZMod N) = 1 from
    MulChar.one_apply ((Group.isUnit (⟨γ, hγ⟩ : Gamma0 N)).map (Gamma0Map N)), one_smul]

/-- Degenerate (the source's ⸢even⸣): `S_k(N, χ) = 0` unless `χ(-1) = (-1)^k`; so
`S₂(N, χ) = 0` for odd `χ`.
Catalogue: nt-def-cusp-forms-with-nebentypus. -/
theorem _root_.CuspForm.nebentypusSpace_eq_bot_of_ne {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N)
    (h : χ (-1) ≠ (-1 : ℂ) ^ k) : CuspForm.nebentypusSpace N k χ = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ (Submodule.mem_bot ℂ).2 ?_
  have h1 := LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 hf ⟨-1, neg_one_mem_gamma0 N⟩)
  rw [LinearMap.sub_apply, sub_eq_zero, CuspForm.diamondOp_neg_one, LinearMap.smul_apply,
    LinearMap.id_apply, gamma0Map_neg_one, ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm h))

/-- Characterisation (agreement with the Stein-side notion of `Nebentypus`): `S_k(N, χ)` is the
preimage of `ModularForm.cuspFormsWithCharacter N k χ ⊆ M_k(Γ₁(N))` under `S_k ↪ M_k`.
Catalogue: nt-def-cusp-forms-with-nebentypus. -/
theorem _root_.CuspForm.nebentypusSpace_eq_comap (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) :
    CuspForm.nebentypusSpace N k χ =
      (ModularForm.cuspFormsWithCharacter N k χ).comap
        (CuspForm.toModularFormₗ (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ))) (k := k)) := by
  ext f
  rw [Submodule.mem_comap, ModularForm.cuspFormsWithCharacter, Submodule.mem_inf,
    CuspForm.mem_nebentypusSpace_iff]
  exact ⟨fun hf ↦ ⟨hf, ⟨f, rfl⟩⟩, fun hf ↦ hf.1⟩

/-- The period pair `(1, i)`, the source's `⟨1, τ⟩` at `τ = i`. -/
def gaussianPeriodPair : PeriodPair :=
  ⟨1, Complex.I, by simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent⟩

/-- `2Λ` has index `2² = 4` in a lattice `Λ = L.lattice`. -/
theorem relIndex_map_two (L : PeriodPair) :
    (L.lattice.map (DistribSMul.toLinearMap ℤ ℂ (2 : ℂ))).toAddSubgroup.relIndex
      L.lattice.toAddSubgroup = 4 := by
  have hmap : (L.lattice.map (DistribSMul.toLinearMap ℤ ℂ (2 : ℂ))).toAddSubgroup =
      L.lattice.toAddSubgroup.map (nsmulAddMonoidHom (α := ℂ) 2) := by
    rw [Submodule.map_toAddSubgroup]
    congr 1
    ext z
    simp only [AddMonoidHom.coe_coe, DistribSMul.toLinearMap_apply, smul_eq_mul, two_mul,
      nsmulAddMonoidHom_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have : Module.Finite ℤ (AddSubgroup.toIntSubmodule L.lattice.toAddSubgroup) :=
    Module.Finite.of_basis L.latticeBasis
  have : Module.Free ℤ (AddSubgroup.toIntSubmodule L.lattice.toAddSubgroup) :=
    Module.Free.of_basis L.latticeBasis
  rw [hmap, AddSubgroup.relIndex_map_nsmul]
  have : Module.finrank ℤ L.lattice.toAddSubgroup = 2 := L.finrank_lattice
  rw [this]
  norm_num

/-- `z ↦ 2z` maps a lattice `Λ = L.lattice` into itself. -/
theorem le_comap_two (L : PeriodPair) :
    L.lattice ≤ L.lattice.comap (DistribSMul.toLinearMap ℤ ℂ (2 : ℂ)) := fun z hz ↦ by
  simpa only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, smul_eq_mul, two_mul] using
    L.lattice.add_mem hz hz

/-- `z ↦ 2z` induces multiplication by `2` on `ℂ/Λ`. -/
theorem mapQ_two_mk (L : PeriodPair) (z : ℂ) :
    L.lattice.mapQ L.lattice (DistribSMul.toLinearMap ℤ ℂ (2 : ℂ)) (le_comap_two L)
      (Submodule.Quotient.mk z) = 2 • Submodule.Quotient.mk z := by
  rw [Submodule.mapQ_apply, DistribSMul.toLinearMap_apply, two_nsmul,
    ← Submodule.Quotient.mk_add, smul_eq_mul, two_mul]

/-- On `ℂ/L`, `2 • (ω₁/3)` has exact order `3`. -/
theorem addOrderOf_two_nsmul_mk_ω₁_div_three (L : PeriodPair) :
    addOrderOf (2 • (Submodule.Quotient.mk (L.ω₁ / (3 : ℕ)) : ℂ ⧸ L.lattice)) = 3 := by
  have h : (addOrderOf (Submodule.Quotient.mk (L.ω₁ / (3 : ℕ)) : ℂ ⧸ L.lattice)).Coprime 2 := by
    rw [addOrderOf_mk_ω₁_div L 3]; decide
  exact (Nat.Coprime.addOrderOf_nsmul h).trans (addOrderOf_mk_ω₁_div L 3)

/-- Example (the source's moduli point `Γ₁(N)τ ↦ (ℂ/⟨1, τ⟩, 1/N)`, p. 24, at `τ = i`, `N = 3`):
the `Γ₁(3)`-structure `(ℂ/⟨1, i⟩, 1/3)`.
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
def GammaOneStructure.gaussianThree : GammaOneStructure 3 :=
  ⟨gaussianPeriodPair.lattice, Submodule.Quotient.mk (gaussianPeriodPair.ω₁ / (3 : ℕ)),
    addOrderOf_mk_ω₁_div gaussianPeriodPair 3⟩

/-- Example (the source's moduli point `Γ₀(N)τ ↦ (ℂ/⟨1, τ⟩, ⟨1/N⟩)`, p. 24, at `τ = i`, `N = 3`):
the `Γ₀(3)`-structure `(ℂ/⟨1, i⟩, ⟨1/3⟩)`.
Catalogue: nt-def-elliptic-curve-with-cyclic-n-isogeny-0-n-level-structure. -/
def GammaZeroStructure.gaussianThree : GammaZeroStructure 3 where
  lattice := gaussianPeriodPair.lattice
  subgroup := AddSubgroup.zmultiples
    (Submodule.Quotient.mk (gaussianPeriodPair.ω₁ / (3 : ℕ)) : ℂ ⧸ gaussianPeriodPair.lattice)
  isAddCyclic := inferInstance
  card_subgroup := by rw [Nat.card_zmultiples, addOrderOf_mk_ω₁_div]

/-- `(ℂ/⟨1, i⟩, 2/3)`, the image of `(ℂ/⟨1, i⟩, 1/3)` under multiplication by `2`. -/
def GammaOneStructure.gaussianThreeTwo : GammaOneStructure 3 :=
  ⟨gaussianPeriodPair.lattice, 2 • Submodule.Quotient.mk (gaussianPeriodPair.ω₁ / (3 : ℕ)),
    addOrderOf_two_nsmul_mk_ω₁_div_three gaussianPeriodPair⟩

/-- Example (Remark 1.11: an isogeny carrying `P` to `P'`): multiplication by `2`,
`z ↦ 2z`, is a `4`-isogeny `(ℂ/⟨1, i⟩, 1/3) → (ℂ/⟨1, i⟩, 2/3)` of `Γ₁(3)`-structures
(degree `[Λ : 2Λ] = 4`).
Catalogue: nt-def-isogeny-of-structures. -/
def GammaOneStructure.Isogeny.gaussianTwo :
    GammaOneStructure.Isogeny 4 GammaOneStructure.gaussianThree
      GammaOneStructure.gaussianThreeTwo where
  scalar := 2
  scalar_ne_zero := two_ne_zero
  map_le := le_comap_two gaussianPeriodPair
  relIndex_eq := relIndex_map_two gaussianPeriodPair
  map_point := mapQ_two_mk gaussianPeriodPair _

/-- Example (Remark 1.11: an isogeny carrying `C` onto `C'`): multiplication by `2`, `z ↦ 2z`,
is a `4`-isogeny of the `Γ₀(3)`-structure `(ℂ/⟨1, i⟩, ⟨1/3⟩)` to itself: `2` is prime to `3`,
so `[2]` carries `⟨1/3⟩` onto itself.
Catalogue: nt-def-isogeny-of-structures. -/
def GammaZeroStructure.Isogeny.gaussianTwo :
    GammaZeroStructure.Isogeny 4 GammaZeroStructure.gaussianThree
      GammaZeroStructure.gaussianThree where
  scalar := 2
  scalar_ne_zero := two_ne_zero
  map_le := le_comap_two gaussianPeriodPair
  relIndex_eq := relIndex_map_two gaussianPeriodPair
  map_subgroup := by
    set P : ℂ ⧸ gaussianPeriodPair.lattice :=
      Submodule.Quotient.mk (gaussianPeriodPair.ω₁ / (3 : ℕ)) with hP
    change (AddSubgroup.zmultiples P).map (gaussianPeriodPair.lattice.mapQ
      gaussianPeriodPair.lattice _ (le_comap_two gaussianPeriodPair)).toAddMonoidHom =
      AddSubgroup.zmultiples P
    rw [AddMonoidHom.map_zmultiples, LinearMap.toAddMonoidHom_coe, hP,
      mapQ_two_mk gaussianPeriodPair, ← hP]
    have h3 : 3 • P = 0 := (nsmul_mk_ω₁_div_eq_zero_iff gaussianPeriodPair 3 3).2 dvd_rfl
    refine le_antisymm (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem_zmultiples P 2))
      (AddSubgroup.zmultiples_le_of_mem ⟨2, ?_⟩)
    change (2 : ℤ) • (2 • P) = P
    rw [two_zsmul, ← add_nsmul, show 2 + 2 = 3 + 1 from rfl, succ_nsmul, h3, zero_add]

end ModularCurve
