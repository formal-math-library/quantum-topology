import Canon.NumberTheory.PAdicHodge.DeRham.HodgeTate
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Linarith

open TensorProduct

namespace HodgeTateSanity

section Generic

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (Fil : ℤ → Submodule (FixedPoints.subalgebra E B G) B) (ρ : Representation E G V)

/-- If `Fil^i B = B` then `Fil^i D_B(V) = D_B(V)`. -/
theorem hodgeFil_eq_top_of_eq_top {i : ℤ} (h : Fil i = ⊤) :
    Representation.hodgeFil B Fil ρ i = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  show (x : B ⊗[E] V) ∈
    LinearMap.range (AlgebraTensorModule.map (Fil i).subtype (LinearMap.id : V →ₗ[E] V))
  have key : ∀ z : B ⊗[E] V,
      z ∈ LinearMap.range (AlgebraTensorModule.map (Fil i).subtype (LinearMap.id : V →ₗ[E] V)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul b v =>
      have hb : b ∈ Fil i := by rw [h]; exact Submodule.mem_top
      exact ⟨⟨b, hb⟩ ⊗ₜ v, rfl⟩
    | add y z hy hz => exact add_mem hy hz
  exact key _

/-- If `Fil^i B = 0` then `Fil^i D_B(V) = 0`. -/
theorem hodgeFil_eq_bot_of_eq_bot {i : ℤ} (h : Fil i = ⊥) :
    Representation.hodgeFil B Fil ρ i = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 ?_
  have hx' : (x : B ⊗[E] V) ∈
      LinearMap.range (AlgebraTensorModule.map (Fil i).subtype (LinearMap.id : V →ₗ[E] V)) := hx
  obtain ⟨y, hy⟩ := hx'
  have key : ∀ y : Fil i ⊗[E] V,
      AlgebraTensorModule.map (Fil i).subtype (LinearMap.id : V →ₗ[E] V) y = 0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b v =>
      have hb : (b : B) ∈ (⊥ : Submodule (FixedPoints.subalgebra E B G) B) := by
        rw [← h]; exact b.2
      show (b : B) ⊗ₜ[E] v = 0
      rw [(Submodule.mem_bot _).1 hb, zero_tmul]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  exact Subtype.ext (hy.symm.trans (key y))

/-- Base change along `H = G` (`K' = K`) is an isomorphism `K ⊗_K D_K(V) ≅ D_K(V)`. -/
theorem periodBaseChange_top_bijective :
    Function.Bijective (Representation.periodBaseChange B (⊤ : Subgroup G) ρ) := by
  have hrep : ∀ z : FixedPoints.subalgebra E B (⊤ : Subgroup G) ⊗[FixedPoints.subalgebra E B G]
      Representation.periodModule B ρ, ∃ d, z = 1 ⊗ₜ d := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul c d =>
      refine ⟨(⟨c.1, fun g => c.2 ⟨g, Subgroup.mem_top g⟩⟩ : FixedPoints.subalgebra E B G) • d, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨d, rfl⟩ := hx
      obtain ⟨d', rfl⟩ := hy
      exact ⟨d + d', (TensorProduct.tmul_add _ _ _).symm⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_,
    fun y => ⟨1 ⊗ₜ ⟨y.1, fun g => y.2 ⟨g, Subgroup.mem_top g⟩⟩, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := hrep z
    have h : ((1 : FixedPoints.subalgebra E B (⊤ : Subgroup G)) • (d : B ⊗[E] V)) = 0 :=
      congrArg Subtype.val hz
    rw [one_smul] at h
    rw [show d = 0 from Subtype.ext h, TensorProduct.tmul_zero]
  · apply Subtype.ext
    change ((1 : FixedPoints.subalgebra E B (⊤ : Subgroup G)) • (y : B ⊗[E] V)) = y
    exact one_smul _ _

end Generic

/-- The trivial group, acting trivially. -/
def Triv : Type := Unit

/-- The group structure of `Triv`. -/
instance : CommGroup Triv := inferInstanceAs (CommGroup PUnit)

/-- `Triv` acts trivially on `ℚ`. -/
instance : MulSemiringAction Triv ℚ where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with `ℚ`. -/
instance : SMulCommClass Triv ℚ ℚ := ⟨fun _ _ _ => rfl⟩

/-- `Fil^i ℚ = ℚ` for `i ≤ 1`, `0` for `i ≥ 2`. -/
def filOne (i : ℤ) : Submodule (FixedPoints.subalgebra ℚ ℚ Triv) ℚ := if i ≤ 1 then ⊤ else ⊥

/-- The trivial representation on `ℚ`. -/
def trivRep : Representation ℚ Triv ℚ := 1

/-- Contravariant convention: the trivial representation has `D*`-weight `1` (the jump of
`D(V^∨)`), not `-1` (what negating the covariant weight would give). -/
theorem isDualHodgeTateWeight_triv_one : trivRep.IsDualHodgeTateWeight ℚ filOne 1 := by
  have htop := hodgeFil_eq_top_of_eq_top ℚ filOne trivRep.dual (i := 1)
    (by simp only [filOne, Std.le_refl, ↓reduceIte])
  have hbot := hodgeFil_eq_bot_of_eq_bot ℚ filOne trivRep.dual (i := 2)
    (by simp only [filOne, Nat.not_ofNat_le_one, ↓reduceIte])
  show ¬ Representation.hodgeFil ℚ filOne trivRep.dual 1 ≤
    Representation.hodgeFil ℚ filOne trivRep.dual 2
  rw [htop, hbot]
  intro h
  let z : Representation.periodModule ℚ trivRep.dual :=
    ⟨(1 : ℚ) ⊗ₜ (LinearMap.id : Module.Dual ℚ ℚ), fun _ => rfl⟩
  have hz : z ≠ 0 := fun h0 => by
    have h1 := congrArg (fun w : Representation.periodModule ℚ trivRep.dual =>
      TensorProduct.lid ℚ (Module.Dual ℚ ℚ) (w : ℚ ⊗[ℚ] Module.Dual ℚ ℚ) 1) h0
    simp only [z, lid_tmul, one_smul, LinearMap.id_coe, id_eq, ZeroMemClass.coe_zero,
      map_zero, LinearMap.zero_apply, one_ne_zero] at h1
  exact hz ((Submodule.mem_bot _).1 (h Submodule.mem_top))

/-- `{±1} = ℤˣ` under a new name. -/
def Sgn : Type := ℤˣ

/-- The group structure of `Sgn`. -/
instance : CommGroup Sgn := inferInstanceAs (CommGroup ℤˣ)

/-- The sign character `Sgn → ℚ`. -/
def sgn : Sgn →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

/-- The element `-1` of `Sgn`. -/
def swap : Sgn := (-1 : ℤˣ)

/-- `sgn(-1) = -1`. -/
theorem sgn_swap : sgn swap = -1 := by
  show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one]

/-- `g` acts on `ℚ[ε]` by `a + bε ↦ a + sgn(g) b ε`. -/
def act (g : Sgn) : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ :=
  TrivSqZeroExt.map (sgn g • LinearMap.id)

/-- The action fixes `a`. -/
theorem act_fst (g : Sgn) (x : DualNumber ℚ) : (act g x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ _

/-- The action scales `b` by the sign. -/
theorem act_snd (g : Sgn) (x : DualNumber ℚ) : (act g x).snd = sgn g * x.snd := by
  simp only [act, TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]

/-- The action of `Sgn` on `ℚ[ε]`. -/
instance : MulSemiringAction Sgn (DualNumber ℚ) where
  smul g x := act g x
  one_smul x := by
    show act 1 x = x
    ext <;> simp only [act_fst, act_snd, map_one, one_mul]
  mul_smul g h x := by
    show act (g * h) x = act g (act h x)
    ext <;> simp only [act_fst, act_snd, map_mul, mul_assoc]
  smul_zero g := map_zero (act g)
  smul_add g := map_add (act g)
  smul_one g := map_one (act g)
  smul_mul g := map_mul (act g)

/-- The action is `ℚ`-linear. -/
instance : SMulCommClass Sgn ℚ (DualNumber ℚ) := ⟨fun g q x => map_smul (act g) q x⟩

/-- The one-dimensional representation of a character `χ : G → ℚ`. -/
def charRep {G : Type*} [Group G] (χ : G →* ℚ) : Representation ℚ G ℚ :=
  (Algebra.lsmul ℚ ℚ ℚ : ℚ →ₐ[ℚ] Module.End ℚ ℚ).toMonoidHom.comp χ

/-- `ℚ[ε] ⊗ ℚ(χ) ≅ ℚ[ε]` turns `g` into `χ(g) · g`. -/
theorem rid_tprod (χ : Sgn →* ℚ) (g : Sgn) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ (DualNumber ℚ)
        ((Representation.ofDistribMulAction ℚ Sgn (DualNumber ℚ)).tprod (charRep χ) g x) =
      χ g • act g (TensorProduct.rid ℚ (DualNumber ℚ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul b v =>
    show (χ g * v) • act g b = χ g • act g (v • b)
    rw [map_smul, mul_smul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Invariance under `{±1}` is invariance under `-1`. -/
theorem mem_periodModule_iff (χ : Sgn →* ℚ) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    x ∈ Representation.periodModule (DualNumber ℚ) (charRep χ) ↔
      χ swap • act swap (TensorProduct.rid ℚ (DualNumber ℚ) x) =
        TensorProduct.rid ℚ (DualNumber ℚ) x := by
  constructor
  · intro hx
    rw [← rid_tprod, hx swap]
  · intro h g
    rcases Int.units_eq_one_or g with hg | hg
    · have hg' : g = 1 := hg
      rw [hg']
      exact LinearMap.congr_fun (map_one _) x
    · have hg' : g = swap := hg
      apply (TensorProduct.rid ℚ (DualNumber ℚ)).injective
      rw [hg', rid_tprod, h]

/-- `Fil^1 ℚ[ε] = ε ℚ`, the kernel of `a + bε ↦ a`. -/
def J : Submodule (FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn) (DualNumber ℚ) :=
  (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ)).restrictScalars _

/-- The `ε`-adic filtration `ℚ[ε] ⊇ εℚ ⊇ 0` of `ℚ[ε]`. -/
def filSgn (i : ℤ) : Submodule (FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn) (DualNumber ℚ) :=
  if i ≤ 0 then ⊤ else if i = 1 then J else ⊥

/-- `Fil^1 D(ℚ(χ^{-1})) = D`. -/
theorem hodgeFil_sign_one :
    Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx := (mem_periodModule_iff sgn x.1).1 x.2
  have hfst : (TensorProduct.rid ℚ (DualNumber ℚ) x.1).fst = 0 := by
    have h1 := congrArg TrivSqZeroExt.fst hx
    rw [sgn_swap, neg_one_smul, TrivSqZeroExt.fst_neg, act_fst] at h1
    linarith
  have hmem : TensorProduct.rid ℚ (DualNumber ℚ) x.1 ∈ filSgn 1 := by
    simp only [filSgn, Int.reduceLE, ↓reduceIte, J, Submodule.restrictScalars_mem,
      RingHom.mem_ker, TrivSqZeroExt.fstHom_apply, hfst]
  show (x : DualNumber ℚ ⊗[ℚ] ℚ) ∈ LinearMap.range
    (AlgebraTensorModule.map (filSgn 1).subtype (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
  refine ⟨⟨_, hmem⟩ ⊗ₜ (1 : ℚ), ?_⟩
  show TensorProduct.rid ℚ (DualNumber ℚ) x.1 ⊗ₜ[ℚ] (1 : ℚ) = x.1
  rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

/-- `Fil^2 D(ℚ(χ^{-1})) = 0`. -/
theorem hodgeFil_sign_two :
    Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 2 = ⊥ :=
  hodgeFil_eq_bot_of_eq_bot _ _ _
    (by simp only [filSgn, Int.reduceLE, ↓reduceIte, OfNat.ofNat_ne_one])

/-- Test (toy form): for the sign representation `ℚ(χ^{-1})`, `D` has its unique filtration
jump in degree `1 = -(-1)`: `Fil^1 D = D` and `Fil^2 D = 0`. -/
theorem hodgeFil_sign_jump :
    Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 1 = ⊤ ∧
      Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 2 = ⊥ :=
  ⟨hodgeFil_sign_one, hodgeFil_sign_two⟩

/-- `ε ⊗ 1 ∈ D(ℚ(χ^{-1}))`. -/
def signVector : Representation.periodModule (DualNumber ℚ) (charRep sgn) :=
  ⟨(TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) ⊗ₜ (1 : ℚ), (mem_periodModule_iff sgn _).2 (by
    rw [TensorProduct.rid_tmul, one_smul, sgn_swap]
    ext <;> simp only [DualNumber.inr_eq_smul_eps, one_smul, neg_smul, TrivSqZeroExt.fst_neg,
      TrivSqZeroExt.snd_neg, act_fst, act_snd, sgn_swap, DualNumber.fst_eps, DualNumber.snd_eps,
      mul_one, neg_zero, neg_neg])⟩

/-- `ε ⊗ 1 ≠ 0`. -/
theorem signVector_ne_zero : signVector ≠ 0 := fun h => by
  have h1 := congrArg (fun w : Representation.periodModule (DualNumber ℚ) (charRep sgn) =>
    (TensorProduct.rid ℚ (DualNumber ℚ) w.1).snd) h
  simp only [signVector, DualNumber.inr_eq_smul_eps, one_smul, rid_tmul, DualNumber.snd_eps,
    ZeroMemClass.coe_zero, map_zero, TrivSqZeroExt.snd_zero, one_ne_zero] at h1

/-- The sign representation has Hodge–Tate weight `1` (`gr^1 D ≠ 0`). -/
theorem isHodgeTateWeight_sign_one : (charRep sgn).IsHodgeTateWeight (DualNumber ℚ) filSgn 1 := by
  show ¬ Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 1 ≤
    Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 2
  rw [hodgeFil_sign_one, hodgeFil_sign_two]
  exact fun h => signVector_ne_zero ((Submodule.mem_bot _).1 (h Submodule.mem_top))

/-- Neither `0` nor `2` is a Hodge–Tate weight of the sign representation. -/
theorem not_isHodgeTateWeight_sign_zero_two :
    ¬ (charRep sgn).IsHodgeTateWeight (DualNumber ℚ) filSgn 0 ∧
      ¬ (charRep sgn).IsHodgeTateWeight (DualNumber ℚ) filSgn 2 := by
  refine ⟨fun h => h ?_, fun h => h ?_⟩
  · show Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 0 ≤
      Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 1
    rw [hodgeFil_sign_one]
    exact le_top
  · show Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 2 ≤
      Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 3
    rw [hodgeFil_sign_two]
    exact bot_le

/-- The multiplicities of `0` and `2` (where `Fil` does not jump) are `0`. -/
theorem hodgeTateMultiplicity_sign_zero_two :
    (charRep sgn).hodgeTateMultiplicity (DualNumber ℚ) filSgn 0 = 0 ∧
      (charRep sgn).hodgeTateMultiplicity (DualNumber ℚ) filSgn 2 = 0 := by
  have e0 : Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) (0 + 1) ⊓
      Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 0 =
        Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 0 := by
    rw [show (0 : ℤ) + 1 = 1 from rfl, hodgeFil_sign_one, top_inf_eq]
  have e2 : Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) (2 + 1) ⊓
      Representation.hodgeFil (DualNumber ℚ) filSgn (charRep sgn) 2 = ⊥ := by
    rw [hodgeFil_sign_two, inf_bot_eq]
  constructor
  · rw [Representation.hodgeTateMultiplicity, e0, Nat.sub_self]
  · rw [Representation.hodgeTateMultiplicity, e2, hodgeFil_sign_two, Nat.sub_self]

/-- `ℚ ≅ B^G` in the sign toy: `a ↦ a + 0ε`. -/
def sgnScalar (a : ℚ) : FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn :=
  ⟨TrivSqZeroExt.inl a, fun g => by
    change act g (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl a
    ext
    · rw [act_fst]
    · rw [act_snd, TrivSqZeroExt.snd_inl, mul_zero]⟩

/-- `c • (ε ⊗ 1) = (c ε) ⊗ 1`. -/
theorem coe_smul_signVector (c : FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn) :
    (LinearMap.toSpanSingleton (FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn) _ signVector c).1 =
      ((c : DualNumber ℚ) * TrivSqZeroExt.inr 1) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (c : DualNumber ℚ) • ((TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- `B^G` has no `ε`-part in the sign toy. -/
theorem snd_fixed (c : FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn) :
    (c : DualNumber ℚ).snd = 0 := by
  have h := congrArg TrivSqZeroExt.snd (c.2 swap)
  change (act swap (c : DualNumber ℚ)).snd = _ at h
  rw [act_snd, sgn_swap] at h
  linarith

/-- `D(ℚ(χ^{-1}))` is free of rank one over `B^G`, generated by `ε ⊗ 1`. -/
noncomputable def signEquiv :
    FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn ≃ₗ[FixedPoints.subalgebra ℚ (DualNumber ℚ) Sgn]
      Representation.periodModule (DualNumber ℚ) (charRep sgn) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ signVector) <| by
    constructor
    · intro c c' h
      have h' := congrArg (fun w : Representation.periodModule (DualNumber ℚ) (charRep sgn) =>
        (TensorProduct.rid ℚ (DualNumber ℚ) w.1).snd) h
      simp only [coe_smul_signVector, TensorProduct.rid_tmul, one_smul, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.snd_inr, mul_one, smul_eq_mul, snd_fixed, smul_zero, add_zero] at h'
      apply Subtype.ext
      ext
      · exact h'
      · rw [snd_fixed, snd_fixed]
    · intro x
      refine ⟨sgnScalar (TensorProduct.rid ℚ (DualNumber ℚ) x.1).snd, ?_⟩
      have hx := (mem_periodModule_iff sgn x.1).1 x.2
      have hfst : (TensorProduct.rid ℚ (DualNumber ℚ) x.1).fst = 0 := by
        have h1 := congrArg TrivSqZeroExt.fst hx
        rw [sgn_swap, neg_one_smul, TrivSqZeroExt.fst_neg, act_fst] at h1
        linarith
      apply Subtype.ext
      apply (TensorProduct.rid ℚ (DualNumber ℚ)).injective
      rw [coe_smul_signVector, TensorProduct.rid_tmul, one_smul]
      ext
      · simp only [sgnScalar, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero, hfst]
      · simp only [sgnScalar, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one, smul_zero, add_zero]

/-- Test (toy form): the weight `1` of the sign representation `ℚ(χ^{-1})` has multiplicity
`1`, a toy form of the source's statement on the weights of a twist by a power of the cyclotomic
character, for `n = -1`. -/
theorem hodgeTateMultiplicity_sign_one :
    (charRep sgn).hodgeTateMultiplicity (DualNumber ℚ) filSgn 1 = 1 := by
  rw [Representation.hodgeTateMultiplicity, show (1 : ℤ) + 1 = 2 from rfl, hodgeFil_sign_two,
    bot_inf_eq, hodgeFil_sign_one, finrank_bot, finrank_top, ← signEquiv.finrank_eq,
    Module.finrank_self, Nat.sub_zero]

/-- `ε ∈ B^{1} = B`. -/
def epsBot : FixedPoints.subalgebra ℚ (DualNumber ℚ) (⊥ : Subgroup Sgn) :=
  ⟨(TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ), fun h => by
    show (h : Sgn) • (TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) = TrivSqZeroExt.inr 1
    rw [Subgroup.mem_bot.1 h.2, one_smul]⟩

/-- Base change to `H = 1` (`K' = B`) is `c ⊗ d ↦ c d`: `1 ⊗ (ε ⊗ 1) ↦ ε ⊗ 1 ≠ 0` while
`ε ⊗ (ε ⊗ 1) ↦ ε² ⊗ 1 = 0`. -/
theorem periodBaseChange_sign_bot :
    Representation.periodBaseChange (DualNumber ℚ) (⊥ : Subgroup Sgn) (charRep sgn)
        (1 ⊗ₜ signVector) ≠ 0 ∧
      Representation.periodBaseChange (DualNumber ℚ) (⊥ : Subgroup Sgn) (charRep sgn)
        (epsBot ⊗ₜ signVector) = 0 := by
  constructor
  · intro h
    have h1 : ((1 : FixedPoints.subalgebra ℚ (DualNumber ℚ) (⊥ : Subgroup Sgn)) •
        (signVector : DualNumber ℚ ⊗[ℚ] ℚ)) = 0 := congrArg Subtype.val h
    rw [one_smul] at h1
    exact signVector_ne_zero (Subtype.ext h1)
  · apply Subtype.ext
    show ((TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) * TrivSqZeroExt.inr 1) ⊗ₜ[ℚ] (1 : ℚ) = 0
    rw [TrivSqZeroExt.inr_mul_inr, TensorProduct.zero_tmul]

/-- `ℤ`, written multiplicatively, under a new name. -/
def Dil : Type := Multiplicative ℤ

/-- The group structure of `Dil`. -/
instance : CommGroup Dil := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The character `g ↦ 2^g` of `Dil`, of infinite order. -/
def dil : Dil →* ℚ :=
  (Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))

/-- The generator `1` of `Dil`. -/
def gen : Dil := Multiplicative.ofAdd (1 : ℤ)

/-- `dil(1) = 2`. -/
theorem dil_gen : dil gen = 2 := by
  show ((Units.mk0 (2 : ℚ) two_ne_zero ^ (1 : ℤ) : ℚˣ) : ℚ) = 2
  rw [zpow_one, Units.val_mk0]

/-- `g` acts on `ℚ[ε]` by `a + bε ↦ a + 2^g b ε`. -/
def actDil (g : Dil) : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ :=
  TrivSqZeroExt.map (dil g • LinearMap.id)

/-- The action fixes `a`. -/
theorem actDil_fst (g : Dil) (x : DualNumber ℚ) : (actDil g x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ _

/-- The action scales `b` by `2^g`. -/
theorem actDil_snd (g : Dil) (x : DualNumber ℚ) : (actDil g x).snd = dil g * x.snd := by
  rw [actDil, TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

/-- The action of `Dil` on `ℚ[ε]`. -/
instance : MulSemiringAction Dil (DualNumber ℚ) where
  smul g x := actDil g x
  one_smul x := by
    show actDil 1 x = x
    ext
    · rw [actDil_fst]
    · rw [actDil_snd, map_one, one_mul]
  mul_smul g h x := by
    show actDil (g * h) x = actDil g (actDil h x)
    ext
    · rw [actDil_fst, actDil_fst, actDil_fst]
    · rw [actDil_snd, actDil_snd, actDil_snd, map_mul, mul_assoc]
  smul_zero g := map_zero (actDil g)
  smul_add g := map_add (actDil g)
  smul_one g := map_one (actDil g)
  smul_mul g := map_mul (actDil g)

/-- The action is `ℚ`-linear. -/
instance : SMulCommClass Dil ℚ (DualNumber ℚ) := ⟨fun g q x => map_smul (actDil g) q x⟩

/-- `Fil^1 ℚ[ε] = ε ℚ`, the kernel of `a + bε ↦ a`. -/
def JDil : Submodule (FixedPoints.subalgebra ℚ (DualNumber ℚ) Dil) (DualNumber ℚ) :=
  (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ)).restrictScalars _

/-- The `ε`-adic filtration `ℚ[ε] ⊇ εℚ ⊇ 0` of `ℚ[ε]`. -/
def filDil (i : ℤ) : Submodule (FixedPoints.subalgebra ℚ (DualNumber ℚ) Dil) (DualNumber ℚ) :=
  if i ≤ 0 then ⊤ else if i = 1 then JDil else ⊥

/-- `ℚ[ε] ⊗ ℚ(χ) ≅ ℚ[ε]` turns `g` into `χ(g) · g`. -/
theorem rid_tprod_dil (χ : Dil →* ℚ) (g : Dil) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ (DualNumber ℚ)
        ((Representation.ofDistribMulAction ℚ Dil (DualNumber ℚ)).tprod (charRep χ) g x) =
      χ g • actDil g (TensorProduct.rid ℚ (DualNumber ℚ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul b v =>
    show (χ g * v) • actDil g b = χ g • actDil g (v • b)
    rw [map_smul, mul_smul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- `D(ℚ(2^g)) = 0`: no vector of `ℚ[ε]` is scaled by `2^{-g}` under `ε ↦ 2^g ε`. -/
theorem eq_zero_of_mem_periodModule_dil
    (x : Representation.periodModule (DualNumber ℚ) (charRep dil)) : x = 0 := by
  have hx : dil gen • actDil gen (TensorProduct.rid ℚ (DualNumber ℚ) x.1) =
      TensorProduct.rid ℚ (DualNumber ℚ) x.1 := by
    rw [← rid_tprod_dil, x.2 gen]
  rw [dil_gen] at hx
  have h1 := congrArg TrivSqZeroExt.fst hx
  have h2 := congrArg TrivSqZeroExt.snd hx
  rw [TrivSqZeroExt.fst_smul, actDil_fst, smul_eq_mul] at h1
  rw [TrivSqZeroExt.snd_smul, actDil_snd, dil_gen, smul_eq_mul] at h2
  have hy : TensorProduct.rid ℚ (DualNumber ℚ) x.1 = 0 := by
    ext
    · rw [TrivSqZeroExt.fst_zero]
      linarith
    · rw [TrivSqZeroExt.snd_zero]
      linarith
  apply Subtype.ext
  rw [Submodule.coe_zero, ← map_zero (TensorProduct.rid ℚ (DualNumber ℚ)).symm, ← hy,
    LinearEquiv.symm_apply_apply]

/-- `ε ⊗ id ∈ D(ℚ(2^g)^∨)`: `2^g ε ⊗ 2^{-g} id = ε ⊗ id`. -/
def dualVector : Representation.periodModule (DualNumber ℚ) (charRep dil).dual :=
  ⟨(TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) ⊗ₜ (LinearMap.id : Module.Dual ℚ ℚ), fun g => by
    have hB : g • (TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) = dil g • TrivSqZeroExt.inr 1 := by
      change actDil g _ = _
      ext
      · rw [actDil_fst, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_inr, smul_zero]
      · rw [actDil_snd, TrivSqZeroExt.snd_smul, smul_eq_mul]
    have hV : (charRep dil).dual g (LinearMap.id : Module.Dual ℚ ℚ) =
        dil g⁻¹ • (LinearMap.id : Module.Dual ℚ ℚ) := by
      ext
      rfl
    change (g • (TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ)) ⊗ₜ[ℚ]
      (charRep dil).dual g (LinearMap.id : Module.Dual ℚ ℚ) = _
    rw [hB, hV, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]⟩

/-- `ε ⊗ id ≠ 0`. -/
theorem dualVector_ne_zero : dualVector ≠ 0 := fun h => by
  have h1 := congrArg (fun w : Representation.periodModule (DualNumber ℚ) (charRep dil).dual =>
    (TensorProduct.rid ℚ (DualNumber ℚ)
      (TensorProduct.map LinearMap.id (Module.Dual.eval ℚ ℚ 1) w.1)).snd) h
  simp only [dualVector, Submodule.coe_zero, map_zero, TensorProduct.map_tmul,
    LinearMap.id_apply, Module.Dual.eval_apply, TensorProduct.rid_tmul, one_smul,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

/-- Contravariant convention, separated from the covariant one by a character of infinite order:
for `χ(g) = 2^g` on `ℚ[ε]` (`ε ↦ 2^g ε`, so `ℚ(χ)` plays `ℚ_p(1)`), `1` is a `D*`-weight
(`D(ℚ(χ)^∨) = ε ⊗ ℚ` jumps at `1`) but not a covariant weight (`D(ℚ(χ)) = 0`): a toy form of
the source's statement on the weights of a twist by a power of the cyclotomic character, for
`n = 1`. -/
theorem isDualHodgeTateWeight_dil_one :
    (charRep dil).IsDualHodgeTateWeight (DualNumber ℚ) filDil 1 ∧
      ¬ (charRep dil).IsHodgeTateWeight (DualNumber ℚ) filDil 1 := by
  constructor
  · have hbot := hodgeFil_eq_bot_of_eq_bot (DualNumber ℚ) filDil (charRep dil).dual (i := 2)
      (if_neg (by decide))
    show ¬ Representation.hodgeFil (DualNumber ℚ) filDil (charRep dil).dual 1 ≤
      Representation.hodgeFil (DualNumber ℚ) filDil (charRep dil).dual 2
    rw [hbot]
    intro h
    have hJ : (TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) ∈ filDil 1 :=
      RingHom.mem_ker.2 (TrivSqZeroExt.fst_inr ℚ (1 : ℚ))
    have hmem : dualVector ∈ Representation.hodgeFil (DualNumber ℚ) filDil (charRep dil).dual 1 :=
      ⟨⟨_, hJ⟩ ⊗ₜ (LinearMap.id : Module.Dual ℚ ℚ), rfl⟩
    exact dualVector_ne_zero ((Submodule.mem_bot _).1 (h hmem))
  · intro h
    apply h
    intro x _
    rw [eq_zero_of_mem_periodModule_dil x]
    exact zero_mem _

end HodgeTateSanity
