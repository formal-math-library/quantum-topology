/-
Coordinates of the 6j-symbols of a monoidal category in bases of the fusion spaces: rescaled
bases, and the symbol of the semion.
-/
import Canon.Lemmas.TensorCat.SixJSymbol
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates of 6j-symbols

* `Module.Basis.tensorProduct_unitsSMul_repr`: the coordinates of a tensor in the tensor product
  of two rescaled bases.
* `TensorCat.VecG.exists_eq_smul_of_ne_zero`: the fusion spaces `Hom(X_{xy}, X_x ⊗ X_y)` of
  `Vec_G^ω` are lines.
* `TensorCat.mul_repr_sixJSymbol_semion`: the coordinate of the 6j-symbol of the semion with the
  unit object in the two upper places, in bases of the fusion spaces;
  `TensorCat.exists_semion_coordinates`: its hypotheses can be met for every choice of bases.
* `TensorCat.rightCombination`: the element of `⨁_m H^{i₄}_{i₁m} ⊗ H^m_{i₂i₃}` with given
  coordinates in the tensor products of bases of the fusion spaces.
* `TensorCat.mul_repr_sixJSymbol_unit_middle`: the coordinates of the 6j-symbol with the unit
  object in the second place; `TensorCat.exists_semion_unit_coordinates`: its hypotheses can be
  met in the semion category.
-/

open TensorProduct

/-- The coordinates of a tensor in the tensor product of two rescaled bases. -/
theorem Module.Basis.tensorProduct_unitsSMul_repr {k : Type*} [Field k] {ι κ M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (b : Module.Basis ι k M)
    (c : Module.Basis κ k N) (w : ι → kˣ) (w' : κ → kˣ) (x : M ⊗[k] N) (i : ι) (j : κ) :
    ((b.unitsSMul w).tensorProduct (c.unitsSMul w')).repr x (i, j) =
      (((w i)⁻¹ : kˣ) : k) * (((w' j)⁻¹ : kˣ) : k) * (b.tensorProduct c).repr x (i, j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.repr_unitsSMul, Module.Basis.repr_unitsSMul, Units.smul_def, Units.smul_def,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, mul_add]

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace VecG

open groupCohomology

universe u v

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The fusion spaces `Hom(X_{xy}, X_x ⊗ X_y)` of `Vec_G^ω` are lines: every morphism is a
multiple of a given non-zero one. -/
theorem exists_eq_smul_of_ne_zero {x y w : G} (h : w = x * y)
    {u : (simpleClassEquiv k ω w).out ⟶
      (simpleClassEquiv k ω x).out ⊗ (simpleClassEquiv k ω y).out} (hu : u ≠ 0)
    (f : (simpleClassEquiv k ω w).out ⟶
      (simpleClassEquiv k ω x).out ⊗ (simpleClassEquiv k ω y).out) :
    ∃ c : k, f = c • u := by
  classical
  obtain ⟨εw⟩ := nonempty_out_simpleClassEquiv_iso k ω w
  obtain ⟨εx⟩ := nonempty_out_simpleClassEquiv_iso k ω x
  obtain ⟨εy⟩ := nonempty_out_simpleClassEquiv_iso k ω y
  obtain ⟨ε⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x y
  have h1 : Module.finrank k ((simpleClassEquiv k ω w).out ⟶
      (simpleClassEquiv k ω x).out ⊗ (simpleClassEquiv k ω y).out) = 1 := by
    rw [(Linear.homCongr k εw ((εx ⊗ᵢ εy) ≪≫ ε)).finrank_eq, finrank_single_hom_single,
      if_pos h]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).1 h1 f
  exact ⟨c, hc.symm⟩

end VecG

section Combination

open DirectSum

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))

/-- The element of `⨁_m H^{i₄}_{i₁m} ⊗ H^m_{i₂i₃}` with coefficients `W` in the tensor
products of the chosen bases. -/
noncomputable def rightCombination [Fintype (SimpleClass C)] (i₁ i₂ i₃ i₄ : SimpleClass C)
    [∀ m, Fintype (ι i₁ m i₄)] [∀ m, Fintype (ι i₂ i₃ m)]
    (W : ∀ m : SimpleClass C, ι i₁ m i₄ → ι i₂ i₃ m → k) :
    ⨁ m : SimpleClass C, fusionSpace k C i₁ m i₄ ⊗[k] fusionSpace k C i₂ i₃ m :=
  ∑ m, DirectSum.lof k (SimpleClass C)
    (fun m => fusionSpace k C i₁ m i₄ ⊗[k] fusionSpace k C i₂ i₃ m) m
      (∑ p : ι i₁ m i₄ × ι i₂ i₃ m, W m p.1 p.2 • (β i₁ m i₄ p.1 ⊗ₜ[k] β i₂ i₃ m p.2))

/-- The morphism into `V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})` of a combination. -/
theorem rightBracketing_rightCombination [Fintype (SimpleClass C)] (i₁ i₂ i₃ i₄ : SimpleClass C)
    [∀ m, Fintype (ι i₁ m i₄)] [∀ m, Fintype (ι i₂ i₃ m)]
    (W : ∀ m : SimpleClass C, ι i₁ m i₄ → ι i₂ i₃ m → k) :
    rightBracketing k C i₁ i₂ i₃ i₄ (rightCombination k β i₁ i₂ i₃ i₄ W) =
      ∑ m, ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, W m p.1 p.2 •
        ((β i₁ m i₄ p.1 : i₄.out ⟶ i₁.out ⊗ m.out) ≫
          i₁.out ◁ (β i₂ i₃ m p.2 : m.out ⟶ i₂.out ⊗ i₃.out)) := by
  rw [rightCombination, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul]
  exact congrArg (W m p.1 p.2 • ·) (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ m _ _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The component of a combination in the summand of `m`. -/
theorem rightCombination_apply [Fintype (SimpleClass C)] (i₁ i₂ i₃ i₄ : SimpleClass C)
    [∀ m, Fintype (ι i₁ m i₄)] [∀ m, Fintype (ι i₂ i₃ m)]
    (W : ∀ m : SimpleClass C, ι i₁ m i₄ → ι i₂ i₃ m → k) (m : SimpleClass C) :
    rightCombination k β i₁ i₂ i₃ i₄ W m =
      ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, W m p.1 p.2 • (β i₁ m i₄ p.1 ⊗ₜ[k] β i₂ i₃ m p.2) := by
  rw [rightCombination, DFinsupp.finsetSum_apply, Finset.sum_eq_single m]
  · exact DirectSum.lof_apply k m _
  · intro m' _ hm'
    exact DFinsupp.single_eq_of_ne hm'.symm
  · intro h
    exact absurd (Finset.mem_univ m) h

end Combination

section Semisimple

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))

/-- The coordinates of the 6j-symbol with the class `o` of the unit object in the second place,
in bases of the fusion spaces whose vectors `R` and `U` are the multiples `μ` and `ν` of the
vectors given by the right and left unit constraints: the symbol sends `R ⊗ A` to the multiple
`μ / ν` of `A ⊗ U`. -/
theorem mul_repr_sixJSymbol_unit_middle (o i₁ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    [DecidableEq (ι i₁ i₃ i₄)] [DecidableEq (ι o i₃ i₃)] (A : ι i₁ i₃ i₄) (R : ι i₁ o i₁)
    (U : ι o i₃ i₃) (μ ν : k)
    (hR : (β i₁ o i₁ R : i₁.out ⟶ i₁.out ⊗ o.out) = μ • ((ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom))
    (hU : (β o i₃ i₃ U : i₃.out ⟶ o.out ⊗ i₃.out) = ν • ((λ_ i₃.out).inv ≫ e.hom ▷ i₃.out))
    (C' : ι i₁ i₃ i₄) (D : ι o i₃ i₃) :
    ν * ((β i₁ i₃ i₄).tensorProduct (β o i₃ i₃)).repr
        (sixJSymbol k C i₁ o i₃ i₄ i₁ i₃ (β i₁ o i₁ R ⊗ₜ[k] β i₁ i₃ i₄ A)) (C', D) =
      if C' = A ∧ D = U then μ else 0 := by
  let r : fusionSpace k C i₁ o i₁ := (ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom
  let u : fusionSpace k C o i₃ i₃ := (λ_ i₃.out).inv ≫ e.hom ▷ i₃.out
  have hR' : β i₁ o i₁ R = μ • r := hR
  have hU' : β o i₃ i₃ U = ν • u := hU
  have hs : sixJSymbol k C i₁ o i₃ i₄ i₁ i₃ (r ⊗ₜ[k] β i₁ i₃ i₄ A) = β i₁ i₃ i₄ A ⊗ₜ[k] u :=
    sixJSymbol_unit_middle k o i₁ i₃ i₄ e (β i₁ i₃ i₄ A)
  rw [hR', ← TensorProduct.smul_tmul', map_smul, hs, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_left_comm, ← smul_eq_mul (a := ν), ← Finsupp.smul_apply, ← map_smul,
    ← TensorProduct.tmul_smul, ← hU', Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : A = C' <;> by_cases h2 : U = D <;> simp [h1, h2, eq_comm]

end Semisimple

section Semion

open VecG groupCohomology

variable [DecidableEq SemionClass] {ι : SemionClass → SemionClass → SemionClass → Type*}
  (β : ∀ a b c : SemionClass, Module.Basis (ι a b c) ℂ
    (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) a b c))

/-- The coordinate of the 6j-symbol of the semion, with the class of the unit object in the two
upper places, in bases of the fusion spaces whose vectors `A` and `C` are the multiples `μ` and
`ν` of the vectors given by the left and right unit constraints: the coordinate is `-μ / ν`. -/
theorem mul_repr_sixJSymbol_semion
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out)
    (A : ι (semionClass 1) (semionClass genTwo) (semionClass genTwo))
    (B : ι (semionClass genTwo) (semionClass genTwo) (semionClass 1))
    (C' : ι (semionClass genTwo) (semionClass 1) (semionClass genTwo)) (μ ν : ℂ)
    (hA : (β _ _ _ A : (semionClass genTwo).out ⟶ (semionClass 1).out ⊗ (semionClass genTwo).out) =
      μ • ((λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out))
    (hC : (β _ _ _ C' : (semionClass genTwo).out ⟶ (semionClass genTwo).out ⊗ (semionClass 1).out) =
      ν • ((ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom)) :
    ν * ((β (semionClass genTwo) (semionClass 1) (semionClass genTwo)).tensorProduct
        (β (semionClass genTwo) (semionClass genTwo) (semionClass 1))).repr
      (sixJSymbol ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass genTwo)
        (semionClass genTwo) (semionClass genTwo) (semionClass genTwo) (semionClass 1)
        (semionClass 1) (β _ _ _ B ⊗ₜ[ℂ] β _ _ _ A)) (C', B) = -μ := by
  classical
  let u : fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass 1)
      (semionClass genTwo) (semionClass genTwo) :=
    (λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out
  let r : fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass genTwo)
      (semionClass 1) (semionClass genTwo) :=
    (ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom
  have hA' : β (semionClass 1) (semionClass genTwo) (semionClass genTwo) A = μ • u := hA
  have hC' : β (semionClass genTwo) (semionClass 1) (semionClass genTwo) C' = ν • r := hC
  have hs : sixJSymbol ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass genTwo)
        (semionClass genTwo) (semionClass genTwo) (semionClass genTwo) (semionClass 1)
        (semionClass 1) (β _ _ _ B ⊗ₜ[ℂ] u) = -(r ⊗ₜ[ℂ] β _ _ _ B) :=
    sixJSymbol_semion e (β _ _ _ B)
  rw [hA', TensorProduct.tmul_smul, map_smul, hs, map_smul, map_neg, Finsupp.smul_apply,
    Finsupp.neg_apply, smul_eq_mul, mul_neg, mul_neg, mul_left_comm, ← smul_eq_mul (a := ν),
    ← Finsupp.smul_apply, ← map_smul, TensorProduct.smul_tmul', ← hC',
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_one]

omit [DecidableEq SemionClass] in
/-- The hypotheses of `TensorCat.mul_repr_sixJSymbol_semion` can be met for every choice of
bases: the unit object is the chosen simple object of its class up to isomorphism, the three
fusion spaces are not zero, and every basis vector of the fusion spaces of the semion with the
unit object is a multiple of the vector given by the unit constraint. -/
theorem exists_semion_coordinates :
    Nonempty (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out) ∧
      Nonempty (ι (semionClass 1) (semionClass genTwo) (semionClass genTwo)) ∧
      Nonempty (ι (semionClass genTwo) (semionClass genTwo) (semionClass 1)) ∧
      Nonempty (ι (semionClass genTwo) (semionClass 1) (semionClass genTwo)) ∧
      ∀ (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out)
        (A : ι (semionClass 1) (semionClass genTwo) (semionClass genTwo))
        (C' : ι (semionClass genTwo) (semionClass 1) (semionClass genTwo)),
        ∃ μ ν : ℂ,
          (β _ _ _ A : (semionClass genTwo).out ⟶
              (semionClass 1).out ⊗ (semionClass genTwo).out) =
            μ • ((λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out) ∧
          (β _ _ _ C' : (semionClass genTwo).out ⟶
              (semionClass genTwo).out ⊗ (semionClass 1).out) =
            ν • ((ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom) := by
  obtain ⟨⟨e⟩, f, hf⟩ := exists_semion_fusion_ne_zero
  have hiso : ∀ {Y : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)}
      (g : (semionClass genTwo).out ⟶ Y) [IsIso g], g ≠ 0 := fun g _ h =>
    id_nonzero (semionClass genTwo).out (by
      rw [← IsIso.hom_inv_id g]
      subst h
      exact Limits.zero_comp)
  have hu : ∀ e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out,
      (λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out ≠ 0 := fun e =>
    hiso _
  have hr : ∀ e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out,
      (ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom ≠ 0 := fun e =>
    hiso _
  have n1 : Nontrivial (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (semionClass 1) (semionClass genTwo) (semionClass genTwo)) := nontrivial_of_ne _ 0 (hu e)
  have n2 : Nontrivial (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (semionClass genTwo) (semionClass genTwo) (semionClass 1)) := nontrivial_of_ne f 0 hf
  have n3 : Nontrivial (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (semionClass genTwo) (semionClass 1) (semionClass genTwo)) := nontrivial_of_ne _ 0 (hr e)
  refine ⟨⟨e⟩, (β _ _ _).index_nonempty, (β _ _ _).index_nonempty, (β _ _ _).index_nonempty,
    fun e A C' => ?_⟩
  obtain ⟨μ, hμ⟩ := VecG.exists_eq_smul_of_ne_zero ℂ (mulAbelianCocycles₃.toCocycle semion)
    (one_mul genTwo).symm (hu e) (β _ _ _ A)
  obtain ⟨ν, hν⟩ := VecG.exists_eq_smul_of_ne_zero ℂ (mulAbelianCocycles₃.toCocycle semion)
    (mul_one genTwo).symm (hr e) (β _ _ _ C')
  exact ⟨μ, ν, hμ, hν⟩

omit [DecidableEq SemionClass] in
/-- The hypotheses of `TensorCat.mul_repr_sixJSymbol_unit_middle` can be met in the semion
category, with the semion in the first place and the unit object in the third, for every
choice of bases: there are basis vectors `R` of `H^s_{s,1}` and `U` of `H^1_{1,1}`, and they
are multiples of the vectors given by the unit constraints. -/
theorem exists_semion_unit_coordinates :
    ∃ (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out)
      (R : ι (semionClass genTwo) (semionClass 1) (semionClass genTwo))
      (U : ι (semionClass 1) (semionClass 1) (semionClass 1)) (μ ν : ℂ),
      (β _ _ _ R : (semionClass genTwo).out ⟶
          (semionClass genTwo).out ⊗ (semionClass 1).out) =
        μ • ((ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom) ∧
      (β _ _ _ U : (semionClass 1).out ⟶ (semionClass 1).out ⊗ (semionClass 1).out) =
        ν • ((λ_ (semionClass 1).out).inv ≫ e.hom ▷ (semionClass 1).out) := by
  obtain ⟨⟨e⟩, -⟩ := exists_semion_fusion_ne_zero
  have hiso : ∀ (g : Multiplicative (ZMod 2))
      {Y : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)}
      (φ : (semionClass g).out ⟶ Y) [IsIso φ], φ ≠ 0 := fun g _ φ _ h =>
    id_nonzero (semionClass g).out (by
      rw [← IsIso.hom_inv_id φ]
      subst h
      exact Limits.zero_comp)
  have hr : (ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom ≠ 0 :=
    hiso genTwo _
  have hu : (λ_ (semionClass 1).out).inv ≫ e.hom ▷ (semionClass 1).out ≠ 0 := hiso 1 _
  have n1 : Nontrivial (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (semionClass genTwo) (semionClass 1) (semionClass genTwo)) := nontrivial_of_ne _ 0 hr
  have n2 : Nontrivial (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (semionClass 1) (semionClass 1) (semionClass 1)) := nontrivial_of_ne _ 0 hu
  obtain ⟨R⟩ := (β (semionClass genTwo) (semionClass 1) (semionClass genTwo)).index_nonempty
  obtain ⟨U⟩ := (β (semionClass 1) (semionClass 1) (semionClass 1)).index_nonempty
  obtain ⟨μ, hμ⟩ := VecG.exists_eq_smul_of_ne_zero ℂ (mulAbelianCocycles₃.toCocycle semion)
    (mul_one genTwo).symm hr (β _ _ _ R)
  obtain ⟨ν, hν⟩ := VecG.exists_eq_smul_of_ne_zero ℂ (mulAbelianCocycles₃.toCocycle semion)
    (one_mul (1 : Multiplicative (ZMod 2))).symm hu (β _ _ _ U)
  exact ⟨e, R, U, μ, ν, hμ, hν⟩

end Semion

end TensorCat
