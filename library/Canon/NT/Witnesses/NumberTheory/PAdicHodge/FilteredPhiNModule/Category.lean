import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category
import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category.Sanity
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

open TensorProduct Module FilteredPhiNModule FilteredPhiNModuleCategorySanity

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.FilteredPhiNModule.Category

/-- The inclusion `d ↦ d e₁` of `ℚ₂` into `ℚ₂ × ℚ₂`. -/
abbrev incl : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2] := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]

lemma incl_phi (d : ℚ_[2]) :
    incl ((R1 1 one_ne_zero 0).phi d) = (R2 1 0 one_ne_zero).phi (incl d) := by
  ext <;> simp [rankOne, rankTwo, mkTrivial]

lemma incl_monodromy (d : ℚ_[2]) :
    incl ((R1 1 one_ne_zero 0).monodromy d) = (R2 1 0 one_ne_zero).monodromy (incl d) := by
  ext <;> simp [rankOne, rankTwo, mkTrivial]

/-- The inclusion of the unit `(ℚ₂, φ = 1, N = 0)` as the line `ker N = ℚ₂ e₁` of `D_{1,0}`, a
morphism of `(φ, N)`-modules with `φ` bijective.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150. -/
def phiNHom : PhiNModuleCat.Hom (P1 1 one_ne_zero) P2 where
  toLinearMap := incl
  map_phi := incl_phi
  map_monodromy := incl_monodromy

/-- The inclusion of the unit `(ℚ₂, φ = 1, N = 0, Fil^0 = D, Fil^1 = 0)` as the line
`ker N = ℚ₂ e₁` of `D_{1,0}`, a morphism of filtered `(φ, N)`-modules.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150. -/
def filteredHom : FilteredPhiNModule.Hom (R1 1 one_ne_zero 0) (R2 1 0 one_ne_zero) where
  toLinearMap := incl
  map_phi := incl_phi
  map_monodromy := incl_monodromy
  map_act _ _ := rfl
  map_fil i x hx := by
    rcases le_or_gt i 0 with h | h
    · rw [fil_R2_one, if_pos h]; exact Submodule.mem_top
    · rw [fil_R1_of_lt h, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _

/-- The sub-object `ℚ₂ e₁ = ker N` of `D_{1,0}`: stable under `φ` (`φ e₁ = e₁`) and `N`
(`N e₁ = 0`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138 and §7.1.5, p. 150. -/
def lineSubobject : (R2 1 0 one_ne_zero).Subobject where
  carrier := LinearMap.ker (LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2])
  phi_mem d hd := by
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hd ⊢
    simp [rankTwo, mkTrivial, hd]
  monodromy_mem d _ := by
    simp [rankTwo, mkTrivial]
  act_mem _ d hd := hd

/-- Non-degeneracy: `lineSubobject` is a proper nonzero sub-object of `D_{1,0}`
(`e₁ ∈ W`, `e₂ ∉ W`). -/
theorem lineSubobject_ne_bot_ne_top :
    lineSubobject.carrier ≠ ⊥ ∧ lineSubobject.carrier ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ lineSubobject.carrier := by
      simp [lineSubobject]
    rw [h, Submodule.mem_bot] at hmem
    simpa using congrArg Prod.fst hmem
  · have hmem : ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ lineSubobject.carrier := h ▸ Submodule.mem_top
    simp [lineSubobject] at hmem

/-- Non-degeneracy: `D_{1,0}` has nonzero monodromy (`N e₂ = e₁`). -/
theorem rankTwo_monodromy_ne_zero : (R2 1 0 one_ne_zero).monodromy ≠ 0 := fun h => by
  have := congrArg Prod.fst (LinearMap.congr_fun h ((0 : ℚ_[2]), (1 : ℚ_[2])))
  simp [rankTwo, mkTrivial] at this

/-- Non-degeneracy: `filteredHom` is injective, in particular nonzero. -/
theorem filteredHom_injective : Function.Injective filteredHom.toLinearMap :=
  LinearMap.inl_injective

theorem filteredHom_ne_zero : filteredHom.toLinearMap ≠ 0 := fun h => by
  have := filteredHom_injective (a₁ := 1) (a₂ := 0) (by rw [h]; rfl)
  exact one_ne_zero this

/-- `D_{1,0}` as an object of `MF^{φ,N}_{ℚ₂}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150. -/
def rankTwoObj : FilteredPhiNModuleCat.{0} 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal :=
  ⟨ℚ_[2] × ℚ_[2], R2 1 0 one_ne_zero⟩

/-- `X² - 2` over `ℚ₂`. -/
abbrev sqrtTwoPoly : Polynomial ℚ_[2] := Polynomial.X ^ 2 - Polynomial.C 2

theorem irreducible_sqrtTwoPoly : Irreducible sqrtTwoPoly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_sub_C]; decide
  · intro x hx
    have hx2 : x ^ 2 = 2 := by
      simpa [Polynomial.IsRoot, sub_eq_zero] using hx
    have h := congrArg Padic.valuation hx2
    rw [Padic.valuation_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num,
      Padic.valuation_p] at h
    omega

instance : Fact (Irreducible sqrtTwoPoly) := ⟨irreducible_sqrtTwoPoly⟩

/-- The ramified quadratic extension `K' = ℚ₂(√2)`; its maximal unramified subfield is `ℚ₂`. -/
abbrev K' := AdjoinRoot sqrtTwoPoly

/-- `J = Gal(K'/ℚ₂)`. -/
abbrev J := K' ≃ₐ[ℚ_[2]] K'

/-- `J` acts trivially on `K₀' = ℚ₂`. -/
instance : MulSemiringAction J ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma hJ : ∀ (g : J) (a : ℚ_[2]), algebraMap ℚ_[2] K' (g • a) = g • algebraMap ℚ_[2] K' a :=
  fun g a => (g.commutes a).symm

/-- `D' = ℚ₂` with `φ = 1/2`, `N = 0` and `J` acting trivially: `D_pst(ℚ₂(1))`. -/
def tateModule : PhiNGModule 2 (RingHom.id ℚ_[2]) J ℚ_[2] where
  phi := (2⁻¹ : ℚ_[2]) • LinearMap.id
  phi_injective x y h := by
    simpa using h
  monodromy := 0
  monodromy_phi _ := by simp
  act _ := { toFun := fun d => d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

/-- `g ⊗ g` on `K' ⊗_{ℚ₂} D'`. -/
abbrev galAct (g : J) : K' ⊗[ℚ_[2]] ℚ_[2] →ₛₗ[MulSemiringAction.toRingHom J ℚ_[2] g]
    K' ⊗[ℚ_[2]] ℚ_[2] :=
  TensorProduct.map (PhiNGModule.galoisSemilinear K' hJ g) (tateModule.act g)

/-- The `J`-invariants of `K' ⊗_{ℚ₂} D'`, as a `ℚ₂`-subspace. -/
def invariants : Submodule ℚ_[2] (RestrictScalars ℚ_[2] K' (K' ⊗[ℚ_[2]] ℚ_[2])) where
  carrier := {x | ∀ g : J, galAct g (RestrictScalars.addEquiv ℚ_[2] K' _ x) =
    RestrictScalars.addEquiv ℚ_[2] K' _ x}
  add_mem' {x y} hx hy g := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    rw [hx g, hy g]
  zero_mem' g := by simp only [map_zero]
  smul_mem' c x hx g := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [RestrictScalars.addEquiv_map_smul, algebraMap_smul, map_smulₛₗ, hx g]
    rfl

/-- The filtered `(φ, N, Gal(ℚ₂(√2)/ℚ₂))`-module `D_pst(ℚ₂(1))`: `D' = ℚ₂`, `φ = 1/2`, `N = 0`,
trivial `J`-action, `Fil^{-1} = (K' ⊗ D')^J` and `Fil^0 = 0` (Hodge jump `-1`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.61, p. 143. -/
def tateFiltered : FilteredPhiNGModule 2 (RingHom.id ℚ_[2]) J K' hJ ℚ_[2] ℚ_[2] where
  toPhiNGModule := tateModule
  finiteDimensional := inferInstance
  fil i := if i ≤ -1 then invariants else ⊥
  fil_antitone i j hij := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  mem_invariants i x hx g := by
    change x ∈ (if i ≤ -1 then invariants else ⊥) at hx
    split_ifs at hx
    · exact hx g
    · rw [Submodule.mem_bot] at hx
      rw [hx]; exact map_zero _
  exists_mem_fil x hx := ⟨-1, by rw [if_pos le_rfl]; exact hx⟩
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le 0 (by rw [if_neg (by omega)]))

/-- Non-degeneracy: `1 ⊗ 1` is a nonzero element of `Fil^{-1}`, so the Hodge jump is at `-1`. -/
theorem tateFiltered_fil_ne_bot : tateFiltered.fil (-1) ≠ ⊥ := by
  intro hbot
  have hmem : (RestrictScalars.addEquiv ℚ_[2] K' (K' ⊗[ℚ_[2]] ℚ_[2])).symm
      ((1 : K') ⊗ₜ[ℚ_[2]] (1 : ℚ_[2])) ∈ tateFiltered.fil (-1) := by
    change _ ∈ (if (-1 : ℤ) ≤ -1 then invariants else ⊥)
    rw [if_pos le_rfl]
    intro g
    simp only [AddEquiv.apply_symm_apply, galAct, TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[ℚ_[2]] (1 : ℚ_[2])) (map_one g)
  rw [hbot, Submodule.mem_bot, AddEquiv.symm_apply_eq, map_zero] at hmem
  have := congrArg (TensorProduct.rid ℚ_[2] K') hmem
  rw [TensorProduct.rid_tmul, map_zero, one_smul] at this
  exact one_ne_zero this

end NT.Witnesses.NumberTheory.PAdicHodge.FilteredPhiNModule.Category
