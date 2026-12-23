import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order

open TensorProduct Module FilteredPhiNModule

noncomputable section

namespace FilteredPhiNModuleCategorySanity

/-- The trivial group `Gal(ℚ₂/ℚ₂)`. -/
abbrev Gal := ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]

instance : Subsingleton Gal :=
  ⟨fun g h => AlgEquiv.ext fun a => (g.commutes a).trans (h.commutes a).symm⟩

instance : TopologicalSpace Gal := ⊥

instance : DiscreteTopology Gal := ⟨rfl⟩

lemma hGal :
    ∀ (g : Gal) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun g a => by simp

/-- Filtered `(φ, N)`-modules over `ℚ₂`. -/
abbrev FM (D : Type) [AddCommGroup D] [Module ℚ_[2] D] :=
  FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal D

/-- `rankOne` over `ℚ₂`. -/
abbrev R1 (a : ℚ_[2]) (ha : a ≠ 0) (r : ℤ) : FM ℚ_[2] :=
  rankOne 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal a ha r

/-- The unit object over `ℚ₂`. -/
abbrev U : FM ℚ_[2] := unit 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal

/-- `ofEigenvalue v_2` over `ℚ₂`. -/
abbrev E (a : ℚ_[2]) (ha : a ≠ 0) : FM ℚ_[2] :=
  ofEigenvalue 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal Padic.addValuation a ha

/-- `rankTwo` over `ℚ₂`. -/
abbrev R2 (a α : ℚ_[2]) (ha : a ≠ 0) : FM (ℚ_[2] × ℚ_[2]) := rankTwo 2 a α ha

lemma fil_R1_of_le {a : ℚ_[2]} {ha : a ≠ 0} {r i : ℤ} (h : i ≤ r) : (R1 a ha r).fil i = ⊤ :=
  if_pos h

lemma fil_R1_of_lt {a : ℚ_[2]} {ha : a ≠ 0} {r i : ℤ} (h : r < i) : (R1 a ha r).fil i = ⊥ :=
  if_neg (not_le.2 h)

lemma bij_R1 (a : ℚ_[2]) (ha : a ≠ 0) (r : ℤ) : Function.Bijective (R1 a ha r).phi :=
  ⟨(R1 a ha r).phi_injective, fun y => ⟨y / a, by
    show a * (y / a) = y
    field_simp⟩⟩

lemma bij_R2 (a α : ℚ_[2]) (ha : a ≠ 0) : Function.Bijective (R2 a α ha).phi :=
  ⟨(R2 a α ha).phi_injective, fun y => ⟨(y.1 / a, y.2 / (2 * a)), by
    show (a * (y.1 / a), (2 : ℕ) * a * (y.2 / (2 * a))) = y
    ext <;> simp <;> field_simp⟩⟩

/-- The filtration with a single jump at `h`. -/
def jumpFil {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] (h i : ℤ) : Submodule ℚ_[2] V :=
  if i ≤ h then ⊤ else ⊥

lemma jumpFil_of_le {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] {h i : ℤ}
    (hi : i ≤ h) : jumpFil (V := V) h i = ⊤ := if_pos hi

lemma jumpFil_of_lt {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] {h i : ℤ}
    (hi : h < i) : jumpFil (V := V) h i = ⊥ := if_neg (not_le.2 hi)

lemma tH_jump {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] (hV : finrank ℚ_[2] V = 1) (h : ℤ) :
    tH (jumpFil (V := V) h) ⊤ = h := by
  unfold tH
  rw [finsum_eq_single _ h]
  · rw [jumpFil_of_le le_rfl, jumpFil_of_lt (lt_add_one h), top_inf_eq, top_inf_eq, finrank_top,
      finrank_bot, hV]
    simp
  · intro i hi
    rcases lt_trichotomy i h with hlt | rfl | hgt
    · rw [jumpFil_of_le hlt.le, jumpFil_of_le (by omega : i + 1 ≤ h)]; simp
    · exact absurd rfl hi
    · rw [jumpFil_of_lt hgt, jumpFil_of_lt (by omega : h < i + 1)]; simp

lemma tH_bot' {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] (F : ℤ → Submodule ℚ_[2] V) :
    tH F ⊥ = 0 := by
  have : ∀ i : ℤ, i * ((finrank ℚ_[2] ↥(⊥ ⊓ F i) : ℤ) - finrank ℚ_[2] ↥(⊥ ⊓ F (i + 1))) = 0 :=
    fun i => by rw [bot_inf_eq, bot_inf_eq, finrank_bot]; simp
  simp only [tH, this, finsum_zero]

lemma tN_smul_eq {W : Type*} [AddCommGroup W] [Module ℚ_[2] W] [Module.Finite ℚ_[2] W]
    {τ : ℚ_[2] →+* ℚ_[2]} (a : ℚ_[2]) (ha : a ≠ 0) (ψ : W →ₛₗ[τ] W) (hψ : ∀ x, ψ x = a • x) :
    tN Padic.addValuation ψ = finrank ℚ_[2] W * a.valuation := by
  have key : (Matrix.of fun i j =>
      (Module.finBasis ℚ_[2] W).repr (ψ (Module.finBasis ℚ_[2] W j)) i) =
      a • (1 : Matrix (Fin (finrank ℚ_[2] W)) (Fin (finrank ℚ_[2] W)) ℚ_[2]) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hψ]
    · simp [hψ, Finsupp.single_apply, h, Ne.symm h]
  simp only [tN, key, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [Padic.addValuation.apply (pow_ne_zero _ ha), Padic.valuation_pow, WithTop.untopD_coe]

/-- `(ℚ₂, φ = a, N = 0)` with Hodge jump `r` is weakly admissible iff `v₂(a) = r`. -/
theorem isWeaklyAdmissible_rankOne_iff (a : ℚ_[2]) (ha : a ≠ 0) (r : ℤ) :
    IsWeaklyAdmissible Padic.addValuation (R1 a ha r) ↔ a.valuation = r := by
  have hV : finrank ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = 1 :=
    (TensorProduct.lid ℚ_[2] ℚ_[2]).finrank_eq.trans (Module.finrank_self ℚ_[2])
  have hD : tH (R1 a ha r).fil ⊤ = r := tH_jump hV r
  have hN : ∀ (W : Submodule ℚ_[2] ℚ_[2]) (hW : ∀ d ∈ W, (R1 a ha r).phi d ∈ W),
      tN Padic.addValuation ((R1 a ha r).phi.restrict hW) = finrank ℚ_[2] W * a.valuation :=
    fun W hW => tN_smul_eq a ha _ (fun x => Subtype.ext rfl)
  have hN' : tN Padic.addValuation (R1 a ha r).phi = a.valuation := by
    rw [tN_smul_eq a ha (R1 a ha r).phi (fun x => rfl), Module.finrank_self]
    simp
  constructor
  · rintro ⟨-, h1, -⟩
    rw [hD, hN'] at h1
    exact h1.symm
  · intro hv
    refine ⟨fun d => isOpen_discrete _, by rw [hD, hN', hv], fun W hW _ _ => ?_⟩
    rw [hN W hW]
    rcases Ideal.eq_bot_or_top W with rfl | rfl
    · rw [Submodule.baseChange_bot, tH_bot']; simp
    · rw [Submodule.baseChange_top, hD, finrank_top, Module.finrank_self, hv]; simp

/-- Test (§7.1.4): `D_λ` is weakly admissible for every `λ ∈ ℚ₂^×`. -/
theorem isWeaklyAdmissible_ofEigenvalue (a : ℚ_[2]) (ha : a ≠ 0) :
    IsWeaklyAdmissible Padic.addValuation
      (E a ha) := by
  refine (isWeaklyAdmissible_rankOne_iff a ha _).2 ?_
  rw [Padic.addValuation.apply ha, WithTop.untopD_coe]

/-- `D_2` has `φ(1) = 2` and its Hodge jump at `v₂(2) = 1`: `Fil^1 = D_K`, `Fil^2 = 0`. -/
theorem ofEigenvalue_two :
    (E 2 two_ne_zero).phi 1 = 2 ∧
      (E 2 two_ne_zero).fil 1 = ⊤ ∧
      (E 2 two_ne_zero).fil 2 = ⊥ := by
  have hv : (Padic.addValuation (2 : ℚ_[2])).untopD 0 = 1 := by
    rw [Padic.addValuation.apply two_ne_zero, WithTop.untopD_coe]; simp
  refine ⟨mul_one _, ?_, ?_⟩
  · exact if_pos (by rw [hv])
  · exact if_neg (by rw [hv]; omega)

/-- The unit object has `Fil^0 = K`, `Fil^1 = 0`, and `φ = σ`. -/
theorem unit_fil : U.fil 0 = ⊤ ∧ U.fil 1 = ⊥ ∧
    ∀ x, U.phi x = x :=
  ⟨fil_R1_of_le (a := 1) (ha := one_ne_zero) (le_refl (0 : ℤ)),
    fil_R1_of_lt (a := 1) (ha := one_ne_zero) (show (0 : ℤ) < 1 by norm_num), fun x => one_mul x⟩

/-- The unit object is weakly admissible (`t_H = t_N = 0`). -/
theorem isWeaklyAdmissible_unit : IsWeaklyAdmissible Padic.addValuation U :=
  (isWeaklyAdmissible_rankOne_iff 1 one_ne_zero 0).2 Padic.valuation_one

/-- Hodge jumps add: `D(r) ⊗ D(s)` has `Fil^{r+s} = D_K` and `Fil^{r+s+1} = 0`. -/
theorem tensor_rankOne_fil (r s : ℤ) :
    (tensor (R1 1 one_ne_zero r) (R1 1 one_ne_zero s) (bij_R1 1 _ r) (bij_R1 1 _ s)).fil
        (r + s) = ⊤ ∧
      (tensor (R1 1 one_ne_zero r) (R1 1 one_ne_zero s) (bij_R1 1 _ r) (bij_R1 1 _ s)).fil
        (r + s + 1) = ⊥ := by
  constructor
  · have htop : ∀ w, w ∈ tensorFil (R1 1 one_ne_zero r).fil (R1 1 one_ne_zero s).fil (r + s) :=
      fun w => by
        induction w using TensorProduct.induction_on with
        | zero => exact zero_mem _
        | tmul x y =>
          exact Submodule.mem_iSup_of_mem r (Submodule.apply_mem_map₂ _
            (by rw [fil_R1_of_le le_rfl]; exact Submodule.mem_top)
            (by rw [fil_R1_of_le (by omega : r + s - r ≤ s)]; exact Submodule.mem_top))
        | add x y hx hy => exact add_mem hx hy
    exact eq_top_iff.2 fun z _ => Submodule.mem_comap.2 (htop _)
  · have h0 : tensorFil (R1 1 one_ne_zero r).fil (R1 1 one_ne_zero s).fil (r + s + 1) = ⊥ :=
      eq_bot_iff.2 (iSup_le fun a => by
        rcases le_or_gt a r with h | h
        · simp only [fil_R1_of_lt (by omega : s < r + s + 1 - a), Submodule.map₂_bot_right,
            le_refl]
        · simp only [fil_R1_of_lt h, Submodule.map₂_bot_left, le_refl])
    refine eq_bot_iff.2 fun z hz => ?_
    have := Submodule.mem_comap.1 hz
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2
      ((AlgebraTensorModule.distribBaseChange ℚ_[2] ℚ_[2] ℚ_[2] ℚ_[2]).map_eq_zero_iff.1 this)

/-- Leibniz rule: on `K₀ ⊗ D_{1,0}`, `N(1 ⊗ e₂) = 1 ⊗ N e₂ = 1 ⊗ e₁`. -/
theorem tensor_monodromy :
    (tensor U (R2 1 0 one_ne_zero) (bij_R1 1 _ 0) (bij_R2 1 0 _)).monodromy
      ((1 : ℚ_[2]) ⊗ₜ ((0 : ℚ_[2]), (1 : ℚ_[2]))) = (1 : ℚ_[2]) ⊗ₜ ((1 : ℚ_[2]), (0 : ℚ_[2])) := by
  simp [tensor, mkTrivial, unit, rankOne, rankTwo]

/-- On the dual of `(ℚ₂, φ = 2)`, `φ(η) = η ∘ φ⁻¹`, so `φ(η)(1) = η(1)/2`. -/
theorem dual_phi_rankOne (η : Module.Dual ℚ_[2] ℚ_[2]) :
    ((R1 2 two_ne_zero 0).toPhiNGModule.dual (bij_R1 2 _ 0)).phi η 1 = η 1 / 2 := by
  have h : (R1 2 two_ne_zero 0).toPhiNGModule.phiInv (bij_R1 2 _ 0) 1 = 1 / 2 :=
    (bij_R1 2 two_ne_zero 0).1 (by
      rw [show (R1 2 two_ne_zero 0).phi
        ((R1 2 two_ne_zero 0).toPhiNGModule.phiInv (bij_R1 2 _ 0) 1) = 1 from
        Function.surjInv_eq (bij_R1 2 two_ne_zero 0).2 1]
      show (1 : ℚ_[2]) = 2 * (1 / 2)
      norm_num)
  show (RingHom.id ℚ_[2]) (η ((R1 2 two_ne_zero 0).toPhiNGModule.phiInv (bij_R1 2 _ 0) 1)) = _
  rw [h, RingHom.id_apply, show (1 / 2 : ℚ_[2]) = (1 / 2 : ℚ_[2]) • (1 : ℚ_[2]) by simp,
    map_smul, smul_eq_mul]
  ring

/-- On the dual of `D_{1,0}`, `N(η) = -η ∘ N`, so `N(η)(e₂) = -η(e₁)`. -/
theorem dual_monodromy_rankTwo (η : Module.Dual ℚ_[2] (ℚ_[2] × ℚ_[2])) :
    ((R2 1 0 one_ne_zero).toPhiNGModule.dual (bij_R2 1 0 _)).monodromy η (0, 1) = -η (1, 0) :=
  rfl

/-- `(ℚ₂, φ = a, N = 0)` as an object of the category of `(φ, N)`-modules with `φ` bijective. -/
abbrev P1 (a : ℚ_[2]) (ha : a ≠ 0) : PhiNModuleCat 2 (RingHom.id ℚ_[2]) Gal :=
  ⟨ℚ_[2], (R1 a ha 0).toPhiNGModule, bij_R1 a ha 0⟩

/-- `D_{1,0}` as an object of the category of `(φ, N)`-modules with `φ` bijective. -/
abbrev P2 : PhiNModuleCat 2 (RingHom.id ℚ_[2]) Gal :=
  ⟨ℚ_[2] × ℚ_[2], (R2 1 0 one_ne_zero).toPhiNGModule, bij_R2 1 0 one_ne_zero⟩

/-- Morphisms commute with `φ`: every morphism `(ℚ₂, φ = 1) ⟶ (ℚ₂, φ = 2)` is zero. -/
theorem phiNModuleCat_hom_phi_eq_zero (f : P1 1 one_ne_zero ⟶ P1 2 two_ne_zero) :
    f.toLinearMap = 0 := by
  have h := f.map_phi 1
  change f.toLinearMap (1 * RingHom.id ℚ_[2] 1) = 2 * RingHom.id ℚ_[2] (f.toLinearMap 1) at h
  rw [RingHom.id_apply, RingHom.id_apply, one_mul] at h
  have h0 : f.toLinearMap 1 = 0 := by linear_combination -h
  exact LinearMap.ext_ring (by rw [h0, LinearMap.zero_apply])

/-- Morphisms commute with `N`: every morphism `D_{1,0} ⟶ (ℚ₂, φ = 1, N = 0)` is zero
(`φ`-compatibility kills `e₂`, and then `N e₂ = e₁` kills `e₁`). -/
theorem phiNModuleCat_hom_monodromy_eq_zero (f : P2 ⟶ P1 1 one_ne_zero) : f.toLinearMap = 0 := by
  have h2 : f.toLinearMap (0, 1) = 0 := by
    have h := f.map_phi (0, 1)
    change f.toLinearMap ((1 : ℚ_[2]) • (0 : ℚ_[2]), ((2 : ℕ) * (1 : ℚ_[2])) • (1 : ℚ_[2])) =
      1 * RingHom.id ℚ_[2] (f.toLinearMap (0, 1)) at h
    rw [smul_zero, smul_eq_mul, mul_one, mul_one, RingHom.id_apply, one_mul,
      show ((0 : ℚ_[2]), ((2 : ℕ) : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) • ((0 : ℚ_[2]), (1 : ℚ_[2])) by
        simp, map_smul, smul_eq_mul] at h
    linear_combination h
  have h1 : f.toLinearMap (1, 0) = 0 := by
    have h := f.map_monodromy (0, 1)
    change f.toLinearMap (1, 0) = 0 at h
    exact h
  refine LinearMap.ext fun x => ?_
  rw [show x = x.1 • ((1 : ℚ_[2]), (0 : ℚ_[2])) + x.2 • ((0 : ℚ_[2]), (1 : ℚ_[2])) by
    ext <;> simp, map_add, map_smul, map_smul, h1, h2]
  simp

/-- The dual of a Hodge jump `r` has its jump at `-r`: `Fil^{-r} = (D*)_K`, `Fil^{1-r} = 0`. -/
theorem dual_rankOne_fil (r : ℤ) :
    ((R1 1 one_ne_zero r).dual (bij_R1 1 _ r)).fil (-r) = ⊤ ∧
      ((R1 1 one_ne_zero r).dual (bij_R1 1 _ r)).fil (1 - r) = ⊥ := by
  constructor
  · refine eq_top_iff.2 fun z _ => Submodule.mem_comap.2 ?_
    simp only [dualFil, homFil, Submodule.mem_iInf, Submodule.mem_comap]
    intro k x hx
    rcases le_or_gt k r with h | h
    · simp [unitFil, show -r + k ≤ 0 by omega]
    · rw [fil_R1_of_lt h, Submodule.mem_bot] at hx
      simp [hx]
  · refine eq_bot_iff.2 fun z hz => ?_
    have := Submodule.mem_comap.1 hz
    simp only [dualFil, homFil, Submodule.mem_iInf, Submodule.mem_comap] at this
    have h1 : ∀ x, (TensorProduct.isBaseChange ℚ_[2] ℚ_[2] ℚ_[2]).toDualBaseChange z x = 0 :=
      fun x => by
        simpa [unitFil] using this r x (by rw [fil_R1_of_le le_rfl]; exact Submodule.mem_top)
    exact (Submodule.mem_bot _).2
      ((TensorProduct.isBaseChange ℚ_[2] ℚ_[2] ℚ_[2]).toDualBaseChange.map_eq_zero_iff.1
        (LinearMap.ext h1))

lemma fil_R2_one (α : ℚ_[2]) (k : ℤ) : (R2 1 α one_ne_zero).fil k = if k ≤ 0 then ⊤ else
    if k ≤ 1 then Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥ := by
  show (if k ≤ 0 then ⊤ else if k ≤ 2 * (1 : ℚ_[2]).valuation + 1 then
    Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥) = _
  rw [Padic.valuation_one]
  rfl

/-- Shift by one on a filtration with a middle step: for `D_{1,α}` (`Fil^0 = D`, `Fil^1` the line
`ℚ₂(e₂ + α e₁)`, `Fil^2 = 0`), `Fil^0` of the dual is the annihilator of `1 ⊗ (α, 1)` and
`Fil^1` of the dual is `0`. -/
theorem dual_rankTwo_fil (α : ℚ_[2]) :
    (∀ z, z ∈ ((R2 1 α one_ne_zero).dual (bij_R2 1 α _)).fil 0 ↔
      (TensorProduct.isBaseChange ℚ_[2] (ℚ_[2] × ℚ_[2]) ℚ_[2]).toDualBaseChange z
        ((1 : ℚ_[2]) ⊗ₜ (α, (1 : ℚ_[2]))) = 0) ∧
      ((R2 1 α one_ne_zero).dual (bij_R2 1 α _)).fil 1 = ⊥ := by
  constructor
  · intro z
    simp only [FilteredPhiNModule.dual, mkTrivial, Submodule.mem_comap, dualFil, homFil,
      Submodule.mem_iInf]
    constructor
    · intro hz
      have hv : (1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2])) ∈ (R2 1 α one_ne_zero).fil 1 := by
        rw [fil_R2_one, if_neg (by norm_num), if_pos le_rfl]
        exact Submodule.mem_span_singleton_self _
      simpa [unitFil] using hz 1 _ hv
    · intro hz k x hx
      rw [fil_R2_one] at hx
      split_ifs at hx with h0 h1
      · simp [unitFil, h0]
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        simp [hz]
      · rw [Submodule.mem_bot] at hx
        simp [hx]
  · refine eq_bot_iff.2 fun z hz => ?_
    have := Submodule.mem_comap.1 hz
    simp only [dualFil, homFil, Submodule.mem_iInf, Submodule.mem_comap] at this
    have h1 : ∀ x,
        (TensorProduct.isBaseChange ℚ_[2] (ℚ_[2] × ℚ_[2]) ℚ_[2]).toDualBaseChange z x = 0 :=
      fun x => by
        simpa [unitFil] using this 0 x (by rw [fil_R2_one, if_pos le_rfl]; exact Submodule.mem_top)
    exact (Submodule.mem_bot _).2
      ((TensorProduct.isBaseChange ℚ_[2] (ℚ_[2] × ℚ_[2]) ℚ_[2]).toDualBaseChange.map_eq_zero_iff.1
        (LinearMap.ext h1))

/-- Non-instance: the line `ℚ₂ e₂` of `D_{1,0}` is not `N`-stable (`N e₂ = e₁`), so it is not a
sub-object. -/
theorem not_subobject_e₂ :
    ¬ ∃ W : (R2 1 0 one_ne_zero).Subobject, W.carrier = ℚ_[2] ∙ ((0 : ℚ_[2]), (1 : ℚ_[2])) := by
  rintro ⟨W, hW⟩
  have h := W.monodromy_mem (0, 1) (hW ▸ Submodule.mem_span_singleton_self _)
  rw [hW] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have := congrArg Prod.fst hc
  simp [rankTwo, mkTrivial] at this

/-- The zero sub-object has the zero induced filtration. -/
theorem subobject_bot_fil (i : ℤ) :
    (⟨⊥, by simp, by simp, by simp⟩ : (R1 1 one_ne_zero 0).Subobject).fil i = ⊥ := by
  simp [Subobject.fil]

/-- The sub-object `D` itself carries the filtration of `D`. -/
theorem subobject_top_fil (i : ℤ) :
    (⟨⊤, by simp, by simp, by simp⟩ : (R1 1 one_ne_zero 0).Subobject).fil i =
      (R1 1 one_ne_zero 0).fil i := by
  simp [Subobject.fil]

/-- Morphisms respect filtrations: every morphism from jump `1` to jump `0` (same `φ`) is zero. -/
theorem hom_jump_eq_zero (f : Hom (R1 1 one_ne_zero 1) (R1 1 one_ne_zero 0)) :
    f.toLinearMap = 0 := by
  have h := f.map_fil 1 ((1 : ℚ_[2]) ⊗ₜ (1 : ℚ_[2]))
    (by rw [fil_R1_of_le le_rfl]; exact Submodule.mem_top)
  rw [fil_R1_of_lt (by norm_num : (0 : ℤ) < 1), Submodule.mem_bot,
    LinearMap.baseChange_tmul] at h
  have h' : f.toLinearMap 1 = 0 := by simpa using congrArg (TensorProduct.lid ℚ_[2] ℚ_[2]) h
  exact LinearMap.ext_ring (by simpa using h')

/-- Non-instance: `(ℚ₂, φ = 2)` with Hodge jump `0` is not in `MF^{ad}`. -/
theorem not_weaklyAdmissible_rankOne :
    ¬ FilteredPhiNModuleCat.weaklyAdmissible 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal
      Padic.addValuation ⟨ℚ_[2], R1 2 two_ne_zero 0⟩ := fun h => by
  have := (isWeaklyAdmissible_rankOne_iff 2 two_ne_zero 0).1 h
  simp at this

/-- The unit object lies in `MF^{ad}`. -/
theorem weaklyAdmissible_unit :
    FilteredPhiNModuleCat.weaklyAdmissible 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal
      Padic.addValuation ⟨ℚ_[2], U⟩ :=
  isWeaklyAdmissible_unit

/-- `φ e₂ = p λ₁ e₂`, `N e₂ = e₁`, `N e₁ = 0` (so `N ≠ 0`). -/
theorem rankTwo_phi_monodromy (a α : ℚ_[2]) (ha : a ≠ 0) :
    (R2 a α ha).phi (0, 1) = (0, 2 * a) ∧ (R2 a α ha).monodromy (0, 1) = (1, 0) ∧
      (R2 a α ha).monodromy (1, 0) = 0 := by
  refine ⟨?_, rfl, rfl⟩
  ext <;> simp [rankTwo, mkTrivial]

/-- For `λ₁ = 1`: `e₂ + α e₁ ∈ Fil^1`, `Fil^0 = D`, `Fil^2 = 0` (the jump is at `2v(λ₁) + 1`). -/
theorem rankTwo_fil (α : ℚ_[2]) :
    (1 : ℚ_[2]) ⊗ₜ (α, (1 : ℚ_[2])) ∈ (R2 1 α one_ne_zero).fil 1 ∧
      (R2 1 α one_ne_zero).fil 0 = ⊤ ∧ (R2 1 α one_ne_zero).fil 2 = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · show _ ∈ (if (1 : ℤ) ≤ 0 then ⊤ else if (1 : ℤ) ≤ 2 * (1 : ℚ_[2]).valuation + 1 then
      Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥)
    rw [if_neg (by norm_num), Padic.valuation_one, if_pos (by norm_num)]
    exact Submodule.mem_span_singleton_self _
  · show (if (0 : ℤ) ≤ 0 then ⊤ else if (0 : ℤ) ≤ 2 * (1 : ℚ_[2]).valuation + 1 then
      Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥) = ⊤
    exact if_pos le_rfl
  · show (if (2 : ℤ) ≤ 0 then ⊤ else if (2 : ℤ) ≤ 2 * (1 : ℚ_[2]).valuation + 1 then
      Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥) = ⊥
    rw [if_neg (by norm_num), Padic.valuation_one, if_neg (by norm_num)]

lemma fil_R2 (a α : ℚ_[2]) (ha : a ≠ 0) (k : ℤ) : (R2 a α ha).fil k = if k ≤ 0 then ⊤ else
    if k ≤ 2 * a.valuation + 1 then
      Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (α, (1 : ℚ_[2]))} else ⊥ :=
  rfl

/-- For `λ₁ = 2` (`v₂(λ₁) = 1`): `e₂ + α e₁ ∈ Fil^3`, `Fil^1 = Fil^3` (the line persists across
`1 ≤ i ≤ 2v(λ₁) + 1 = 3`), and `Fil^4 = 0`. -/
theorem rankTwo_two_fil (α : ℚ_[2]) :
    (1 : ℚ_[2]) ⊗ₜ (α, (1 : ℚ_[2])) ∈ (R2 2 α two_ne_zero).fil 3 ∧
      (R2 2 α two_ne_zero).fil 1 = (R2 2 α two_ne_zero).fil 3 ∧
      (R2 2 α two_ne_zero).fil 4 = ⊥ := by
  have hv : (2 : ℚ_[2]).valuation = 1 := by
    exact_mod_cast Padic.valuation_p (p := 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [fil_R2, if_neg (by norm_num), hv, if_pos (by norm_num)]
    exact Submodule.mem_span_singleton_self _
  · rw [fil_R2, fil_R2, hv]
    norm_num
  · rw [fil_R2, if_neg (by norm_num), hv, if_neg (by norm_num)]

/-- Degenerate case `λ₁ = 1/2` (`v₂(λ₁) = -1`): the middle range is empty, so `Fil^0 = D` and
`Fil^1 = 0`. -/
theorem rankTwo_half_fil (α : ℚ_[2]) :
    (R2 (1 / 2) α (by norm_num)).fil 0 = ⊤ ∧ (R2 (1 / 2) α (by norm_num)).fil 1 = ⊥ := by
  have hv : (1 / 2 : ℚ_[2]).valuation = -1 := by
    rw [one_div, Padic.valuation_inv, neg_inj]
    exact_mod_cast Padic.valuation_p (p := 2)
  refine ⟨?_, ?_⟩
  · rw [fil_R2, if_pos le_rfl]
  · rw [fil_R2, if_neg (by norm_num), hv, if_neg (by norm_num)]

/-- The group `C₂ = S₂`, acting trivially on `ℚ₂`. -/
abbrev C₂ := Equiv.Perm (Fin 2)

instance : MulSemiringAction C₂ ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma hC₂ :
    ∀ (g : C₂) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun _ _ => rfl

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, with `g ∈ C₂` acting by its sign. -/
def signModule : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * (a * d) =
          a * (((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d)
        ring }
  act_one d := by simp
  act_mul g h d := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul, Int.cast_mul]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

/-- Non-instance: the sign character has no nonzero invariants, so every filtration of the
invariants of `K' ⊗ D'` is zero. -/
theorem filteredPhiNGModule_sign_fil (F : FilteredPhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂
    ℚ_[2] ℚ_[2]) (hF : F.toPhiNGModule = signModule) (i : ℤ) : F.fil i = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h := F.mem_invariants i x hx (Equiv.swap 0 1)
  rw [hF] at h
  have hneg : ∀ y : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2], TensorProduct.map
      (PhiNGModule.galoisSemilinear ℚ_[2] hC₂ (Equiv.swap 0 1)) (signModule.act (Equiv.swap 0 1))
      y = -y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      simp [signModule, PhiNGModule.galoisSemilinear, TensorProduct.tmul_neg]
      rfl
    | add y y' hy hy' => rw [map_add, hy, hy', neg_add]
  have h' : -(x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = x := (hneg x).symm.trans h
  have h2 : (2 : ℚ_[2]) • (x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel _
  exact (Submodule.mem_bot _).2 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, with `C₂` acting trivially. -/
def trivModule : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act _ := { toFun := fun d => d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

lemma trivModule_map (g : C₂) (x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) :
    TensorProduct.map (PhiNGModule.galoisSemilinear ℚ_[2] hC₂ g) (trivModule.act g) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a d => rw [TensorProduct.map_tmul]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- The trivial-action filtered `(φ, N, C₂)`-module on `ℚ₂` with a single Hodge jump at `h`. -/
def trivFiltered (h : ℤ) :
    FilteredPhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂ ℚ_[2] ℚ_[2] where
  toPhiNGModule := trivModule
  finiteDimensional := inferInstance
  fil i := if i ≤ h then ⊤ else ⊥
  fil_antitone i j hij := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  mem_invariants _ x _ g := trivModule_map g x
  exists_mem_fil _ _ := ⟨h, by rw [if_pos le_rfl]; exact Submodule.mem_top⟩
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le (h + 1) (by rw [if_neg (by omega)]))

/-- Positive inhabitant: `C₂` acting trivially on `D' = ℚ₂` carries a filtered
`(φ, N, C₂)`-module structure with one Hodge jump at `h`: `Fil^h ≠ 0` and `Fil^{h+1} = 0`. -/
theorem filteredPhiNGModule_trivial_jump (h : ℤ) :
    ∃ F : FilteredPhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂ ℚ_[2] ℚ_[2],
      F.toPhiNGModule = trivModule ∧ F.fil h ≠ ⊥ ∧ F.fil (h + 1) = ⊥ := by
  refine ⟨trivFiltered h, rfl, fun hbot => ?_, if_neg (by omega)⟩
  have hmem : (RestrictScalars.addEquiv ℚ_[2] ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2])).symm
      ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2])) ∈ (trivFiltered h).fil h := by
    show _ ∈ if h ≤ h then _ else _
    rw [if_pos le_rfl]; exact Submodule.mem_top
  rw [hbot, Submodule.mem_bot, AddEquiv.symm_apply_eq, map_zero] at hmem
  have := congrArg (TensorProduct.lid ℚ_[2] ℚ_[2]) hmem
  rw [TensorProduct.lid_tmul, map_zero, one_smul] at this
  exact one_ne_zero this

/-- The inclusion `d ↦ d e₁` of `ℚ₂` into `ℚ₂ × ℚ₂`. -/
abbrev inclE₁ : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2] := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]

lemma inclE₁_phi (d : ℚ_[2]) :
    inclE₁ ((R1 1 one_ne_zero 0).phi d) = (R2 1 0 one_ne_zero).phi (inclE₁ d) := by
  ext <;> simp [rankOne, rankTwo, mkTrivial]

lemma inclE₁_monodromy (d : ℚ_[2]) :
    inclE₁ ((R1 1 one_ne_zero 0).monodromy d) = (R2 1 0 one_ne_zero).monodromy (inclE₁ d) := by
  ext <;> simp [rankOne, rankTwo, mkTrivial]

/-- The inclusion of the unit `(ℚ₂, φ = 1, N = 0)` as the line `ker N = ℚ₂ e₁` of `D_{1,0}`, a
morphism of `(φ, N)`-modules with `φ` bijective.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150.
Catalogue: nt-con-dual-n-module. -/
def phiNHom_prepWitness : PhiNModuleCat.Hom (P1 1 one_ne_zero) P2 where
  toLinearMap := inclE₁
  map_phi := inclE₁_phi
  map_monodromy := inclE₁_monodromy

/-- The inclusion of the unit `(ℚ₂, φ = 1, N = 0, Fil^0 = D, Fil^1 = 0)` as the line
`ker N = ℚ₂ e₁` of `D_{1,0}`, a morphism of filtered `(φ, N)`-modules between two different
objects (rank one into rank two), injective and nonzero.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
def filteredHom_prepWitness :
    FilteredPhiNModule.Hom (R1 1 one_ne_zero 0) (R2 1 0 one_ne_zero) where
  toLinearMap := inclE₁
  map_phi := inclE₁_phi
  map_monodromy := inclE₁_monodromy
  map_act _ _ := rfl
  map_fil i x hx := by
    rcases le_or_gt i 0 with h | h
    · rw [fil_R2_one, if_pos h]; exact Submodule.mem_top
    · rw [fil_R1_of_lt h, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _

/-- Non-degeneracy: `filteredHom_prepWitness` is injective. -/
theorem filteredHom_prepWitness_injective :
    Function.Injective filteredHom_prepWitness.toLinearMap :=
  LinearMap.inl_injective

/-- Non-degeneracy: `filteredHom_prepWitness` is nonzero. -/
theorem filteredHom_prepWitness_ne_zero : filteredHom_prepWitness.toLinearMap ≠ 0 := fun h => by
  have := filteredHom_prepWitness_injective (a₁ := 1) (a₂ := 0) (by rw [h]; rfl)
  exact one_ne_zero this

/-- The sub-object `ℚ₂ e₁ = ker N` of `D_{1,0}`: stable under `φ` (`φ e₁ = e₁`) and `N`
(`N e₁ = 0`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138 and §7.1.5, p. 150.
Catalogue: nt-def-sub-object-of-a-filtered-n-module. -/
def lineSubobject_prepWitness : (R2 1 0 one_ne_zero).Subobject where
  carrier := LinearMap.ker (LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2])
  phi_mem d hd := by
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hd ⊢
    simp [rankTwo, mkTrivial, hd]
  monodromy_mem d _ := by
    simp [rankTwo, mkTrivial]
  act_mem _ d hd := hd

/-- Non-degeneracy: `lineSubobject_prepWitness` is a proper nonzero sub-object of `D_{1,0}`
(`e₁ ∈ W`, `e₂ ∉ W`). -/
theorem lineSubobject_prepWitness_ne_bot_ne_top :
    lineSubobject_prepWitness.carrier ≠ ⊥ ∧ lineSubobject_prepWitness.carrier ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ lineSubobject_prepWitness.carrier := by
      simp [lineSubobject_prepWitness]
    rw [h, Submodule.mem_bot] at hmem
    simpa using congrArg Prod.fst hmem
  · have hmem : ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ lineSubobject_prepWitness.carrier :=
      h ▸ Submodule.mem_top
    simp [lineSubobject_prepWitness] at hmem

/-- `D_{1,0}` as an object of `MF^{φ,N}_{ℚ₂}`: rank two, with nonzero monodromy `N e₂ = e₁`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
def obj_prepWitness : FilteredPhiNModuleCat.{0} 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal :=
  ⟨ℚ_[2] × ℚ_[2], R2 1 0 one_ne_zero⟩

/-- Non-degeneracy: the object `obj_prepWitness` has nonzero monodromy. -/
theorem obj_prepWitness_monodromy_ne_zero :
    obj_prepWitness.str.monodromy ≠ 0 := fun h => by
  have h' : (R2 1 0 one_ne_zero).monodromy ((0 : ℚ_[2]), (1 : ℚ_[2])) = 0 :=
    LinearMap.congr_fun h ((0 : ℚ_[2]), (1 : ℚ_[2]))
  rw [(rankTwo_phi_monodromy 1 0 one_ne_zero).2.1] at h'
  exact one_ne_zero (congrArg Prod.fst h')

end FilteredPhiNModuleCategorySanity
