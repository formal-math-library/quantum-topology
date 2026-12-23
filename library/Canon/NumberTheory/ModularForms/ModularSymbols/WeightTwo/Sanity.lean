import Canon.NumberTheory.ModularForms.ModularSymbols.WeightTwo
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Algebra.Homology.SingleHomology

open Matrix CongruenceSubgroup ModularCurve OnePoint ExtendedUpperHalfPlane CategoryTheory
  CategoryTheory.Limits AlgebraicTopology
open scoped MatrixGroups TensorProduct UpperHalfPlane Simplicial

noncomputable section

namespace ModularSymbols.Sanity

/-- `S • 0 = ∞`, `S • ∞ = 0`, `T • ∞ = ∞`, `T • 0 = 1` on `ℙ¹(ℚ)`. -/
theorem cusp_S_T_smul :
    ModularGroup.S • ((0 : ℚ) : OnePoint ℚ) = ∞ ∧
      ModularGroup.S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
      ModularGroup.T • (∞ : OnePoint ℚ) = ∞ ∧
      ModularGroup.T • ((0 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
  simp only [show ∀ (γ : SL(2, ℤ)) (c : OnePoint ℚ), γ • c = SpecialLinearGroup.mapGL ℚ γ • c
    from fun _ _ => rfl, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]
  simp [SpecialLinearGroup.mapGL, ModularGroup.coe_S, ModularGroup.coe_T]

/-- `Γ₀(1) = SL(2, ℤ)` has a single cusp (`SL(2, ℤ)` is transitive on `ℙ¹(ℚ)`). -/
abbrev cuspsGamma0OneUnique : Unique (ModularGroup.Cusps (Gamma0 1)) where
  default := Quotient.mk _ ∞
  uniq x := Quotient.inductionOn x fun α => by
    obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℤ α
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨g, Gamma0_mem.2 (Subsingleton.elim _ _)⟩, hg⟩))

/-- The cusps `0` and `∞` of `Γ₀(2)` are distinct (no `γ ∈ Γ₀(2)` has `a = 0`). -/
theorem cusp_zero_ne_infty_two :
    (Quotient.mk _ ((0 : ℚ) : OnePoint ℚ) : ModularGroup.Cusps (Gamma0 2)) ≠ Quotient.mk _ ∞ := by
  intro h
  obtain ⟨⟨γ, hγ⟩, hγ0⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have h0 : SpecialLinearGroup.mapGL ℚ γ • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := hγ0
  rw [smul_infty_eq_ite] at h0
  split_ifs at h0 with hc
  · exact infty_ne_coe _ h0
  · have hc' : γ 1 0 ≠ 0 := by simpa using hc
    have h0' := coe_injective h0
    simp only [div_eq_zero_iff] at h0'
    have ha : γ 0 0 = 0 := by
      rcases h0' with h0' | h0'
      · simpa using h0'
      · exact absurd (by simpa using h0') hc'
    have hdet := γ.det_coe
    rw [det_fin_two, ha, zero_mul, zero_sub] at hdet
    have h2 := Gamma0_mem.1 hγ
    have h3 := congrArg (Int.cast : ℤ → ZMod 2) hdet
    push_cast at h3
    rw [h2] at h3
    simp at h3

/-- Characterisation: the 3-term relation `{α, β} + {β, γ} + {γ, α} = 0` holds in `M₂`. -/
theorem symbol_three_term (α β γ : OnePoint ℚ) :
    symbol α β + symbol β γ + symbol γ α = 0 := by
  have hg : Finsupp.single (α, β) (1 : ℤ) + Finsupp.single (β, γ) 1 + Finsupp.single (γ, α) 1 ∈
      threeTermRelations := Submodule.subset_span ⟨(α, β, γ), rfl⟩
  simp only [symbol, ← Submodule.Quotient.mk_add]
  rw [(Submodule.Quotient.mk_eq_zero _).2 hg, Submodule.Quotient.mk_zero]

/-- `{α, α} = 0` in `M₂` (`3 {α, α}` is a relation and `M₂` is taken modulo torsion). -/
theorem symbol_self (α : OnePoint ℚ) : symbol α α = 0 := by
  have hrel : (3 : ℤ) • Finsupp.single (α, α) (1 : ℤ) ∈ threeTermRelations := by
    have h : Finsupp.single (α, α) (1 : ℤ) + Finsupp.single (α, α) 1 + Finsupp.single (α, α) 1 ∈
        threeTermRelations := Submodule.subset_span ⟨(α, α, α), rfl⟩
    convert h using 1
    rw [← Finsupp.single_add, ← Finsupp.single_add, Finsupp.smul_single]
    norm_num
  rw [symbol, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  exact ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩,
    (Submodule.Quotient.mk_smul _ (3 : ℤ) _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hrel)⟩

/-- Characterisation: `{β, α} = -{α, β}` in `M₂`. -/
theorem symbol_swap (α β : OnePoint ℚ) : symbol β α = -symbol α β := by
  have h := symbol_three_term α β α
  rw [symbol_self, add_zero] at h
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h)

/-- Characterisation: `{α, β} + {β, γ} = {α, γ}` in `M₂` (paths concatenate). -/
theorem symbol_add_symbol (α β γ : OnePoint ℚ) : symbol α β + symbol β γ = symbol α γ := by
  have h := symbol_three_term α β γ
  rw [symbol_swap α γ] at h
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)

/-- Characterisation: `g {α, β} = {g α, g β}`. -/
theorem glRep_symbol (g : GL (Fin 2) ℚ) (α β : OnePoint ℚ) :
    glRep g (symbol α β) = symbol (g • α) (g • β) := by
  change (Submodule.Quotient.mk (Submodule.Quotient.mk
    (Finsupp.mapDomain (g • ·) (Finsupp.single (α, β) (1 : ℤ)))) : ModularSymbols) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- `S = (0 -1; 1 0)` swaps `0` and `∞`, so `S {0, ∞} = {∞, 0} = -{0, ∞}`. -/
theorem glRep_S_symbol :
    glRep (SpecialLinearGroup.mapGL ℚ ModularGroup.S) (symbol ((0 : ℚ) : OnePoint ℚ) ∞) =
      -symbol ((0 : ℚ) : OnePoint ℚ) ∞ := by
  rw [glRep_symbol,
    show SpecialLinearGroup.mapGL ℚ ModularGroup.S • ((0 : ℚ) : OnePoint ℚ) = ∞ from
      cusp_S_T_smul.1,
    show SpecialLinearGroup.mapGL ℚ ModularGroup.S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) from
      cusp_S_T_smul.2.1]
  exact symbol_swap _ _

/-- Characterisation: `{γ α, γ β} = {α, β}` in `M₂(Γ₀(N))` for `γ ∈ Γ₀(N)`. -/
theorem mk_symbol_smul (N : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) (α β : OnePoint ℚ) :
    Gamma0ModularSymbols.mk N (symbol (γ • α) (γ • β)) =
      Gamma0ModularSymbols.mk N (symbol α β) := by
  have h1 := Representation.Coinvariants.mk_self_apply (gamma0Rep N) ⟨γ, hγ⟩ (symbol α β)
  have h2 : gamma0Rep N ⟨γ, hγ⟩ (symbol α β) = symbol (γ • α) (γ • β) :=
    glRep_symbol (SpecialLinearGroup.mapGL ℚ γ) α β
  rw [h2] at h1
  exact congrArg (Submodule.torsion ℤ (gamma0Rep N).Coinvariants).mkQ h1

/-- Test (Stein, §3.2): `{0, 1} = 0` in `M₂(Γ₀(N))` for every `N`, as `T ∈ Γ₀(N)` gives
`{∞, 1} = {∞, 0}`. -/
theorem mk_symbol_zero_one (N : ℕ) :
    Gamma0ModularSymbols.mk N (symbol ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ)) = 0 := by
  have hT : ModularGroup.T ∈ Gamma0 N := Gamma0_mem.2 (by simp [ModularGroup.coe_T])
  have h := mk_symbol_smul N ModularGroup.T hT ∞ ((0 : ℚ) : OnePoint ℚ)
  rw [cusp_S_T_smul.2.2.1, cusp_S_T_smul.2.2.2] at h
  rw [← symbol_add_symbol _ ∞ _, map_add, h, ← map_add, symbol_add_symbol, symbol_self, map_zero]

/-- Degenerate (level 1): `{0, ∞} = 0` in `M₂(Γ₀(1))`: `S {0, ∞} = -{0, ∞}`, so `2 {0, ∞} = 0`,
and `M₂(Γ₀(1))` is taken modulo torsion. -/
theorem mk_symbol_zero_infty_one :
    Gamma0ModularSymbols.mk 1 (symbol ((0 : ℚ) : OnePoint ℚ) ∞) = 0 := by
  have hS : ModularGroup.S ∈ Gamma0 1 := Gamma0_mem.2 (Subsingleton.elim _ _)
  have h := mk_symbol_smul 1 ModularGroup.S hS ((0 : ℚ) : OnePoint ℚ) ∞
  rw [cusp_S_T_smul.1, cusp_S_T_smul.2.1, symbol_swap, map_neg] at h
  exact (smul_eq_zero_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).1
    ((two_smul ℤ _).trans (add_eq_zero_iff_eq_neg.2 h.symm))

/-- Degenerate (level 1): `B₂(Γ₀(1)) ≅ ℤ`, there being one cusp. -/
theorem boundarySymbols_one : Nonempty (Gamma0BoundarySymbols 1 ≃ₗ[ℤ] ℤ) := by
  have := cuspsGamma0OneUnique
  exact ⟨Finsupp.uniqueLinearEquiv ℤ ℤ (Quotient.mk _ ∞)⟩

/-- Characterisation: the basis elements `{0}` and `{∞}` of `B₂(Γ₀(2))` are distinct. -/
theorem boundarySymbols_single_ne_two :
    (Finsupp.single (Quotient.mk _ ((0 : ℚ) : OnePoint ℚ)) 1 : Gamma0BoundarySymbols 2) ≠
      Finsupp.single (Quotient.mk _ ∞) 1 := fun h =>
  cusp_zero_ne_infty_two ((Finsupp.single_left_inj one_ne_zero).1 h)

/-- Characterisation: `δ {α, β} = {β} - {α}`. -/
theorem boundary_mk_symbol (N : ℕ) (α β : OnePoint ℚ) :
    Gamma0ModularSymbols.boundary N (Gamma0ModularSymbols.mk N (symbol α β)) =
      Finsupp.single (Quotient.mk _ β) 1 - Finsupp.single (Quotient.mk _ α) 1 := by
  change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
      (Finsupp.single (Quotient.mk _ p.2) 1 - Finsupp.single (Quotient.mk _ p.1) 1 :
        Gamma0BoundarySymbols N)) (Finsupp.single (α, β) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Degenerate (level 1): `δ = 0` on the symbols of `M₂(Γ₀(1))`, there being one cusp. -/
theorem boundary_mk_symbol_one (α β : OnePoint ℚ) :
    Gamma0ModularSymbols.boundary 1 (Gamma0ModularSymbols.mk 1 (symbol α β)) = 0 := by
  have := cuspsGamma0OneUnique
  rw [boundary_mk_symbol, Subsingleton.elim (Quotient.mk _ β : ModularGroup.Cusps (Gamma0 1))
    (Quotient.mk _ α), sub_self]

/-- Non-instance: `{0, ∞} ≠ 0` in `M₂(Γ₀(2))` (its boundary `{∞} - {0}` is not zero); a fortiori
`{0, ∞} ≠ 0` in `M₂`. -/
theorem mk_symbol_zero_infty_ne_zero_two :
    Gamma0ModularSymbols.mk 2 (symbol ((0 : ℚ) : OnePoint ℚ) ∞) ≠ 0 ∧
      symbol ((0 : ℚ) : OnePoint ℚ) ∞ ≠ 0 := by
  have h2 : Gamma0ModularSymbols.mk 2 (symbol ((0 : ℚ) : OnePoint ℚ) ∞) ≠ 0 := by
    intro h
    have := congrArg (Gamma0ModularSymbols.boundary 2) h
    rw [boundary_mk_symbol, map_zero, sub_eq_zero] at this
    exact boundarySymbols_single_ne_two this.symm
  exact ⟨h2, fun h => h2 (by rw [h, map_zero])⟩

/-- For `S = (0 -1; 1 0)`, `δ [S] = {a/c} - {b/d} = {0} - {∞}`. -/
theorem boundary_maninGenerator_S (N : ℕ) :
    Gamma0ModularSymbols.boundary N (Gamma0ModularSymbols.maninGenerator N ModularGroup.S) =
      Finsupp.single (Quotient.mk _ ((0 : ℚ) : OnePoint ℚ)) 1 -
        Finsupp.single (Quotient.mk _ ∞) 1 := by
  rw [Gamma0ModularSymbols.maninGenerator, cusp_S_T_smul.1, cusp_S_T_smul.2.1, boundary_mk_symbol]

/-- For `T = (1 1; 0 1)`, `δ [T] = {a/c} - {b/d} = {∞} - {1}`. -/
theorem boundary_maninGenerator_T (N : ℕ) :
    Gamma0ModularSymbols.boundary N (Gamma0ModularSymbols.maninGenerator N ModularGroup.T) =
      Finsupp.single (Quotient.mk _ ∞) 1 -
        Finsupp.single (Quotient.mk _ ((1 : ℚ) : OnePoint ℚ)) 1 := by
  rw [Gamma0ModularSymbols.maninGenerator, cusp_S_T_smul.2.2.1, cusp_S_T_smul.2.2.2,
    boundary_mk_symbol]

/-- Characterisation: `{α, γ α}` is cuspidal for `γ ∈ Γ₀(N)` (its path closes up on `X₀(N)`). -/
theorem mk_symbol_smul_mem_cuspidal (N : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) (α : OnePoint ℚ) :
    Gamma0ModularSymbols.mk N (symbol α (γ • α)) ∈ Gamma0ModularSymbols.cuspidal N := by
  rw [Gamma0ModularSymbols.cuspidal, LinearMap.mem_ker, boundary_mk_symbol, sub_eq_zero]
  exact congrArg (fun c : ModularGroup.Cusps (Gamma0 N) => Finsupp.single c (1 : ℤ))
    (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨γ, hγ⟩, rfl⟩)))

/-- Non-instance: `{0, ∞}` is not cuspidal for `Γ₀(2)` (`{∞} - {0} ≠ 0`). -/
theorem mk_symbol_zero_infty_not_mem_cuspidal_two :
    Gamma0ModularSymbols.mk 2 (symbol ((0 : ℚ) : OnePoint ℚ) ∞) ∉
      Gamma0ModularSymbols.cuspidal 2 := by
  rw [Gamma0ModularSymbols.cuspidal, LinearMap.mem_ker, boundary_mk_symbol, sub_eq_zero]
  exact fun h => boundarySymbols_single_ne_two h.symm

/-- Characterisation: `M₂(Γ₀(N); ℚ)` is a `ℚ`-vector space: every element is divisible by 2. -/
theorem overRat_exists_add_self (N : ℕ) (x : Gamma0ModularSymbols.OverRat N) :
    ∃ y, y + y = x :=
  ⟨(2⁻¹ : ℚ) • x, by rw [← add_smul, show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num, one_smul]⟩

/-- Characterisation: `S₂(Γ₀(N); ℚ)` is a `ℚ`-vector space: every element is divisible by 2. -/
theorem cuspidalOverRat_exists_add_self (N : ℕ) (x : Gamma0ModularSymbols.CuspidalOverRat N) :
    ∃ y, y + y = x :=
  ⟨(2⁻¹ : ℚ) • x, by rw [← add_smul, show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num, one_smul]⟩

/-- Agreement: `M₂(Γ₀(N), ℤ) ≅ M₂(Γ₀(N))`. -/
theorem overRing_int_equiv (N : ℕ) :
    Nonempty (Gamma0ModularSymbols.OverRing N ℤ ≃ₗ[ℤ] Gamma0ModularSymbols N) :=
  ⟨TensorProduct.lid ℤ _⟩

/-- Degenerate: over the zero ring, `M₂(Γ₀(N), R)` and `S₂(Γ₀(N), R)` are zero. -/
theorem overRing_subsingleton (N : ℕ) (R : Type*) [CommRing R] [Subsingleton R] :
    Subsingleton (Gamma0ModularSymbols.OverRing N R) ∧
      Subsingleton (Gamma0ModularSymbols.CuspidalOverRing N R) :=
  ⟨Module.subsingleton R _, Module.subsingleton R _⟩

/-- The width-algorithm matrix of `α` sends `∞` to `α`. -/
theorem cuspMatrix_smul_infty (α : OnePoint ℚ) :
    ModularGroup.cuspMatrix α • (∞ : OnePoint ℚ) = α := by
  cases α with
  | infty => exact one_smul _ _
  | coe q =>
    change SpecialLinearGroup.mapGL ℚ (ModularGroup.cuspMatrix q) • (∞ : OnePoint ℚ) = q
    have hden : (q.den : ℚ) ≠ 0 := by positivity
    rw [smul_infty_eq_ite]
    change (if ((q.den : ℤ) : ℚ) = 0 then ∞ else
      ((((q.num : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) : ℚ) : OnePoint ℚ)) = q
    rw [Int.cast_natCast, if_neg hden, Rat.num_div_den]

/-- Every cusp is `Γ₀(2)`-equivalent to `∞` or to `0`. -/
theorem cusp_two_cases (α : OnePoint ℚ) : ∃ g : Gamma0 2,
    (g : SL(2, ℤ)) • (∞ : OnePoint ℚ) = α ∨ (g : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = α := by
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hS : ModularGroup.S • ((0 : ℚ) : OnePoint ℚ) = ∞ :=
    cusp_S_T_smul.1
  have hT : ModularGroup.T • (∞ : OnePoint ℚ) = ∞ := cusp_S_T_smul.2.2.1
  obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℤ α
  by_cases hc : ((g 1 0 : ℤ) : ZMod 2) = 0
  · exact ⟨⟨g, Gamma0_mem.2 hc⟩, Or.inl hg⟩
  by_cases hd : ((g 1 1 : ℤ) : ZMod 2) = 0
  · refine ⟨⟨g * ModularGroup.S, Gamma0_mem.2 ?_⟩, Or.inr ?_⟩
    · simpa [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two] using hd
    · change (g * ModularGroup.S) • ((0 : ℚ) : OnePoint ℚ) = α
      rw [mul_smul, hS]; exact hg
  · refine ⟨⟨g * ModularGroup.T * ModularGroup.S, Gamma0_mem.2 ?_⟩, Or.inr ?_⟩
    · have e : (((g * ModularGroup.T * ModularGroup.S : SL(2, ℤ)) 1 0 : ℤ) : ZMod 2) =
          ((g 1 0 : ℤ) : ZMod 2) + ((g 1 1 : ℤ) : ZMod 2) := by
        simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e, h01 _ hc, h01 _ hd]; decide
    · change (g * ModularGroup.T * ModularGroup.S) • ((0 : ℚ) : OnePoint ℚ) = α
      rw [mul_smul, mul_smul, hS, hT]; exact hg

/-- A point of `ℍ` and a cusp are distinct in `X₀(N)`. -/
theorem mk_ofUpperHalfPlane_ne_mk_cusp {N : ℕ} (w : ℍ) (γ : OnePoint ℚ) :
    (Quotient.mk _ (ofUpperHalfPlane w) : X0 N) ≠ Quotient.mk _ (cusp γ) := by
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  exact Sum.inr_ne_inl hg

/-- A cusp is a closed point of `X₀(N)`. -/
theorem isOpen_ne_mk_cusp (N : ℕ) (γ : OnePoint ℚ) :
    IsOpen {x | x ≠ (Quotient.mk _ (cusp γ) : X0 N)} := by
  rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
  rintro (w | δ) hz
  · refine ⟨Sum.inl '' Set.univ, ?_, TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inl ⟨_, isOpen_univ, rfl⟩), ⟨w, trivial, rfl⟩⟩
    rintro _ ⟨w', -, rfl⟩
    exact mk_ofUpperHalfPlane_ne_mk_cusp w' γ
  · refine ⟨insert (Sum.inr δ) (Sum.inl '' UpperHalfPlane.horoball δ 1), ?_,
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨δ, 1, one_pos, rfl⟩),
      Set.mem_insert _ _⟩
    rintro _ (rfl | ⟨w', -, rfl⟩)
    · exact hz
    · exact mk_ofUpperHalfPlane_ne_mk_cusp w' γ

/-- The cusps `0` and `∞` are distinct points of `X₀(2)`. -/
theorem mk_cusp_zero_ne_infty_two :
    (Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ)) : X0 2) ≠ Quotient.mk _ (cusp ∞) := by
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  exact cusp_zero_ne_infty_two (Quotient.sound
    (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, Sum.inr_injective hg⟩)))

/-- `X₀(2)` has the two cusps `0` and `∞`. -/
theorem mem_cusps_two {x : X0 2} (hx : x ∈ cusps 2) :
    x = Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ)) ∨ x = Quotient.mk _ (cusp ∞) := by
  obtain ⟨α, rfl⟩ := hx
  obtain ⟨g, hg | hg⟩ := cusp_two_cases α
  · exact Or.inr (Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Sum.inr hg⟩)))
  · exact Or.inl (Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Sum.inr hg⟩)))

/-- The ray `τ_γ` starts at `i`. -/
theorem cuspRay_zero (N : ℕ) (γ : OnePoint ℚ) :
    cuspRay N γ 0 = Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I) := by
  change Quotient.mk _ (if max 0 (min (0 : ℝ) 1) < 1 then _ else _) = _
  rw [if_pos (by norm_num)]
  congr 2
  convert smul_inv_smul (ModularGroup.cuspMatrix γ) UpperHalfPlane.I using 2
  ext
  simp

/-- The ray `τ_γ` ends at the cusp `γ`. -/
theorem cuspRay_one (N : ℕ) (γ : OnePoint ℚ) :
    cuspRay N γ 1 = Quotient.mk _ (cusp γ) := by
  change Quotient.mk _ (if max 0 (min (1 : ℝ) 1) < 1 then _ else _) = _
  rw [if_neg (by norm_num), cuspMatrix_smul_infty]

/-- The class of the path from the cusp `0` through `i` to the cusp `∞` is not zero in
`H₁(X₀(2), cusps; ℤ)`: with `χ` the indicator of the cusp `0`, `σ ↦ χ(σ(1)) - χ(σ(0))` kills
boundaries and chains in the cusps (the two cusps are closed points), and is `-1` on `τ_∞ - τ_0`. -/
theorem cuspPathClass_zero_infty_ne_zero_two :
    cuspPathClass 2 ((0 : ℚ) : OnePoint ℚ) ∞ ≠ 0 := by
  classical
  let X := TopCat.toSSet.obj (TopCat.of (X0 2))
  let R := ModuleCat.of ℤ ℤ
  let K := X.chainComplex R
  let g : TopCat.of (cusps 2) ⟶ TopCat.of (X0 2) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f := SSet.chainComplexMap (TopCat.toSSet.map g) R
  let p0 : X0 2 := Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ))
  let χ : X _⦋0⦌ → ℤ := fun q =>
    if (TopCat.toSSetObjEquiv _ _ q) (default : stdSimplex ℝ (Fin 1)) = p0 then 1 else 0
  let e : K.X 0 ⟶ R :=
    Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R 0) fun q => χ q • 𝟙 _
  have hI : ∀ σ : X _⦋1⦌, X.ιChainComplex σ ≫ K.d 1 0 ≫ e =
      (χ (X.δ 0 σ) - χ (X.δ 1 σ)) • 𝟙 R := by
    intro σ
    have he : ∀ q, X.ιChainComplex q ≫ e = χ q • 𝟙 R := fun q => Cofan.IsColimit.fac _ _ q
    rw [← Category.assoc, show K.d 1 0 = K.d (0 + 1) 0 from rfl, X.ιChainComplex_d R σ,
      Fin.sum_univ_two, Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.zsmul_comp,
      he, he, sub_smul]
    simp [sub_eq_add_neg]
  have hA : ∀ τ : C(stdSimplex ℝ (Fin 2), cusps 2), ∀ a b,
      ((τ a : X0 2) = p0 ↔ (τ b : X0 2) = p0) := by
    intro τ a b
    have hS : IsClopen {z | (τ z : X0 2) = p0} := by
      constructor
      · rw [← isOpen_compl_iff]
        exact (isOpen_ne_mk_cusp 2 _).preimage (continuous_subtype_val.comp τ.continuous)
      · have : {z | (τ z : X0 2) = p0} = (fun z => (τ z : X0 2)) ⁻¹'
            {x | x ≠ (Quotient.mk _ (cusp ∞) : X0 2)} := by
          ext z
          refine ⟨fun h => ?_, fun h => ?_⟩
          · change (τ z : X0 2) ≠ _
            rw [h]; exact mk_cusp_zero_ne_infty_two
          · exact (mem_cusps_two (τ z).2).resolve_right h
        rw [this]
        exact (isOpen_ne_mk_cusp 2 _).preimage (continuous_subtype_val.comp τ.continuous)
    rcases isClopen_iff.1 hS with h | h
    · exact iff_of_false (fun ha => (h ▸ ha : a ∈ (∅ : Set _)))
        (fun hb => (h ▸ hb : b ∈ (∅ : Set _)))
    · exact iff_of_true (show a ∈ {z | (τ z : X0 2) = p0} from h ▸ Set.mem_univ a)
        (show b ∈ {z | (τ z : X0 2) = p0} from h ▸ Set.mem_univ b)
  let Ψ : K ⟶ (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).obj R :=
    HomologicalComplex.mkHomToSingle (K.d 1 0 ≫ e) (by
      rintro i rfl
      rw [← Category.assoc, HomologicalComplex.d_comp_d, zero_comp])
  have hf : f ≫ Ψ = 0 := by
    ext : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, HomologicalComplex.mkHomToSingle_f,
      ← Category.assoc]
    suffices f.f 1 ≫ K.d 1 0 ≫ e = 0 by rw [this, zero_comp]
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [comp_zero, ← Category.assoc, SSet.ι_chainComplexMap_f, hI]
    have hv : ∀ i : Fin 2, χ (X.δ i ((TopCat.toSSet.map g).app _ σ)) =
        if ((TopCat.toSSetObjEquiv _ _ σ) (stdSimplex.map (SimplexCategory.δ i)
          (default : stdSimplex ℝ (Fin 1))) : X0 2) = p0 then 1 else 0 := fun i => rfl
    rw [hv, hv, if_congr (hA _ _ _) rfl rfl, sub_self, zero_smul]
  let ψ := cokernel.desc f Ψ hf
  let Φ : (cokernel f).homology 1 ⟶ R := HomologicalComplex.homologyMap ψ 1 ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 1 R).hom
  have hΦ : (cokernel f).homologyπ 1 ≫ Φ = (cokernel f).iCycles 1 ≫ ψ.f 1 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 R).hom := by
    simp only [Φ, HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc]
  have hψ : (cokernel.π f).f 1 ≫ ψ.f 1 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 R).hom = K.d 1 0 ≫ e := by
    rw [← Category.assoc, ← HomologicalComplex.comp_f, cokernel.π_desc,
      HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let σ : C(ℝ, X0 2) → X _⦋1⦌ := fun c => (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun t => c (t 1), c.continuous.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hχ : ∀ (c : C(ℝ, X0 2)) (i : Fin 2),
      χ (X.δ i (σ c)) = if c (if i = 0 then 1 else 0) = p0 then 1 else 0 := by
    intro c i
    change (if c ((stdSimplex.map i.succAbove (default : stdSimplex ℝ (Fin 1)) : Fin 2 → ℝ) 1) =
      p0 then 1 else 0) = _
    congr 3
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    fin_cases i
    · simp [Fin.succAbove]; decide
    · simp [Fin.succAbove]
  have hval : ∀ c : C(ℝ, X0 2), (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d 1 0 ≫ e)
      ((forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (σ c)) (1 : ℤ)) =
      ((if c 1 = p0 then 1 else 0) - (if c 0 = p0 then 1 else 0) : ℤ) := by
    intro c
    have hsm : ∀ n : ℤ, (forget₂ (ModuleCat.{0} ℤ) Ab).map (n • 𝟙 R) (1 : ℤ) = n := fun n => by
      simp
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hI, hsm, hχ, hχ]
    rfl
  have hne : ∀ w : ℍ, (Quotient.mk _ (ofUpperHalfPlane w) : X0 2) ≠ p0 := fun w =>
    mk_ofUpperHalfPlane_ne_mk_cusp w _
  intro h0
  have h := congrArg ((forget₂ (ModuleCat.{0} ℤ) Ab).map Φ) h0
  dsimp only [cuspPathClass] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hΦ, Functor.map_comp,
    ConcreteCategory.comp_apply] at h
  erw [HomologicalComplex.i_cyclesMk] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
  erw [hψ] at h
  rw [map_sub, hval, hval, cuspRay_zero, cuspRay_zero, cuspRay_one, cuspRay_one,
    if_neg (hne _), if_pos rfl, if_neg mk_cusp_zero_ne_infty_two.symm] at h
  simp at h
  exact absurd (h.trans (map_zero Φ.hom)) (by norm_num)

/-- Non-instance: the zero map is not a comparison map at level 2. `φ {0, ∞}` is the class of the
path from the cusp `0` through `i` to the cusp `∞`, which is not zero. -/
theorem comparisonMapData_map_symbol_zero_infty_ne_zero_two (d : ComparisonMapData 2) :
    d.toLinearMap (Gamma0ModularSymbols.mk 2 (symbol ((0 : ℚ) : OnePoint ℚ) ∞)) ≠ 0 := by
  rw [d.map_symbol]
  exact cuspPathClass_zero_infty_ne_zero_two

/-- Characterisation: if `φ` exists, the loop class `[T]` (`T = (1 1; 0 1)`, fixing the cusp `∞`)
dies in `H₁(X₀(N), cusps; ℤ)`, as `φ {∞, T ∞} = φ {∞, ∞} = 0`. -/
theorem comparisonMapData_toRelative_T {N : ℕ} (d : ComparisonMapData N)
    (hT : ModularGroup.T ∈ Gamma0 N) :
    H1.toRelative N (cusps N) (H1.ofGamma0 N ⟨ModularGroup.T, hT⟩) = 0 := by
  rw [← d.map_symbol_smul ⟨ModularGroup.T, hT⟩ ∞,
    show ((⟨ModularGroup.T, hT⟩ : Gamma0 N) • (∞ : OnePoint ℚ)) = ∞ from cusp_S_T_smul.2.2.1,
    symbol_self, map_zero, map_zero]

end ModularSymbols.Sanity

