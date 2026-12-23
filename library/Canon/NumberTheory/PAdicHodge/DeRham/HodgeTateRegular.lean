import Canon.NumberTheory.PAdicHodge.DeRham.HodgeTate

open TensorProduct

namespace Representation

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {L : Type*} [Field L] [Algebra E L]
  {V : Type*} [AddCommGroup V] [Module L V] [Module E V] [IsScalarTower E L V]

local notation "𝔽" => FixedPoints.subalgebra E B G

variable (E) in
/-- The `E`-linear representation underlying a representation `ρ` over `L ⊇ E`: the same action
`g ↦ ρ(g)`, each `ρ(g)` regarded as `E`-linear (a representation of `G_K` over `Q̄_l` as one
over `ℚ_l`, the input of `D_dR`).
See more: Barnet-Lamb–Gee–Geraghty–Taylor, Potential automorphy and change of weight, Ann. of Math.
179 (2014), Introduction, paragraph ⸢Notation⸣ (arXiv:1010.2561v4, p. 8): `HT_τ(ρ)` for `ρ` de
Rham over `Q̄_l`; regular: §2.1 (p. 31), `HT_τ(ρ)` consisting of `n` distinct integers for all
`τ`.
Catalogue: nt-def-hodge-tate-regular-weights. -/
def restrictScalars (ρ : Representation L G V) : Representation E G V where
  toFun g := (ρ g).restrictScalars E
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The `τ`-part of the Hodge filtration, `Fil^i D_B(V)_τ`, for an embedding `τ : K = B^G → L`:
inside `V ⊗_E B` (where `L` acts through `V`), the `y` all of whose `L`-multiples `y'` satisfy
`comm y' ∈ Fil^i D_B(V)` and `(c ⊗ 1) · comm y' = comm ((1 ⊗ τ c) · y')` for all `c ∈ K`, an
`L`-subspace. For `L`-linear `ρ` this is the `τ`-part of `Fil^i D_B(V)` itself.
See more: Barnet-Lamb–Gee–Geraghty–Taylor, Potential automorphy and change of weight, Ann. of Math.
179 (2014), Introduction, paragraph ⸢Notation⸣ (arXiv:1010.2561v4, p. 8): `HT_τ(ρ)` for `ρ` de
Rham over `Q̄_l`; regular: §2.1 (p. 31), `HT_τ(ρ)` consisting of `n` distinct integers for all
`τ`.
Catalogue: nt-def-hodge-tate-regular-weights. -/
def hodgeFilEmb (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation L G V) (τ : 𝔽 →ₐ[E] L)
    (i : ℤ) : Submodule L (V ⊗[E] B) where
  carrier := {y | ∀ a : L, _root_.TensorProduct.comm E V B (a • y) ∈
      (hodgeFil B Fil (ρ.restrictScalars E) i).map
        (periodModule B (ρ.restrictScalars E)).subtype ∧
    ∀ c : 𝔽, c • _root_.TensorProduct.comm E V B (a • y) =
      _root_.TensorProduct.comm E V B (τ c • a • y)}
  add_mem' {x y} hx hy a := by
    refine ⟨?_, fun c => ?_⟩
    · rw [smul_add, map_add]
      exact add_mem (hx a).1 (hy a).1
    · simp only [smul_add, map_add, (hx a).2 c, (hy a).2 c]
  zero_mem' a := by
    refine ⟨?_, fun c => ?_⟩
    · rw [smul_zero, map_zero]
      exact zero_mem _
    · rw [smul_zero, smul_zero, map_zero, smul_zero]
  smul_mem' b y hy a := by
    rw [smul_smul]
    exact hy (a * b)

/-- The multiplicity of `i` in the multiset `HT_τ(ρ)` of `τ`-Hodge–Tate numbers of `ρ`:
`dim_L gr^i D_B(V)_τ`, computed as `dim Fil^i D_τ - dim (Fil^{i+1} D_τ ∩ Fil^i D_τ)` (`0` when
`i` is not a `τ`-weight). Covariant convention: for `B = B_dR`, `HT_τ(ε_l) = {-1}`.
See more: Barnet-Lamb–Gee–Geraghty–Taylor, Potential automorphy and change of weight, Ann. of Math.
179 (2014), Introduction, paragraph ⸢Notation⸣ (arXiv:1010.2561v4, p. 8): `HT_τ(ρ)` for `ρ` de
Rham over `Q̄_l`; regular: §2.1 (p. 31), `HT_τ(ρ)` consisting of `n` distinct integers for all
`τ`.
Catalogue: nt-def-hodge-tate-regular-weights. -/
noncomputable def hodgeTateMultiplicityEmb (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation L G V)
    (τ : 𝔽 →ₐ[E] L) (i : ℤ) : ℕ :=
  Module.finrank L (hodgeFilEmb B Fil ρ τ i) -
    Module.finrank L ↥(hodgeFilEmb B Fil ρ τ (i + 1) ⊓ hodgeFilEmb B Fil ρ τ i)

/-- `ρ` has regular Hodge–Tate weights: for every embedding `τ : K → L`, `HT_τ(ρ)` consists of
`n = dim_L V` distinct integers, i.e. there is a set `s` of `n` integers with `i` of multiplicity
`1` in `HT_τ(ρ)` for `i ∈ s` and `0` for `i ∉ s`.
See more: Barnet-Lamb–Gee–Geraghty–Taylor, Potential automorphy and change of weight, Ann. of Math.
179 (2014), Introduction, paragraph ⸢Notation⸣ (arXiv:1010.2561v4, p. 8): `HT_τ(ρ)` for `ρ` de
Rham over `Q̄_l`; regular: §2.1 (p. 31), `HT_τ(ρ)` consisting of `n` distinct integers for all
`τ`.
Catalogue: nt-def-hodge-tate-regular-weights. -/
def HasRegularHodgeTateWeights [FiniteDimensional L V] (Fil : ℤ → Submodule 𝔽 B)
    (ρ : Representation L G V) : Prop :=
  ∀ τ : 𝔽 →ₐ[E] L, ∃ s : Finset ℤ, s.card = Module.finrank L V ∧
    ∀ i : ℤ, hodgeTateMultiplicityEmb B Fil ρ τ i = if i ∈ s then 1 else 0

end Representation
