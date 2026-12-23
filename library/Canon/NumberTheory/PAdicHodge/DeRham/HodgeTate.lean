import Canon.NumberTheory.PAdicHodge.Admissible

open TensorProduct

namespace Representation

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]

local notation "𝔽" => FixedPoints.subalgebra E B G

section Filtration

/-- The Hodge filtration `Fil^i D_dR(V) = (Fil^i B_dR ⊗_{ℚ_p} V)^{G_K}` on `D_B(V) = (B ⊗_E V)^G`:
the elements of `D_B(V)` lying in the image of `Fil^i B ⊗_E V → B ⊗_E V`, a `B^G`-submodule.
For `B = B_dR`, `Fil^i B = t^i B_dR⁺`, it makes `D_dR(V)` an object of `Fil_K` (`V` de Rham).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose),
p. 76.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 99, prose
(unnumbered, immediately before Theorem 5.29).
Catalogue: nt-def-hodge-filtration-on-d-dr. -/
noncomputable def hodgeFil (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation E G V) (i : ℤ) :
    Submodule 𝔽 (periodModule B ρ) :=
  (LinearMap.range (AlgebraTensorModule.map (Fil i).subtype (LinearMap.id : V →ₗ[E] V))).comap
    (periodModule B ρ).subtype

/-- The multiplicity of `i` as a weight of `V`, computed via `D_dR`: `dim_K gr^i D_dR(V)`, the
dimension over `K = B^G`, computed as `dim Fil^i - dim (Fil^{i+1} ∩ Fil^i)` (equal to `dim gr^i`
since `D_dR(V)` is finite-dimensional; `0` when `i` is not a weight).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
following Proposition 6.3.2), p. 76.
Catalogue: nt-def-hodge-tate-weight-2. -/
noncomputable def hodgeTateMultiplicity (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation E G V)
    (i : ℤ) : ℕ :=
  Module.finrank 𝔽 (hodgeFil B Fil ρ i) -
    Module.finrank 𝔽 ↥(hodgeFil B Fil ρ (i + 1) ⊓ hodgeFil B Fil ρ i)

/-- `i` is a Hodge–Tate weight of `V` via `D_dR` (covariant convention): the Hodge filtration of
`D_dR(V)` jumps from degree `i` to `i + 1`, i.e. `Fil^i D_dR(V) ⊄ Fil^{i+1} D_dR(V)`, i.e.
`gr^i D_dR(V) ≠ 0`. With `B = B_dR`, `ℚ_p(n)` has the single weight `-n`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
following Proposition 6.3.2), p. 76.
Catalogue: nt-def-hodge-tate-weight-2. -/
def IsHodgeTateWeight (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation E G V) (i : ℤ) : Prop :=
  ¬ hodgeFil B Fil ρ i ≤ hodgeFil B Fil ρ (i + 1)

/-- `i` is a Hodge–Tate weight of `V` in the contravariant convention: the filtration of
`D*_dR(V) = D_dR(V^∨)` jumps at `i` (for `B = B_dR` this negates the weights: `ℚ_p(n)` has weight
`n`); the multiplicity is `hodgeTateMultiplicity B Fil ρ.dual i`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
following Proposition 6.3.2), p. 76.
Catalogue: nt-def-hodge-tate-weight-2. -/
def IsDualHodgeTateWeight (Fil : ℤ → Submodule 𝔽 B) (ρ : Representation E G V) (i : ℤ) :
    Prop :=
  IsHodgeTateWeight B Fil ρ.dual i

end Filtration

section BaseChange

variable (H : Subgroup G)

/-- `B^G ⊆ B^H` for `H ≤ G`: the embedding `K ⊆ K'` of the fixed fields of `G_K ⊇ G_{K'}` inside
`B_dR⁺`, as an algebra structure of `B^H` over `B^G`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
before Proposition 6.3.8), p. 80.
Catalogue: nt-con-base-change-map-k-k-d-dr-k-v-d-dr-k-v. -/
instance _root_.FixedPoints.subalgebraAlgebraSubgroup :
    Algebra 𝔽 (FixedPoints.subalgebra E B H) :=
  (Subalgebra.inclusion (S := 𝔽) (T := FixedPoints.subalgebra E B H)
    fun _ hb h => hb (h : G)).toRingHom.toAlgebra

/-- The embeddings `K ⊆ K' ⊆ B` are compatible, so `K ⊆ K'` acts on `B ⊗_E V` through `K'`:
`(c d) · x = c · (d · x)` for `c ∈ B^G`, `d ∈ B^H`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
before Proposition 6.3.8), p. 80.
Catalogue: nt-con-base-change-map-k-k-d-dr-k-v-d-dr-k-v. -/
instance _root_.FixedPoints.isScalarTower_subalgebra_subgroup :
    IsScalarTower 𝔽 (FixedPoints.subalgebra E B H) (B ⊗[E] V) where
  smul_assoc c d x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero]
    | tmul b v =>
      exact congrArg (· ⊗ₜ[E] v) (mul_assoc (c : B) (d : B) b)
    | add x y hx hy => simp only [smul_add, hx, hy]

variable (ρ : Representation E G V)

/-- The base change map `K' ⊗_K D_{dR,K}(V) → D_{dR,K'}(V)`, `c ⊗ d ↦ c · d`, for `G_{K'} = H ≤ G`
and `K' = B^H`: the `B^H`-linear extension of the inclusion `(B ⊗ V)^G ⊆ (B ⊗ V)^H`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.3, unnumbered (prose,
before Proposition 6.3.8), p. 80.
Catalogue: nt-con-base-change-map-k-k-d-dr-k-v-d-dr-k-v. -/
noncomputable def periodBaseChange :
    FixedPoints.subalgebra E B H ⊗[𝔽] periodModule B ρ →ₗ[FixedPoints.subalgebra E B H]
      periodModule B (ρ.comp H.subtype) :=
  LinearMap.liftBaseChange (FixedPoints.subalgebra E B H)
    { toFun := fun x => ⟨x, fun h => x.2 h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end BaseChange

end Representation

