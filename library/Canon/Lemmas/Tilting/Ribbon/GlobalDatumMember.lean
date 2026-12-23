/-
The images of the members of a global family under an embedding of `V(n)` into a module with a
global datum.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumBar
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumMonomial
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumRigid
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumWeight

/-!
# Embeddings of `V(n)` send global families to members of a global datum

Let `D` be a global datum on a module `M` of the generic quantum group, with basis `G`, lattice
`L` over the functions regular at `q = 0` and bar map `Ψ`, and let `φ : V(n) → M` be a
homomorphism that sends the highest weight vector `v_n` to a member `G b₀` of the basis.

* `Tilting.GlobalDatum.map_prod_kashiwaraF`: homomorphisms from `V(n)` commute with the
  monomials in Kashiwara's operators `f̃_i`.
* `Tilting.GlobalDatum.map_mem_span_of_mem_crystalLattice`,
  `Tilting.GlobalDatum.map_mem_X_smul_span`: `φ` maps the crystal lattice `L(n)` into `L` and
  `q L(n)` into `q L`.
* `Tilting.GlobalDatum.exists_eq_of_isGlobalFamily`: if `φ` is injective, it sends every member
  of a global family of `V(n)` to a member of the basis.  The image of a member lies in the span
  of `G` over `ℚ[q, q⁻¹]`, is fixed by `Ψ` and is congruent modulo `q L` to a monomial
  `f̃_{i₁} ⋯ f̃_{iᵣ} (G b₀)`, which is a member of the basis or `0` modulo `q L`; such a vector
  is that member, or `0`, and `0` is excluded by injectivity.
-/

open scoped Pointwise

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- The image under a homomorphism of a monomial in Kashiwara's operators is the monomial of the
image. -/
theorem map_prod_kashiwaraF (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M) (l : List I) (x : IntegrableModule.RootForm C n) :
    φ ((l.map (IntegrableModule.RootForm.kashiwaraF C n)).prod x) =
      (l.map (Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M)).prod (φ x) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, ← ih]
    exact (Uq.kashiwaraF_map i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
      (IntegrableModule.RootForm.isTypeOne C n)
      (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n i)
      (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n i) D.isTypeOne
      (fun v => (D.exists_pow_smul_eq_zero i v).1) (fun v => (D.exists_pow_smul_eq_zero i v).2)
      φ _).symm

/-- A homomorphism from `V(n)` that sends the highest weight vector to a member of the basis
maps the crystal lattice `L(n)` into the span `L` of the basis over the functions regular at
`0`. -/
theorem map_mem_span_of_mem_crystalLattice (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M) {b₀ : D.ι}
    (hb₀ : φ (IntegrableModule.RootForm.vector C n) = D.G b₀)
    {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.crystalLattice C n) :
    φ x ∈ Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [D.map_prod_kashiwaraF φ l, hb₀]
    rcases D.prod_kashiwaraF_G l b₀ with ⟨b', h⟩ | h
    · have := add_mem (D.X_smul_span_le h) (Submodule.subset_span ⟨b', rfl⟩)
      rwa [sub_add_cancel] at this
    · exact D.X_smul_span_le h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have h : φ (a • x) = a • φ x := (φ.restrictScalars (RatFunc ℚ)).map_smul (a : RatFunc ℚ) x
    rw [h]
    exact Submodule.smul_mem _ a hx

/-- A homomorphism from `V(n)` that sends the highest weight vector to a member of the basis
maps `q L(n)` into `q L`. -/
theorem map_mem_X_smul_span (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M) {b₀ : D.ι}
    (hb₀ : φ (IntegrableModule.RootForm.vector C n) = D.G b₀)
    {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) :
    φ x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨φ y, D.map_mem_span_of_mem_crystalLattice φ hb₀ hy, ?_⟩
  exact ((φ.restrictScalars (RatFunc ℚ)).map_smul (RatFunc.X : RatFunc ℚ) y).symm

/-- **The images of the members of a global family are members of the basis.**  Let
`φ : V(n) → M` be an injective homomorphism that sends the highest weight vector to a member of
the basis of a global datum.  Then `φ` sends every member of a global family of `V(n)` to a
member of the basis. -/
theorem exists_eq_of_isGlobalFamily (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M)
    (hφ : Function.Injective φ) {b₀ : D.ι}
    (hb₀ : φ (IntegrableModule.RootForm.vector C n) = D.G b₀)
    {β : Type} {g : β → IntegrableModule.RootForm C n} (hg : IsGlobalFamily C n g) (b : β) :
    ∃ b', φ (g b) = D.G b' := by
  have h1 : φ (g b) ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G) := by
    have hgb : g b ∈ IntegrableModule.RootForm.rationalForm C n := by
      rw [← hg.span_eq_rationalForm]
      exact Submodule.subset_span ⟨b, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp ((hg.mem_rationalForm_iff _).mp hgb)
    have hu' : (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
        IntegrableModule.RootForm.vector C n = g b := hu
    rw [← hu', map_smul, hb₀]
    exact D.smul_mem u u.2 b₀
  have h2 : D.Ψ (φ (g b)) = φ (g b) := by
    rw [D.Ψ_map φ (by rw [hb₀, D.Ψ_G]), hg.bar_eq]
  obtain ⟨w, hw⟩ := hg.exists_monomial b
  have h3 : φ (g b) - (w.map (Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C)
      M)).prod (D.G b₀) ∈
      (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) := by
    rw [← hb₀, ← D.map_prod_kashiwaraF φ w, ← map_sub]
    exact D.map_mem_X_smul_span φ hb₀ hw
  rcases D.prod_kashiwaraF_G w b₀ with ⟨b', h⟩ | h
  · refine ⟨b', (D.eq_of_sub_mem h1 h2).2 b' ?_⟩
    have := add_mem h3 h
    rwa [sub_add_sub_cancel] at this
  · exfalso
    have h0 : φ (g b) = 0 := (D.eq_of_sub_mem h1 h2).1 (by
      have := add_mem h3 h
      rwa [sub_add_cancel] at this)
    exact hg.linearIndependent.ne_zero b (hφ (by rw [h0, map_zero]))

end GlobalDatum

end Tilting
