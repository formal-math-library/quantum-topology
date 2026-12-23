import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
import Mathlib.RingTheory.LaurentSeries

universe u v

open CategoryTheory IntermediateField

noncomputable section

/-- An object of `R_{F,t}`: a finite-dimensional `F((t))`-vector space `V` with a meromorphic
connection `∇ = ∇₀ ⊗ dt`, i.e. an additive `∇₀ : V → V` with `∇₀(fv) = f'v + f∇₀(v)`.
`R_{K_∞,t}` is the case `F = K_∞`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit, immediately
before Proposition 15.4.12).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
structure MeromorphicConnectionCat (F : Type u) [Field F] where
  /-- The underlying `F((t))`-vector space.
  See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
  immediately before Proposition 15.4.12).
  Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module (LaurentSeries F) carrier]
  [isFiniteDimensional : FiniteDimensional (LaurentSeries F) carrier]
  /-- `∇₀ = ∇_{d/dt}`.
  See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
  immediately before Proposition 15.4.12).
  Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
  conn : carrier →+ carrier
  /-- The Leibniz rule `∇₀(fv) = (df/dt)v + f∇₀(v)`.
  See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
  immediately before Proposition 15.4.12).
  Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
  conn_smul (f : LaurentSeries F) (v : carrier) :
    conn (f • v) = LaurentSeries.derivative F f • v + f • conn v

namespace MeromorphicConnectionCat
variable {F : Type u} [Field F]

/-- An object of `R_{F,t}` coerces to its underlying space.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
immediately before Proposition 15.4.12).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
instance : CoeSort (MeromorphicConnectionCat F) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule isFiniteDimensional

/-- A morphism of `R_{F,t}`: an `F((t))`-linear map commuting with the connections.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit, immediately
before Proposition 15.4.12).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
@[ext] structure Hom (V W : MeromorphicConnectionCat F) where
  /-- The underlying `F((t))`-linear map.
  See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
  immediately before Proposition 15.4.12).
  Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
  hom : V →ₗ[LaurentSeries F] W
  /-- Horizontality: `f ∘ ∇_V = ∇_W ∘ f`.
  See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit,
  immediately before Proposition 15.4.12).
  Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
  comm (v : V) : hom (V.conn v) = W.conn (hom v)

/-- The category `R_{F,t}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit, immediately
before Proposition 15.4.12).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
instance : Category (MeromorphicConnectionCat F) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun v => by rw [LinearMap.comp_apply, f.comm, g.comm]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end MeromorphicConnectionCat

variable (p : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

set_option quotPrecheck false in
local notation "𝐇" => (pPowCyclotomic p K Kbar).fixingSubgroup

/-- `R_{K_∞,t}`: finite-dimensional `K_∞((t))`-vector spaces with a meromorphic connection.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 285, prose (implicit, immediately
before Proposition 15.4.12).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
abbrev MeromorphicConnectionCat.cyclotomic : Type _ :=
  MeromorphicConnectionCat (pPowCyclotomic p K Kbar)

/-- `F[[t]] ⊆ R`, the image under `ι : F((t)) → R` of the power series; for `ι : K_∞((t)) → L_dR`
the ring `K_∞[[t]] ⊆ L_dR⁺`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §15.3, p. 271, prose.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
def LaurentSeries.powerSeriesRange {F R : Type*} [Field F] [CommRing R]
    (ι : LaurentSeries F →+* R) : Subring R :=
  (ι.comp (HahnSeries.ofPowerSeries ℤ F)).range

section Categories

/-- `Rep_{K_∞[[t]]}(Γ_K)`, for the topological ring `B = B_dR⁺` and the inclusion `ι` of `K_∞[[t]]`
in `L_dR⁺ = B^{H_K}`, `H_K = Gal(K̄/K_∞)`: finitely generated modules over `K_∞[[t]]`, the image of
`ι` with the topology of `B`, with a semilinear action of `Γ_K = G_K/H_K` that is continuous for
their natural topology.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.3.6.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
abbrev SemilinearRepCat.powerSeries {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B]
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)
    [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range] : Type _ :=
  SemilinearRepCat (Gal(Kbar/K) ⧸ 𝐇) ι.range

variable {B : Type u} [CommRing B] [TopologicalSpace B] [MulSemiringAction Gal(Kbar/K) B]
  (ι : LaurentSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)

/-- `Rep_{K_∞((t))}(Γ_K)`: finite `K_∞((t))`-semilinear representations of `Γ_K` with a
`Γ_K`-stable finite free `K_∞[[t]]`-lattice on which the action is continuous (`t`-isogeny
category; `K_∞((t)) = ι(K_∞((t))) ⊆ L_dR`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.4.8, second sentence.
Catalogue: nt-def-the-category-rep-k-t-k. -/
abbrev LatticeSemilinearRepCat.laurent [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range] :
    Type _ :=
  LatticeSemilinearRepCat (Gal(Kbar/K) ⧸ 𝐇)
    ((LaurentSeries.powerSeriesRange ι).comap ι.range.subtype)

end Categories

variable {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B] (Bplus : Subring B)
  [IsInvariantSubring Gal(Kbar/K) Bplus]

/-- The decompletion `X_f ⊆ X` of `X ∈ Rep_{L_dR⁺}(Γ_K)` (`t` the chosen generator of the maximal
ideal of `L_dR⁺`): `x ∈ X_f` when the class of `x` in `X/t^m X` lies, for every `m`, in a
`Γ_K`-stable finite-dimensional `K`-subspace, i.e. `X_f = lim (X/t^m X)_f`, with the subspace
topology.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.3.1.
Catalogue: nt-def-the-decompletion-x-f-of-an-object-of-rep-l-dr-k. -/
def SemilinearRepCat.decompletion [Algebra K (FixedPoints.subring Bplus 𝐇)]
    [SMulCommClass (Gal(Kbar/K) ⧸ 𝐇) K (FixedPoints.subring Bplus 𝐇)]
    (t : FixedPoints.subring Bplus 𝐇) (X : SemilinearRepCat.cyclotomic p K Kbar Bplus)
    [Module K X] [IsScalarTower K (FixedPoints.subring Bplus 𝐇) X] : Submodule K X where
  carrier := {x | ∀ m : ℕ, ∃ V : Submodule K X, FiniteDimensional K V ∧ ∀ γ,
    X.rep.act γ x ∈
      V ⊔ (Ideal.span {t ^ m} • (⊤ : Submodule (FixedPoints.subring Bplus 𝐇) X)).restrictScalars K}
  zero_mem' m := ⟨⊥, inferInstance, fun γ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' {x y} hx hy m := by
    obtain ⟨V, hV, hxV⟩ := hx m
    obtain ⟨W, hW, hyW⟩ := hy m
    refine ⟨V ⊔ W, inferInstance, fun γ => ?_⟩
    have hle (U : Submodule K X) (hU : U ≤ V ⊔ W) (T : Submodule K X) (z : X) (hz : z ∈ U ⊔ T) :
        z ∈ V ⊔ W ⊔ T :=
      SetLike.le_def.1 (sup_le_sup_right hU T) hz
    rw [map_add]
    exact add_mem (hle V le_sup_left _ _ (hxV γ)) (hle W le_sup_right _ _ (hyW γ))
  smul_mem' k x hx m := by
    obtain ⟨V, hV, hxV⟩ := hx m
    refine ⟨V, hV, fun γ => ?_⟩
    have hk : γ • algebraMap K (FixedPoints.subring Bplus 𝐇) k = algebraMap K _ k := by
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    have e : X.rep.act γ (k • x) = k • X.rep.act γ x := by
      rw [← algebraMap_smul (FixedPoints.subring Bplus 𝐇) k x, X.rep.act_smul, hk,
        algebraMap_smul]
    rw [e]
    exact Submodule.smul_mem _ k (hxV γ)

end
