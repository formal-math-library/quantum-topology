/-
The representation of the polynomial core given by the holonomy of a fibre, and its intertwiner.
-/
import Canon.Lemmas.FareySet.Pleating.CuspVector
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.CoreRepresentation
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FibreCuspMap

/-!
# The representation of the polynomial core given by the holonomy of a fibre

For a monodromy with a holonomy representation the cusp map gives every triangulation non-zero
shear-bend parameters with product `1`, hence a family of irreducible representations of the
Chekhov–Fock algebras, compatible in pairs, with trivial puncture scalars, of dimension
`N ^ (3 g + p - 3)`.  Two intertwiners of two isomorphic families with their images under the
monodromy are conjugate up to a scalar (Bonahon–Liu, Theorem 40).

## Main results

* `FareySet.IdealTriangulation.exists_parameters_of_fibreHolonomy`: the parameters.
* `FareySet.IdealTriangulation.finrank_eq_of_irreducible`: the dimension.
* `FareySet.IdealTriangulation.exists_conj_of_intertwiners`: invariance of the intertwiner.
-/

open CentralFractionEval Hyperbolic MulOpposite Skein Skein.QuantumTorus
open Surface (IsOfType)
open scoped Classical Manifold MatrixGroups

universe u

namespace FareySet

namespace IdealTriangulation

section Parameters

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} [Fintype ι] {g₀ p₀ : ℕ}

/-- **The parameters of the holonomy of a fibre.** The holonomy is injective with squared trace
`4` at the cusps, its one equivariant cusp map is injective and is moved by the monodromy through
a Möbius transformation, and along every triangulation its parameters have product `1`. -/
theorem exists_parameters_of_fibreHolonomy (T₀ : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g₀ 0 p₀) {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {f : S ≃ₜ S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : IsFibreHolonomy o f r) (e : p ⁻¹' {x₀})
    {ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∀ c, ρ (unop (T₀.isQuotientCoveringMap.fundamentalGroupToMulOpposite e c))⁻¹ = r c)
    {Φ : E ≃ₜ E} (hΦ : ∀ a, p (Φ a) = f (p a)) {φ : C ≃ C}
    (hφ : ∀ c, Filter.map Φ (cusp c) = cusp (φ c)) :
    Function.Injective ρ ∧
    (∀ (c : C) (g : G), g • c = c → ∀ A : SL(2, ℂ),
      QuotientGroup.mk A = ρ g → (A 0 0 + A 1 1) ^ 2 = 4) ∧
    ∃ (z : C → OnePoint ℂ) (X : IdealTriangulation G p cusp ι → ι → ℂ),
      (∀ g c, z (g • c) = pslBoundary (ρ g) (z c)) ∧ Function.Injective z ∧
      (∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (ρ g) (z' c)) → z' = z) ∧
      (∃ (α : G ≃* G) (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        (∀ g c, φ (g • c) = α g • φ c) ∧ (∀ g, ρ (α g) = A * ρ g * A⁻¹) ∧
        ∀ c, z (φ c) = pslBoundary A (z c)) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
          X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) ∧
      (∀ T h, X T h ≠ 0) ∧ ∀ T : IdealTriangulation G p cusp ι, ∏ h, X T h = 1 := by
  obtain ⟨hinj, W, z, -, hWr, hsep, hfin, hpt, hzi, hze, hpar, hsymm, huniq⟩ :=
    T₀.exists_cuspMap_of_fibreHolonomy hS hr e hρ hΦ hφ
  have hinner : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h := fun T h => by
    obtain ⟨n, U, π, hU⟩ := T.exists_isPatternUnder hS
    exact hU.isInnerEdge h
  obtain ⟨X, hX, hX0, -, -⟩ := exists_squareRatio_family (p := p) (cusp := cusp) (ι := ι) (z := z)
    (shearBendRatio_smul_of_equivariant hze) hzi
  refine ⟨hinj, hpar, z, X, hze, hzi, huniq, hsymm, hX, fun T h => hX0 T h (hinner T h),
    fun T => prod_eq_one_of_cuspVector (hinner T) (fun g => ?_) hsep hfin hpt (hX T)⟩
  obtain ⟨A, -, hA⟩ := hWr g
  exact ⟨A, hA⟩

end Parameters

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {g₀ p₀ : ℕ}
  {k : Type*} [Field k] {κ : kˣ} {N : ℕ}

/-- **The dimension.** An irreducible representation at a triangulation of a surface of type
`(g, 0, p)` has dimension `N ^ (3 g + p - 3)`. -/
theorem finrank_eq_of_irreducible [IsAlgClosed k] (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g₀ 0 p₀) (hgp : 2 < 2 * g₀ + p₀)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (hirr : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank k V = N ^ (3 * g₀ + p₀ - 3) := by
  obtain ⟨n, U, π, hU⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, -, hvv⟩ := hU.exists_vertexMap
  have : Fintype (Quot (Surface.CornerGlued U.side)) := Fintype.ofFinite _
  choose K hK using T.exists_vertexWeight hvv
  have hidx := hU.index_centralExponents (κ := κ) hvtx hK hS hgp hκ hN
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  have := T.finite_quotient_centralExponents_edgeFormInner hκN hN.pos
  exact finrank_eq_of_index_eq_sq ρ hirr hidx

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The generators determine a representation. -/
theorem algHom_ext_gen [Fintype ι] {B : Type*} [Ring B] [Algebra k B]
    {T : IdealTriangulation G p cusp ι} {σ σ' : T.InnerChekhovFock k κ →ₐ[k] B}
    (h : ∀ (i : ι) (hi : T.IsInnerEdge i),
      σ (InnerChekhovFock.gen κ T i hi) = σ' (InnerChekhovFock.gen κ T i hi)) : σ = σ' :=
  QuantumTorus.algHom_ext_single κ T.edgeFormInner fun j => h j.1 j.2

/-- **Invariance of the intertwiner.** If `A` carries the family `ρ` to the family `ρ'` and `L`,
`L'` intertwine them with their images under a symmetry on the generators, then `L'` is a
multiple of `A L A⁻¹`. -/
theorem exists_conj_of_intertwiners {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {q : ℂˣ}
    {ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock ℂ q →ₐ[ℂ] Module.End ℂ V}
    {ρ' : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock ℂ q →ₐ[ℂ] Module.End ℂ V'}
    (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, ρ T a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : V ≃ₗ[ℂ] V') (hA : ∀ U a, ρ' U a = A.conjAlgEquiv ℂ (ρ U a))
    (L : V ≃ₗ[ℂ] V) (L' : V' ≃ₗ[ℂ] V')
    (hL : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (φ • T).IsInnerEdge i),
      ρ (φ • T) (InnerChekhovFock.gen q (φ • T) i hi') =
        L.conjAlgEquiv ℂ (ρ T (InnerChekhovFock.gen q T i hi)))
    (hL' : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (φ • T).IsInnerEdge i),
      ρ' (φ • T) (InnerChekhovFock.gen q (φ • T) i hi') =
        L'.conjAlgEquiv ℂ (ρ' T (InnerChekhovFock.gen q T i hi))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, L' v = c • A (L (A.symm v)) := by
  let σ := (ρ (φ • T)).comp (symmAlgEquiv q φ T).toAlgHom
  have h1 : σ = (L.conjAlgEquiv ℂ).toAlgHom.comp (ρ T) := algHom_ext_gen fun i hi => by
    change ρ (φ • T) (symmAlgEquiv q φ T _) = L.conjAlgEquiv ℂ _
    rw [symmAlgEquiv_gen φ T i hi ((isInnerEdge_smul_iff φ T i).2 hi)]
    exact hL i hi _
  have h2 : σ = (((A.trans L').trans A.symm).conjAlgEquiv ℂ).toAlgHom.comp (ρ T) :=
    algHom_ext_gen fun i hi => by
    change ρ (φ • T) (symmAlgEquiv q φ T _) = ((A.trans L').trans A.symm).conjAlgEquiv ℂ _
    rw [symmAlgEquiv_gen φ T i hi ((isInnerEdge_smul_iff φ T i).2 hi)]
    refine (A.conjAlgEquiv ℂ).injective ?_
    rw [← hA, hL' i hi _, hA]
    refine LinearMap.ext fun v => ?_
    simp only [LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨c, hc, hcv⟩ := exists_smul_eq_of_intertwiner (ρ T) σ hirr L ((A.trans L').trans A.symm)
    (fun a => AlgHom.congr_fun h1 a) (fun a => AlgHom.congr_fun h2 a)
  refine ⟨c, hc, fun v => ?_⟩
  have h3 := congrArg A (hcv (A.symm v))
  rw [map_smul] at h3
  simpa using h3

end IdealTriangulation

end FareySet
