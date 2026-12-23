/-
The scheme of flags of a classical group over a base ring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFlagField
import Canon.Lemmas.StatementNotions.GenusOne.FlagScheme
import Canon.Lemmas.StatementNotions.GenusOne.FlagSmooth

/-!
# The scheme of flags

Lemmas only.  Let `R` be étale over the functions of a reductive group at a point `s` of its torus.
The highest line of a representation in the flag of the general point over `R` has coordinates that
are integral over `R`.  They define a projective scheme over `R` with small fibres, which is regular
and smooth over the characters of a parabolic subgroup.

## Main results

* `StatementNotions.GenusOne.exists_flagScheme`: the coordinates, for a cell datum.
* `StatementNotions.GenusOne.exists_classicalFlagScheme`: **the same** for a classical group.
-/

noncomputable section

open ChainFactorization HopfAlgebra IsLocalRing QuantumGroup SatakeCategory ShortProofs.GoodLocus
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open scoped TensorProduct

universe u

namespace StatementNotions.GenusOne

/-- **The scheme of flags**, in the letters of `exists_retract_of_bundles`: homogeneous coordinates
`h` of the highest line in the integral functions `E`. -/
theorem exists_flagScheme {k H ι X Y : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    [Module.Free ℤ X] [Module.Finite ℤ X] (D : CellDatum k H ι X Y) [D.P.IsReduced]
    (hD : Function.Surjective D.torus) {b : D.P.Base} (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    -- the representation with its highest weight
    {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    (hli : ∀ i, LinearIndependent k (c i))
    -- the field of flags
    {R L : Type u} [CommRing R] [Algebra H R] [Algebra.EssFiniteType H R]
    [Algebra.FormallyEtale H R] [Field L] [Algebra k L] [Algebra H L] [IsScalarTower k H L]
    [FaithfulSMul H L] [Algebra R L] [IsScalarTower H R L] [FaithfulSMul R L]
    [Algebra (torusGerm k X) L] [IsScalarTower k (torusGerm k X) L] [FaithfulSMul (torusGerm k X) L]
    {W : Subgroup (X ≃ₗ[ℤ] X)} [Finite W] [MulSemiringAction W L]
    (hK : ∀ (w : W) (x : torusGerm k X), w • algebraMap _ L x = algebraMap _ L (w • x))
    (hinv : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r) (hμ : ∀ w ∈ W, w (χ i₀) = χ i₀ → w = 1)
    (t : Multiplicative X →* kˣ) {l : ℕ} (hl : l ≠ 0) {a : ι → L}
    (ha : ∀ f, (D.flagPt ((algebraMap (torusGerm k X) L : _ →* L).comp (torusGerm.point t l))
      a).toAlgHom f = algebraMap H L f)
    -- the integral functions
    {E : Type u} [CommRing E] [Algebra R E] [Algebra E L] [IsScalarTower R E L] [IsFractionRing E L]
    {τ : E} (hτ : algebraMap E L τ = algebraMap _ L (torusGerm.point t l (ofAdd (χ i₀))))
    -- the characters of the parabolic subgroup
    {Λ : Type*} [AddCommGroup Λ] (e : Λ →+ X) (he : Function.Injective e)
    (hΛ : ∀ i, D.P.coroot' i (χ i₀) = 0 → ∀ μ, D.P.coroot' i (e μ) = 0)
    [Algebra (AddMonoidAlgebra k Λ) L] [IsScalarTower k (AddMonoidAlgebra k Λ) L]
    (hu : ∀ μ, algebraMap (AddMonoidAlgebra k Λ) L (.single μ 1) =
      algebraMap _ L (torusGerm.char k X (ofAdd (e μ)))) :
    ∃ (h : Fin N → E) (s : L), s ≠ 0 ∧ (∀ i, h i ≠ 0) ∧
      (∀ i, algebraMap E L (h i) = s * (D.lowerPt a).toAlgHom (c i i₀)) ∧
      (((Matrix.of c).map (algebraMap H R)).map (algebraMap R E)).mulVec h = τ • h ∧
      (∀ v, (((Matrix.of c).map (algebraMap H R)).map (algebraMap R E)).mulVec v = τ • v →
        ∀ i j, v i * h j = v j * h i) ∧
      HasSmallFibres R (fun i => algebraMap E L (h i)) ∧
      ∀ i, IsRegularRing (chartRing R (fun i => algebraMap E L (h i)) i) ∧
        IsIntegrallyClosedIn (chartRing R (fun i => algebraMap E L (h i)) i) L ∧
        ∃ (_ : Algebra (AddMonoidAlgebra k Λ) (chartRing R (fun i => algebraMap E L (h i)) i))
          (_ : IsScalarTower (AddMonoidAlgebra k Λ)
            (chartRing R (fun i => algebraMap E L (h i)) i) L),
          Algebra.FormallySmooth (AddMonoidAlgebra k Λ)
            (chartRing R (fun i => algebraMap E L (h i)) i) := by
  have hb' (i) (hi : i ∈ D.lpos) : b.IsPos i := (hb i).1 hi
  obtain ⟨h, s, hs, h0, hh, h1, h2⟩ := exists_flagCoordinates D hb' hr hc hχ hi₀ ha
    ((FaithfulSMul.algebraMap_injective _ L).comp (torusGerm.point_injective t hl))
    (fun i => (hli i).ne_zero i₀) (R := R) hτ
  refine ⟨h, s, hs, h0, hh, h1, h2, hasSmallFibres_of_flagPt D hb' hr hc hχ hi₀ hD ha hh,
    fun i => ?_⟩
  have hi : algebraMap E L (h i) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective E L)).2 (h0 i)
  have := isFractionRing_chartRing_of_flagPt D hb' hr hc hχ hi₀ hK hinv hμ hl ha hh hi
  refine exists_formallySmooth_chartRing D hD hb hr hc hχ hi₀ (hli i₀) ha hh i hi e he hΛ
    (fun μ => ((t (ofAdd (e μ)))⁻¹ : kˣ)) hl fun μ => ?_
  have h3 : (t (ofAdd (e μ)))⁻¹ • torusGerm.point t l (ofAdd (e μ)) =
      torusGerm.char k X (ofAdd (e μ)) ^ l := inv_smul_eq_iff.2
    ((torusGerm.expand_single ..).trans (by rw [one_mul, Units.smul_def, Algebra.smul_def]; rfl))
  rw [hu, ← map_pow, ← h3]
  exact map_smul (IsScalarTower.toAlgHom k (torusGerm k X) L) _ _


/-- **The scheme of flags of a classical group** over a base ring. -/
theorem exists_classicalFlagScheme {I : Type} [Fintype I] [DecidableEq I] {X : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {G : ReductiveDatum I X}
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))]
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X} (hφ : Function.Surjective φ)
    (F : RootDecomposition φ (rootDatum G)) {r : Module.Dual ℤ X}
    (hr : ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r)
    -- the representation with its highest weight
    {N : ℕ} {c : Fin N → Fin N → ClassicalFunctions G} (hc : FDComod.IsComatrix (k := ℂ) c)
    {χ : Fin N → X}
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin N}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G).toLinearMap (χ i) r < (rootDatum G).toLinearMap (χ i₀) r)
    (hli : ∀ i, LinearIndependent ℂ (c i))
    -- the point
    {W : Subgroup (X ≃ₗ[ℤ] X)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    (s : Multiplicative X →* ℂˣ) {l : ℕ} (hl : l ≠ 0)
    (hs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β (χ i₀) ≠ 0)
    -- the base ring
    {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R] [Algebra (ClassicalFunctions G) R]
    [IsScalarTower ℂ (ClassicalFunctions G) R] [Algebra.EssFiniteType (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R] (π : R →+* ℂ) [IsLocalHom π]
    (hπ : ∀ f, π (algebraMap (ClassicalFunctions G) R f) = torusValue s (φ f))
    [Algebra (stableGerms W s) R]
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G), ∀ a : stableGerms W s,
      (a : torusGerm ℂ X) = torusGerm.expand s l (φ f) → algebraMap _ R f = algebraMap _ R a)
    -- the characters of the parabolic subgroup
    {Λ : Type} [AddCommGroup Λ] (e : Λ →+ X) (he : Function.Injective e)
    (hΛ : ∀ β, (rootDatum G).coroot' β (χ i₀) = 0 → ∀ μ, (rootDatum G).coroot' β (e μ) = 0) :
    ∃ (_ : Module.Finite R (R ⊗[stableGerms W s] torusGerm ℂ X)) (L : Type) (_ : Field L)
      (_ : Algebra ℂ L) (_ : Algebra (ClassicalFunctions G) L)
      (_ : IsScalarTower ℂ (ClassicalFunctions G) L) (_ : FaithfulSMul (ClassicalFunctions G) L)
      (_ : Algebra R L) (_ : IsScalarTower ℂ R L) (_ : IsScalarTower (ClassicalFunctions G) R L)
      (_ : FaithfulSMul R L) (_ : Algebra.IsAlgebraic R L) (_ : Algebra (torusGerm ℂ X) L)
      (_ : IsScalarTower ℂ (torusGerm ℂ X) L) (_ : FaithfulSMul (torusGerm ℂ X) L)
      (_ : MulSemiringAction (pointStabiliser W s) L)
      (_ : Algebra (R ⊗[stableGerms W s] torusGerm ℂ X) L)
      (_ : IsScalarTower R (R ⊗[stableGerms W s] torusGerm ℂ X) L)
      (_ : IsFractionRing (R ⊗[stableGerms W s] torusGerm ℂ X) L)
      (_ : Algebra (AddMonoidAlgebra ℂ Λ) L) (_ : IsScalarTower ℂ (AddMonoidAlgebra ℂ Λ) L)
      (a : G.cartan.roots → L) (h : Fin N → R ⊗[stableGerms W s] torusGerm ℂ X) (z : L),
      -- the field
      ((∀ x : torusGerm ℂ X, algebraMap (R ⊗[stableGerms W s] torusGerm ℂ X) L (1 ⊗ₜ x) =
          algebraMap _ L x) ∧
        (∀ μ, algebraMap (AddMonoidAlgebra ℂ Λ) L (.single μ 1) =
          algebraMap _ L (torusGerm.char ℂ X (ofAdd (e μ)))) ∧
        (∀ (w : pointStabiliser W s) (x : torusGerm ℂ X),
          w • algebraMap _ L x = algebraMap _ L (w • x)) ∧
        (∀ (w : pointStabiliser W s) (r : R), w • algebraMap R L r = algebraMap R L r) ∧
        (∀ u : L, (∀ w : pointStabiliser W s, w • u = u) → ∃ r s : R, s ≠ 0 ∧
          algebraMap R L s * u = algebraMap R L r) ∧
        ∀ u : L, IsIntegral R u → ∃ (n : ℕ) (c : Fin n → R) (e : Fin n → torusGerm ℂ X),
          u = ∑ i, algebraMap R L (c i) * algebraMap _ L (e i)) ∧
      -- the flag of the general point, and its highest line
      (∀ f, ((F.cellDatum (base G)).flagPt ((algebraMap (torusGerm ℂ X) L : _ →* L).comp
        (torusGerm.point s l)) a).toAlgHom f = algebraMap (ClassicalFunctions G) L f) ∧
      z ≠ 0 ∧ (∀ i, h i ≠ 0) ∧
      (∀ i, algebraMap _ L (h i) = z * ((F.cellDatum (base G)).lowerPt a).toAlgHom (c i i₀)) ∧
      (((Matrix.of c).map (algebraMap _ R)).map (algebraMap R _)).mulVec h =
        ((1 : R) ⊗ₜ[stableGerms W s] torusGerm.point s l (ofAdd (χ i₀))) • h ∧
      (∀ v, (((Matrix.of c).map (algebraMap _ R)).map (algebraMap R _)).mulVec v =
        ((1 : R) ⊗ₜ[stableGerms W s] torusGerm.point s l (ofAdd (χ i₀))) • v →
          ∀ i j, v i * h j = v j * h i) ∧
      -- the scheme
      HasSmallFibres R (fun i => algebraMap _ L (h i)) ∧
      ∀ i, IsRegularRing (chartRing R (fun i => algebraMap _ L (h i)) i) ∧
        IsIntegrallyClosedIn (chartRing R (fun i => algebraMap _ L (h i)) i) L ∧
        (∀ f : R ⊗[stableGerms W s] torusGerm ℂ X,
          algebraMap _ L f ∈ chartRing R (fun i => algebraMap _ L (h i)) i) ∧
        ∃ (_ : Algebra (AddMonoidAlgebra ℂ Λ) (chartRing R (fun i => algebraMap _ L (h i)) i))
          (_ : IsScalarTower (AddMonoidAlgebra ℂ Λ)
            (chartRing R (fun i => algebraMap _ L (h i)) i) L),
          Algebra.FormallySmooth (AddMonoidAlgebra ℂ Λ)
            (chartRing R (fun i => algebraMap _ L (h i)) i) := by
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, a, h1, h2,
    h3, h4, h5, ha⟩ := exists_classicalFlagField hG F hW s hl π hπ hcl
  have := finite_closure_reflection (P := rootDatum G)
  have : Finite W := hW ▸ this
  have hst : pointStabiliser W s = pointWeylGroup G s := by
    rw [hW, pointStabiliser_eq_pointWeylGroup hG]
  let D := F.cellDatum (base G)
  have : D.P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  have := (free_and_finite_stableGerms hG hW s).2
  have hfin : Module.Finite R (R ⊗[stableGerms W s] torusGerm ℂ X) := inferInstance
  let ε : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ (torusGerm ℂ X) L).comp
    ((IsScalarTower.toAlgHom ℂ (AddMonoidAlgebra ℂ X) (torusGerm ℂ X)).comp
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ e))
  let _ : Algebra (AddMonoidAlgebra ℂ Λ) L := ε.toAlgebra
  have : IsScalarTower ℂ (AddMonoidAlgebra ℂ Λ) L := .of_algebraMap_eq fun r => (ε.commutes r).symm
  have hu (μ) : algebraMap (AddMonoidAlgebra ℂ Λ) L (.single μ 1) =
      algebraMap _ L (torusGerm.char ℂ X (ofAdd (e μ))) := by
    change algebraMap (torusGerm ℂ X) L (algebraMap (AddMonoidAlgebra ℂ X) _
      (AddMonoidAlgebra.mapDomain e (.single μ 1))) = _
    rw [AddMonoidAlgebra.mapDomain_single, torusGerm.char_apply]
  obtain ⟨h, z, hz, h6, h7, h8, h9, h10, h11⟩ := exists_flagScheme D hφ
    (fun i => mem_lpos_cellDatum F (base G)) hr hc hχ hi₀ hli h2 h4
    (fun w hw hw' => eq_one_of_mem_pointWeylGroup (hst ▸ hw) hw' hs) s hl ha (h1 _) e he hΛ hu
  refine ⟨hfin, L, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17,
    inferInstance, inferInstance, a, h, z, ⟨h1, hu, h2, h3, h4, h5⟩, ha, hz, h6, h7, h8, h9, h10,
    fun i => ⟨(h11 i).1, (h11 i).2.1, fun f => ?_, (h11 i).2.2⟩⟩
  have h12 := (Algebra.IsIntegral.isIntegral (R := R) f).map
    (IsScalarTower.toAlgHom R (R ⊗[stableGerms W s] torusGerm ℂ X) L)
  have := (h11 i).2.1
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (h12.tower_top (A := chartRing R (fun i => algebraMap _ L (h i)) i))
  exact (congrArg (· ∈ chartRing R (fun i => algebraMap _ L (h i)) i) hy).mp y.2

end StatementNotions.GenusOne
