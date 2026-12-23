import Canon.NumberTheory.GlobalField.Arithmetic
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.NumberTheory.ArithmeticDuality.PoitouTate
import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Canon.AlgebraicGeometry.Sites.FlatCohomology
import Canon.RepresentationTheory.Homological.GroupCohomology.Tate
import Canon.Algebra.Homology.SpectralSequence.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Module.Lattice
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.AdicCompletion.Basic

noncomputable section
universe u w

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The generic point `g : Spec K → Spec R` of a domain `R` with fraction field `K` (the map induced
by `R → K`; `IsFractionRing R K` is assumed where it is used): for a number field
`g : Spec K → X = Spec 𝓞_K`; for `R` a complete DVR (§III.7) `j : u = Spec K ↪ X = Spec R`.
Defined for any field `K` over `R` (the `K`-point induced by `R → K`), it is the generic point
exactly when `R → K` is injective; for `K` the residue field of a local `R` it is `closedPointMap`.
See more: milne-adt, §2, unnumbered, prose.
See more: milne-adt, §III.7, unnumbered, standing notation.
Catalogue: nt-con-the-scheme-x-attached-to-a-global-field-and-its-generic-poin.
Catalogue: nt-not-standing-notation-for-iii-7-r-k-k-x-u-i-j. -/
def genericPointMap (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    Spec (.of K) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- The scheme `X` of a function field `K` with field of constants `k`: the connected smooth
complete curve over `k` with function field `K` — integral, proper and smooth of relative
dimension `1` over `k`, with function field identified with `K` over `k`. Stated over any base
field `k` (the source's `k` is finite).
See more: milne-adt, §2, unnumbered, prose.
Catalogue: nt-con-the-scheme-x-attached-to-a-global-field-and-its-generic-poin. -/
structure SmoothCompleteModel (k K : Type u) [Field k] [Field K] [Algebra k K] where
  /-- The curve `X`. -/ X : Scheme.{u}
  /-- The structure morphism `X → Spec k`. -/ toSpec : X ⟶ Spec (.of k)
  /-- `X` is integral (hence connected). -/ [isIntegral : IsIntegral X]
  /-- `X` is complete over `k`. -/ isProper : IsProper toSpec
  /-- `X` is a smooth curve over `k`. -/ smooth : SmoothOfRelativeDimension 1 toSpec
  /-- The function field of `X` is `K`. -/ functionFieldIso : X.functionField ≅ CommRingCat.of K
  /-- The identification is `k`-linear. -/ over_k : Spec.map functionFieldIso.hom ≫
    X.fromSpecStalk (genericPoint X) ≫ toSpec = Spec.map (CommRingCat.ofHom (algebraMap k K))
  /-- `k` is the field of constants of `K`. -/ constants :
    ∀ x : K, _root_.IsIntegral k x → x ∈ Set.range (algebraMap k K)

attribute [instance] SmoothCompleteModel.isIntegral

/-- The generic point `g : Spec K → X` of the smooth complete model of a function field.
See more: milne-adt, §2, unnumbered, prose.
Catalogue: nt-con-the-scheme-x-attached-to-a-global-field-and-its-generic-poin. -/
def SmoothCompleteModel.genericPointMap {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : SmoothCompleteModel k K) : Spec (.of K) ⟶ M.X :=
  Spec.map M.functionFieldIso.hom ≫ M.X.fromSpecStalk (genericPoint M.X)

/-- `F ↦ F_v`: pullback of sheaves from the big étale site of `X` to that of `Spec K_v` along
`f_v : Spec K_v → Spec K → X` (`g` the generic point, `K → K_v` the given map).
See more: milne-adt, §2, unnumbered, prose.
Catalogue: nt-con-the-local-field-k-v-and-the-pullback-sheaf-f-v-at-a-place-of. -/
abbrev localPullback {K : Type u} [Field K] {X : Scheme.{u}} (g : Spec (.of K) ⟶ X)
    (Kv : Type u) [Field Kv] [Algebra K Kv] (A : Type w) [Category A] :
    Sheaf (Scheme.etaleTopology.over X) A ⥤ Sheaf (Scheme.etaleTopology.over (Spec (.of Kv))) A :=
  Scheme.etaleTopology.overMapPullback A (Spec.map (CommRingCat.ofHom (algebraMap K Kv)) ≫ g)

/-- The Galois module of a presheaf `F` on the big étale site of `Spec K_v` (for a sheaf, of its
underlying presheaf): the sections `F(Spec Ω → Spec K_v)` at any field `Ω ⊇ K_v`, with
`σ ∈ Aut(Ω/K_v)` acting by `F(Spec σ)`. It is the source's `G_v`-module (the stalk
`colim_L F(Spec L)`) when `Ω` is a separable closure and `F` is locally of finite presentation
(e.g. finite étale); for `F(T) = ∏_ℕ Γ(T, 𝒪_T)` it is `∏_ℕ Ω`, not the stalk `⋃_L ∏_ℕ L`.
See more: milne-adt, §2, unnumbered, prose.
Catalogue: nt-con-the-local-field-k-v-and-the-pullback-sheaf-f-v-at-a-place-of. -/
def galoisModule {Kv : Type u} [Field Kv] {A : Type w} [Category A]
    (F : (Over (Spec (.of Kv)))ᵒᵖ ⥤ A) (Ω : Type u) [Field Ω] [Algebra Kv Ω] :
    Action A (Ω ≃ₐ[Kv] Ω) where
  V := F.obj (.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Kv Ω)))))
  ρ :=
    { toFun σ := F.map (Over.homMk (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (by
        change _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext σ.commutes))).op
      map_one' := by
        refine Eq.trans ?_ (F.map_id _)
        congr 1
        apply Quiver.Hom.unop_inj
        ext : 1
        exact Spec.map_id _
      map_mul' σ τ := by
        rw [End.mul_def, ← F.map_comp, ← op_comp]
        congr 2
        ext : 1
        simp only [Over.homMk_left, Over.comp_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl }

end AlgebraicGeometry

/-- `H^r(K_v, F) := Ĥ^r(G_v, M)` (`r ∈ ℤ`): Tate cohomology of `G_v = Gal(Ω/K_v)`, `Ω` a separable
closure of `K_v` finite over it, `M` the `G_v`-module of `F` (coefficients in any `R`, `ℤ` in the
source); for a sheaf `F`, `M = (Rep.repIsoAction R _).inverse.obj (galoisModule F.obj Ω)`.
Every field with a finite separable closure is admitted (by Artin–Schreier: the separably closed
and the real closed fields); at an archimedean place `v` of a number field, `K_v = v.Completion`
and `Ω = ℂ`.
See more: milne-adt, §2, unnumbered, prose.
Catalogue: nt-def-cohomology-at-an-archimedean-place-defined-via-tate-cohomolo. -/
abbrev Field.localCohomology {R : Type u} [CommRing R] (Kv Ω : Type u) [Field Kv] [Field Ω]
    [Algebra Kv Ω] [IsSepClosure Kv Ω] [FiniteDimensional Kv Ω] (M : Rep R (Ω ≃ₐ[Kv] Ω))
    (r : ℤ) : ModuleCat R :=
  tateCohomology M r

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  [DiscreteTopology A] (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] [∀ v, CompactSpace (Gv v)]
  [∀ v, TotallyDisconnectedSpace (Gv v)]

/-- The Shafarevich–Tate group `Ш(A) = ker(H¹(k, A) → ∏_v H¹(k_v, A))`: `A` is `A(k^s)` over
`G = G_k`, `Av v` is `A(k_v^s)` over `G_v`, `ι v : G_v → G_k`, and `φ v : A(k^s) → A(k_v^s)`;
`G` and every `G_v` are profinite, `A` and every `A_v` discrete (Galois modules).
Original citation: Poonen (2017), Rational points on varieties, p. 145.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 October 2019),
text just before Proposition 12.3.4 (p. 253).
Catalogue: nt-def-shafarevich-tate-group. -/
def shafarevichTate (ι : ∀ v, Gv v →ₜ* G) (Av : ∀ v, Rep.{u} k (Gv v))
    [∀ v, TopologicalSpace (Av v)] [∀ v, IsTopologicalAddGroup (Av v)]
    [∀ v, ContinuousConstSMul k (Av v)] [∀ v, DiscreteTopology (Av v)]
    (hAv : ∀ v, Continuous fun p : Gv v × Av v => (Av v).ρ p.1 p.2)
    (φ : ∀ v, Rep.res (ι v).toMonoidHom A ⟶ Av v) (hφ : ∀ v, Continuous (φ v).hom) :
    Submodule k (inhomogeneousCohomology A hA 1) :=
  ⨅ v, LinearMap.ker (HomologicalComplex.homologyMap
    (inhomogeneousCochainsMap (Av v) (hAv v) hA (ι v) (φ v) (hφ v)) 1).hom

end ContinuousCohomology

/-- `dim k ≤ 1` (by Prop. 1.5.25 (iv)): for every algebraic extension `K` of `k` and every finite
Galois extension `L / K`, the norm `N_{L/K} : L^× → K^×` is surjective.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.5.26.
See more: Chipchakov, Fields of dimension one algebraic over a global or local field need not be of
type C₁, arXiv:1905.06701, §1.
Catalogue: nt-def-field-of-dimension-1. -/
def Field.GaloisDimensionLEOne (k : Type u) [Field k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (L : Type u) [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    Function.Surjective (Algebra.norm K : L → K)

/-- The cohomological dimension of a space `S`: the least `i ≥ 0` with `H^{i+1}(S, F) = 0` for
every abelian sheaf `F` (`⊤` if there is none).
See more: scholze-torsion-locally-symmetric, p. 71, prose, unnumbered (within the proof of
Corollary IV.2.2).
Catalogue: nt-def-cohomological-dimension-2. -/
def TopologicalSpace.cohomologicalDimension (S : Type u) [TopologicalSpace S]
    [HasSheafify (Opens.grothendieckTopology S) AddCommGrpCat.{u}]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u})] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u},
    Subsingleton (F.H (n + 1))), (n : ℕ∞)

/-- `E₂^{p,q} ⇒ L^{p+q}`: `E` vanishes off the first quadrant, and `L^n` has a filtration
`L^n = F^0 ⊇ F^1 ⊇ ⋯ ⊇ F^{n+1} = 0` with `F^p / F^{p+1} ≅ E_∞^{p,n-p} = E_r^{p,n-p}`,
`r = max(2, p+1, n-p+2)`.
Original citation: Poonen (2017), Rational points on varieties, §6.7.
See more: Sharifi, Homological Algebra, Definition 4.1.14; May, A primer on spectral sequences; Löh,
Group Cohomology & Bounded Cohomology, Definition 1.10.2.
Catalogue: nt-def-spectral-sequence. -/
structure CategoryTheory.CohomologicalSpectralSequence.Abutment {C : Type*} [Category C]
    [Abelian C] (E : CohomologicalSpectralSequence C 2) (L : ℕ → C) where
  /-- `E_r^{p,q} = 0` for `p < 0` or `q < 0`. -/ isFirstQuadrant : E.IsFirstQuadrant
  /-- The filtration `F^p L^n`. -/ filtration : ∀ n : ℕ, ℕ → Subobject (L n)
  /-- `F^0 = L^n`. -/ filtration_zero : ∀ n, filtration n 0 = ⊤
  /-- `F^{p+1} ⊆ F^p`. -/ filtration_antitone : ∀ n, Antitone (filtration n)
  /-- `F^{n+1} = 0`. -/ filtration_succ : ∀ n, filtration n (n + 1) = ⊥
  /-- `F^p L^{p+q} / F^{p+1} L^{p+q} ≅ E_∞^{p,q}`. -/
  iso : ∀ p q : ℕ, cokernel (Subobject.ofLE _ _ (filtration_antitone (p + q) (Nat.le_succ p))) ≅
    (E.page (max 2 (max (p + 1) (q + 2))) (le_max_left _ _)).X (p, q)

/-- The Poincaré duality spectral sequence `E₂^{j,k} = E^j(H̃_k) ⇒ H̃^BM_{2d-j-k}`: `Λ` the Iwasawa
algebra, `E^j(M) = Ext^j_Λ(M, Λ)` (as abelian groups), `H k = H̃_k`, `HBM n = H̃^BM_n`.
See more: scholze-torsion-locally-symmetric, p. 72, displayed formula, unnumbered, cited from
[17, Section 1.3].
Catalogue: nt-con-poincar-duality-spectral-sequence. -/
structure PoincareDualitySpectralSequence (Λ : Type u) [Ring Λ] [HasExt.{u} (ModuleCat.{u} Λ)]
    (d : ℕ) (H : ℕ → ModuleCat.{u} Λ) (HBM : ℤ → AddCommGrpCat.{u}) where
  /-- The spectral sequence, from page `2`. -/ E : CohomologicalSpectralSequence AddCommGrpCat.{u} 2
  /-- `E₂^{j,k} ≅ Ext^j_Λ(H̃_k, Λ)`. -/
  e₂Iso : ∀ j k : ℕ, (E.page 2).X (j, k) ≅ AddCommGrpCat.of (Abelian.Ext (H k) (.of Λ Λ) j)
  /-- The abutment `L^n = H̃^BM_{2d-n}`. -/ abutment : E.Abutment fun n => HBM (2 * d - n)

/-- The §III.7 standing assumptions on a DVR `R`: complete, of characteristic `p ≠ 0`, with finite
residue field `k`; `X = Spec R`, `i = closedPointMap R`, `j = genericPointMap R K`, `K = Frac R`.
See more: milne-adt, §III.7, unnumbered, standing notation.
Catalogue: nt-not-standing-notation-for-iii-7-r-k-k-x-u-i-j. -/
structure IsDiscreteValuationRing.CompleteOfCharP (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (p : ℕ) : Prop where
  /-- `char R = p`. -/ charP : CharP R p
  /-- `p ≠ 0`. -/ ne_zero : p ≠ 0
  /-- `k` is finite. -/ finite_residueField : Finite (IsLocalRing.ResidueField R)
  /-- `R` is complete. -/ complete : IsAdicComplete (IsLocalRing.maximalIdeal R) R

/-- The closed point `i : Spec k ↪ Spec R` of a local ring `R` with residue field `k`.
See more: milne-adt, §III.7, unnumbered, standing notation.
Catalogue: nt-not-standing-notation-for-iii-7-r-k-k-x-u-i-j. -/
def AlgebraicGeometry.closedPointMap (R : Type u) [CommRing R] [IsLocalRing R] :
    Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

namespace Representation

variable {ℓ : ℕ} [Fact ℓ.Prime] {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ_[ℓ] V]
  [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]

/-- A `G`-stable `ℤ_ℓ`-lattice `T` in an `ℓ`-adic representation `V`: a finitely generated
`ℤ_ℓ`-submodule spanning `V` over `ℚ_ℓ`, mapped into itself by every `ρ(g)`.
See more: fontaine-ouyang, p. 10, unnumbered, prose and diagram.
Catalogue: nt-con-galois-stable-lattice. -/
structure StableLattice (ρ : Representation ℚ_[ℓ] G V) where
  /-- The lattice `T ⊆ V`. -/ carrier : Submodule ℤ_[ℓ] V
  /-- `T` is a lattice. -/ isLattice : carrier.IsLattice ℚ_[ℓ]
  /-- `T` is `G`-stable. -/ mapsTo : ∀ g, ∀ x ∈ carrier, ρ g x ∈ carrier

/-- The integral representation `ρ_T : G → Aut_{ℤ_ℓ}(T)`, `ρ_T(g) = ρ(g)|_T`.
See more: fontaine-ouyang, p. 10, unnumbered, prose and diagram.
Catalogue: nt-con-galois-stable-lattice. -/
def StableLattice.rep {ρ : Representation ℚ_[ℓ] G V} (T : ρ.StableLattice) :
    Representation ℤ_[ℓ] G T.carrier where
  toFun g := ((ρ g).restrictScalars ℤ_[ℓ]).restrict (T.mapsTo g)
  map_one' := LinearMap.ext fun x => Subtype.ext
    (show ρ 1 (x : V) = x by rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext
    (show ρ (g * h) (x : V) = ρ g (ρ h x) by rw [map_mul]; rfl)

end Representation
