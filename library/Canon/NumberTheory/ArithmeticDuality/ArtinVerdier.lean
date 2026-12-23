import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

universe w w' v u
open CategoryTheory Limits Opposite Abelian
open scoped MonObj

noncomputable section
local notation "ℚ/ℤ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace CategoryTheory
variable {C : Type u} [Category.{v} C]

/-- The presheaf `Hom(F, G) : X ↦ Hom(F|_{C/X}, G|_{C/X})` of abelian presheaves.
See more: milne-adt, §4, unnumbered (prose before Proposition 4.13), p. 195.
Catalogue: nt-not-duals-f-d-of-a-sheaf-and-m-d-of-a-galois-module. -/
def presheafHomAb (F G : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Cᵒᵖ ⥤ AddCommGrpCat.{max u v w} where
  obj X := AddCommGrpCat.of ((Over.forget X.unop).op ⋙ F ⟶ (Over.forget X.unop).op ⋙ G)
  map f := AddCommGrpCat.ofHom
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj (Over.map f.unop).op).mapAddHom
  map_id X := AddCommGrpCat.ext fun φ => ConcreteCategory.congr_hom ((presheafHom F G).map_id X) φ
  map_comp f g := AddCommGrpCat.ext fun φ =>
    ConcreteCategory.congr_hom ((presheafHom F G).map_comp f g) φ

/-- The sheaf `Hom(F, G)`; for `G = G_m` the dual `F^D = Hom(F, G_m)`, on `U_fl` Milne's `F^D`.
See more: milne-adt, §4, unnumbered (prose before Proposition 4.13), p. 195.
See more: milne-adt, Theorem 3.1, statement (§III.3), p. 252.
Catalogue: nt-not-duals-f-d-of-a-sheaf-and-m-d-of-a-galois-module.
Catalogue: nt-con-the-dual-sheaf-f-d-for-a-constructible-sheaf-on-an-open-subs. -/
def Sheaf.homAb {J : GrothendieckTopology C} (F G : Sheaf J AddCommGrpCat.{max u v}) :
    Sheaf J AddCommGrpCat.{max u v} :=
  ⟨presheafHomAb F.1 G.1, (Presheaf.isSheaf_iff_isSheaf_forget (J := J)
    (P' := presheafHomAb F.1 G.1) (s := forget AddCommGrpCat)).2 (G.2.hom F.1)⟩

/-- The functor `G ↦ Hom(F, G)` on abelian sheaves, by postcomposition.
See more: milne-adt, Corollary 3.3, prose, p. 177.
Catalogue: nt-def-dual-complex-f-d-rhom-f-g-m. -/
def Sheaf.homAbFunctor {J : GrothendieckTopology C} (F : Sheaf J AddCommGrpCat.{max u v}) :
    Sheaf J AddCommGrpCat.{max u v} ⥤ Sheaf J AddCommGrpCat.{max u v} where
  obj G := F.homAb G
  map g := ObjectProperty.homMk
    { app X := AddCommGrpCat.ofHom
        (Preadditive.rightComp _ (Functor.whiskerLeft (Over.forget X.unop).op g.1))
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G ↦ Hom(F, G)` sends zero morphisms to zero morphisms.
See more: milne-adt, Corollary 3.3, prose, p. 177.
Catalogue: nt-def-dual-complex-f-d-rhom-f-g-m. -/
instance Sheaf.homAbFunctor_preservesZeroMorphisms {J : GrothendieckTopology C}
    (F : Sheaf J AddCommGrpCat.{max u v}) : (Sheaf.homAbFunctor F).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The dual complex `F^D = RHom(F, G_m) = Hom^•(F, I^•)`, `I^•` an injective resolution of
`G_m` (lifted to `AddCommGrpCat.{max u v}`, see the module note on universes).
See more: milne-adt, Corollary 3.3, prose, p. 177.
Catalogue: nt-def-dual-complex-f-d-rhom-f-g-m. -/
def Sheaf.dualComplex {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max u v}]
    [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{max u v})]
    (F : Sheaf J AddCommGrpCat.{max u v}) {Gm : Sheaf J AddCommGrpCat.{max u v}}
    (R : InjectiveResolution Gm) : DerivedCategory (Sheaf J AddCommGrpCat.{max u v}) :=
  DerivedCategory.Q.obj (((Sheaf.homAbFunctor F).mapHomologicalComplex _).obj R.cochainComplex)

/-- The presheaf `X ↦ Hom(X, G)` of a commutative group object `G`, written additively.
See more: milne-adt, §4, p. 191, prose ('Tori').
Catalogue: nt-def-character-group-sheaf-of-a-torus. -/
def yonedaAdditiveObj [CartesianMonoidalCategory C] [BraidedCategory C] (G : CommGrp C) :
    Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj X := AddCommGrpCat.of (Additive (X.unop ⟶ G.X))
  map φ := AddCommGrpCat.ofHom
    { toFun f := Additive.ofMul (φ.unop ≫ f.toMul)
      map_zero' := MonObj.comp_one φ.unop
      map_add' f g := MonObj.comp_mul φ.unop f.toMul g.toMul }
  map_id _ := AddCommGrpCat.ext fun _ => Category.id_comp _
  map_comp _ _ := AddCommGrpCat.ext fun _ => Category.assoc _ _ _

namespace Sheaf
variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- `Ext^r_X(F, G) × H^s_x(X, F) → H^{s+r}_x(X, G)`: Yoneda composition with `Ext^s(i_*ℤ, F)`.
See more: milne-adt, §III.1, unnumbered, prose (before Theorem 1.3), p. 233.
Catalogue: nt-con-identification-of-the-ext-pairing-with-a-pairing-into-cohomo. -/
def extSupportPairing {U T : C} (j : U ⟶ T) (F G : Sheaf J AddCommGrpCat.{v}) (r s n : ℕ)
    (h : s + r = n) :
    Ext F G r →+ cohomologyWithSupports j F s →+ cohomologyWithSupports j G n :=
  (Ext.bilinearComp (supportSheaf j) F G s r n h).flip

/-- `H^r(X, N^D) × H^s_x(X, N) → ℚ/ℤ`, `s + r = 3`, `⟨a, y⟩ = tr(e(a) · y)`, with `e`
the edge map `H^r(X, N^D) → Ext^r_X(N, G_m)` (`N^D` the Cartier dual) and
`tr : H^3_x(X, G_m) → ℚ/ℤ`.
`ND` is a free argument: `N.homAb Gm` lives in `AddCommGrpCat.{max u v}`, while `H^r` and `H^s_x`
need the coefficient universe `v` of `N`; on the sites concerned (`u = v + 1`) the two differ.
`N^D` is supplied as a sheaf `ND` in universe `v` (Cartier duality gives it as a representable
sheaf) together with its edge map; the edge map is where the pairing `N^D × N → G_m` enters.
See more: milne-adt, §III.1, unnumbered, prose (before Theorem 1.3), p. 233.
Catalogue: nt-con-local-duality-pairing-h-r-x-n-d-hx-3-r-x-n-q-z-for-a-finite. -/
def localDualityPairing {U T : C} (j : U ⟶ T) {N ND Gm : Sheaf J AddCommGrpCat.{v}}
    (r s : ℕ) (h : s + r = 3) (edge : ND.H r →+ Ext N Gm r)
    (tr : cohomologyWithSupports j Gm 3 →+ ℚ/ℤ) :
    ND.H r →+ cohomologyWithSupports j N s →+ ℚ/ℤ :=
  (AddMonoidHom.compHom tr).comp ((extSupportPairing j N Gm r s 3 h).comp edge)

end Sheaf

/-- The trace `H^3_x(X_fl, G_m) → ℚ/ℤ`: the étale trace `t` after `c⁻¹`, for the
comparison isomorphism `c : H^3_x(X_et, G_m) ≅ H^3_x(X_fl, G_m)`.
See more: milne-adt, §III.1, unnumbered, prose (before Theorem 1.3), p. 233.
Catalogue: nt-con-canonical-trace-map-hx-3-xfl-gm-q-z. -/
def Sheaf.flatSupportTrace {Jet Jfl : GrothendieckTopology C}
    [HasSheafify Jet AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf Jet AddCommGrpCat.{v})]
    [HasSheafify Jfl AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf Jfl AddCommGrpCat.{v})]
    {U T : C} (j : U ⟶ T) {Get : Sheaf Jet AddCommGrpCat.{v}}
    {Gfl : Sheaf Jfl AddCommGrpCat.{v}}
    (c : cohomologyWithSupports j Get 3 ≃+ cohomologyWithSupports j Gfl 3)
    (t : cohomologyWithSupports j Get 3 →+ ℚ/ℤ) :
    cohomologyWithSupports j Gfl 3 →+ ℚ/ℤ :=
  t.comp c.symm.toAddMonoidHom
end CategoryTheory

/-- The dual `M^D = Hom(M, K_s^×)` of a `Gal(K_s/K)`-module `M`, with `(gf)(m) = g f(g⁻¹m)`.
See more: milne-adt, §4, unnumbered (prose before Proposition 4.13), p. 195.
Catalogue: nt-not-duals-f-d-of-a-sheaf-and-m-d-of-a-galois-module. -/
abbrev Rep.unitsDual (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) : Rep.{u} ℤ (Ks ≃ₐ[K] Ks) :=
  (Rep.ihom M).obj (Rep.ofAlgebraAutOnUnits K Ks)

namespace NumberField
open IsDedekindDomain WithZero
/-- Traces `H S ≅ ℚ/ℤ`, `H S = H^3_c(U_S, G_m)`, `U_S = Spec 𝒪_K ∖ S`, compatible with
`res` (`V ⊆ U`) and, via `Br(K_v) → H^3_c` (`locFin`, `locInf`, places `v ∉ U_S`), with
the local invariants. `H`, `res`, `locFin` and `locInf` are arbitrary parameters (the true
groups and maps need `RΓ_c` functoriality and a `G_m` sheaf): this is the type of trace data on
such a family.
See more: milne-adt, §3, prose (from (2.6) and its proof), p. 176.
Catalogue: nt-con-trace-map-hc-3-u-g-m-q-z-and-its-compatibilities. -/
structure CompactSupportTraceSystem (K : Type) [Field K] [NumberField K]
    (H : Finset (HeightOneSpectrum (𝓞 K)) → Type*) [∀ S, AddCommGroup (H S)]
    (res : ∀ {S T : Finset (HeightOneSpectrum (𝓞 K))}, S ⊆ T → H T →+ H S)
    (locFin : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)),
      v ∈ S → BrauerGroup.{0, 0} (v.adicCompletion K) → H S)
    (locInf : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (w : InfinitePlace K),
      BrauerGroup.{0, 0} w.Completion → H S) where
  /-- The trace isomorphism `H^3_c(U_S, G_m) ≅ ℚ/ℤ`. -/
  trace (S : Finset (HeightOneSpectrum (𝓞 K))) : H S ≃+ ℚ/ℤ
  /-- Compatibility with `H^3_c(V, G_m) → H^3_c(U, G_m)`. -/
  trace_res {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) (x : H T) :
    trace S (res h x) = trace T x
  /-- At a finite place `v ∉ U_S`, `tr ∘ (Br(K_v) → H^3_c) = inv_v`. -/
  trace_locFin (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∈ S) (β : BrauerGroup.{0, 0} (v.adicCompletion K)) : trace S (locFin S v hv β) =
      BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) β
  /-- At an infinite place `w`, `tr ∘ (Br(K_w) → H^3_c) = inv_w`. -/
  trace_locInf (S : Finset (HeightOneSpectrum (𝓞 K))) (w : InfinitePlace K)
    (β : BrauerGroup.{0, 0} w.Completion) : trace S (locInf S w β) = β.archimedeanInvariant
end NumberField

namespace AlgebraicGeometry.GroupScheme
/-- A torus over `Y`: a commutative group scheme which, after base change along a finite étale
surjective `Y' → Y`, is isomorphic to `G_m^n = Spec O_{Y'}[ℤ^n]` for some `n`.
See more: milne-adt, §4, p. 191, prose ('Tori').
Catalogue: nt-def-algebraic-torus-3. -/
def IsTorus {Y : Scheme.{u}} (G : CommGrp (Over Y)) : Prop :=
  ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), IsFinite f ∧ Etale f ∧ Surjective f ∧ ∃ n : ℕ,
    Nonempty ((Over.pullback f).mapCommGrp.obj G ≅ (Over.pullback Y'.toSpecΓ).mapCommGrp.obj
      ⟨(Spec (.of (MonoidAlgebra Γ(Y', ⊤) (Multiplicative (Fin n → ℤ))))).asOver
        (Spec Γ(Y', ⊤))⟩)

/-- The presheaf of characters `X^*(T) : V ↦ Hom_V(T, G_m)` on the big site over `U`:
homomorphisms `T ×_U V → G_m ×_U V` of group functors over `V`; `characterSheaf` is the sheaf.
See more: milne-adt, §4, p. 191, prose ('Tori').
Catalogue: nt-def-character-group-sheaf-of-a-torus. -/
def characterPresheaf {U : Scheme.{u}} (T : CommGrp (Over U)) :
    (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  presheafHomAb (yonedaAdditiveObj T) (yonedaAdditiveObj (mu U 0))

/-- The functor of points `V ↦ Hom_U(V, G)` of a commutative group scheme `G` over `U`, as an
abelian sheaf on the big fppf site over `U` (the fppf topology is subcanonical), lifted to
`AddCommGrpCat.{u + 1}` so that `Sheaf.homAb` applies.
See more: milne-adt, §4, p. 191, prose ('Tori').
Catalogue: nt-def-character-group-sheaf-of-a-torus. -/
def pointsSheaf {U : Scheme.{u}} (G : CommGrp (Over U)) :
    Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
    ⟨yonedaAdditiveObj G, Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) <|
      (isSheaf_iff_isSheaf_of_type _ _).2 <|
        GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj G.X)⟩

/-- The sheaf of characters `X^*(T) = Hom(T, G_m)` on the big fppf site over `U`:
`V ↦ Hom_V(T ×_U V, G_m ×_U V)`, the Hom sheaf of the functors of points of `T` and
`G_m = mu U 0`; its underlying presheaf is `characterPresheaf T` up to `ULift`.
See more: milne-adt, §4, p. 191, prose ('Tori').
Catalogue: nt-def-character-group-sheaf-of-a-torus. -/
def characterSheaf {U : Scheme.{u}} (T : CommGrp (Over U)) :
    Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1} :=
  Sheaf.homAb (pointsSheaf T) (pointsSheaf (mu U 0))
end AlgebraicGeometry.GroupScheme
