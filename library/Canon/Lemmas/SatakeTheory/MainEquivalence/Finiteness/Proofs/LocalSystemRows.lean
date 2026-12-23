import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowCovectors
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowFiniteness
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.LocalSystemsGenerators

/-!
# Values at coherent summands of powers of direct images

Let `S` be an affine scheme with noetherian functions `R`.  Let a coherent sheaf on the product of
`S` and the stack of local systems be a summand of a power of the direct image of an affine scheme
with functions `B` of finite type over `R`, such that the functions in `B` act on the summand, after
the projection, as functions in `R`.  Then `R` acts on its value under functors from sheaves to
half-twisted crystals.  The covectors over `R` are covectors over `B`, and the cohomology modules on
charts are finitely generated over the operators and `R`.

## Main result

* `SatakeTheory.MainEquivalence.exists_rowAction`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne TensorProduct
  CategoryTheory.Triangulated.CompactThick LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped ModuleCat
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open SatakeTheory.CoarseFunctor.Joint (chartCohomology chartRestriction chartAction)
open DerivedGeometry.ClassicalPrestack (Covector)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor LanglandsTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap TensorProduct.Algebra.module

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} (hH : HopfAlgebra.IsReductive k H)
  (hHd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (a : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c)
  [(e ⋙ onGerbe L).Linear k]
  {S : Prestack k} {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) (hR : S.proj.app _ x =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k R)))
  (f : R ≃ₐ[k] End (unitObject S))
  {push : StableHomotopy (isStableCategory_qcoh (prod S (localSystems X BG))) ⥤
    StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
  (adj : hoPull (prod.snd S (localSystems X BG)) ⊣ push)

include hH hHd hη hc a hx hR adj in
/-- **The values at coherent summands of powers of direct images.** -/
theorem exists_rowAction {b : ℤ}
    (he : ∀ M, connectiveHo (localSystems X BG) M → ∀ (w : (squareRootGerbe L).obj)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
      (squareRootGerbe L).HasInfinitesimalLifting w → ∀ m > b,
        IsZero ((chartCohomology w m).obj ((onGerbe L).obj (e.obj M))))
    {E : StableHomotopy (isStableCategory_qcoh (prod S (localSystems X BG)))}
    (hE : ∀ y, IsSmoothPoint (localSystems X BG) y →
      noetherianSheaves hm (prod S (pointSlice (localSystems X BG) y))
        ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase (localSystems X BG) y))).obj
          ((toColours hm _).obj E)))
    (hE' : ∀ y, IsSmoothPoint (localSystems X BG) y → ∃ l : ℤ, ∀ m < l,
      ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice (localSystems X BG) y))))⟦m⟧ ⟶
        (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase (localSystems X BG) y))).obj
          ((toColours hm _).obj E), f = 0)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType R B] (F : AffineFamily (localSystems X BG) B)
    {p : F.base ⟶ prod S (localSystems X BG)} (hp : p ≫ prod.snd S (localSystems X BG) = F.map)
    (hf : ∀ r, pullFunction (p ≫ prod.fst S (localSystems X BG)) (f r) =
      F.functions (algebraMap R B r)) (D : DirectImage p) {n : ℕ}
    {ι : E ⟶ ⨁ fun _ : Fin n => D.sheaf} {π : (⨁ fun _ : Fin n => D.sheaf) ⟶ E} (h : ι ≫ π = 𝟙 E)
    (ρ : B →ₗ[R] R) (hρ : ρ 1 = 1) (h' : ∀ b, ι ≫ biproduct.map (fun _ =>
      (D.scalar (F.functions b)).asHom) ≫ π = ι ≫ biproduct.map (fun _ =>
        (D.scalar (F.functions (algebraMap R B (ρ b)))).asHom) ≫ π) :
    ∃ α : R →ₐ[k] End ((onGerbe L).obj (e.obj (push.obj E))),
      (∀ r, α r = (onGerbe L).map (e.map (push.map (prodFunctions hm f.toAlgHom E r).asHom))) ∧
      (∀ β : B →ₐ[k] End ((onGerbe L).obj (e.obj F.image)),
        (∀ b, β b = (onGerbe L).map (e.map (F.push.map (F.functions b)))) →
          ∀ ⦃x : (squareRootGerbe L).obj⦄ (ξ : Covector x), IsCovectorOf α ξ → IsCovectorOf β ξ) ∧
      ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w → ∀ {m : ℕ}
          (t : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin m)) (i : ℤ),
          letI := ModuleCat.actionModule (chartAction α t i)
          haveI := ModuleCat.isScalarTower_actionModule (chartAction α t i)
          haveI := ModuleCat.smulCommClass_actionModule (chartAction α t i)
          Module.Finite (R ⊗[k] differentialOperators k ((squareRootGerbe L).p.obj w))
            ((chartCohomology w i).obj ((onGerbe L).obj (e.obj (push.obj E)))) := by
  have : Algebra.Smooth k Hd := hHd.1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : push.Additive := adj.right_adjoint_additive
  have : push.Linear k :=
    ⟨fun f r => (adj.homEquiv _ _).symm.injective (by simp [Adjunction.homEquiv_counit])⟩
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (preservesSmallColimits_halfTwisted_ι L)
  have : e.Additive := a.left_adjoint_additive
  let α := ((push ⋙ e ⋙ onGerbe L).mapEndAlgHom (k := k) E).comp (prodFunctions hm f.toAlgHom E)
  refine ⟨α, fun r => rfl, fun β hβ x ξ hξ => isCovectorOf_of_rows hm f.toAlgHom adj F hp hf D h ρ
    hρ h' (fun _ => rfl) hβ hξ, fun w _ hw m t i => ?_⟩
  exact finite_chartCohomology_push hH hw hc a hx hR f adj t i
    (isPerfectArtinStack_localSystems hHd hη)
    (isQuasiSmoothStack_and_atlas_localSystems X hHd BG η hη).1
    (hasSmoothGenerators_localSystems hHd hη) (fun M hM m hm => he M hM w hw m hm) hE hE' α
    fun _ => rfl

end SatakeTheory.MainEquivalence

end
