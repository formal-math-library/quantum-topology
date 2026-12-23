import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.DModule.IntermediatePairDual
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasUntwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ExponentialModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PulledProducts

/-!
# The module of the inverse of an exponential crystal

Crystals of rank one on a chart are functions with a connection, and the connections of tensor
products are the sums.  So the inverse of the pullback of the exponential crystal along a function
`t` has the connection `d - dt`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_inverseExponentialModule`: the module of the inverse.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  Simplicial SSet TensorProduct SatakeTheory.Transforms
open DerivedCategory (homologyFunctor singleFunctor singleFunctorCompHomologyFunctorIso)
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (functionsModule functionsMap)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k : Type u} [Field k]

section Line

variable {R : Type u} [CommRing R] [Algebra k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))

/-- The module `E` is the functions with the connection `d + a`: it is free on one generator, on
which the partial derivatives are the functions `a`. -/
private def IsLine (E : ModuleCat.{u} (differentialOperators k R)) (a : Fin n → R) : Prop :=
  ∃ g : E, (∀ y : E, ∃! r : R, r • g = y) ∧ ∀ j, c.derivOperator j • g = a j • g

variable {c} {M N T : ModuleCat.{u} (differentialOperators k R)} {a b : Fin n → R}

/-- Modules isomorphic to functions with a connection. -/
private theorem IsLine.of_iso (h : IsLine c N a) (i : M ≅ N) : IsLine c M a := by
  obtain ⟨g, hg, ha⟩ := h
  refine ⟨i.inv g, fun y => ?_, fun j => ?_⟩
  · have h1 (r : R) : r • i.inv g = y ↔ r • g = i.hom y := by
      rw [← i.toLinearEquiv.apply_eq_iff_eq]
      refine Eq.congr ?_ rfl
      exact ((functionsMap i.hom).map_smul r _).trans
        (congrArg (r • ·) (i.toLinearEquiv.apply_symm_apply g))
    exact (existsUnique_congr h1).2 (hg (i.hom y))
  · exact (i.inv.hom.map_smul _ g).symm.trans ((congrArg i.inv (ha j)).trans
      ((functionsMap i.inv).map_smul (a j) g))

/-- A module is its tensor product with the functions. -/
private theorem exists_addEquiv_of_isOperatorProduct {τ : M →+ N →+ T} (hτ : IsOperatorProduct τ)
    {g : N} (hg : ∀ y : N, ∃! r : R, r • g = y) : ∃ θ : M ≃+ T, ∀ m, θ m = τ m g := by
  let b : R ≃ₗ[R] N := .ofBijective (LinearMap.toSpanSingleton R N g)
    ((Function.bijective_iff_existsUnique _).2 hg)
  obtain ⟨e, he⟩ := hτ.exists_equiv
  exact ⟨((TensorProduct.rid R M).symm ≪≫ₗ TensorProduct.congr (.refl _ _) b).toAddEquiv.trans e,
    fun m => (he m (b 1)).trans (congrArg (τ m) (one_smul R g))⟩

/-- Dividing by functions with a connection subtracts the connection. -/
private theorem IsLine.of_isOperatorProduct {τ : M →+ N →+ T} (hτ : IsOperatorProduct τ)
    (hN : IsLine c N a) (hT : IsLine c T b) : IsLine c M (b - a) := by
  obtain ⟨g, hg, ha⟩ := hN
  obtain ⟨g', hg', hb⟩ := hT
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_isOperatorProduct hτ hg
  have hs (r : R) (m : M) : θ (r • m) = r • θ m := by
    rw [hθ, hθ, hτ.map_smul_left]
  refine ⟨θ.symm g', fun y => ?_, fun j => θ.injective ?_⟩
  · have h1 (r : R) : r • θ.symm g' = y ↔ r • g' = θ y := by
      rw [← θ.apply_eq_iff_eq, hs, θ.apply_symm_apply]
    exact (existsUnique_congr h1).2 (hg' (θ y))
  · have h1 : c.derivOperator j • θ (θ.symm g') = θ (c.derivOperator j • θ.symm g') +
        a j • θ (θ.symm g') := by
      rw [hθ, hθ, hτ.leibniz (P := c.derivOperator j) (c.deriv j).leibniz, ha, hτ.map_smul_right]
    rw [θ.apply_symm_apply, hb] at h1
    rw [hs, θ.apply_symm_apply, Pi.sub_apply, sub_smul, h1, add_sub_cancel_right]

end Line

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Connection

variable {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n))

/-- On the chart the crystal `K` is the functions with the connection `d + a`. -/
private def HasConnection (K : Crystals X) (a : Fin n → X.p.obj w) : Prop :=
  ∃ E, IsLine c E a ∧
    Nonempty ((chartComplex w).obj ((Crystals.toStable X).obj K) ≅ (singleFunctor _ 0).obj E)

open MonoidalCategory in
/-- Dividing by a crystal of rank one subtracts its connection. -/
private theorem HasConnection.of_tensor_iso {N F G : Crystals X} {a b : Fin n → X.p.obj w}
    (hN : HasConnection c N a) (hG : HasConnection c G b) (i : N ⊗ F ≅ G) :
    HasConnection c F (b - a) := by
  obtain ⟨E, hE, ⟨β⟩⟩ := hN
  obtain ⟨E', hE', ⟨β'⟩⟩ := hG
  obtain ⟨g, hg, -⟩ := id hE
  have hp : Module.Projective (X.p.obj w) E := .of_equiv (.ofBijective
    (LinearMap.toSpanSingleton (X.p.obj w) E g) ((Function.bijective_iff_existsUnique _).2 hg))
  let κ (l : ℤ) : (pointCohomology w l).obj (N ⊗ F) ≅
      (homologyFunctor _ l).obj ((singleFunctor _ 0).obj E') :=
    (pointCohomology w l).mapIso i ≪≫ (homologyFunctor _ l).mapIso β'
  have hτ (l : ℤ) : ∃ τ : (pointCohomology w l).obj F →+ E →+ (pointCohomology w l).obj (N ⊗ F),
      IsOperatorProduct τ := by
    obtain ⟨τ, -, hτ⟩ := exists_tensorProducts c (J := Discrete PUnit.{1})
      (M := (Functor.const _).obj N) (κ := (Functor.const _).obj E) (fun _ => hp)
      (Discrete.natIso fun _ => β) (add_zero l)
    exact ⟨τ ⟨⟨⟩⟩ F, hτ ⟨⟨⟩⟩ F⟩
  refine ⟨(pointCohomology w 0).obj F, ?_,
    DerivedCategory.nonempty_iso_singleFunctor_homology _ fun l hl => ?_⟩
  · obtain ⟨τ, hτ⟩ := hτ 0
    exact hE.of_isOperatorProduct hτ
      (hE'.of_iso (κ 0 ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app E'))
  · obtain ⟨τ, hτ⟩ := hτ l
    obtain ⟨θ, -⟩ := exists_addEquiv_of_isOperatorProduct hτ hg
    have h1 : IsZero ((homologyFunctor _ l).obj ((singleFunctor _ 0).obj E')) :=
      hl.lt_or_gt.elim ((DerivedCategory.isGE_iff _ 0).1 inferInstance l)
        ((DerivedCategory.isLE_iff _ 0).1 inferInstance l)
    have := ModuleCat.subsingleton_of_isZero (h1.of_iso (κ l))
    have h2 := θ.toEquiv.subsingleton
    exact ModuleCat.isZero_of_iff_subsingleton.2 h2

end Connection

variable {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {X : ClassicalPrestack k} (ψ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)

include he

/-- The pullback of the exponential crystal along `t` is the functions with the connection
`d + dt`. -/
private theorem hasConnection_pullback (w : X.obj) [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    HasConnection c ((Crystals.ofStable X).obj (hoObj ((underlyingPullback (deRhamMap ψ)).app _ e)))
      fun j => c.deriv j (lineValue ψ w) := by
  obtain ⟨E, g, ⟨β⟩, hg, hd⟩ := exists_exponentialModule he.1 c (lineValue ψ w)
  refine ⟨E, ⟨g, hg, hd⟩, ?_⟩
  let b : (affineLine k).obj := affineLine.point k (X.p.obj w) (lineValue ψ w)
  have : Algebra.Smooth k ((affineLine k).p.obj b) := ‹_›
  let m : b ⟶ ψ.obj w := ⟨eqToHom (ψ.w_obj w).symm, by
    have h : eqToHom (ψ.w_obj w) ≫ eqToHom (ψ.w_obj w).symm = 𝟙 _ := by simp
    exact congr(($h).hom (affineLine.coord k (ψ.obj w)))⟩
  have hm : imageMap ψ m = (affineLine k).p.map (𝟙 b) :=
    eqToHom_trans (ψ.w_obj w).symm (ψ.w_obj w)
  obtain ⟨i⟩ := nonempty_chartComplex_map_iso ψ m (hoObj e)
  rw [hm] at i
  obtain ⟨i'⟩ := nonempty_chartComplex_iso (𝟙 b)
  let u := (Crystals.ofStable X).asEquivalence.unitIso.app
    (hoObj ((underlyingPullback (deRhamMap ψ)).app _ e))
  let v := (crystal k (X.p.obj w)).asEquivalence.unitIso.app ((singleFunctor _ 0).obj E)
  exact ⟨(chartComplex w).mapIso u.symm ≪≫ i.symm ≪≫ i'.app (hoObj e) ≪≫
    (crystal k (X.p.obj w)).inv.mapIso β.symm ≪≫ v.symm⟩

/-- **The module of the inverse of an exponential crystal** along `t` is the functions with the
connection `d - dt`. -/
theorem exists_inverseExponentialModule {x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x (SSet.const ((underlyingPullback (deRhamMap ψ)).app _ e) :
      Δ[0] ⟶ QCoh X.deRham) (SSet.const (structureSheaf X.deRham))) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    ∃ (E : ModuleCat.{u} (differentialOperators k (X.p.obj w))) (g : E),
      Nonempty ((chartComplex w).obj (hoObj x) ≅ (singleFunctor _ 0).obj E) ∧
      (∀ y : E, ∃! r : X.p.obj w, mulOperator (k := k) r • g = y) ∧
      ∀ j, c.derivOperator j • g = -(mulOperator (k := k) (c.deriv j (lineValue ψ w)) • g) := by
  have := quasicategory_dgAlgebra k
  have hN := hasConnection_pullback he ψ w c
  have h1 := hN.of_tensor_iso c hN (MonoidalCategory.rightUnitor _)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨i⟩ := hx.nonempty_objColour_iso hq
  obtain ⟨j⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit
    ((Prestack.isUnitVertex_structureSheaf X.deRham).isUnitObject
      (Prestack.isSymmetricMonoidal_qcohProj hq X.deRham))
  obtain ⟨E, ⟨g, hg, hd⟩, ⟨β⟩⟩ := hN.of_tensor_iso (F := (Crystals.ofStable X).obj (hoObj x)) c h1
    (i ≪≫ j)
  refine ⟨E, g, ⟨(chartComplex w).mapIso ((Crystals.ofStable X).asEquivalence.unitIso.app _) ≪≫ β⟩,
    hg, fun j => (hd j).trans ?_⟩
  rw [sub_self, zero_sub, Pi.neg_apply, neg_smul]
  rfl

end SatakeTheory.CoarseFunctor.Joint

end
