import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints

/-!
# Affine prestacks over the stack of local systems

An affine prestack that maps to the stack of local systems by a left fibration has an initial point
over the point of a bundle with connection in the classifying family, when its algebra is discrete.
The slice under the point of such a bundle receives a map from every affine prestack with the
algebra of the bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_bundle_of_isStronglyInitial`
* `SatakeTheory.MainEquivalence.exists_pointSlice_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral
open ClassicalLanglands (LocalSystemPoint)
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {K L D A : SSet.{u}} [Quasicategory A] {p : D ⟶ A}

/-- Homotopies over invertible ones have invertible components. -/
theorem nonempty_iso_of_homotopy [Quasicategory D] (hp : leftFibrations p) {h : K ⊗ Δ[1] ⟶ D}
    {f g : K ⟶ D} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) {m : K ⟶ L} {G : L ⊗ Δ[1] ⟶ A}
    (hG : IsInvertibleTransformation G) (hh : h ≫ p = m ▷ Δ[1] ≫ G) (x : K _⦋0⦌) :
    Nonempty (hoObj (f.app _ x) ≅ hoObj (g.app _ x)) := by
  have he : D.IsInvertibleEdge (MapEdge.component h h₀ h₁ x).edge := hp.isInvertibleEdge_of_map (by
    change A.IsInvertibleEdge (p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ h)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hh, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hG _))
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class (MapEdge.component h h₀ h₁ x)).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).2 he))⟩

/-- A strongly initial point of a left fibration moves to every equivalent point of the base. -/
theorem exists_isStronglyInitial_of_iso (hp : leftFibrations p) {x : D _⦋0⦌}
    (hx : IsStronglyInitial x) {a : A _⦋0⦌} (i : hoObj (p.app _ x) ≅ hoObj a) :
    ∃ y, IsStronglyInitial y ∧ p.app _ y = a := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨y, -, hy, hya, -⟩ := leftFibrations.exists_isStronglyInitial_of_invertible hp hx rfl e
    ((isInvertibleEdge_iff_isIso_class e).2 (he ▸ i.isIso_hom)).nonempty_invStruct
  exact ⟨y, hy, hya⟩

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}

variable {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}

section Points

variable (hg : IsComparedBundlePoints ψ ρ hρ f g) {S : Prestack k} {w : S.points _⦋0⦌}
  (hw : IsStronglyInitial w) {σ : S ⟶ localSystems X BG} (hσ : leftFibrations (Hom.points σ))

include hg hσ hw

/-- An affine prestack over the point of a bundle has an initial point over the bundle. -/
theorem exists_isStronglyInitial_bundlePoint
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (i : hoObj ((Hom.points σ).app (op ⦋0⦌) w) ≅ hoObj (bundlePoint g A)) :
    ∃ v, IsStronglyInitial v ∧ (Hom.points σ).app (op ⦋0⦌) v =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm (allBundlesObj A)) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  have := hq.innerFibration
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_innerFibration (localSystems X BG).proj
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  obtain ⟨G, L, -, -, hG, hL, h₀, h₁⟩ := hg.comparison
  obtain ⟨j⟩ := nonempty_iso_of_homotopy hq h₀ h₁ hG hL (ComposableArrows.mk₀ (allBundlesObj A))
  exact exists_isStronglyInitial_of_iso hσ hw (i ≪≫ j.symm)

/-- An affine prestack over the stack of local systems has an initial point over a bundle. -/
theorem exists_bundle_of_isStronglyInitial {T : CommAlgCat.{u} k}
    (hT : S.proj.app (op ⦋0⦌) w = constantVertex T) :
    ∃ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : A.toBunPoint.algebra = T)
      (v : S.points _⦋0⦌), IsStronglyInitial v ∧ (Hom.points σ).app (op ⦋0⦌) v =
        f.left.app (op ⦋0⦌) (nerveEquiv.symm (allBundlesObj A)) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  have := hq.innerFibration
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_innerFibration (localSystems X BG).proj
  have hσw : (localSystems X BG).proj.app (op ⦋0⦌) ((Hom.points σ).app (op ⦋0⦌) w) =
      constantVertex T :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj σ) (op ⦋0⦌)) w).trans hT
  obtain ⟨A, hA, r, hr⟩ := hg.exists_edge_bundlePoint hσw
  have he : (localSystems X BG).points.IsInvertibleEdge r.edge := hq.isInvertibleEdge_of_map
    (hr ▸ InfinityCat.isInvertibleEdge_σ _)
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_bundlePoint hg hw hσ (A := A)
    (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class r).1
      ((InfinityCat.isInvertibleEdge_iff_edge _).2 he)))
  exact ⟨A, hA, v, hv⟩

end Points

/-- **The slice under the point of a bundle** receives a map from every affine prestack with the
algebra of the bundle. -/
theorem exists_pointSlice_map (hg : IsComparedBundlePoints ψ ρ hρ f g)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {S : Prestack k}
    {w : S.points _⦋0⦌} (hw : IsStronglyInitial w) (hA : S.proj.app (op ⦋0⦌) w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra)) :
    ∃ (e : (pointSlice (localSystems X BG) (bundlePoint g A)).points _⦋0⦌)
      (r : S ⟶ pointSlice (localSystems X BG) (bundlePoint g A)), IsStronglyInitial e ∧
        (Hom.points r).app (op ⦋0⦌) w = e ∧
        (Hom.points (r ≫ pointSlice.toBase _ (bundlePoint g A))).app (op ⦋0⦌) w =
          f.left.app (op ⦋0⦌) (nerveEquiv.symm (allBundlesObj A)) := by
  have := pointSlice.quasicategory_base (localSystems X BG)
  obtain ⟨e, he, hef⟩ := exists_isStronglyInitial_bundlePoint hg
    (HomInitial.isStronglyInitial_identity (bundlePoint g A))
    (pointSlice.leftFibrations_points (localSystems X BG) (bundlePoint g A))
    (eqToIso (congrArg hoObj (pointSlice.toBase_identityPoint _ (bundlePoint g A))))
  have hpe : (pointSlice (localSystems X BG) (bundlePoint g A)).proj.app (op ⦋0⦌) e =
      S.proj.app (op ⦋0⦌) w := by
    refine Eq.trans ?_ hA.symm
    refine (congrArg ((localSystems X BG).proj.app (op ⦋0⦌)) hef).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) _
  obtain ⟨r, hr, hrw⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice (localSystems X BG) (bundlePoint g A)).property S.proj hw e hpe
  refine ⟨e, ObjectProperty.homMk (Over.homMk r hr), he, hrw, ?_⟩
  exact (congrArg ((Hom.points (pointSlice.toBase _ (bundlePoint g A))).app (op ⦋0⦌)) hrw).trans hef

end SatakeTheory.MainEquivalence
