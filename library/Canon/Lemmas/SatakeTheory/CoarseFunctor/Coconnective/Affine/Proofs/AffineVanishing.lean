import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothVanishing
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ContractingCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow

/-!
# Maps to crystals in high degrees on affine schemes of finite type

Let an affine scheme of finite type map to a smooth affine scheme with coordinates.  There are no
maps from a crystal on it bounded at smooth charts to the pullbacks of crystals in high degrees, and
how high depends on the bound only: the scheme is closed in an affine space over the smooth one.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_pullback`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- The map of points of a map of schemes. -/
abbrev schemeMap {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (schemePrestack Y).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map g)

/-- Maps of points of affine schemes are those of maps of algebras. -/
theorem exists_eq_schemeMap {R C : CommAlgCat.{u} k}
    (H : (schemePrestack (specOver C)).toBasedCategory ⥤ᵇ
      (schemePrestack (specOver R)).toBasedCategory) :
    ∃ f : R ⟶ C, H = schemeMap ((algSpec (CommRingCat.of k)).map f.op) := by
  let S := Scheme.schemePoints (CommRingCat.of k)
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let x₀ : (schemePrestack (specOver C)).obj := (S.obj (specOver C)).elementsMk C (𝟙 (specOver C))
  let g : specOver C ⟶ specOver R := ClassicalPrestack.valueAt H x₀
  refine ⟨(F.preimage g).unop, ClassicalPrestack.ext_of_valueAt fun z => ?_⟩
  obtain ⟨A, x⟩ := z
  let x : specOver A ⟶ specOver C := x
  let h := F.preimage x
  let φ : x₀ ⟶ (⟨A, x⟩ : (schemePrestack (specOver C)).obj) :=
    CategoryOfElements.homMk _ _ h.unop ((Category.comp_id _).trans (F.map_preimage x))
  refine (ClassicalPrestack.valueAt_naturality H φ).symm.trans
    (Eq.trans ?_ (Functor.map_id_apply (S.obj (specOver R)) A _).symm)
  change (algSpec (CommRingCat.of k)).map h ≫ g =
    x ≫ (algSpec (CommRingCat.of k)).map (F.preimage g)
  rw [F.map_preimage, F.map_preimage]

section Closed

variable {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- Points of a closed subscheme have the maps of their images. -/
theorem bijective_map_schemeMap (a b : (schemePrestack X).obj) :
    Function.Bijective ((schemeMap g).map : (a ⟶ b) → _) :=
  have : Mono g := Over.mono_of_mono_left _
  bijective_map_ofFunctorMap _ (fun _ _ _ h => (cancel_mono g).1 h) a b

/-- A closed subscheme covers its image. -/
theorem coversLocus_schemeMap :
    CoversLocus (schemeMap g) {a | Set.range a.2.left ⊆ Set.range g.left} where
  mem b _ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(b.2 : _ ⟶ X).left y, rfl⟩
  exists_smooth a ha hred p := by
    have : AlgebraicGeometry.IsReduced (unop ((algSpec (CommRingCat.of k)).rightOp.obj a.1)).left :=
      have : _root_.IsReduced a.1 := hred
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of a.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset g a.2 ha
    obtain ⟨b, rfl⟩ : ∃ b, (schemeMap g).obj b = a :=
      ⟨((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk a.1 t,
        Sigma.ext rfl (heq_of_eq ht)⟩
    refine ⟨b, 𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩

end Closed

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- Coordinates of an algebra are coordinates of the functions on its spectrum. -/
theorem nonempty_coordinateSystem_spec {B : CommAlgCat.{u} k} {ι : Type*}
    (c : CoordinateSystem k B ι) :
    Nonempty (CoordinateSystem k Γ((specOver B).left, ⊤) ι) := by
  let e : B ≃ₐ[k] Γ((specOver B).left, ⊤) := functionsOnSpec k B
  let := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k B Γ((specOver B).left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  have : Algebra.FormallyEtale B Γ((specOver B).left, ⊤) :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId B Γ((specOver B).left, ⊤)) e.bijective)
  exact ⟨c.ofFormallyEtale _⟩

variable [CharZero k] [IsAlgClosed k]

/-- There are no maps to high degrees on a closed subscheme of a smooth affine scheme with
coordinates. -/
theorem subsingleton_hom_pullback_of_isClosedImmersion {Z : Over (Spec (CommRingCat.of k))}
    {X : (smoothSeparatedFiniteType k).FullSubcategory} (g : Z ⟶ X.obj) [IsClosedImmersion g.left]
    (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) {d : ℕ}
    (c : CoordinateSystem k Γ(X.obj.left, ⊤) (Fin d))
    {K : (QCoh (schemePrestack Z).deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} {s b : ℤ}
    (hK : HasChartBound (schemePrestack Z) s K) (hN : ∀ n < b, ChartsVanish N n) (h : s + 1 < b) :
    Subsingleton (hoObj K ⟶ (hoPullback (schemeMap g)).obj (hoObj N)) := by
  let U : X.obj.left.Opens :=
    ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hcut := cutOut_range X U
  have hcov : CoversLocus (schemeMap g) {a | Set.range a.2.left ⊆ (U : Set X.obj.left)ᶜ} := by
    have : ((U : Set X.obj.left)ᶜ) = Set.range g.left := compl_compl _
    rw [this]
    exact coversLocus_schemeMap g
  have hff := fun a b (_ : _root_.IsReduced ((schemePrestack Z).p.obj b)) =>
    bijective_map_schemeMap g a b
  obtain ⟨M, hM, ⟨i⟩⟩ := hcov.exists_hoPullback_iso hff hcut (hoObj K)
  have hMb : HasChartBound (schemePrestack X.obj) s M.as.as :=
    hasChartBound_of_pullback (schemeMap g) hcut hcov hM (hK.of_retract (Retract.ofIso i))
  have h₁ : Subsingleton (M ⟶ hoObj N) := subsingleton_hom_of_hasChartBound hX c hMb hN h
  exact ((Equiv.ofBijective _ (hcov.bijective_hoPullback_map hff hcut hM)).trans
    (i.homCongr (Iso.refl _))).symm.subsingleton

/-- **Vanishing on affine schemes of finite type**: over a smooth affine scheme with coordinates
there are no maps from a crystal bounded at smooth charts to the pullback of one in high degrees. -/
theorem subsingleton_hom_pullback {R C : CommAlgCat.{u} k} [Algebra.Smooth k R]
    [Algebra.FiniteType k C] {d : ℕ} (c : CoordinateSystem k R (Fin d)) (f : R ⟶ C)
    {K : (QCoh (schemePrestack (specOver C)).deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (schemePrestack (specOver R)).deRham : SSet.{u + 1}) _⦋0⦌} {s b : ℤ}
    (hK : HasChartBound (schemePrestack (specOver C)) s K)
    (hN : ∀ n < b, ChartsVanish (X := specOver R) N n) (h : s + 1 < b) :
    Subsingleton (hoObj K ⟶
      (hoPullback (schemeMap ((algSpec (CommRingCat.of k)).map f.op))).obj (hoObj N)) := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : Algebra.FiniteType R C := .of_restrictScalars_finiteType k R C
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  let P := CommAlgCat.of k (MvPolynomial (Fin n) R)
  let j : R ⟶ P := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R _)
  let q : P ⟶ C := CommAlgCat.ofHom (φ.restrictScalars k)
  have hf : f = j ≫ q := CommAlgCat.hom_ext (AlgHom.ext fun r => (φ.commutes r).symm)
  have : Algebra.Smooth R (MvPolynomial (Fin n) R) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k P := Algebra.Smooth.comp k R (MvPolynomial (Fin n) R)
  let S := algSpec (CommRingCat.of k)
  let ψ : CommRingCat.of k ⟶ CommRingCat.of P := CommRingCat.ofHom (algebraMap k P)
  let X : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver P, HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map ψ)), inferInstanceAs (QuasiCompact (Spec.map ψ))⟩
  let g : specOver C ⟶ X.obj := S.map q.op
  have : IsClosedImmersion g.left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q.hom.toRingHom) hφ
  let c₀ : CoordinateSystem R (MvPolynomial (Fin n) R) (Fin n) :=
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis R (Fin n),
      KaehlerDifferential.mvPolynomialBasis_apply R (Fin n)⟩
  obtain ⟨c'⟩ := nonempty_coordinateSystem_spec (B := P)
    ((Spencer.compCoordinates c c₀).reindex finSumFinEquiv)
  have hN' : ∀ n < b, ChartsVanish (X := X.obj)
      ((underlyingPullback (specDeRhamMap j)).app _ N) n := fun n hn =>
    chartsVanish_underlyingPullback j (RingHom.flat_algebraMap_iff.2 inferInstance) (hN n hn)
  have h' := subsingleton_hom_pullback_of_isClosedImmersion g (isAffineOpen_top _) c' hK hN' h
  have e : (hoPullback (schemeMap (S.map f.op))).obj (hoObj N) = (hoPullback (schemeMap g)).obj
      (hoObj ((underlyingPullback (specDeRhamMap j)).app _ N)) := by
    have hS : S.map f.op = g ≫ S.map j.op := by rw [hf, op_comp, S.map_comp]
    have hm : schemeMap (S.map f.op) = (schemeMap g).comp (schemeMap (S.map j.op)) := by
      rw [hS, schemeMap, Functor.map_comp]
      rfl
    rw [hm]
    exact (Functor.congr_obj (hoPullback_comp (schemeMap g) (schemeMap (S.map j.op)))
      (hoObj N)).symm
  exact e ▸ h'

end SatakeTheory.CoarseFunctor

end
