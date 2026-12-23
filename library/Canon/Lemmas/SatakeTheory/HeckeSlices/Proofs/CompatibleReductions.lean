import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.EqualPullbacks
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ReducedCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ValueCovectors

/-!
# Values with the covectors of modifications at nilpotent crystals

A functor from half-twisted crystals on bundles to those with a point of the curve may have the
covectors of modifications.  Then the covectors of its values at crystals with nilpotent covectors
are nilpotent along the bundles and vanish along the curve.

## Main results

* `SatakeTheory.HeckeSlices.exists_vanishesOnDeformations`: covectors that are compatible with a
  nilpotent one vanish on the deformations of a reduction to a parabolic subgroup.
* `SatakeTheory.HeckeSlices.HasModifiedCovectors.exists_isNilpotent`: the covectors of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory HopfAlgebra
  AlgebraicGeometry.SchemeTorsor
  ClassicalLanglands LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.OneLabel (IsLoopClass)
open SatakeTheory.Transforms hiding universalPoint
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (TorsorMapAlong exists_squareRootPoint_push)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H}
  {N : ℕ} {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k}
  [IsClosedImmersion i.left] {U : Γ.left.Opens} {c : FramedPoint hV hs (squareRootGerbeProj L)}
  {x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
  {g : tuplePoint c.point c.position ⟶ x} {ζ : Covector x} {w : (typedRoots c.frame i U L).obj}

/-- **Covectors at the bundle that is modified**: a covector at a point under a versal bundle
extends to this bundle with the values of its extension on the parameters. -/
theorem exists_extension_target {n : ℕ} (hc : c.IsVersal n)
    (hc' : Algebra.Smooth k c.point.point.algebra)
    (hx : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hw : IsField (Hecke.heckePt w.point.obj).algebra)
    {m : homPoint g ⟶ (typedBase c.frame i U L).obj w}
    {ξ : Covector ((typedBase c.frame i U L).obj w)} (hξ : (homCovector g ζ).IsExtension m ξ)
    {R hR sq hsq} (m₁ : c.point ⟶ (⟨⟨_, (Hecke.heckePt w.point.obj).target⟩, R, hR, sq, hsq⟩ :
      (squareRootGerbe L).obj)) (hm₁ : m₁.point = Hecke.bundleHom w.point.obj)
    {y : specOver (Hecke.heckePt w.point.obj).algebra ⟶ X}
    (hy : algHomEquivSpec (BunPoint.Hom.map m₁.point).hom ≫ c.position = y) :
    ∃ (e : x ⟶ tuplePoint ⟨⟨_, (Hecke.heckePt w.point.obj).target⟩, R, hR, sq, hsq⟩ y)
      (ζ' : Covector (tuplePoint ⟨⟨_, (Hecke.heckePt w.point.obj).target⟩, R, hR, sq, hsq⟩ y)),
      ζ.IsExtension e ζ' ∧
      ∀ (D : tangentVectors (Transforms.universalHom ((typedBase c.frame i U L).obj w)).1.hom)
        (E : tangentVectors (BunPoint.Hom.map m₁.point).hom), E.1 = D.1 →
          ζ'.toFun (tupleHom m₁ hy) E =
            ξ.toFun (Transforms.universalHom ((typedBase c.frame i U L).obj w)) D := by
  let 𝒯 := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  let G := tupleHom m₁ hy
  have hG' : 𝒯.p.map G = 𝒯.p.map g ≫ m.1 := by
    refine (congrArg BunPoint.Hom.map hm₁).trans ((universalHom_typedBase w).symm.trans ?_)
    refine (congrArg Subtype.val (universalHom_comp m)).symm.trans ?_
    exact congrArg (· ≫ m.1) (universalHom_affineMap (𝒯.p.map g))
  have he := 𝒯.exists_factor g G m.1 hG'
  obtain ⟨e, he, he'⟩ := he
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  have : Algebra.Smooth k (𝒯.p.obj (tuplePoint c.point c.position)) := hc'
  have hζ' := Covector.exists_isExtension hasFibreProducts_tuples hc.hasInfinitesimalLifting
    g hx e ζ
  obtain ⟨ζ', hζ'⟩ := hζ'
  refine ⟨e, ζ', hζ', fun D E hE => ?_⟩
  let E' : tangentVectors (𝒯.p.map (g ≫ e)).hom := ⟨E.1, by rw [he']; exact E.2⟩
  have h₁ := toFun_eq_of_isExtension (g := g) hx hw hξ hζ' (κ := 𝟙 _)
    ((Category.comp_id _).trans he.symm) D E' fun a => LinearMap.congr_fun hE a
  have h₂ := ζ'.toFun_congr (D := E) (D' := E') he'.symm rfl
  exact h₂.trans h₁

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Covectors that are compatible with a nilpotent covector** vanish on the deformations of a
reduction to a parabolic subgroup. -/
theorem exists_vanishesOnDeformations (hG : IsReductive k H) (hc : c.IsVersal (2 * N))
    (hc' : Algebra.Smooth k c.point.point.algebra)
    (hx : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hw : IsField (Hecke.heckePt w.point.obj).algebra)
    (hw' : letI := hw.toField; IsAlgClosed (Hecke.heckePt w.point.obj).algebra)
    {m : homPoint g ⟶ (typedBase c.frame i U L).obj w}
    {ν : Covector ((typedResult c.frame i U L).obj w)}
    (hν : IsCompatible (typedBase c.frame i U L) (typedKind c.frame i U L)
      (typedResult c.frame i U L) (homCovector g ζ) m ν) (hν' : IsNilpotent ν) :
    ∃ (b : (squareRootGerbe L).obj) (y : specOver b.point.algebra ⟶ X) (e : x ⟶ tuplePoint b y)
      (ζ' : Covector (tuplePoint b y)) (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H')
      (π : H →ₐc[k] H') (Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra))
      (z : TorsorMapAlong π Z b.point.torsor) (hb : IsField b.point.algebra),
      (letI := hb.toField; IsAlgClosed b.point.algebra) ∧ ζ.IsExtension e ζ' ∧ IsParabolic π ∧
        VanishesOnDeformations ζ' z := by
  obtain ⟨ξ, hξ, hcomp⟩ := hν
  let M := Hecke.modification w.point.obj
  have h₀ := exists_reduction_of_isNilpotent hG (y := (typedResult c.frame i U L).obj w) hw hw' hν'
    (seriesDisc hV hs (le_preimage_paramTuple c.le_preimage M.map))
  obtain ⟨η, H', _, _, π, Z, z, δ, hη, hπ, hδ, hloop, hz⟩ := h₀
  have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
  have : Algebra.FinitePresentation k H' := .of_finiteType.1 ‹_›
  have : Algebra.Smooth k H' := smooth_of_finiteType_of_charZero k H'
  have h₁ := exists_squareRootPoint_push c.point (Hecke.bundleHom w.point.obj)
  obtain ⟨R, hR, sq, hsq, m₁, hm₁⟩ := h₁
  obtain ⟨q, hq⟩ : ∃ q, algHomEquivSpec (BunPoint.Hom.map m₁.point).hom ≫ c.position = q := ⟨_, rfl⟩
  have h₂ := exists_extension_target hc hc' hx hw hξ m₁ hm₁ hq
  obtain ⟨e, ζ', hζ', h₂⟩ := h₂
  obtain ⟨hM, -⟩ := w.point.property
  have hm : (BunPoint.Hom.map m₁.point).hom = M.map :=
    congrArg (fun f => (BunPoint.Hom.map f).hom) hm₁
  have h₃ := hc.exists_vanishesOnDeformations m₁ (M := M) hm hM z hδ hloop hz hq (ζ := ζ')
    fun {M'} hcl hp n hn D hD => by
      let d : c.point.point.algebra ⟶ dual (Hecke.heckePt w.point.obj).algebra :=
        CommAlgCat.ofHom M'.map
      have hd : d ≫ dualπ _ = (Transforms.universalHom ((typedBase c.frame i U L).obj w)).1 :=
        (CommAlgCat.hom_ext hp).trans (universalHom_typedBase w).symm
      have hD' : D.1 = (dualTangent d hd).1 := LinearMap.ext hD
      have h₃ := h₂ (dualTangent d hd) D hD'
      have h₄ := toFun_eq_deformationValue hcomp hη
        (Transforms.universalHom ((typedBase c.frame i U L).obj w)) hd rfl hcl hp n hn
      exact h₃.trans h₄
  obtain ⟨Z', z', h₃⟩ := h₃
  exact ⟨_, _, e, ζ', H', _, _, π, Z', z', hw, hw', hζ', hπ, h₃⟩

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Values at nilpotent crystals**: if a functor has the covectors of modifications, then the
covectors of its value at a crystal with nilpotent covectors are nilpotent along the bundles and
vanish along the curve. -/
theorem HasModifiedCovectors.exists_isNilpotent {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
    {Φ : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (h : HasModifiedCovectors T l Φ) (hG : IsReductive k H) {F : HoHalfTwisted L} {A : Type u}
    [CommRing A] [IsNoetherianRing A] [Algebra k A] {α : A →ₐ[k] End ((onGerbe L).obj F)}
    (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ)
    {β : A →ₐ[k] End ((onGerbeProd L _).obj (Φ.obj F))}
    (hβ : ∀ a, ∃ f : F ⟶ F, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map (Φ.map f) = β a)
    (hζ : IsCovectorOf β ζ) : ∃ ξ : Covector x.fst, IsNilpotent ξ ∧
      ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
        (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
          ζ.toFun g D = ξ.toFun g.fst D := by
  obtain ⟨ρ, N, hN, U₁, O₁, hU₁, hO, hO', h⟩ := h
  obtain ⟨hx, hx', χ, hχ⟩ := hζ
  have := hx.isDomain
  have h₁ := exists_hom_of_isAlgClosed hG (2 * N) hx hx'
  obtain ⟨V, s, hV, hs, c, hc, hc', ⟨g⟩⟩ := h₁
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  have : Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj
    (tuplePoint c.point c.position)) := hc'
  let y := homPoint g
  let ζ₀ := homCovector g ζ
  have : IsDomain ((affinePoints _).p.obj y) := hx.isDomain
  have h₂ := isCharacteristic_homCovector (b := tuplePoint c.point c.position) (g := g)
    hasFibreProducts_tuples hc.hasInfinitesimalLifting hx
    ((isCharacteristic_ofStable_iff β χ ζ).2 hχ)
  have : IsDomain ((schemePoints (testScheme (bundleAt c.point).algebra)).p.obj y) := hx.isDomain
  have h₃ := (h c hc hc' α β hβ (y := y) (χ := χ) (ξ := ζ₀) hx).1 h₂
  obtain ⟨U, -, w, m, hw, hw', hw₁, ν, hν, hν'⟩ := h₃
  have h₄ := hα ν ⟨hw, hw', _, (isCharacteristic_ofStable_iff α _ ν).1 hν'⟩
  have h₅ := exists_vanishesOnDeformations hG hc hc' hx (g := g) hw hw' hν h₄
  obtain ⟨b, y, e, ζ', H', _, _, π, Z, z, hb, hb', he, hπ, hz⟩ := h₅
  exact hz.exists_isNilpotent hG hπ hx hx' hb hb' he

end SatakeTheory.HeckeSlices

end
