import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreProductBundles
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SectionCoefficients
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Coefficients of half-twisted crystals on a section

Let `y` be an affine space of square roots of a line over an affine scheme, with a section `σ`. If a
half-twisted crystal vanishes off the section, its coefficient along `y` is its value on the
section, up to a shift.

## Main results

* `CategoryTheory.StructuredArrow.exists_comp_eq_of_retract`,
  `MainEquivalence.prop_of_map_ker_eq_top`: points that come from the section.
* `SatakeTheory.MainEquivalence.exists_coefficient_iso_of_section`: coefficients.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard LanglandsSpectral
open LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (map_eq_top_of_forall_point)
open SatakeTheory.OneLabel (zeroColours)

/-- Maps out of an initial object under `e` factor through a section if their targets come from
it. -/
theorem CategoryTheory.StructuredArrow.exists_comp_eq_of_retract {𝒜 ℬ : Type*} [Category* 𝒜]
    [Category* ℬ] {F : ℬ ⥤ 𝒜} {G : 𝒜 ⥤ ℬ} (ι : G ⋙ F ≅ 𝟭 𝒜) {e : 𝒜} {E : StructuredArrow e F}
    (hE : Limits.IsInitial E) (η : e ⟶ F.obj (G.obj e)) [IsIso η] {y : ℬ} {W : 𝒜}
    (u : y ≅ G.obj W) (g : E.right ⟶ y) :
    ∃ v : G.obj e ⟶ y, (hE.to (StructuredArrow.mk η)).right ≫ v = g := by
  let m : e ⟶ W := inv (η ≫ ι.hom.app e) ≫ E.hom ≫ F.map (g ≫ u.hom) ≫ ι.hom.app W
  have hm : η ≫ F.map (G.map m) = E.hom ≫ F.map (g ≫ u.hom) := by
    have h := ι.hom.naturality m
    dsimp only [Functor.comp_map, Functor.id_map] at h
    rw [← cancel_mono (ι.hom.app W), Category.assoc, h]
    simp [m]
  let t := hE.to (StructuredArrow.mk η)
  have ht : E.hom ≫ F.map t.right = η := StructuredArrow.w t
  let a : E ⟶ StructuredArrow.mk (E.hom ≫ F.map g) := StructuredArrow.homMk g rfl
  let b : E ⟶ StructuredArrow.mk (E.hom ≫ F.map g) :=
    StructuredArrow.homMk (t.right ≫ G.map m ≫ u.inv) (by
      change E.hom ≫ F.map (t.right ≫ G.map m ≫ u.inv) = E.hom ≫ F.map g
      rw [F.map_comp, F.map_comp, reassoc_of% ht, reassoc_of% hm, ← F.map_comp]
      simp)
  exact ⟨G.map m ≫ u.inv, congrArg CommaMorphism.right (hE.hom_ext b a)⟩

namespace MainEquivalence

section Support

variable {k : Type u} [Field k] [IsAlgClosed k] {X B G : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj G] {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}
  {rt : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {U : ObjectProperty (bunStack X G).obj} (hU : (bunStack X G).IsOpenPart U)

include i hU

/-- Let the points of `y` over the ground field off an open part come from `z`. Then the points of
`y` off the zeros of the ideal of `z` lie in the open part. -/
theorem prop_of_map_ker_eq_top {y z : BunPoint X B} [Algebra.FiniteType k y.algebra] (t : y ⟶ z)
    (h : ∀ (x : BunPoint X B) (f : y ⟶ x), Function.Bijective (algebraMap k x.algebra) →
      ¬ U ((inducedFunctor X j).obj x) → ∃ v : z ⟶ x, t ≫ v = f) {a : (squareRootGerbe L).obj}
    (g : rt.obj y ⟶ a) (hg : (RingHom.ker ((squareRootGerbe L).p.map (rt.map t)).hom).map
      ((squareRootGerbe L).p.map g).hom = ⊤) : U (SquareRootPoint.point a) := by
  have : Algebra.FiniteType k ((bunStack X B).p.obj y) := ‹_›
  obtain ⟨I, hI⟩ := (hU.inverseImage (bunStackMap X j)).exists_ideal y
  let J : Ideal ((bunStack X B).p.obj y) := RingHom.ker ((bunStack X B).p.map t).hom
  have key {x : (bunStack X B).obj} (f : y ⟶ x) (hJ : J.map ((bunStack X B).p.map f).hom = ⊤) :
      I.map ((bunStack X B).p.map f).hom = ⊤ := by
    refine map_eq_top_of_forall_point (X := bunStack X B) (a := y) (J := J)
      (fun x f hx hJ => ?_) f hJ
    by_contra hI'
    obtain ⟨v, rfl⟩ := h x f hx fun hUx => hI' ((hI x f).1 hUx)
    have h₁ : J.map ((bunStack X B).p.map (t ≫ v)).hom = ⊥ :=
      (Ideal.map_eq_bot_iff_le_ker _).2 fun c hc =>
        (congrArg ((bunStack X B).p.map v).hom hc).trans (map_zero _)
    have : Nontrivial ((bunStack X B).p.obj x) := hx.1.nontrivial
    exact bot_ne_top (h₁.symm.trans hJ)
  let q : y.algebra ⟶ (squareRootGerbe L).p.obj a :=
    (i.inv.app y).map ≫ (squareRootGerbe L).p.map g
  obtain ⟨x, f, e, hf⟩ := (bunStack X B).exists_lift_iso y q
  have hJ : J.map ((bunStack X B).p.map f).hom = ⊤ := by
    refine map_eq_top_of_comp (eq_top_iff.2 (hg.symm.le.trans (Ideal.map_le_iff_le_comap.2
      fun c hc => ?_))) e.hom hf
    let s : y.algebra := (i.hom.app y).map.hom c
    have hs : (i.inv.app y).map.hom s = c := ConcreteCategory.congr_hom
      (congrArg BunPoint.Hom.map (i.hom_inv_id_app y)) c
    have hs' : s ∈ J := (ConcreteCategory.congr_hom (congrArg BunPoint.Hom.map
      (i.hom.naturality t).symm) c).trans ((congrArg (i.hom.app z).map.hom hc).trans (map_zero _))
    exact (congrArg (fun c => ((squareRootGerbe L).p.map g).hom c ∈ J.map q.hom) hs).mp
      (Ideal.mem_map_of_mem _ hs')
  obtain ⟨χ, -⟩ := (bunStack X G).exists_factor ((inducedFunctor X j).map f)
    (i.inv.app y ≫ SquareRootPoint.Hom.point g) e.inv
    ((Category.comp_id q).symm.trans ((congrArg (q ≫ ·) e.hom_inv_id.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) hf.symm))))
  exact hU.of_hom χ ((hI x f).2 (key f hJ))

end Support

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Coefficients of crystals in terms of those of sheaves. -/
theorem nonempty_toSheafColours_comp_iso {X : ClassicalPrestack k} (z : X.obj)
    [Algebra.Smooth k (X.p.obj z)] {S : CommAlgCat.{u} k} [Algebra.Smooth k S] (f : S ⟶ X.p.obj z)
    (χ : X.p.obj z) : Nonempty (toSheafColours X.deRham ⋙ colourCoefficient z f χ ≅
      Joint.coefficient z f.hom χ) := by
  have := isEquivalence_toSheafColours X.deRham
  exact ⟨Functor.isoWhiskerRight (toSheafColours X.deRham).asEquivalence.unitIso.symm
    (Joint.coefficient z f.hom χ)⟩

/-- **Coefficients of half-twisted crystals on a section** of an affine space are their values on
the section. -/
theorem exists_coefficient_iso_of_section {X : ClassicalPrestack k} {L : StackLine X}
    {U : ObjectProperty X.obj} {y σ : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj y)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj σ)] {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {f : S ⟶ (squareRootGerbe L).p.obj y} {n : ℕ} {x : Fin n → (squareRootGerbe L).p.obj y}
    (hx : BunUnipotent.IsFreeExtension f x) (t : y ⟶ σ) {w : S ⟶ (squareRootGerbe L).p.obj σ}
    [IsIso w] (hw : f ≫ (squareRootGerbe L).p.map t = w)
    (hO : ∀ (a : (squareRootGerbe L).obj) (g : y ⟶ a),
      (RingHom.ker ((squareRootGerbe L).p.map t).hom).map ((squareRootGerbe L).p.map g).hom = ⊤ →
        U (SquareRootPoint.point a)) {χ : (squareRootGerbe L).p.obj y} {χ' : S}
    (hχ : (squareRootGerbe L).p.map t χ = w χ') {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] (a : R →ₐ[k] S) :
    ∃ m : ℤ, Nonempty ((vanishingHalfTwisted L U).ι ⋙ ofHalfTwisted L ⋙
        Joint.coefficient y (f.hom.comp a) χ ≅
      (vanishingHalfTwisted L U).ι ⋙ (ofHalfTwisted L ⋙
        Joint.coefficient σ (w.hom.comp a) (w χ')) ⋙ shiftFunctor _ m) := by
  subst hw
  let g := f ≫ (squareRootGerbe L).p.map t
  have ht : Function.Surjective ((squareRootGerbe L).p.map t).hom := fun c =>
    ⟨f.hom ((inv g).hom c), ConcreteCategory.congr_hom (IsIso.inv_hom_id g) c⟩
  have h₁ : (squareRootGerbe L).p.map (𝟙 σ) = 𝟙 _ := (squareRootGerbe L).p.map_id σ
  have : IsIso ((squareRootGerbe L).p.map (𝟙 σ)) := h₁ ▸ inferInstance
  obtain ⟨i⟩ := nonempty_colourCoefficient_iso_of_closed (X := squareRootGerbe L) hx t ht (𝟙 σ)
    (BunUnipotent.isFreeExtension_of_isIso _) (g := g)
    ((congrArg (g ≫ ·) h₁).trans (Category.comp_id g)).symm
    (O := {a | U (SquareRootPoint.point a)}) hO (χ := χ) (χ₀ := g χ')
    (hχ.trans (congrArg (fun m => m.hom (g χ')) h₁).symm)
  obtain ⟨i₁⟩ := nonempty_toSheafColours_comp_iso y f χ
  obtain ⟨i₂⟩ := nonempty_toSheafColours_comp_iso σ g (g χ')
  let P := (vanishingHalfTwisted L U).ι ⋙ ofHalfTwisted L
  let O : Set (squareRootGerbe L).obj := {a | U (SquareRootPoint.point a)}
  let K := (zeroColours O).lift (P ⋙ toSheafColours (squareRootGerbe L).deRham) fun F =>
    ⟨(ofHalfTwisted L).obj F.obj, F.property, ⟨Iso.refl _⟩⟩
  let j : P ⋙ Joint.coefficient y f.hom χ ≅ P ⋙ Joint.coefficient σ g.hom (g χ') ⋙
      shiftFunctor _ _ := Functor.isoWhiskerLeft P i₁.symm ≪≫ Functor.isoWhiskerLeft K i ≪≫
    Functor.isoWhiskerLeft P (Functor.isoWhiskerRight i₂ (shiftFunctor _ _))
  exact ⟨_, ⟨Functor.isoWhiskerLeft (P ⋙ Joint.chartComplex y ⋙ Joint.exponentialTwist χ)
    (Joint.directImageComp a f.hom) ≪≫ Functor.isoWhiskerRight j (Joint.directImage a) ≪≫
      Functor.isoWhiskerLeft (P ⋙ Joint.coefficient σ g.hom (g χ'))
        ((Joint.directImage a).commShiftIso _) ≪≫
      Functor.isoWhiskerLeft (P ⋙ Joint.chartComplex σ ⋙ Joint.exponentialTwist (g χ'))
        (Functor.isoWhiskerRight (Joint.directImageComp a g.hom).symm (shiftFunctor _ _))⟩⟩

end SatakeTheory.MainEquivalence

end
