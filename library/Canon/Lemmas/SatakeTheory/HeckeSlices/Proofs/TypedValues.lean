import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ColourWindow
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypeCrystals
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedRoots

/-!
# Values of colours at modifications of given types

A crystal on the modifications of a bundle at one point may be, on chains, the product of the sheaf
of a colour of a weight and a crystal at the first bundle.  Then near each point of the parameters
with a lattice of a part with a loop it is the product of the crystal of the weight at the inverse
lattice, a crystal on the curve, and the second crystal at the modified bundle.

## Main results

* `SatakeTheory.HeckeSlices.exists_typedChain`: modifications of chains have all lattices.
* `SatakeTheory.HeckeSlices.exists_typedChain_iso`: the sheaf of a colour at them.
* `SatakeTheory.HeckeSlices.exists_typedRoot_iso`: the values of a colour.
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
  MonoidalCategory HopfAlgebra CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
  SatakeTheory.CoarseFunctor SatakeTheory.Transforms SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (ZeroOver ambientSmooth classWindow classWindow_eq_iff)
open SatakeTheory.LocalHecke (localFibre stepPoint)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H}
  {N : ℕ} {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor) {Γ : Over (Spec (CommRingCat.of k))}
  (i : Γ ⟶ ρ.latticeAmbient N k) (U : Γ.left.Opens)

/-- The modification of a chain with a lattice in an open part, with the root at its first
bundle. -/
def typedChain (c : (chainsTo e x).obj) (h : IsTypeIn σ i U ((chainsToSlice e x).obj c)) :
    (typedRoots σ i U L).obj :=
  let R := startRoot e isStep_id (fun _ => x) c
  (⟨⟨(chainsToSlice e x).obj c, h⟩, R.root, R.invertible, R.square, R.square_surjective⟩ :
    SquareRootPoint (L.pullback (typedSource σ i U)))

variable {c : (chainsTo e x).obj} (h : IsTypeIn σ i U ((chainsToSlice e x).obj c))

/-- Crystals on modifications at the modification of a chain. -/
theorem nonempty_atPoint_typedChain_iso :
    Nonempty (atPoint ((squareRootGerbeProj _).comp (typedι σ i U)) (typedChain σ i U c h) ≅
      atPoint (chainsToSlice e x) c) := by
  obtain ⟨m, hm⟩ := exists_hom_atPoint ((squareRootGerbeProj _).comp (typedι σ i U))
    (typedChain σ i U c h)
  exact nonempty_iso_atPoint (W := chainsTo e x) (w := c)
    ((pointPrestack (typedChain σ i U c h)).comp ((squareRootGerbeProj _).comp (typedι σ i U)))
      (chainsToSlice e x) m hm

/-- Crystals on bundles with a root at the modification of a chain. -/
theorem nonempty_atPoint_typedResult_iso :
    Nonempty (atPoint (typedResult σ i U L) (typedChain σ i U c h) ≅
      atPoint ((chainsToι e x).comp (firstRoot L)) c) := by
  obtain ⟨m, hm⟩ := exists_hom_atPoint (typedResult σ i U L) (typedChain σ i U c h)
  exact nonempty_iso_atPoint (W := chainsTo e x) (w := c)
    ((pointPrestack (typedChain σ i U c h)).comp (typedResult σ i U L))
      ((chainsToι e x).comp (firstRoot L)) m hm

variable [IsClosedImmersion i.left]

omit [CharZero k] in
/-- The parameters and the lattice of the modification of a chain. -/
theorem typedRootForget_typedChain {Δ : Over (Spec (.of k))}
    (f : testScheme (bundleAt e).algebra ⨯ openPart U ⟶ Δ) :
    (((typedRootForget σ i U L).comp (schemeMap f)).obj (typedChain σ i U c h)).2 =
      prod.lift (testHom (Hecke.paramHom ((chainsToSlice e x).obj c)))
        (latticePoint σ i U ⟨(chainsToSlice e x).obj c, h⟩) ≫ f :=
  rfl

/-- Crystals on a scheme over the parameters and the lattices at the modification of a chain. -/
theorem nonempty_schemeMap_iso_typedChain {Δ : Over (Spec (.of k))}
    (f : testScheme (bundleAt e).algebra ⨯ openPart U ⟶ Δ)
    {t : testScheme ((typedRoots σ i U L).p.obj (typedChain σ i U c h)) ⟶ Δ}
    (ht : prod.lift (testHom (Hecke.paramHom ((chainsToSlice e x).obj c)))
      (latticePoint σ i U ⟨(chainsToSlice e x).obj c, h⟩) ≫ f = t) :
    Nonempty (Crystals.pull (schemeMap t) ≅
      atPoint ((typedRootForget σ i U L).comp (schemeMap f)) (typedChain σ i U c h)) := by
  refine nonempty_schemeMap_iso_atPoint (W := typedRoots σ i U L)
    (r := (typedRootForget σ i U L).comp (schemeMap f)) (w := typedChain σ i U c h) (t := t) ?_
  rw [typedRootForget_typedChain, ht]
  exact (congrArg (· ≫ t) ((algSpec (.of k)).map_id _)).trans (Category.id_comp t)

variable {σ i U}

omit [CharZero k] in
/-- **The modifications of chains** have all lattices. -/
theorem exists_typedChain (hU : HasLoop i U)
    (e₀ : (schemePoints (testScheme (bundleAt e).algebra ⨯ openPart U)).obj)
    (p : PrimeSpectrum e₀.1) : ∃ (c : (chainsTo e x).obj)
      (h : IsTypeIn σ i U ((chainsToSlice e x).obj c))
      (f : e₀ ⟶ (typedForget σ i U).obj ⟨(chainsToSlice e x).obj c, h⟩),
        f.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.1.hom.toRingHom) := by
  obtain ⟨w, f, hf, q, rfl⟩ := exists_typedRoot i U σ L hU e₀ p
  let y : SquareRootPoint (L.pullback (stepSource
      (l := fun _ : PUnit.{u + 1} => (0 : Fin (0 + 1)))
      (ρ := mapOperation (colourAction.{u + 1} 0 (id : Fin (0 + 1) → Fin (0 + 1))))
        e fun _ => x)) :=
    ⟨w.point.obj, w.root, w.invertible, w.square, w.square_surjective⟩
  obtain ⟨c, φ, hφ⟩ := (isPointEquivalence_chainGerbe e isStep_id fun _ => x).reachesPoints y
  have : IsIso φ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id
    (R := (squareRootGerbe (L.pullback _)).p.obj y) _ φ
  let m : w.point.obj ⟶ (chainsToSlice e x).obj c := SquareRootPoint.Hom.point (inv φ)
  let z : (typedSlice σ i U).obj := ⟨(chainsToSlice e x).obj c, w.point.property.map m⟩
  let n : w.point ≅ z := ⟨⟨m⟩, ⟨SquareRootPoint.Hom.point φ⟩,
    InducedCategory.hom_ext (congrArg SquareRootPoint.Hom.point (IsIso.inv_hom_id φ)),
    InducedCategory.hom_ext (congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id φ))⟩
  let ε := CommAlgCat.algEquivOfIso ((schemePoints (testScheme (bundleAt e).algebra ⨯
    openPart U)).p.mapIso ((typedForget σ i U).mapIso n))
  refine ⟨c, z.property, f ≫ (typedForget σ i U).map n.hom,
    hf.comp (.of_bijective ε.bijective), PrimeSpectrum.comap ε.symm.toRingEquiv.toRingHom q, ?_⟩
  have h : ε.symm.toRingEquiv.toRingHom.comp
      ((typedForget σ i U).map n.hom).1.hom.toRingHom = RingHom.id _ :=
    RingHom.ext fun r => ε.symm_apply_apply r
  exact congrArg (PrimeSpectrum.comap f.1.hom.toRingHom)
    ((PrimeSpectrum.comap_comp_apply _ _ _).symm.trans
      (congrArg (fun f => PrimeSpectrum.comap f q) h))

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} {hρ : IsSelfDual ρ} {N : ℕ}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)}
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {l : Λ →+ ℤ}
  (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hρ E J l) {I : DModule (ambientSmooth ρ N).obj}
  (hI : ρ.IsIntersectionCohomology T N l I.obj) {C : HoCrystals (schemePrestack X)}
  (hC : sheafClass (discSheaf hL hv₀) =
    pullbackClass (deRhamMap (stepPoint hL)) (sheafClass C.as.as) * sheafClass J.as.as)
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor)
  {A : Type u} [CommRing A] [Algebra k A]
  {P : Transforms.Crystals (Hecke.targetSlice (bundleAt e) (oneTuple x))} {π : A →ₐ[k] End P}
  {M : Transforms.Crystals (squareRootGerbe L)} {ν : A →ₐ[k] End M}
  (j : (Crystals.pull (chainsToSlice e x)).obj P ≅ (Crystals.pull (chainsToι e x)).obj
    (colourCrystal hG hv₀) ⊗ (Crystals.pull ((chainsToι e x).comp (firstRoot L))).obj M)
  (hj : ∀ a, mapAction (Crystals.pull (chainsToSlice e x)) π a ≫ j.hom = j.hom ≫
    tensorAction _ (mapAction (Crystals.pull ((chainsToι e x).comp (firstRoot L))) ν) a)
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} (hU : HasLoop i U)

include hJ hI hC

/-- **Colours at the modifications of chains**, near each lattice. -/
theorem exists_typedChain_iso
    (e₀ : (schemePoints (testScheme (bundleAt e).algebra ⨯ openPart U)).obj)
    (p : PrimeSpectrum e₀.1) : ∃ (c : (chainsTo e x).obj)
      (h : IsTypeIn σ i U ((chainsToSlice e x).obj c))
      (f : e₀ ⟶ (typedForget σ i U).obj ⟨(chainsToSlice e x).obj c, h⟩),
        f.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.1.hom.toRingHom) ∧
        Nonempty ((atPoint (chainsToι e x) c).obj (colourCrystal hG hv₀) ≅
          (atPoint ((typedRootForget σ i U L).comp (schemeMap (prod.fst ≫ x)))
            (typedChain σ i U c h)).obj ((Crystals.ofStable _).obj C) ⊗
              (atPoint ((typedRootForget σ i U L).comp (schemeMap prod.snd))
                (typedChain σ i U c h)).obj (typeCrystal E I hU)) := by
  obtain ⟨c₁, h₁, f₁, hf₁, q, rfl⟩ := exists_typedChain (σ := σ) (L := L) hU e₀ p
  obtain ⟨g, hg, hg₁, hg₂⟩ := hU.exists_loop (latticePoint σ i U ⟨(chainsToSlice e x).obj c₁, h₁⟩)
  have hg' : loopTorsorClass k H _ g = (sliceClass σ).cls ((chainsToSlice e x).obj c₁) :=
    (classWindow_eq_iff _ _).1 (hg₁.trans (latticePoint_comp σ i U ⟨_, h₁⟩))
  obtain ⟨c₂, φ, hφ, ⟨q₂, rfl⟩, ⟨κ⟩⟩ := exists_colourCrystal_iso (hG := hG) hJ hI hC σ c₁ hg'
    (isLoopClass_inv hg) q
  have h₂ : IsTypeIn σ i U ((chainsToSlice e x).obj c₂) := h₁.map ((chainsToSlice e x).map φ)
  let n : (⟨(chainsToSlice e x).obj c₁, h₁⟩ : (typedSlice σ i U).obj) ⟶
    ⟨(chainsToSlice e x).obj c₂, h₂⟩ := ⟨(chainsToSlice e x).map φ⟩
  have h₃ : testHom (Hecke.paramHom ((chainsToSlice e x).obj c₂)) =
      testHom ((chainsTo e x).p.map φ) ≫ testHom (Hecke.paramHom ((chainsToSlice e x).obj c₁)) :=
    ((testHom_comp _ _).symm.trans (congrArg testHom (congrArg BunPoint.Hom.map
      (Hecke.bundleHom_comp n.hom)))).symm
  have h₄ : latticePoint σ i U ⟨_, h₂⟩ = testHom ((chainsTo e x).p.map φ) ≫
      latticePoint σ i U ⟨_, h₁⟩ := (testHom_latticePoint σ i U n).symm
  refine ⟨c₂, h₂, f₁ ≫ (typedForget σ i U).map n, hf₁.comp hφ, ⟨q₂, rfl⟩, ?_⟩
  have hc : schemeMap (prod.snd (X := testScheme (bundleAt e).algebra) ≫ hU.inverse) =
    (schemeMap prod.snd).comp (schemeMap hU.inverse) :=
      congrArg ClassicalPrestack.ofFunctorMap (Functor.map_comp _ _ _)
  obtain ⟨θ₃⟩ := nonempty_schemeMap_iso_typedChain σ i U h₂ (prod.fst ≫ x)
    (t := testHom ((chainsTo e x).p.map φ) ≫
      testHom (Hecke.paramHom ((chainsToSlice e x).obj c₁)) ≫ x)
    ((prod.lift_fst_assoc _ _ _).trans ((congrArg (· ≫ x) h₃).trans (Category.assoc _ _ _)))
  obtain ⟨θ₄⟩ := nonempty_schemeMap_iso_typedChain σ i U h₂ (prod.snd ≫ hU.inverse)
    (t := testHom ((chainsTo e x).p.map φ) ≫ classWindow (isLoopClass_inv hg))
    ((prod.lift_snd_assoc _ _ _).trans ((congrArg (· ≫ hU.inverse) h₄).trans
        ((Category.assoc _ _ _).trans (congrArg (testHom _ ≫ ·) hg₂.symm))))
  have hw : atPoint ((typedRootForget σ i U L).comp (schemeMap (prod.snd ≫ hU.inverse)))
      (typedChain σ i U c₂ h₂) = Crystals.pull (schemeMap hU.inverse) ⋙
        atPoint ((typedRootForget σ i U L).comp (schemeMap prod.snd)) (typedChain σ i U c₂ h₂) := by
    rw [hc]
    exact Crystals.pull_comp ((pointPrestack (typedChain σ i U c₂ h₂)).comp
      ((typedRootForget σ i U L).comp (schemeMap prod.snd))) (schemeMap hU.inverse)
  exact ⟨κ ≪≫ (θ₃.app _ ⊗ᵢ (θ₄.app _ ≪≫ (eqToIso hw).app _))⟩

include hj

/-- **Values of colours at modifications**, near each lattice. -/
theorem exists_typedRoot_iso
    (e₀ : (schemePoints (testScheme (bundleAt e).algebra ⨯ openPart U)).obj)
    (p : PrimeSpectrum e₀.1) :
    ∃ (w : (typedRoots σ i U L).obj) (f : e₀ ⟶ (typedRootForget σ i U L).obj w),
      f.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.1.hom.toRingHom) ∧
      ∃ l : (atPoint ((squareRootGerbeProj _).comp (typedι σ i U)) w).obj P ≅
          ((atPoint ((typedRootForget σ i U L).comp (schemeMap (prod.fst ≫ x))) w).obj
            ((Crystals.ofStable _).obj C) ⊗
              (atPoint ((typedRootForget σ i U L).comp (schemeMap prod.snd)) w).obj
                (typeCrystal E I hU)) ⊗ (atPoint (typedResult σ i U L) w).obj M,
        ∀ a, mapAction (atPoint ((squareRootGerbeProj _).comp (typedι σ i U)) w) π a ≫ l.hom =
          l.hom ≫ tensorAction _ (mapAction (atPoint (typedResult σ i U L) w) ν) a := by
  obtain ⟨c, h, f, hf, hp, ⟨κ⟩⟩ := exists_typedChain_iso (hG := hG) hJ hI hC σ hU e₀ p
  obtain ⟨θ₁⟩ := nonempty_atPoint_typedChain_iso σ i U h
  obtain ⟨θ₂⟩ := nonempty_atPoint_typedResult_iso σ i U h
  obtain ⟨l, hl⟩ := exists_iso_tensor (Crystals.pull (pointPrestack c))
    ((θ₁ ≪≫ eqToIso (Crystals.pull_comp (pointPrestack c) (chainsToSlice e x))).app P)
    (κ.symm ≪≫ (eqToIso (Crystals.pull_comp (pointPrestack c) (chainsToι e x))).app _)
    ((θ₂ ≪≫ eqToIso (Crystals.pull_comp (pointPrestack c)
      ((chainsToι e x).comp (firstRoot L)))).app M) j
  exact ⟨typedChain σ i U c h, f, hf, hp, l, fun a => hl
    ((θ₁ ≪≫ eqToIso (Crystals.pull_comp (pointPrestack c) _)).hom.naturality (π a))
    ((θ₂ ≪≫ eqToIso (Crystals.pull_comp (pointPrestack c) _)).hom.naturality (ν a)) (hj a)⟩

end SatakeTheory.HeckeSlices

end
