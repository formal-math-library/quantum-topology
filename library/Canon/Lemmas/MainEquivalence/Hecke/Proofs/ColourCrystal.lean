import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourArrow
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairCrystal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts

/-!
# The crystal of a value of a colour

Over the affine scheme of a bundle with a section on the disc, the value of a Hecke colour at a
half-twisted crystal is the direct image of one crystal from the product of a lattice ambient with
this scheme.  At a chain that changes the bundle by a loop it is the kernel of the colour there,
multiplied with the value of the half-twisted crystal at the first bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_productValue`: values of products at points.
* `SatakeTheory.MainEquivalence.exists_colourCrystal`: the crystal on the lattice ambient.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (deRhamMap pointFunctor pointSpec)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms between objects on which a set acts, after a functor. -/
theorem exists_iso_map_trans {S R R' : Type*} [Category* R] [Category* R'] (s : R ⥤ R') {x y : R}
    {z : R'} {f : S → (x ⟶ x)} {g : S → (y ⟶ y)} {h : S → (z ⟶ z)}
    (hi : ∃ i : x ≅ y, ∀ a, f a ≫ i.hom = i.hom ≫ g a)
    (hj : ∃ i : s.obj y ≅ z, ∀ a, s.map (g a) ≫ i.hom = i.hom ≫ h a) :
    ∃ i : s.obj x ≅ z, ∀ a, s.map (f a) ≫ i.hom = i.hom ≫ h a := by
  obtain ⟨i, hi⟩ := hi
  exact exists_iso_trans ⟨s.mapIso i, fun a => by simp [← Functor.map_comp, hi a]⟩ hj

section Values

variable {k : Type u} [Field k] [CharZero k] {W W' : ClassicalPrestack k}

/-- Pullbacks of products with a class of sheaves. -/
theorem nonempty_hoTensor_comp_iso {Y Z : Prestack k} (f : Z ⟶ Y)
    (K : StableHomotopy (isStableCategory_qcoh Y)) :
    Nonempty (hoTensor (sheafClass K.as.as) ⋙ hoPull f ⋙ toSheafColours Z ≅
      hoPull f ⋙ toSheafColours Z ⋙ tensorLeft ((toSheafColours Z).obj ((hoPull f).obj K))) := by
  obtain ⟨t⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso f (sheafClass K.as.as)
  obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso
    ((toSheafColours Z).obj ((hoPull f).obj K))
  have e : toSkeleton ((toSheafColours Z).obj ((hoPull f).obj K)) =
      pullbackClass f (sheafClass K.as.as) := (pullbackClass_sheafClass f K.as.as).symm
  rw [e] at j
  let t' : hoTensor (sheafClass K.as.as) ⋙ hoPull f ≅
    hoPull f ⋙ hoTensor (pullbackClass f (sheafClass K.as.as)) := t
  exact ⟨Functor.isoWhiskerRight t' (toSheafColours Z) ≪≫
    Functor.isoWhiskerLeft (hoPull f) j.symm ≪≫ Functor.isoWhiskerLeft
      (hoPull f ⋙ toSheafColours Z) (BraidedCategory.tensorLeftIsoTensorRight _).symm⟩

/-- **Values of products at a point.** -/
theorem exists_productValue {S : Type*} (Φ : W.toBasedCategory ⥤ᵇ W'.toBasedCategory) (c : W.obj)
    (e : (algSpec (CommRingCat.of k)).obj (.op (W'.p.obj (Φ.obj c))) ⟶ pointSpec c) [IsIso e]
    (he : (algSpec (CommRingCat.of k)).map (eqToHom (Φ.w_obj c)).op ≫ e = 𝟙 _)
    (K : StableHomotopy (isStableCategory_qcoh W.deRham))
    {F : StableHomotopy (isStableCategory_qcoh W'.deRham)} (α : S → (F ⟶ F)) :
    let p := hoPull (deRhamMap Φ)
    let q := chartRestriction c
    let t := hoTensor (sheafClass K.as.as)
    let s := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
    let q' := hoPull (deRhamMap (pointFunctor W' e))
    ∃ i : s.obj (q.obj (t.obj (p.obj F))) ≅ s.obj (q.obj K) ⊗ s.obj (q'.obj F), ∀ r,
      s.map (q.map (t.map (p.map (α r)))) ≫ i.hom = i.hom ≫ _ ◁ s.map (q'.map (α r)) := by
  intro p q t s q'
  obtain ⟨i⟩ := nonempty_hoTensor_comp_iso (deRhamMap (pointFunctor W (𝟙 (pointSpec c)))) K
  obtain ⟨j⟩ := nonempty_chartRestriction_iso Φ c e he
  let i' : t ⋙ q ⋙ s ≅ q ⋙ s ⋙ tensorLeft (s.obj (q.obj K)) := i
  let j' : p ⋙ q ≅ q' := j
  let l : p ⋙ t ⋙ q ⋙ s ≅ q' ⋙ s ⋙ tensorLeft (s.obj (q.obj K)) :=
    Functor.isoWhiskerLeft p i' ≪≫ Functor.isoWhiskerRight j' (s ⋙ tensorLeft (s.obj (q.obj K)))
  exact ⟨l.app F, fun r => l.hom.naturality (α r)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A sheaf is zero if it is the product of a zero sheaf with another one. -/
theorem isZero_of_tensor {Y : Prestack k} {M N : StableHomotopy (isStableCategory_qcoh Y)}
    {B : sheafColours Y} (i : (toSheafColours Y).obj M ≅ (toSheafColours Y).obj N ⊗ B)
    (hN : IsZero N) : IsZero M := by
  have : Functor.IsEquivalence (C := StableHomotopy (isStableCategory_qcoh Y)) (toSheafColours Y) :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours Y) _ ((isZero_tensor_sheafColours B
    (isZero_obj_of_isEquivalence (toSheafColours Y) hN)).of_iso (i ≪≫ β_ _ _))

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
  {F : StableHomotopy (isStableCategory_halfTwisted L)}
  {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End ((ofHalfTwisted L).obj F))
  (β : A →ₐ[k] End ((valuesAlong b O).obj F))
  (hαβ : ∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (valuesAlong b O).map f)
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj}
  {a : Fin (besideColour.{u + 1} 1).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 id)) = {a})
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v) i
    = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N : ℕ}

include hH hb h₀ T hαβ

/-- **The crystal of a value of a colour** on the lattice ambient. Its direct image is the value. At
a chain it is the kernel of the colour, multiplied with the value at the first bundle. -/
theorem exists_colourCrystal
    (hM : ∀ (c : (actionFibre L id).obj)
      (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
      {g : LoopGroup k H ((actionFibre L id).p.obj c)},
      (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
        lastPoint c n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 id) v)
            {y | (lastClass ha hy σ hV ht hx).level ρ N y} →
          IsZero ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := id))))) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme
        ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v)))
      (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj ((bundleRestriction v).obj ((valuesAlong b O).obj F))),
      vanishesOff _ (loopClosed _ ρ N) E ∧ (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map ((bundleRestriction v).map
          (β r : (valuesAlong b O).obj F ⟶ (valuesAlong b O).obj F))) ∧
        ∀ (c : (actionFibre L id).obj)
          (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
            ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
          {g : LoopGroup k H ((actionFibre L id).p.obj c)} (hg : OneLabel.HasLevel ρ N g),
          (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
            let s := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
            let q := schemeInverse (lift (loopPointOver hg) (chainParam ha (lastPoint c n)))
            let q' := chartRestriction (X := squareRootGerbe L) ((firstRoot L id).obj c)
            ∃ i : s.obj (q.obj E) ≅
                s.obj ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ⊗
                  s.obj (q'.obj ((ofHalfTwisted L).obj F)),
              ∀ r, s.map (q.map (γ r : E ⟶ E)) ≫ i.hom = i.hom ≫ _ ◁ s.map (q'.map (α r)) := by
  obtain ⟨η, hη, hη', hP⟩ := exists_arrow_of_isColourValue hH hb O hv₀ h₀ α β hαβ
  let p := hoPull (deRhamMap (firstRoot L id))
  let K := hoTensor (sheafClass (chainSheaf hG hv₀ (e := id)))
  let F₀ := (ofHalfTwisted L).obj F
  let α' : A →ₐ[k] End (K.obj (p.obj F₀)) :=
    (K.mapEndAlgHom (p.obj F₀)).comp ((p.mapEndAlgHom F₀).comp α)
  have hv (c : (actionFibre L id).obj) :
      let s := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
      let q := chartRestriction c
      let q' := chartRestriction (X := squareRootGerbe L) ((firstRoot L id).obj c)
      ∃ i : s.obj (q.obj (K.obj (p.obj F₀))) ≅
          s.obj (q.obj (hoObj (chainSheaf hG hv₀ (e := id)))) ⊗ s.obj (q'.obj F₀),
        ∀ r, s.map (q.map (α' r)) ≫ i.hom = i.hom ≫ _ ◁ s.map (q'.map (α r)) := by
    let e : (algSpec (CommRingCat.of k)).obj (.op ((squareRootGerbe L).p.obj
      ((firstRoot L id).obj c))) ⟶ pointSpec c := 𝟙 (pointSpec c)
    have : IsIso e := inferInstanceAs (IsIso (𝟙 (pointSpec c)))
    exact exists_productValue (firstRoot L id) c e
      ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
      (hoObj (chainSheaf hG hv₀ (e := id))) α
  obtain ⟨E, γ, ε, h₁, h₂, h₃, h₄⟩ := exists_pairCrystal hH ha hy σ hV ht hx T (ρ := ρ) (N := N)
    α' β hη hη' hP fun c n g hc hn => by
      obtain ⟨j, -⟩ := hv c
      exact isZero_of_tensor j (hM c n hc hn)
  refine ⟨E, γ, ε, h₁, h₂, h₃, fun c n g hg hc => ?_⟩
  intro s q q'
  have h₅ := h₄ c n hg hc
  have h₆ := hv c
  exact exists_iso_map_trans s h₅ h₆

end SatakeTheory.MainEquivalence

end
