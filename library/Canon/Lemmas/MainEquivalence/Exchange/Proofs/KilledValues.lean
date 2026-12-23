import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ChangedRoots
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CoveredCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CurveCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.SimpleValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ValueCrystals
import Canon.Lemmas.MainEquivalence.Hecke.LatticeLoopCharts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound

/-!
# Representations at other points keep the crystals killed at a point

Let a half-twisted crystal on the stack of bundles be killed at a point of the curve by the
Whittaker character.  The values of representations of the dual group at the other points of the
curve, along a moving one, are killed there too.  For an irreducible representation the value at a
moving point is the direct image of a crystal on pairs of a lattice and a point of the chart.  Along
a family of loops this crystal is a product of the first crystal, at the bundle changed by the
loops, with one on the base of the family.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.MainEquivalence.HasChangedRoots.isZero_coefficient`: the value at a chart.
* `SatakeTheory.MainEquivalence.hasNoCoefficientAt_valuesAlong`: **values are killed.**
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
  SSet DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands HopfAlgebra LanglandsTheory
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

/-- A root with one point of the curve, as a pair of a root and a point over its algebra. -/
theorem exists_hom_rootWithPoint {z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
    {x : testScheme z.fst.point.algebra ⟶ X}
    (h : z.snd.2 = fun _ => testHom (eqToHom z.base_eq.symm) ≫ x) :
    ∃ m : z ⟶ rootWithPoint z.fst x, m.fst = 𝟙 _ := by
  let ψ : z.snd ⟶ (rootWithPoint z.fst x).snd :=
    CategoryOfElements.homMk _ _ (eqToHom z.base_eq) (by
      rw [h]
      exact funext fun _ => (testHom_comp_comp _ _ x).symm.trans ((congrArg (testHom · ≫ x)
        (eqToHom_trans _ _)).trans ((congrArg (· ≫ x) (PuncturedDiscData.testHom_id _)).trans
          (Category.id_comp x))))
  obtain ⟨m, hm, -⟩ := exists_prod_hom_of_isHomLift (P := z) (Q := rootWithPoint z.fst x) (𝟙 _)
    (𝟙 z.fst) ψ (IsHomLift.id rfl)
    (IsHomLift.of_fac' _ _ _ z.base_eq rfl ((Category.comp_id _).trans (Category.comp_id _)).symm)
  exact ⟨m, hm⟩

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {ι : Type u} [Finite ι] {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁]
  [AddCommGroup Λ₂] {D : CellDatum k H ι Λ₁ Λ₂} {β : D.P.Base} {m : ι → ℤ}
  {F : StableHomotopy (isStableCategory_halfTwisted L)}

section Chart

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {y : testScheme S ⟶ X} {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {z : SquareRootPoint L}
  [hz : Algebra.Smooth k z.point.algebra]
  {h : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) S) ⟶ z.point.algebra} [IsIso h]
  {x₀ : testScheme z.point.algebra ⟶ X} {hx₀V : ⊤ ≤ x₀.left ⁻¹ᵁ V} {σ : PointSection z.point x₀}
  {ρ : MatrixRealisation k H} {N : ℕ} {M : SchemeCrystals (testScheme z.point.algebra)}
  {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme z.point.algebra)}
  {ε : E ⟶ (schemeInverse (snd _ _)).obj M}

/-- **The value at a chart** has coefficient zero, if it is the direct image along lattices of a
crystal with kernels along affine spaces. -/
theorem HasChangedRoots.isZero_coefficient (hσ : HasChangedRoots ht D β m h hV hs hx₀V σ)
    (hx₀ : x₀ = testHom h ≫ testHom (toOrbit D β m 0 S) ≫ y) (hF : killedAt L ht D β m F)
    (hH : IsReductive k H) (T : BorelTorus k H Λ)
    (hE : vanishesOff _ (loopClosed (testScheme z.point.algebra) ρ N) E)
    (hε : (schemeInverse (snd _ _)).IsUniversalArrowTo ε)
    (hE' : HasConstantKernels σ hV hs hx₀V E F) :
    IsZero ((Joint.coefficient (Frame.schemePoint (𝟙 (testScheme z.point.algebra)))
      (toOrbit D β m 0 S ≫ h).hom (h.hom (D.orbitCharacter β m 0 S))).obj M) := by
  have h₀ (R : CommAlgCat.{u} k) : Algebra.Smooth R (MvPolynomial (D.OrbitIndex β m 0) R) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have hf : (toOrbit D β m 0 S ≫ h).hom.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap.2 (h₀ S)).comp (.of_bijective (f := h.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso h))
  refine isZero_coefficient_of_pieces _ hf _ hε fun t₀ => ?_
  obtain ⟨B, _, b, ht₀, hb | ⟨g, hg, rfl⟩⟩ := exists_smooth_loopPointOver hH T t₀
  · exact ⟨B, ‹_›, b, ht₀, hasNoCoefficientAlong_of_vanishesOff hE hb⟩
  refine ⟨B, ‹_›, _, ht₀, hasNoCoefficientAlong_of_covering hf fun S' _ i j p => ?_⟩
  obtain ⟨P, hP, l, w, e, ψ, he, hp, hψ, hch⟩ := hσ j ((loopGroupPresheaf k H).map i g) p
  have hA : Algebra.Smooth k (MvPolynomial (D.OrbitIndex β m 0) P.algebra) := .comp k P.algebra _
  have hw : Algebra.Smooth k w.point.point.algebra := .of_equiv (CommAlgCat.algEquivOfIso e)
  let f : P.algebra ⟶ w.point.point.algebra := toOrbit D β m 0 P.algebra ≫ e.hom
  have hsq : IsPushout (toOrbit D β m 0 S ≫ h) (j ≫ l) ψ f :=
    (CommAlgCat.isPushout_mvPolynomial (j ≫ l).hom (D.OrbitIndex β m 0)).of_iso (Iso.refl _)
      (asIso h) (Iso.refl _) e (Category.id_comp _).symm
      ((Category.comp_id (j ≫ l)).trans (Category.id_comp (j ≫ l)).symm) hψ.symm
      (Category.id_comp _).symm
  refine ⟨P.algebra, w.point.point.algebra, hP, hw, l, ψ, f, hp, hsq, ?_⟩
  have hg₁ : OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map l
      ((loopGroupPresheaf k H).map i g)) := (hg.map i.hom).map l.hom
  have hy : testHom ψ ≫ x₀ = testHom f ≫ testHom (j ≫ l) ≫ y := by
    rw [hx₀, ← testHom_comp_comp, ← testHom_comp_comp, ← testHom_comp_comp, ← hsq.w, Category.assoc]
  have hg₂ : (loopGroupPresheaf k H).map ((l ≫ toOrbit D β m 0 P.algebra) ≫ e.hom)
      ((loopGroupPresheaf k H).map i g) = (loopGroupPresheaf k H).map f
        ((loopGroupPresheaf k H).map l ((loopGroupPresheaf k H).map i g)) := by
    rw [Category.assoc]
    exact loopGroupPresheaf_map_comp l f _
  rw [hg₂] at hch
  obtain ⟨K, ⟨a⟩⟩ := hE' w.point e (f := f) rfl ψ hy hg₁ hch
  have hp₁ : testHom f ≫ loopPointOver hg₁ = testHom ((i ≫ l) ≫ f) ≫ loopPointOver hg := by
    have e₁ : testHom i ≫ loopPointOver hg = loopPointOver (hg.map i.hom) :=
      Over.OverMorphism.ext (map_windowPoint hg i.hom)
    have e₂ : testHom l ≫ loopPointOver (hg.map i.hom) = loopPointOver hg₁ :=
      Over.OverMorphism.ext (map_windowPoint (hg.map i.hom) l.hom)
    rw [← e₂, ← e₁, ← testHom_comp_comp, ← testHom_comp_comp, Category.assoc]
  rw [hp₁] at a
  have hχ : ψ.hom (h.hom (D.orbitCharacter β m 0 S)) =
      e.hom.hom (D.orbitCharacter β m 0 P.algebra) :=
    (congrArg (fun q => q.hom (D.orbitCharacter β m 0 S)) hψ).trans
      (congrArg e.hom.hom (D.map_orbitCharacter_eq β m 0
        (f := (mapPolynomial (D.OrbitIndex β m 0) (j ≫ l)).hom) fun i => MvPolynomial.map_X _ i))
  have hw' : Algebra.Smooth k ((squareRootGerbe L).p.obj w.point) := hw
  refine isZero_coefficient_of_schemeInverse (W := squareRootGerbe L) (w := w.point) f
    (smooth_of_isPushout hsq.flip hf) (ψ.hom (h.hom (D.orbitCharacter β m 0 S))) _ a ?_
  rw [hχ]
  have hq {q : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) P.algebra) ⟶
      w.point.point.algebra} (hq : q = w.hom.map) :
      IsZero ((Joint.coefficient (X := squareRootGerbe L) w.point
        (toOrbit D β m 0 P.algebra ≫ q).hom (q.hom (D.orbitCharacter β m 0 P.algebra))).obj
          ((ofHalfTwisted L).obj F)) := by
    subst hq
    exact hF P hP w hw
  exact hq he

end Chart

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {P₀ : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- Values of irreducible representations at the other points of the curve are killed if the crystal
is. -/
theorem hasNoCoefficientAt_valuesAlong_of_simple (hH : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P₀.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P₀.toBorelTorus Pd.toBorelTorus η S) (hb : IsColourValue hS.1 hG b)
    {V₀ : FDComod.{u, u} k Hd} (hV₀ : Simple V₀) {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero V₀) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) (hF : killedAt L ht D β m F)
    (P : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k P.algebra]
    (y : testScheme P.algebra ⟶ X) (hy : ratPointImage x ∉ Set.range y.left) :
    HasNoCoefficientAt ht D β m ((valuesAlong b O).obj F) P y := by
  obtain ⟨ρ, N, hE⟩ := exists_valueCrystal hH hGd hdual hη hS hb hV₀ hc hO
  refine hasNoCoefficientAt_of_sections D β m _ (fun P _ y hy E₀ σ V s hV hs hyV => ?_) P y hy
  intro z hz' Q h hh hz
  let f := toOrbit D β m 0 P.algebra
  let h' : Q.toBun ⟶ z.fst.point := h
  have hh' : IsIso h'.map := hh
  let x₀ : testScheme z.fst.point.algebra ⟶ X := testHom h'.map ≫ testHom f ≫ y
  have hx₀V : ⊤ ≤ x₀.left ⁻¹ᵁ V := fun _ _ => hyV trivial
  obtain ⟨σ₀, hσ₀⟩ := exists_hasChangedRoots D β m hy E₀ σ hV hs hyV Q h' (x₀ := x₀) rfl hx₀V
  have hz₀ : Algebra.Smooth k z.fst.point.algebra := hz'
  obtain ⟨E, ε, hE₁, hε, hE₂⟩ := hE F z.fst x₀ hV hs hx₀V σ₀
  obtain ⟨n, hn⟩ := exists_hom_rootWithPoint (z := z) (x := x₀) (hz.trans (funext fun _ =>
    (testHom_comp_comp f (h'.map ≫ eqToHom z.base_eq.symm) y).trans
      (testHom_comp_comp h'.map (eqToHom z.base_eq.symm) _)))
  let g : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) P.algebra) ⟶ z.fst.point.algebra :=
    h'.map
  have hg : IsIso g := hh
  have key := hσ₀.isZero_coefficient (S := P.algebra) (h := g) rfl hF hH P₀.toBorelTorus hE₁ hε hE₂
  let W := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  have hz₁ : Algebra.Smooth k (W.p.obj (rootWithPoint z.fst x₀)) := hz'
  have key' : IsZero ((Joint.coefficient (X := W) (rootWithPoint z.fst x₀) (f ≫ g).hom
      (g.hom (D.orbitCharacter β m 0 P.algebra))).obj ((valuesAlong b O).obj F)) :=
    coefficient_chartRestriction (W := W) (w := rootWithPoint z.fst x₀) (f ≫ g)
      (g.hom (D.orbitCharacter β m 0 P.algebra)) ((valuesAlong b O).obj F) ▸ key
  have hn' : W.p.map n = 𝟙 z.fst.point.algebra :=
    (congrArg (squareRootGerbe L).p.map hn).trans ((squareRootGerbe L).p.map_id _)
  obtain ⟨i⟩ := Joint.nonempty_chartComplex_iso (X := W) n
  obtain ⟨a⟩ := Joint.nonempty_coefficient_iso_of_values (Θ := 𝟭 _) (Ξ := 𝟭 _)
    (e := (W.p.map n).hom) (hn' ▸ Function.bijective_id) i (f ≫ g).hom
    (g.hom (D.orbitCharacter β m 0 P.algebra))
  have h₁ {e : z.fst.point.algebra ⟶ z.fst.point.algebra} (he : e = 𝟙 _) :
      IsZero ((Joint.coefficient (X := W) (rootWithPoint z.fst x₀) (e.hom.comp (f ≫ g).hom)
        (e.hom (g.hom (D.orbitCharacter β m 0 P.algebra)))).obj ((valuesAlong b O).obj F)) := by
    subst he
    exact key'
  exact (h₁ hn').of_iso (a.app _)

/-- **Values of representations at the other points of the curve are killed** if the crystal is. -/
theorem hasNoCoefficientAt_valuesAlong (hH : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P₀.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P₀.toBorelTorus Pd.toBorelTorus η S) (hb : IsColourValue hS.1 hG b)
    (hF : killedAt L ht D β m F) (V : RepresentationSheaf X η)
    (P : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k P.algebra]
    (y : testScheme P.algebra ⟶ X) (hy : ratPointImage x ∉ Set.range y.left) :
    HasNoCoefficientAt ht D β m ((valuesAlong b V.1).obj F) P y := by
  obtain ⟨O, V₀, c, hc, hO⟩ := V
  intro z _ Q h hh hz
  let K : ObjectProperty (StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)) := fun G =>
    IsZero ((Joint.coefficient z (toOrbit D β m 0 P.algebra ≫ h.map).hom
      (h.map.hom (D.orbitCharacter β m 0 P.algebra))).obj G)
  have : K.IsTriangulated := Joint.isTriangulated_isZero_coefficient _ _ _
  have : K.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso (Functor.mapIso _ e.symm)⟩
  exact valuesAlong_of_simple hH hGd hη hb (K := K) (fun hV _ hc _ hO =>
    hasNoCoefficientAt_valuesAlong_of_simple hH hGd hdual hη hS hb hV hc hO hF P y hy Q h hh hz)
      hc hO

end SatakeTheory.MainEquivalence
