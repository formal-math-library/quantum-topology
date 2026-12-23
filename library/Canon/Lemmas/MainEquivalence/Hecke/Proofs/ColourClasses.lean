import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TwistedCrystals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopChains
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# The sheaf of a Hecke colour at chains

The sheaf of a Hecke colour on discs is the product of a kernel with a line on the curve.  At a
chain of the action of the colour its value is that of the kernel, multiplied with the value of the
line at the moving point.  So it vanishes where the kernel does, and at the chain of a loop it is
given by the inverse loop, up to the line.

## Main results

* `SatakeTheory.MainEquivalence.sheafClass_chainValue`: the value at a chain.
* `SatakeTheory.MainEquivalence.isZero_chainSheaf_slicePoint`: it is zero if the loop avoids a level.
* `SatakeTheory.MainEquivalence.exists_isLoopAt_chainSheaf`: the value at chains of loops.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap pointSpec)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

omit [CharZero k] in
/-- The point of the curve of the disc of a chain. -/
theorem chainDisc_point (c : (actionFibre L e).obj) :
    (algSpec (CommRingCat.of k)).map (eqToHom ((((chainColour hG e).comp (discChain hL hG s)).comp
      (stepPoint hL)).w_obj c)).op ≫ ((((chainColour hG e).comp (discChain hL hG s)).comp
        (stepPoint hL)).obj c).2 = actingPoint c := by
  obtain ⟨h, hc⟩ := exists_map_crossDisc hG c
  let d : (localFibre hL (identity (heckeColour.{u} 0))).obj :=
    ((chainColour hG e).comp (discChain hL hG s)).obj c
  have h₁ : (((stepPoint hL).obj d).2 : testScheme d.1.chain.algebra ⟶ X) =
      testHom (crossDisc hG c).chain.map ≫ actingPoint c := colourDisc_points_eq hG c _
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ actingPoint c) ?_).trans (Category.id_comp _)
  rw [hc]
  have h₂ : eqToHom h ≫ eqToHom ((((chainColour hG e).comp (discChain hL hG s)).comp
      (stepPoint hL)).w_obj c) = 𝟙 c.1.chain.algebra :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  exact ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans ((congrArg
    (fun q => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op q)) h₂).trans
      ((algSpec (CommRingCat.of k)).map_id _))

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}

/-- **The value of the sheaf of a colour at a chain** is that of the kernel, up to the line at the
point of the chain. -/
theorem sheafClass_chainValue (h : sheafClass (discSheaf hL hv₀) =
      pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    (c : (actionFibre L e).obj) {x : pointSpec c ⟶ X} (hx : actingPoint c = x) :
    sheafClass ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e)))).as.as =
      inverseClass x l * sheafClass ((chartRestriction c).obj ((hoPull (deRhamMap
        ((chainColour hG e).comp (discChain hL hG s)))).obj J)).as.as := by
  let D := (chainColour hG e).comp (discChain hL hG s)
  obtain ⟨l₀, rfl⟩ := Prestack.exists_sheafClass_eq l
  have h₁ : sheafClass (chainSheaf hG hv₀ (e := e)) =
      pullbackClass (deRhamMap (D.comp (stepPoint hL))) (sheafClass l₀) *
        pullbackClass (deRhamMap D) (sheafClass J.as.as) := by
    rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL hG s hv₀,
      ← Prestack.pullbackClass_sheafClass, ← pullbackClass_deRhamMap_comp, h]
    exact (map_mul (pullbackClass (deRhamMap D)) _ _).trans (congrArg (· * _)
      (pullbackClass_deRhamMap_comp _ _ _).symm)
  let q := deRhamMap (ClassicalPrestack.pointFunctor (actionFibre L e) (𝟙 (pointSpec c)))
  have h₂ : sheafClass ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e)))).as.as =
      pullbackClass q (sheafClass (chainSheaf hG hv₀ (e := e))) :=
    (Prestack.pullbackClass_sheafClass q _).symm
  have h₃ : sheafClass ((chartRestriction c).obj ((hoPull (deRhamMap D)).obj J)).as.as =
      pullbackClass q (pullbackClass (deRhamMap D) (sheafClass J.as.as)) :=
    ((congrArg (pullbackClass q) (Prestack.pullbackClass_sheafClass (deRhamMap D) _)).trans
      (Prestack.pullbackClass_sheafClass q _)).symm
  have h₄ : pullbackClass q (pullbackClass (deRhamMap (D.comp (stepPoint hL))) (sheafClass l₀)) =
      inverseClass x (sheafClass l₀) := by
    let o := ((D.comp (stepPoint hL)).obj c).2
    let r := (algSpec (CommRingCat.of k)).map (eqToHom ((D.comp (stepPoint hL)).w_obj c)).op
    have ho : r ≫ o = x := (chainDisc_point hL hG c).trans hx
    obtain ⟨i⟩ := nonempty_chartRestriction_comp_iso (D.comp (stepPoint hL)) c
    have h₅ : chartRestriction ((D.comp (stepPoint hL)).obj c) = schemeInverse o :=
      congrArg (StableHomotopy.map _ _) (Frame.pointRestriction_schemePoint o)
    have h₆ : (schemeInverse r).obj ((chartRestriction ((D.comp (stepPoint hL)).obj c)).obj
        (hoObj l₀)) = (schemeInverse x).obj (hoObj l₀) := by
      rw [h₅, ← ho]
      exact (Functor.congr_obj (schemeInverse_comp r o) _).symm
    let M := (chartRestriction c).obj ((hoPull (deRhamMap (D.comp (stepPoint hL)))).obj (hoObj l₀))
    let N := (schemeInverse x).obj (hoObj l₀)
    have h₇ : sheafClass M.as.as = sheafClass N.as.as :=
      Prestack.sheafClass_eq_iff.2 ⟨i.app (hoObj l₀) ≪≫ eqToIso h₆⟩
    have h₈ : pullbackClass q (pullbackClass (deRhamMap (D.comp (stepPoint hL)))
        (sheafClass l₀)) = sheafClass M.as.as :=
      (congrArg (pullbackClass q) (Prestack.pullbackClass_sheafClass _ _)).trans
        (Prestack.pullbackClass_sheafClass q _)
    exact h₈.trans (h₇.trans (Prestack.pullbackClass_sheafClass _ _).symm)
  rw [h₂, h₃, h₁]
  exact (map_mul (pullbackClass q) _ _).trans (congrArg (· * _) h₄)

/-- **The kernel is the value of the sheaf of a colour**, without the line. -/
theorem toSkeleton_chainSheaf_mul {l : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ}
    (h : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL))
      (l : SheafClasses (LanglandsStatement.schemeDeRham X)) * sheafClass J.as.as)
    (c : (actionFibre L e).obj) {x : pointSpec c ⟶ X} (hx : actingPoint c = x)
    {K : SchemeCrystals (pointSpec c)}
    (hK : Nonempty ((chartRestriction c).obj ((hoPull (deRhamMap ((chainColour hG e).comp
      (discChain hL hG s)))).obj J) ≅ K)) :
    let κ := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
    toSkeleton (κ.obj ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e))))) *
        inverseClass x (l⁻¹ : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ) =
      toSkeleton (κ.obj K) := by
  intro κ
  obtain ⟨j⟩ := hK
  let M := (chartRestriction c).obj ((hoPull (deRhamMap
    ((chainColour hG e).comp (discChain hL hG s)))).obj J)
  have h₁ : toSkeleton (κ.obj ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e))))) =
      inverseClass x (l : SheafClasses _) * toSkeleton (κ.obj M) :=
    sheafClass_chainValue hL hG h c hx
  have h₂ : toSkeleton (κ.obj M) = toSkeleton (κ.obj K) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨κ.mapIso j⟩
  rw [h₁, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul, h₂]

section Zero

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {c : (actionFibre L e).obj} {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
  {ρ : MatrixRealisation k H} {N : ℕ}
  {g : LoopGroup k H ((lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n))}
  (hM : ((isModifications_lastSlice (colourAction.{u + 1} 0 e) v ha).naturalClass hy σ hV ht
    hx).cls (slicePoint n) = loopTorsorClass k H _ g)

include hM

/-- **The sheaf of a colour vanishes** at the chains whose loops avoid the level. -/
theorem isZero_chainSheaf_slicePoint (h : sheafClass (discSheaf hL hv₀) =
      pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    (hJ : ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
      zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F).level ρ N a}))
    (hn : slicePoint n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 e) v)
      {y | ((isModifications_lastSlice (colourAction.{u + 1} 0 e) v ha).naturalClass hy σ hV ht
        hx).level ρ N y}) :
    IsZero ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e)))) := by
  obtain ⟨l', hl'⟩ := Prestack.exists_sheafClass_eq (inverseClass (actingPoint c) l)
  have h₁ := sheafClass_chainValue hL hG h c rfl
  have h₂ := isZero_kernel_slicePoint hL hG hH hV ht J 𝒜 F ha n σ hy hx hM hJ hn
  refine isZero_of_sheafClass_eq_mul (h₁.trans ((mul_comm _ _).trans
    (congrArg (_ * ·) hl'.symm))) h₂

end Zero

section Loops

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {ρ : MatrixRealisation k H} {N : ℕ} (K : SchemeCrystals (ρ.latticeAmbient N k))
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (hρ : IsSelfDual ρ)
  {B : CommAlgCat.{u} k} (g : LoopGroup k H B) {k' : Type u} [Field k'] [IsAlgClosed k']
  [Algebra k k'] (t₀ : B ⟶ .of k k')
  (z₀ : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).p.obj v ⟶ .of k k')

/-- **The sheaf of a colour at chains of loops**: every loop over a reduced algebra is that of a
chain with roots, at which the sheaf is given by the inverse loop, up to the line. -/
theorem exists_isLoopAt_chainSheaf {l : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ}
    (h : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL))
      (l : SheafClasses (LanglandsStatement.schemeDeRham X)) * sheafClass J.as.as)
    (i : (hoPullback (windowChains hV ht hH 𝒜 F T hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    [_root_.IsReduced B]
    [Algebra.Smooth k ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).p.obj v)]
    (hg : OneLabel.HasLevel ρ N g⁻¹) :
    ∃ (c : (actionFibre L e).obj) (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
      (ρ' : B ⟶ (lastSlice (colourAction.{u + 1} 0 e) v).p.obj (lastPoint c n))
      (u : (lastSlice (colourAction.{u + 1} 0 e) v).p.obj (lastPoint c n) ⟶ .of k k'),
      IsLoopAt ha hy σ hV ht hx g t₀ z₀ (lastPoint c n) ρ' u ∧
      let z : pointSpec c ⟶ testScheme ((rootedCurveFibre L _).p.obj v) :=
        testHom (sliceParam ha (lastPoint c n))
      toSkeleton ((toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))).obj
          ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := e))))) * inverseClass z
            (inverseClass x (l⁻¹ : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ)) =
        toSkeleton ((colourPullback ((Prestack.schemeDeRham k).map (testHom ρ'))).obj
          ((toSheafColours (LanglandsStatement.schemeDeRham (testScheme B))).obj
            ((schemeInverse (loopPointOver hg)).obj K))) := by
  obtain ⟨c, n, ρ', u, hu, hj⟩ := exists_isLoopAt_kernel hL hG hH ha hy σ hV ht hx J K 𝒜 F T hρ g
    t₀ z₀ i hg
  have hc : actingPoint c = testHom (sliceParam ha (lastPoint c n)) ≫ x :=
    actingPoint_eq_chainPoint ha n hy
  exact ⟨c, n, ρ', u, hu, (congrArg (_ * ·) (inverseClass_comp _ x _).symm).trans
    ((toSkeleton_chainSheaf_mul hL hG h c hc hj).trans
      (toSkeleton_schemeInverse_comp (testHom ρ') (loopPointOver hg) K))⟩

end Loops

end SatakeTheory.MainEquivalence

end
