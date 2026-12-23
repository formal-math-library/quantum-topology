import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairCrystal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SectionCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover

/-!
# Chains of given loops

Every loop over a reduced algebra changes a bundle with a section on the disc.  The chains that do
so are smooth over the pairs of parameters of the loop and of the bundle, have roots at both ends,
and reach each point over an algebraically closed field.  The kernel of a Hecke colour is given at
them by the inverse of the loop.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsLoopAt`: chains that change their last bundle by a loop.
* `SatakeTheory.MainEquivalence.exists_isLoopAt`: every loop occurs.
* `SatakeTheory.MainEquivalence.exists_isLoopAt_kernel`: the kernel of a colour at such chains.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Maps to an algebraically closed field extend to smooth algebras that reach them. -/
theorem exists_comp_eq_of_isAlgClosed {k : Type u} [Field k] {C D : CommAlgCat.{u} k} {φ : C ⟶ D}
    (hφ : φ.hom.toRingHom.Smooth) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (u : C ⟶ .of k K) (hu : PrimeSpectrum.comap u.hom.toRingHom ⊥ ∈
      Set.range (PrimeSpectrum.comap φ.hom.toRingHom)) : ∃ e : D ⟶ .of k K, φ ≫ e = u := by
  let W : ClassicalPrestack k := .ofFunctor ((Functor.const _).obj PUnit.{u + 1})
  let a : W.obj := ⟨C, ⟨⟩⟩
  let b : W.obj := ⟨D, ⟨⟩⟩
  let w : W.obj := ⟨.of k K, ⟨⟩⟩
  obtain ⟨g, hg⟩ := exists_factor_of_isAlgClosed (W := W) (a := a) (b := b) (w := w) (Iso.refl _)
    (m := ⟨φ, rfl⟩) hφ ⟨u, rfl⟩ hu
  exact ⟨g.1, congrArg Subtype.val hg⟩

/-- The class of a loop over another algebra. -/
theorem map_loopTorsorClass_map {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (φ : B ⟶ C)
    (g : LoopGroup k H A) : (torsorGrassmannian (hopfGroup k H)).map φ
        (loopTorsorClass k H B ((loopGroupPresheaf k H).map f g)) =
      loopTorsorClass k H C ((loopGroupPresheaf k H).map (f ≫ φ) g) :=
  (OneLabel.map_loopTorsorClass φ _).trans (congrArg (loopTorsorClass k H C)
    (DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((loopGroupPresheaf k H).map_comp f φ)).symm g))

section Slice

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  {v : (rootedCurveFibre L (identityOperation Z)).obj}

include ha in
/-- Chains with a given last bundle have all their roots smooth locally. -/
theorem exists_smooth_lastPoint (y : (lastSlice h v).obj) (hy : IsReduced ((lastSlice h v).p.obj y))
    (p : PrimeSpectrum ((lastSlice h v).p.obj y)) :
    ∃ (c : (rootedCurveFibre L (mapOperation h)).obj)
      (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c)) (f : y ⟶ lastPoint c n),
      ((lastSlice h v).p.map f).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((lastSlice h v).p.map f).hom.toRingHom) := by
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  have hR := (holdsSmoothLocally_toRootedTarget (L := L) (toEnd h) c₀
    (eq_start_or_eq_lift_toEnd ha c₀) fun h' =>
      inputs_lift_toEnd_ne ha c₀ (h' ▸ rfl)).coversLocus_univ
  obtain ⟨c, m, hm, hp⟩ := hR.exists_smooth y.1 trivial hy p
  exact ⟨c, y.2 ≫ (lastChain L h).map m, CategoryOfElements.homMk _ _ m rfl, hm, hp⟩

end Slice

section Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  {v : (rootedCurveFibre L (identityOperation Z)).obj}
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode h a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode h a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {B : CommAlgCat.{u} k} (g : LoopGroup k H B)
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  (t₀ : B ⟶ .of k K) (z₀ : (rootedCurveFibre L (identityOperation Z)).p.obj v ⟶ .of k K)

/-- The parameters of a chain with a given last bundle. -/
abbrev sliceParam (y : (lastSlice h v).obj) :
    (rootedCurveFibre L (identityOperation Z)).p.obj v ⟶ (lastSlice h v).p.obj y :=
  CommAlgCat.ofHom (lastModification ha y).map

/-- A chain **changes its last bundle by a loop** `g`, is smooth over the pairs of parameters of the
loop and of the bundle, and has a point over the given ones. -/
structure IsLoopAt (y : (lastSlice h v).obj) (ρ' : B ⟶ (lastSlice h v).p.obj y)
    (u : (lastSlice h v).p.obj y ⟶ .of k K) : Prop where
  comp_left : ρ' ≫ u = t₀
  comp_right : sliceParam ha y ≫ u = z₀
  smooth : (Algebra.TensorProduct.productMap ρ'.hom (sliceParam ha y).hom).toRingHom.Smooth
  cls_eq : (lastClass ha hy σ hV ht hx).cls y =
    loopTorsorClass k H _ ((loopGroupPresheaf k H).map ρ' g)

variable {ha hy σ hV ht hx g t₀ z₀}

/-- The loop is carried along smooth maps. -/
theorem IsLoopAt.exists_of_hom {y y' : (lastSlice h v).obj} {ρ' : B ⟶ (lastSlice h v).p.obj y}
    {u : (lastSlice h v).p.obj y ⟶ .of k K} (hu : IsLoopAt ha hy σ hV ht hx g t₀ z₀ y ρ' u)
    (f : y ⟶ y') (hf : ((lastSlice h v).p.map f).hom.toRingHom.Smooth)
    (hp : PrimeSpectrum.comap u.hom.toRingHom ⊥ ∈
      Set.range (PrimeSpectrum.comap ((lastSlice h v).p.map f).hom.toRingHom)) :
    ∃ u', IsLoopAt ha hy σ hV ht hx g t₀ z₀ y' (ρ' ≫ (lastSlice h v).p.map f) u' := by
  obtain ⟨u', hu'⟩ := exists_comp_eq_of_isAlgClosed hf u hp
  have hf' : sliceParam ha y ≫ (lastSlice h v).p.map f = sliceParam ha y' :=
    CommAlgCat.hom_ext (isPush_lastModification ha f).1
  refine ⟨u', ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hu', hu.comp_left]
  · rw [← hf', Category.assoc, hu', hu.comp_right]
  · have e : Algebra.TensorProduct.productMap (ρ' ≫ (lastSlice h v).p.map f).hom
        (sliceParam ha y').hom = ((lastSlice h v).p.map f).hom.comp
          (Algebra.TensorProduct.productMap ρ'.hom (sliceParam ha y).hom) := by
      rw [← hf']
      exact Algebra.TensorProduct.ext' fun b r => by simp
    rw [e]
    exact hu.smooth.comp hf
  · exact ((lastClass ha hy σ hV ht hx).map_cls f).symm.trans ((congrArg _ hu.cls_eq).trans
      (map_loopTorsorClass_map ρ' _ g))

omit [IsAlgClosed K] in
/-- Such chains live over reduced algebras. -/
theorem IsLoopAt.isReduced [_root_.IsReduced B]
    [Algebra.Smooth k ((rootedCurveFibre L (identityOperation Z)).p.obj v)]
    {y : (lastSlice h v).obj} {ρ' : B ⟶ (lastSlice h v).p.obj y}
    {u : (lastSlice h v).p.obj y ⟶ .of k K} (hu : IsLoopAt ha hy σ hV ht hx g t₀ z₀ y ρ' u) :
    _root_.IsReduced ((lastSlice h v).p.obj y) := by
  let R := (rootedCurveFibre L (identityOperation Z)).p.obj v
  exact isReduced_of_smoothHom (R := .of k (B ⊗[k] R)) (g := CommAlgCat.ofHom _) hu.smooth
    (SatakeTheory.isReduced_of_smooth B (B ⊗[k] R))

variable (ha hy σ hV ht hx g t₀ z₀)

omit [IsAlgClosed K] in
/-- **Loops change bundles**: every loop is that of a chain with the given last bundle. -/
theorem exists_isLoopAt [_root_.IsReduced B]
    [Algebra.Smooth k ((rootedCurveFibre L (identityOperation Z)).p.obj v)] :
    ∃ (y : (lastSlice h v).obj) (ρ' : B ⟶ (lastSlice h v).p.obj y)
      (u : (lastSlice h v).p.obj y ⟶ .of k K), IsLoopAt ha hy σ hV ht hx g t₀ z₀ y ρ' u := by
  let R := (rootedCurveFibre L (identityOperation Z)).p.obj v
  let C : CommAlgCat.{u} k := .of k (B ⊗[k] R)
  let i : B ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : R ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have hC : _root_.IsReduced C := SatakeTheory.isReduced_of_smooth B (B ⊗[k] R)
  obtain ⟨y, e, he, h₁, h₂⟩ := (isModifications_lastSlice h v ha).exists_point_of_class hy σ hV ht
    hx hC (testHom j) (loopTorsorClass k H C ((loopGroupPresheaf k H).map i g))
  let u : C ⟶ .of k K := CommAlgCat.ofHom (Algebra.TensorProduct.productMap t₀.hom z₀.hom)
  have hj : j ≫ e = sliceParam ha y := by
    have h₃ : testHom (j ≫ e) = testHom (sliceParam ha y) :=
      (PuncturedDiscData.testHom_comp _ _).trans h₁
    exact CommAlgCat.hom_ext (algHomEquivSpec.injective h₃)
  refine ⟨y, i ≫ e, inv e ≫ u, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  · rw [← hj, Category.assoc, IsIso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  · have h₃ : Algebra.TensorProduct.productMap (i ≫ e).hom (sliceParam ha y).hom = e.hom := by
      rw [← hj]
      refine Algebra.TensorProduct.ext' fun b r =>
        (Algebra.TensorProduct.productMap_apply_tmul _ _ b r).trans
          ((map_mul e.hom (b ⊗ₜ[k] 1) (1 ⊗ₜ[k] r)).symm.trans (congrArg e.hom ?_))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h₃]
    exact .of_bijective (ConcreteCategory.bijective_of_isIso e)
  · exact h₂.symm.trans (map_loopTorsorClass_map i e g)

end Loops

/-- The level of the inverse of a loop over another algebra. -/
theorem hasLevel_inv_map {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {N : ℕ} {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ N g⁻¹) :
    OneLabel.HasLevel ρ N (((loopGroupPresheaf k H).map φ g : LoopGroup k H B)⁻¹) := by
  have h := OneLabel.HasLevel.map hg φ.hom
  rwa [map_inv] at h

/-- The lattice of a loop over another algebra. -/
theorem testHom_comp_loopPointOver {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H} {N : ℕ} {A B : CommAlgCat.{u} k}
    (φ : A ⟶ B) {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ N g) {g' : LoopGroup k H B}
    (hg' : OneLabel.HasLevel ρ N g') (h : (loopGroupPresheaf k H).map φ g = g') :
    testHom φ ≫ loopPointOver hg = loopPointOver hg' := by
  have h₀ : IsLoopClass ρ N (loopTorsorClass k H A g) := ⟨g, hg, rfl⟩
  exact (congrArg (testHom φ ≫ ·) (classWindow_eq_loopPointOver h₀ hg rfl)).symm.trans
    ((map_classWindow h₀ φ).trans (classWindow_eq_loopPointOver (h₀.map φ) hg'
      ((congrArg (loopTorsorClass k H B) h).symm.trans (OneLabel.map_loopTorsorClass φ g).symm)))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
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
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  {ρ : MatrixRealisation k H} {N : ℕ} (K : SchemeCrystals (ρ.latticeAmbient N k))
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (hρ : IsSelfDual ρ)
  {B : CommAlgCat.{u} k} (g : LoopGroup k H B) {k' : Type u} [Field k'] [IsAlgClosed k']
  [Algebra k k'] (t₀ : B ⟶ .of k k')
  (z₀ : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).p.obj v ⟶ .of k k')

/-- **The kernel of a colour at chains of loops**: every loop over a reduced algebra is that of a
chain with roots at which the kernel is given by the inverse loop. -/
theorem exists_isLoopAt_kernel
    (i : (hoPullback (windowChains hV ht hH 𝒜 F T hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    [_root_.IsReduced B]
    [Algebra.Smooth k ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).p.obj v)]
    (hg : OneLabel.HasLevel ρ N g⁻¹) :
    ∃ (c : (actionFibre L e).obj) (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
      (ρ' : B ⟶ (lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n))
      (u : (lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n) ⟶ .of k k'),
      IsLoopAt ha hy σ hV ht hx g t₀ z₀ (slicePoint n) ρ' u ∧
      Nonempty ((chartRestriction c).obj ((hoPull (deRhamMap ((chainColour hG e).comp
        (discChain hL hG s)))).obj J) ≅
          (schemeInverse (testHom ρ' ≫ loopPointOver hg)).obj K) := by
  obtain ⟨y, ρ₀, u₀, h₀⟩ := exists_isLoopAt ha hy σ hV ht hx g t₀ z₀
  have hr := h₀.isReduced
  obtain ⟨c, n, f, hf, hp⟩ := exists_smooth_lastPoint ha y hr
    (PrimeSpectrum.comap u₀.hom.toRingHom ⊥)
  obtain ⟨u₁, h₁⟩ := h₀.exists_of_hom f hf hp
  have hc : _root_.IsReduced c.1.chain.algebra := isReduced_of_smoothHom hf hr
  have hg₁ : OneLabel.HasLevel ρ N (((loopGroupPresheaf k H).map (ρ₀ ≫
    (lastSlice (colourAction.{u + 1} 0 e) v).p.map f) g : LoopGroup k H _)⁻¹) :=
      hasLevel_inv_map _ hg
  obtain ⟨c', f', hf', hp', ⟨j⟩⟩ := exists_kernel_slicePoint hL hG hH hV ht J K 𝒜 F T hρ ha n σ hy
    hx h₁.cls_eq i hc hg₁ (PrimeSpectrum.comap u₁.hom.toRingHom ⊥)
  let T := toRootedTarget (L := L) (toEnd (colourAction.{u + 1} 0 e))
  let n' := n ≫ (lastChain L (colourAction.{u + 1} 0 e)).map (T.map f')
  let l : slicePoint n ⟶ slicePoint n' := CategoryOfElements.homMk _ _ (T.map f') rfl
  obtain ⟨u₂, h₂⟩ := h₁.exists_of_hom l hf' hp'
  refine ⟨c', n', _, u₂, h₂, ⟨j ≪≫ eqToIso (congrArg (fun q => (schemeInverse q).obj K) ?_)⟩⟩
  exact (congrArg (testHom ((lastSlice _ v).p.map l) ≫ ·)
    (testHom_comp_loopPointOver _ hg hg₁ (map_inv (HopfAlgebra.pointsMap k H
      (LaurentSeries.mapCoeffAlgHom _)) g))).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ loopPointOver hg) (PuncturedDiscData.testHom_comp _ _).symm))

end SatakeTheory.MainEquivalence

end
