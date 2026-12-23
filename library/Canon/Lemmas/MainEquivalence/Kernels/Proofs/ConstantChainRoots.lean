import Canon.Lemmas.MainEquivalence.Kernels.AffineSpaceRoots
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist
import Canon.Lemmas.SatakeTheory.Existence.TwoStepRoots
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.LevelWindow

/-!
# Canonical roots along affine spaces

The roots of chains of modifications over a polynomial ring over a smooth algebra are determined by
those at zero, as square roots of lines are.  So a point of the affine Grassmannian over such a ring
has an isomorphism from its canonical root as soon as its restriction to zero has one.

## Main results

* `SatakeTheory.MainEquivalence.exists_rootMap_of_constantCoeff`: maps of chains with one run.
* `SatakeTheory.MainEquivalence.nonempty_openLevelRoots_of_constantCoeff`: canonical roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.OpenWindow
open _root_.MainEquivalence.LeviTwist (surjective_lift_curry)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S σ : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [Finite σ]

include hH in
/-- **Maps of roots of chains along affine spaces**: a map of chains with one run, over an
isomorphism of polynomial rings, lifts to the roots if it does so at zero. -/
theorem exists_rootMap_of_constantCoeff {A B A₀ B₀ : RootedChainPoint.{u, u + 1} k H X}
    [Subsingleton (RootSet B.chain.operation)] (hB : Nonempty (RootSet B₀.chain.operation))
    (f : A.chain ⟶ B.chain) [IsIso (ChainPoint.Hom.map f)] (μ : A ⟶ A₀) (ν : B ⟶ B₀) (f₀ : A₀ ⟶ B₀)
    (hf : (RootedChainPoint.toChain k H X).map μ ≫ (RootedChainPoint.toChain k H X).map f₀ =
      f ≫ (RootedChainPoint.toChain k H X).map ν)
    (e : B.chain.algebra ≃+* MvPolynomial σ S)
    (hν : Function.Surjective (RootedChainPoint.Hom.chain ν).map.hom) (he : ∀ r,
      (RootedChainPoint.Hom.chain ν).map.hom r = 1 → MvPolynomial.constantCoeff (e r) = 1) :
    ∃ l : A ⟶ B, (RootedChainPoint.toChain k H X).map l = f := by
  have := isReduced_of_smooth k S
  let := Algebra.compHom S (algebraMap ℚ k)
  have hinv := invertible_runDet_chainPoint.{u, u + 1} (X := X) hH
  have hpush {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :=
    exists_runPushMap hH f h
  obtain ⟨E₀⟩ := hB
  have h₁ := RootSet.isComap_comap (RootedChainPoint.Hom.chain ν).operation E₀
  have h₂ := RootSet.isComap_comap (ChainPoint.Hom.operation f)
    (RootSet.comap (RootedChainPoint.Hom.chain ν).operation E₀)
  have h₃ := h₂.comp h₁
  obtain ⟨M, s, j, hM, hs, hj⟩ := exists_root_of_isIso hinv hpush f h₂
  let g : A.chain ⟶ B₀.chain := f ≫ RootedChainPoint.Hom.chain ν
  have key (m : A ⟶ B₀) (g : A.chain ⟶ B₀.chain) (hm : RootedChainPoint.Hom.chain m = g)
      {D : RootSet A.chain.operation} (h : RootSet.IsComap (ChainPoint.Hom.operation g) D E₀) :
      ∃ φ : A.root D →ₛₗ[(ChainPoint.Hom.map g).hom.toRingHom] B₀.root E₀,
        Submodule.span B₀.chain.algebra (Set.range φ) = ⊤ ∧ ∀ x y,
          B₀.square E₀ (φ x ⊗ₜ φ y) = runPush hpush g h (A.square D (x ⊗ₜ y)) := by
    subst hm
    exact ⟨m.root h, m.span_root h, square_root hpush m h⟩
  obtain ⟨φ, hφ, hφs⟩ := key (μ ≫ f₀) g hf h₃
  let φ' : M →ₛₗ[(ChainPoint.Hom.map g).hom.toRingHom] B₀.root E₀ :=
    semilinearComp (ν.root h₁) j fun _ => rfl
  have hφ's (x y) : B₀.square E₀ (φ' x ⊗ₜ φ' y) = runPush hpush g h₃ (s (x ⊗ₜ y)) :=
    (square_root hpush ν h₁ _ _).trans ((congrArg _ (hj x y)).trans
      (runPush_comp hpush _ h₁ rfl h₃ _))
  have := A.invertible (RootSet.comap (ChainPoint.Hom.operation f)
    (RootSet.comap (RootedChainPoint.Hom.chain ν).operation E₀))
  have := B₀.invertible E₀
  have := hinv A.chain (RootSet.comap (ChainPoint.Hom.operation f)
    (RootSet.comap (RootedChainPoint.Hom.chain ν).operation E₀))
  have := hinv B₀.chain E₀
  let i := CommAlgCat.algEquivOfIso (asIso (ChainPoint.Hom.map f))
  obtain ⟨m, hm⟩ := exists_map_square_of_image (i.toRingEquiv.trans e)
    (ν := (ChainPoint.Hom.map g).hom.toRingHom) (hν.comp i.surjective) (fun _ hr => he _ hr)
    (surjective_lift_curry (A.square_bijective _).surjective)
    (surjective_lift_curry hs.surjective) hφ (span_range_of_square hs.surjective
      (B₀.square_bijective E₀).surjective (span_runPush hpush g h₃) hφ's) (span_runPush hpush g h₃)
    (u := fun x y => B₀.square E₀ (x ⊗ₜ y)) (fun x y => (hφs x y).symm) fun x y => (hφ's x y).symm
  obtain ⟨l, hl, -⟩ := exists_hom_of_one_run hinv hpush f (fun _ => Subsingleton.elim _ _) h₂
    (semilinearComp j m fun _ => rfl) fun x y => (hj _ _).trans (congrArg _ (hm x y))
  exact ⟨l, hl⟩

variable [Algebra.FinitePresentation k H] {V : X.left.Opens} {t : Γ(X.left, V)}
  (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Canonical roots along affine spaces**: a point of a level over a polynomial ring has an
isomorphism from its canonical root if it has one at zero. -/
theorem nonempty_openLevelRoots_of_constantCoeff
    {a a₀ : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).obj} (m : a ⟶ a₀)
    (e : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).p.obj a ≃+* MvPolynomial σ S)
    (hm : Function.Surjective (((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).p.map m).hom)
    (he : ∀ r, (((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).p.map m).hom r = 1 →
      MvPolynomial.constantCoeff (e r) = 1)
    (h : Nonempty ((openLevelRoots hV ht hH 𝒜 F ρ N).obj a₀)) :
    Nonempty ((openLevelRoots hV ht hH 𝒜 F ρ N).obj a) := by
  obtain ⟨s⟩ := h
  let T := openLevelRooted hV ht hH 𝒜 F ρ N
  let K := canonicalRoot (spinorRoot hH 𝒜 F) T fun a => a.obj.property
  let η := canonicalOver (spinorRootChain hH 𝒜 F) T fun a => a.obj.property
  let f : (K.obj a).chain ⟶ (T.obj a).chain := η.app a
  have : Subsingleton (RootSet (T.obj a).chain.operation) :=
    (isNegation_grassmannianSign a.obj.obj.obj).2.1
  have : IsIso (ChainPoint.Hom.map f) := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨l, hl⟩ := exists_rootMap_of_constantCoeff hH
    (isNegation_grassmannianSign a₀.obj.obj.obj).1 f (K.map m) (T.map m) s.1
    ((congrArg _ s.2).trans (η.naturality m)) e hm he
  exact ⟨l, hl⟩

end SatakeTheory.MainEquivalence

end
