import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist

/-!
# Coefficients of inverse images and the choice of square roots

Half-twisted crystals for `G` have inverse images on the stack of `M`-bundles with respect to two
lines: the inverse image of the given line, and a line that differs from it by a square. Over a
polynomial algebra all square roots are isomorphic, so both inverse images have the same
coefficients there.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_hoPull_coefficient_iso_hoPull`: coefficients of inverse
  images at points with isomorphic images.
* `MainEquivalence.nonempty_coefficient_iso_rootTwist`: the two inverse images.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X X' Y : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
  (F' : X'.toBasedCategory ⥤ᵇ Y.toBasedCategory) {x : X.obj} {x' : X'.obj}
  [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (X'.p.obj x')]

/-- The coefficients of two inverse images are the same at points with isomorphic images. -/
theorem nonempty_hoPull_coefficient_iso_hoPull (m : F.obj x ⟶ F'.obj x')
    (φ : X.p.obj x ⟶ X'.p.obj x') [Y.p.IsHomLift φ m] (hφ : Function.Bijective φ.hom) {S : Type u}
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] {f : S →ₐ[k] X.p.obj x}
    {f' : S →ₐ[k] X'.p.obj x'} (hf : φ.hom.comp f = f') {ψ : X.p.obj x} {ψ' : X'.p.obj x'}
    (hψ : φ.hom ψ = ψ') :
    Nonempty (hoPull (ClassicalPrestack.deRhamMap F) ⋙ coefficient x f ψ ≅
      hoPull (ClassicalPrestack.deRhamMap F') ⋙ coefficient x' f' ψ') := by
  subst hf hψ
  let e : Y.p.obj (F.obj x) ≅ X.p.obj x := eqToIso (F.w_obj x)
  have he (a : X.p.obj x) : e.hom.hom (e.inv.hom a) = a := congr($(e.inv_hom_id).hom a)
  have : Algebra.Smooth k (Y.p.obj (F.obj x)) := F.w_obj x ▸ inferInstance
  have : Y.p.IsHomLift e.hom (𝟙 (F.obj x)) := IsHomLift.id_lift_eqToHom_domain (F.w_obj x) rfl
  have : Y.p.IsHomLift (e.hom ≫ φ) m := IsHomLift.lift_eqToHom_comp _ _ _ (F.w_obj x)
  have hb : Function.Bijective e.hom.hom := (CommAlgCat.algEquivOfIso e).bijective
  obtain ⟨i⟩ := nonempty_hoPull_coefficient_iso F (𝟙 (F.obj x)) (φ := e.hom) hb
    (f := e.inv.hom.comp f) (AlgHom.ext fun a => he (f a)) (he ψ)
  obtain ⟨i'⟩ := nonempty_hoPull_coefficient_iso F' m (φ := e.hom ≫ φ) (hφ.comp hb)
    (f := e.inv.hom.comp f) (f' := φ.hom.comp f) (AlgHom.ext fun a => congrArg φ.hom (he (f a)))
    (congrArg φ.hom (he ψ))
  exact ⟨i ≪≫ i'.symm⟩

end SatakeTheory.CoarseFunctor.Joint

namespace MainEquivalence

/-- Two functors after a common one are isomorphic if they are so on its values. -/
theorem nonempty_comp_iso_of_squares {A B B' C C' E K : Type*} [Category* A] [Category* B]
    [Category* B'] [Category* C] [Category* C'] [Category* E] [Category* K] {a : A ⥤ B}
    {a' : A ⥤ B'} {o : B ⥤ C} {o' : B' ⥤ C'} {o₀ : A ⥤ E} {h : E ⥤ C} {h' : E ⥤ C'} {q : C ⥤ K}
    {q' : C' ⥤ K} (w : a ⋙ o = o₀ ⋙ h) (w' : a' ⋙ o' = o₀ ⋙ h') (c : h ⋙ q ≅ h' ⋙ q') :
    Nonempty (a ⋙ o ⋙ q ≅ a' ⋙ o' ⋙ q') :=
  ⟨Functor.isoWhiskerRight (eqToIso w) q ≪≫ Functor.isoWhiskerLeft o₀ c ≪≫
    (Functor.isoWhiskerRight (eqToIso w') q').symm⟩

variable {k : Type u} [Field k] [CharZero k]

/-- The inverse image of half-twisted crystals is that of crystals on the gerbes. -/
theorem LeviTwist.map_halfTwistedAlong_comp {X Y : ClassicalPrestack k} {L : StackLine X}
    {N R : StackLine Y} (J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J)) :
    StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (halfTwistedAlong J ε) ⋙ ofHalfTwisted N =
      ofHalfTwisted L ⋙ hoPull (ClassicalPrestack.deRhamMap (rootTwistAlong J ε)) :=
  (StableHomotopy.map_comp _ (halfTwisted N).ι).symm.trans
    (StableHomotopy.map_comp (halfTwisted L).ι
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootTwistAlong J ε))))

variable [IsAlgClosed k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The coefficients of an inverse image do not depend on the square roots.** The inverse images
of half-twisted crystals for `L`, with respect to the inverse image of `L` and with respect to a
line `N` that differs from it by a square, have the same coefficients. -/
theorem nonempty_coefficient_iso_rootTwist {X P M T G : Over (Spec (.of k))} [GrpObj P] [GrpObj M]
    [GrpObj T] [GrpObj G] {π : P ⟶ T} [IsMonHom π] [IsAffineHom T.hom] [Flat T.hom]
    [LocallyOfFinitePresentation T.hom] {j : P ⟶ M} [IsMonHom j] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom]
    (J : (bunStack X M).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    {L : StackLine (bunStack X G)} {N R : StackLine (bunStack X M)}
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J))
    {rt : BunPoint X P ⥤ (squareRootGerbe (L.pullback J)).obj}
    (i : rt ⋙ (squareRootGerbeProj (L.pullback J)).toFunctor ≅ inducedFunctor X j)
    {rt' : BunPoint X P ⥤ (squareRootGerbe N).obj}
    (i' : rt' ⋙ (squareRootGerbeProj N).toFunctor ≅ inducedFunctor X j)
    {V : BunPoint X T} [Algebra.Smooth k V.algebra]
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X π V} {n : ℕ}
    (σ : b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    [Algebra.Smooth k ((squareRootGerbe (L.pullback J)).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe N).p.obj
      ((CoefficientDatum.ofRoots i' V ψ hψ).point.obj b))] :
    Nonempty (pullHalfTwisted J (.refl _) ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
          (LeviTwist.halfTwistedAlong J ε) ⋙
        (CoefficientDatum.ofRoots i' V ψ hψ).coefficient b) := by
  let D := CoefficientDatum.ofRoots i V ψ hψ
  let D' := CoefficientDatum.ofRoots i' V ψ hψ
  let θ : (D.point.obj b).point ≅ (D'.point.obj b).point := i.app b.right ≪≫ (i'.app b.right).symm
  let Φ := squareRootGerbeMap J (.refl (L.pullback J))
  -- the images of the two square roots are isomorphic
  obtain ⟨m, hm⟩ := exists_rootIso (P := Φ.obj (D.point.obj b))
    (Q := (LeviTwist.rootTwistAlong J ε).obj (D'.point.obj b))
    (eqToIso (J.w_obj _) ≪≫ (bunStack X M).p.mapIso (i.app b.right) ≪≫ σ) (J.mapIso θ)
  let α : (squareRootGerbe (L.pullback J)).p.obj (D.point.obj b) ⟶
    (squareRootGerbe N).p.obj (D'.point.obj b) := θ.hom.map
  have : (bunStack X M).p.IsHomLift α θ.hom := IsHomLift.map _ θ.hom
  have : (squareRootGerbe L).p.IsHomLift α m := by
    have : (bunStack X G).p.IsHomLift α ((squareRootGerbeProj L).map m) := by
      rw [show (squareRootGerbeProj L).map m = J.map θ.hom from hm]
      exact J.preserves_isHomLift α θ.hom
    exact (squareRootGerbeProj L).isHomLift_map α m
  have hθ : D.toPoint b ≫ α = D'.toPoint b :=
    congrArg BunPoint.Hom.map (i.inv_hom_id_app_assoc b.right (i'.inv.app b.right))
  obtain ⟨c⟩ := Joint.nonempty_hoPull_coefficient_iso_hoPull Φ (LeviTwist.rootTwistAlong J ε)
    (x := D.point.obj b) (x' := D'.point.obj b) m α
    (CommAlgCat.algEquivOfIso ((bunStack X M).p.mapIso θ)).bijective
    (f := (b.hom.map ≫ D.toPoint b).hom) (f' := (b.hom.map ≫ D'.toPoint b).hom)
    (congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).trans (congrArg (b.hom.map ≫ ·) hθ)))
    (ψ := D.toPoint b (ψ b)) congr($(hθ).hom (ψ b))
  exact nonempty_comp_iso_of_squares (pullHalfTwisted_comp_ofHalfTwisted J (.refl (L.pullback J)))
    (LeviTwist.map_halfTwistedAlong_comp J ε) c

end MainEquivalence

end
