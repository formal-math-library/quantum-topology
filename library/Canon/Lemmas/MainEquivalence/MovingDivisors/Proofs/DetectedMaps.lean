import Canon.Lemmas.MainEquivalence.Coefficients.TypeBaseChange
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootsOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SmoothImages

/-!
# Coefficients over an affine scheme and maps from inverse images

If the coefficients over the ground field see the maps from a sheaf on bundles, then coefficients
over a smooth affine scheme see the maps from its inverse image on bundles over this scheme.

## Main result

* `MainEquivalence.comp_eq_zero_of_coefficientOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor

namespace MainEquivalence

attribute [local instance] SatakeTheory.additiveColours StatementNotions.isAffineHom_asOver
  StatementNotions.flat_asOver StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ hopfGroup k H} [IsMonHom j]
  {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- Roots at the bundles of a base change. -/
theorem isPushout_root {V₀ V : BunPoint X M} {v : V₀ ⟶ V} {b : BundlesOfType X π V₀}
    {b' : BundlesOfType X π V} {β : b ⟶ (StructuredArrow.map v).obj b'}
    (h : IsPushout b.hom.map v.map β.right.map b'.hom.map) :
    IsPushout (b.hom.map ≫ (i.inv.app b.right).map) v.map
      ((squareRootGerbe L).p.map (R.map β.right)) (rootMapOfType i (𝟙 _) b') := by
  let e (E : BunPoint X P) : E.algebra ≅ (squareRootGerbe L).p.obj (R.obj E) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.app E).symm
  refine IsPushout.of_iso h (Iso.refl _) (e b.right) (Iso.refl _) (e b'.right)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
  · exact congrArg BunPoint.Hom.map (i.inv.naturality β.right)
  · exact ((Category.id_comp _).trans (Category.id_comp _)).symm

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Coefficients over an affine scheme see the maps from inverse images** of a sheaf on bundles if
coefficients over the ground field see the maps from this sheaf. -/
theorem comp_eq_zero_of_coefficientOver {V₀ V : BunPoint X M} (v : V₀ ⟶ V)
    (hV₀ : Function.Bijective (algebraMap k V₀.algebra)) [Algebra.Smooth k V.algebra]
    {ψ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X π V₀} (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V₀) b)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right))]
    {E : BundlesOfType X π V} (hE : IsFreeAtlas (BundlesOfType.toAlgebra X π V) E)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E.right))]
    {Y : sheafColours (squareRootGerbe L).deRham}
    (hY : ∀ {N N' : sheafColours (squareRootGerbe L).deRham} (f : Y ⟶ N) (r : N ⟶ N'),
      (colourCoefficient (S := .of k k) (R.obj b.right) (CommAlgCat.ofHom (Algebra.ofId k _))
        ((i.inv.app b.right).map (ψ b))).map r = 0 → f ≫ r = 0)
    {N N' : sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
    (f : (colourPullback (deRhamMap (rootOver L))).obj Y ⟶ N) (r : N ⟶ N')
    (hr : (coefficientOver i (𝟙 _) (fun E => ψ ((StructuredArrow.map v).obj E)) E).map r = 0) :
    f ≫ r = 0 := by
  obtain ⟨b', β, hP, hu⟩ := BundlesOfType.exists_baseChange v b
  have hb' := hb.of_baseChange v hu
  have hP' := isPushout_root i hP
  have hs {R' : CommAlgCat.{u} k} (a : (squareRootGerbe L).p.obj (R.obj b.right) ⟶ R')
      (t : V.algebra ⟶ R') : ∃! g, (squareRootGerbe L).p.map (R.map β.right) ≫ g = a ∧
        rootMapOfType i (𝟙 _) b' ≫ g = t := by
    have w : (b.hom.map ≫ (i.inv.app b.right).map) ≫ a = v.map ≫ t :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => by
        obtain ⟨c, rfl⟩ := hV₀.2 z
        exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm)
    exact ⟨hP'.desc a t w, ⟨hP'.inl_desc _ _ _, hP'.inr_desc _ _ _⟩, fun g hg =>
      hP'.hom_ext (hg.1.trans (hP'.inl_desc _ _ _).symm) (hg.2.trans (hP'.inr_desc _ _ _).symm)⟩
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b'.right)) := by
    let A := (squareRootGerbe L).p.obj (R.obj b.right)
    have hc := Limits.BinaryCofan.IsColimit.mk
      (Limits.BinaryCofan.mk ((squareRootGerbe L).p.map (R.map β.right)) (rootMapOfType i (𝟙 _) b'))
      (fun a t => (hs a t).choose) (fun a t => (hs a t).choose_spec.1.1)
      (fun a t => (hs a t).choose_spec.1.2) fun a t g h₁ h₂ => (hs a t).choose_spec.2 g ⟨h₁, h₂⟩
    have : Algebra.Smooth k (CommAlgCat.binaryCofan A V.algebra).pt :=
      Algebra.Smooth.comp k A (TensorProduct k A V.algebra)
    exact Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso
      ((CommAlgCat.binaryCofanIsColimit A V.algebra).coconePointUniqueUpToIso hc))
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj
    (rootOfType i (𝟙 V.algebra) b')) := this
  let ψ' (E : BundlesOfType X π V) : E.right.algebra := ψ ((StructuredArrow.map v).obj E)
  obtain ⟨e⟩ := nonempty_coefficientOver_iso i (𝟙 _) (ψ := ψ')
    (fun m => hψ ((StructuredArrow.map v).map m)) hE hb'
  have hr' : (coefficientOver i (𝟙 _) ψ' b').map r = 0 := by
    have h := e.hom.naturality r
    rw [hr, Limits.zero_comp] at h
    exact (cancel_epi (e.hom.app N)).1 (h.symm.trans Limits.comp_zero.symm)
  refine comp_eq_zero_of_hasSmoothFibres (leftFibrations_rootOver L) (hasSmoothFibres_rootOver L)
    (x := rootOfType i (𝟙 V.algebra) b') (R.map β.right)
      ((squareRootGerbe L).p.map (R.map β.right)) (hφ := IsHomLift.map _ (R.map β.right))
      (existsUnique_rootOver_map L _ hs)
      (g := CommAlgCat.ofHom (Algebra.ofId k _)) (f := rootMapOfType i (𝟙 _) b') ?_ hY f r ?_
  · exact CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)
  · have h₁ : (squareRootGerbe L).p.map (R.map β.right) ((i.inv.app b.right).map (ψ b)) =
        (i.inv.app b'.right).map (ψ ((StructuredArrow.map v).obj b')) :=
      (ConcreteCategory.congr_hom (congrArg BunPoint.Hom.map (i.inv.naturality β.right)).symm
        (ψ b)).trans (congrArg (i.inv.app b'.right).map (hψ β))
    exact Eq.mpr (congrArg (fun a => (colourCoefficient (rootOfType i (𝟙 V.algebra) b')
      (rootMapOfType i (𝟙 _) b') a).map r = 0) h₁) hr'

end MainEquivalence
