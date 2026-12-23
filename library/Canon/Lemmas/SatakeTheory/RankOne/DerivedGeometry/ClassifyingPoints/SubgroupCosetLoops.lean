import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre.Framed
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.SubgroupLoops

/-!
# The loops of the classifying stack of a closed subgroup

Let `π : H' → H` be a surjection of Hopf algebras, making `G = Spec H` a closed subgroup of
`G' = Spec H'`, and let `ι : B → H'` be flat with the cosets as fibres.  Let `S` have `G'` as loops
at the trivial torsor and let the quotient of the cosets by `G'` map to a left fibration `W` over
`S`.  If the fibre over the trivial torsor is corepresented over `B` with a framed point sent to
the point of the base of its translated coset, the loops of `W` at the unit coset are `G`.

## Main results

* `DerivedGeometry.isPushout_cosetBase`: the group as the fibre of the base over the unit.
* `DerivedGeometry.isInitialOver_torsorArrows_of_cosets`: the theorem.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H)

/-- Precomposition with a homomorphism, on groups of points. -/
def pointsPrecompHom : affineGroupFunctor k H ⟶ affineGroupFunctor k H' where
  app R := GrpCat.ofHom (pointsPrecomp π R)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun s =>
    (pointsMap_pointsPrecomp π f s).symm)

/-- The map of algebras of the precomposition is the homomorphism. -/
theorem groupHomComap_pointsPrecompHom :
    groupHomComap (pointsPrecompHom π) = CommAlgCat.ofHom (π : H' →ₐ[k] H) :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The map of algebras of an inverse point. -/
theorem pointAlgebraHom_inv {R : CommAlgCat.{u} k} (g : (affineGroupFunctor k H').obj R) :
    pointAlgebraHom g⁻¹ = CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') ≫ pointAlgebraHom g :=
      by
  let g' : HopfAlgebra.Points k H' R := g
  have h : g' = HopfAlgebra.pointsMap k H' g'.val.ofConv (HopfAlgebra.universalPoint k H') :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
  change (g'⁻¹).val.ofConv a = g'.val.ofConv (HopfAlgebra.antipode k a)
  conv_lhs => rw [h, ← map_inv]
  rfl

variable {B : CommAlgCat.{u} k} (ι : B →ₐ[k] H')

/-- The map from the base composed with the antipode. -/
abbrev baseAntipode : B ⟶ CommAlgCat.of k H' :=
  CommAlgCat.ofHom ι ≫ CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H')

/-- The map from the base composed with the antipode and a point is the base of the inverse. -/
theorem baseAntipode_pointAlgebraHom {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R) :
    baseAntipode ι ≫ pointAlgebraHom g = CommAlgCat.ofHom ((g⁻¹).val.ofConv.comp ι) :=
  (Category.assoc _ _ _).trans ((congrArg (CommAlgCat.ofHom ι ≫ ·)
    (pointAlgebraHom_inv (R := R) g).symm).trans rfl)

/-- The map from the base composed with the antipode is flat. -/
theorem flat_baseAntipode (hι : ι.toRingHom.Flat) : (baseAntipode ι).hom.toRingHom.Flat := by
  refine hι.comp (RingHom.Flat.of_bijective (f := (HopfAlgebra.antipodeAlgHom k H').toRingHom)
    (Function.Involutive.bijective fun a => ?_))
  exact RightComodule.antipode_antipode_of_commRing (k := k) a

/-- **A closed subgroup is the fibre over the unit coset of the map to the base.** -/
theorem isPushout_cosetBase (hπ : Function.Surjective π)
    (hfib : ∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
      (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
        g₁⁻¹ * g₂ ∈ subgroupPoints π R) :
    IsPushout (baseAntipode ι)
      (baseAntipode ι ≫ pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k)))
      (groupHomComap (pointsPrecompHom π)) (CommAlgCat.ofHom (Algebra.ofId k H)) := by
  rw [groupHomComap_pointsPrecompHom]
  let e := baseAntipode ι ≫ pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k))
  let p : CommAlgCat.of k H' ⟶ CommAlgCat.of k H := CommAlgCat.ofHom (π : H' →ₐ[k] H)
  -- the composites with the point of a map out of the ground ring
  have hunit : ∀ {R : CommAlgCat.{u} k} (b : CommAlgCat.of k k ⟶ R),
      e ≫ b = CommAlgCat.ofHom ((1 : HopfAlgebra.Points k H' R).val.ofConv.comp ι) := fun {R} b =>
        by
    have h : pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k)) ≫ b =
        pointAlgebraHom (1 : (affineGroupFunctor k H').obj R) :=
      congrArg (pointAlgebraHom (R := R)) (map_one ((affineGroupFunctor k H').map b).hom)
    refine (Category.assoc _ _ _).trans ((congrArg (baseAntipode ι ≫ ·) h).trans ?_)
    exact (baseAntipode_pointAlgebraHom ι (1 : HopfAlgebra.Points k H' R)).trans (by rw [inv_one])
  have comm : baseAntipode ι ≫ p = e ≫ CommAlgCat.ofHom (Algebra.ofId k H) := by
    rw [hunit]
    let g : HopfAlgebra.Points k H' (CommAlgCat.of k H) :=
      pointsPrecomp π (CommAlgCat.of k H) (HopfAlgebra.universalPoint k H)
    have hp : p = pointAlgebraHom (R := CommAlgCat.of k H) g :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    rw [hp, baseAntipode_pointAlgebraHom]
    refine congrArg CommAlgCat.ofHom ((hfib (CommAlgCat.of k H) g⁻¹ 1).2 ?_)
    rw [inv_inv, mul_one]
    exact ⟨_, rfl⟩
  have key : ∀ s : PushoutCocone (baseAntipode ι) e,
      ∃ m : CommAlgCat.of k H ⟶ s.pt, p ≫ m = s.inl := fun s => by
    let g : HopfAlgebra.Points k H' s.pt := HopfAlgebra.Points.ofAlgHom k H' s.inl.hom
    have hg : s.inl = pointAlgebraHom (R := s.pt) g := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    have h := s.condition
    rw [hunit, hg, baseAntipode_pointAlgebraHom] at h
    have hmem := (hfib s.pt g⁻¹ 1).1 (congrArg CommAlgCat.Hom.hom h)
    rw [inv_inv, mul_one] at hmem
    obtain ⟨σ, hσ⟩ := hmem
    refine ⟨CommAlgCat.ofHom σ.val.ofConv, ?_⟩
    rw [hg, ← hσ]
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  choose m hm using key
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm m hm
    (fun s => CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
    fun s m' h _ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩⟩
  obtain ⟨y, rfl⟩ := hπ x
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (h.trans (hm s).symm)) y

variable [Algebra ℚ k] {S W : Over (animatedAlgebras k)} (ηS : classifyingPoints k H' ⟶ S)
  (η' : (ClassicalPrestack.quotient (cosetAction π)).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap (cosetAction π).torsorFunctor ≫ ηS.left)

include hfac in
omit [Algebra ℚ k] in
/-- The trivial torsors of the subgroup in the quotient of the cosets, over those of the group. -/
theorem toCosets_comp_fac :
    (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η').left ≫ φ.left =
      nerveMap (inducedTorsors (pointsPrecompHom π)) ≫ ηS.left := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfac).trans ?_)
  exact congrArg (fun F => nerveMap F ≫ ηS.left)
    (CategoryTheory.Functor.hext (F := (toCosets π).toFunctor ⋙ (cosetAction π).torsorFunctor)
      (G := inducedTorsors (pointsPrecompHom π)) (fun _ => rfl) fun _ _ _ => HEq.rfl)

omit [Algebra ℚ k] in
/-- A trivialised point of a coset is the framed point of the unit coset. -/
theorem cosetPoints_eq_framedFibreMap (t : Coset (pointsPrecompHom π)) :
    (cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η')
        ηS φ (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t) =
      (framedFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀
        (⟨t.base, (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base), t.point)⟩ :
          (cosetAction π).framed.QuotientPoint)) := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : nerve (Coset (pointsPrecompHom π)) ⟶ W.left => f.app (op ⦋0⦌) _)
      (cosetPoints_fst _ _ _ _ _)).trans (Eq.trans ?_ (congrArg
        (fun f : (ClassicalPrestack.quotient (cosetAction π).framed).animatedPoints.left ⟶ W.left =>
          f.app (op ⦋0⦌) _) (pullback.lift_fst _ _ _)).symm)
    exact congrArg (η'.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : nerve (Coset (pointsPrecompHom π)) ⟶
      LeftLocalization.slice (torsorVertex H' ηS) =>
      f.app (op ⦋0⦌) _) (cosetPoints_snd _ _ _ _ _)).trans (Eq.trans ?_ (congrArg
        (fun f : (ClassicalPrestack.quotient (cosetAction π).framed).animatedPoints.left ⟶
          LeftLocalization.slice (torsorVertex H' ηS) => f.app (op ⦋0⦌) _)
            (pullback.lift_snd _ _ _)).symm)
    exact congrArg ((torsorSlice H' ηS).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

include hfac in
/-- **The loops at the unit coset are the closed subgroup.** -/
theorem isInitialOver_torsorArrows_of_cosets (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : SSet.leftFibrations S.hom) (hφ : SSet.leftFibrations φ.left)
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R)))
    (hπ : Function.Surjective π) (hι : ι.toRingHom.Flat)
    (hfib : ∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
      (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
        g₁⁻¹ * g₂ ∈ subgroupPoints π R)
    {x : (pullback φ.left (sliceEnd (torsorVertex H' ηS))) _⦋0⦌} (hx : IsStronglyInitial x)
    (hedge : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H' R),
      ∃ α : SSet.Edge x ((framedFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀
          (⟨R, (QuotientGroup.mk (1 : HopfAlgebra.Points k H' R), g)⟩ :
            (cosetAction π).framed.QuotientPoint))),
        (pullback.fst φ.left (sliceEnd (torsorVertex H' ηS)) ≫ φ.left ≫ S.hom).app _ α.edge =
          (ofAlgebraEdge k (A := B) (B := R) (CommAlgCat.ofHom ((g⁻¹).val.ofConv.comp ι))).edge)
    (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H (ClassicalPrestack.animatedPointsMap (toCosets π) ≫
        η')))
        (arrowTarget W.left) ≫ arrowSource W.left)
      ((torsorArrows (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η')).app _
        (universalPair R)) :=
  isInitialOver_torsorArrows_of_subgroup (pointsPrecompHom π) _ ηS φ
    (toCosets_comp_fac π ηS η' φ hfac) hT hS hφ hloop hx (baseAntipode ι) (flat_baseAntipode ι hι)
    (fun t => by
      obtain ⟨α, hα⟩ := hedge t.base t.point
      exact ⟨α.ofEq rfl (cosetPoints_eq_framedFibreMap π ηS η' φ hfac t).symm,
        hα.trans (congrArg (fun g => (ofAlgebraEdge k g).edge)
          (baseAntipode_pointAlgebraHom ι t.point).symm)⟩)
    (isPushout_cosetBase π ι hπ hfib) R

end SatakeTheory.RankOne.DerivedGeometry
