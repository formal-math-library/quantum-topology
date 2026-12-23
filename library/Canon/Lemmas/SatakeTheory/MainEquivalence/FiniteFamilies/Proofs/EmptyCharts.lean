import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.DerivedGeometry.BaseChange.InitialPaths
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.ChartFunctions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SpectrumFunctions

/-!
# Charts that do not meet a family

A family of points and a chart have an affine base change. If it has no points, then the direct
image of the structure sheaf vanishes on the chart.

## Main results

* `SatakeTheory.MainEquivalence.isZero_unitObject`: the affine scheme of the zero ring.
* `SatakeTheory.MainEquivalence.DirectImage.exists_pathReplacement`: direct images as direct images
  along a left fibration.
* `SatakeTheory.MainEquivalence.AffineFamily.isZero_hoPull_image`: charts that do not meet a family.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the affine scheme of a ring which is zero is zero. -/
theorem isZero_unitObject {S : Prestack k} {z : S.points _⦋0⦌} (hz : IsStronglyInitial z)
    (h : Subsingleton (pointRing (animatedAlgebras.piZero k) S.proj z)) :
    IsZero (unitObject S) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  have : Subsingleton ((animatedAlgebras.piZeroChain (S.proj.app _ z)).obj 0) := h
  have ht : animatedAlgebras.IsTruncated 0 (S.proj.app _ z) := fun n _ =>
    Module.subsingleton ((animatedAlgebras.piZeroChain (S.proj.app _ z)).obj 0) _
  obtain ⟨q, e, he⟩ := exists_discretePoint_of_isTruncated S.property z ht
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨f⟩ := nonempty_functions (hz.of_invStruct I) q.over
  have : Subsingleton q.R :=
    (pointMap (animatedAlgebras.piZero k) S.proj e ≫ q.ringIso.hom).hom.toRingHom.codomain_trivial
  have := f.toEquiv.symm.subsingleton
  exact (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim (α := End (unitObject S)) _ _)

/-- Pullback of functionals along an equivalence is a bijection. -/
private theorem restrictFunctional_bijective {S S' Z : Prestack k} {p : S ⟶ Z} {p' : S' ⟶ Z}
    (t : S' ⟶ S) (w : t ≫ p = p') [(hoPull t).Full] [(hoPull t).Faithful]
    (M : StableHomotopy (isStableCategory_qcoh Z)) :
    Function.Bijective (restrictFunctional (M := M) t w) := by
  refine ⟨fun f g h => (hoPull t).map_injective ?_, fun f => ?_⟩
  · rw [restrictFunctional, restrictFunctional, cancel_epi, cancel_mono] at h
    exact h
  · obtain ⟨g, hg⟩ := (hoPull t).map_surjective (X := (hoPull p).obj M) (Y := unitObject S)
      (eqToHom (hoPull_obj_of_comp w M).symm ≫ f ≫ eqToHom (hoPull_obj_unitObject t).symm)
    exact ⟨g, by rw [restrictFunctional, hg]; simp⟩

/-- Direct images along a map are direct images along its path replacement. -/
theorem DirectImage.exists_pathReplacement {S Z : Prestack k} {f : S ⟶ Z} (D : DirectImage f) :
    ∃ D' : DirectImage (pathReplacement.proj f), D'.sheaf = D.sheaf := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let ι := pathReplacement.incl f
  have w : ι ≫ pathReplacement.proj f = f := pathReplacement.incl_proj f
  have : (hoPull ι).IsEquivalence :=
    isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_incl f)
  obtain ⟨c, hc⟩ := (restrictFunctional_bijective ι w D.sheaf).2 D.counit
  refine ⟨⟨D.sheaf, c, fun M => (Function.Bijective.of_comp_iff'
    (restrictFunctional_bijective ι w M) _).1 ?_⟩, rfl⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (D.bijective M)
  rw [← hc, Function.comp_apply, restrictFunctional_map_comp]

variable {Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] (F : AffineFamily Y R)

/-- **A family that does not meet a chart** has no direct image there. -/
theorem AffineFamily.isZero_hoPull_image (hY : HasAffineDiagonal Y.proj) {y : Y.points _⦋0⦌}
    (h : ∀ z : DiscretePoint Y.proj, Nonempty (Edge y z.pt) →
      Nonempty (Edge ((Prestack.Hom.points F.map).app _ F.point) z.pt) → Subsingleton z.R) :
    IsZero ((hoPull (pointSlice.toBase Y y)).obj F.image) := by
  have := animatedAlgebras.quasicategory k
  let t := pointSlice.toBase Y y
  let p := pathReplacement.proj F.map
  have hp := pathReplacement.leftFibrations_points F.map
  have ha : IsAffineMorphism (Hom.points p) := isAffineMorphism_points_of_dgPointsMap _
    (Prestack.isAffineMorphism_pathReplacement_proj F.map (isEquivalence_toAnimated k) hY
      ⟨_, F.isStronglyInitial_point⟩)
  have hy : IsStronglyInitial (pointSlice.identityPoint Y y) :=
    HomInitial.isStronglyInitial_identity y
  obtain ⟨v, hv⟩ := ha.exists_isStronglyInitial_pullback (pointSlice.leftFibrations_points Y y) hy
  let W := strictPullback t p hp
  let q₁ : W ⟶ pointSlice Y y := strictPullback.fst t p hp
  let q₂ : W ⟶ pathReplacement F.map := strictPullback.snd t p hp
  have h₀ : Subsingleton (pointRing (animatedAlgebras.piZero k) W.proj v) := by
    obtain ⟨z, hz, -, -⟩ := exists_edge_discretePoint W.property v
      (𝟙 (pointRing (animatedAlgebras.piZero k) W.proj v))
    obtain ⟨e₁⟩ := hy.nonempty_edge ((Hom.points q₁).app _ z)
    obtain ⟨e₂⟩ := (pathReplacement.isStronglyInitial_incl F.map
      F.isStronglyInitial_point).nonempty_edge ((Hom.points q₂).app _ z)
    refine h ⟨(Hom.points t).app _ ((Hom.points q₁).app _ z), _, Eq.trans ?_ hz⟩
      ⟨(e₁.map (Hom.points t)).ofEq (pointSlice.toBase_identityPoint Y y) rfl⟩
      ⟨(e₂.map (Hom.points p)).ofEq ?_ ?_⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (q₁ ≫ t)) (op ⦋0⦌)) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points
        (pathReplacement.incl_proj F.map)) (op ⦋0⦌)) F.point
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points
        (strictPullback.condition t p hp).symm) (op ⦋0⦌)) z
  obtain ⟨D, hD⟩ := (DirectImage.ofAdjunction F.adj).exists_pathReplacement
  refine (congrArg (fun M => IsZero ((hoPull t).obj M)) hD).mp ((IsZero.iff_id_eq_zero _).2
    ((D.bijective_restrictFunctional (strictPullback.condition t p hp).symm hp ha
      (strictPullback.isPullback_points t p hp).flip _).1
        ((isZero_unitObject hv h₀).eq_of_tgt _ _)))

end SatakeTheory.MainEquivalence
