import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.LocusPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.SubgroupCosetLoops

/-!
# The chart of the cosets at an invariant function

An invariant function `b` on `G' = Spec H'` under a closed subgroup `G = Spec H` is a function on
the cosets.  When `B ⟶ H'[1/b]` has the cosets as fibres and every point of `B` lifts etale
locally, the cosets at which `b` is invertible map to the points of `Spec B` by a fully faithful
etale local surjection, and `G` is the fibre over the unit coset of the composite with inversion.

## Main definitions and results

* `DerivedGeometry.cosetValue`: an invariant function on the cosets.
* `DerivedGeometry.isUniversalMapTo_chartToBase_comp`: the chart keeps universal maps.
* `DerivedGeometry.isPushout_chartAntipode`: the subgroup as the fibre over the unit coset.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat WithConv RightComodule
  RightComodule.IsAlgebraCoaction
open scoped TensorProduct
open CategoryTheory.Limits (PushoutCocone)

noncomputable section

namespace SatakeTheory.RankOne

/-- Maps out of localisations compose. -/
theorem CommAlgCat.awayDesc_comp_awayDesc {k : Type u} [CommRing k] {A A' R : CommAlgCat.{u} k}
    {c : A} {c' : A'} (φ : A ⟶ A') (hφ : IsUnit ((φ ≫ CommAlgCat.awayMap c').hom c)) (g : A' ⟶ R)
    (h : IsUnit (g.hom c')) (g' : A ⟶ R) (e : g' = φ ≫ g) {h' : IsUnit (g'.hom c)} :
    CommAlgCat.awayDesc (φ ≫ CommAlgCat.awayMap c') hφ ≫ CommAlgCat.awayDesc g h =
      CommAlgCat.awayDesc g' h' := by
  refine CommAlgCat.awayHom_ext ?_
  rw [← Category.assoc, CommAlgCat.awayMap_awayDesc, Category.assoc, CommAlgCat.awayMap_awayDesc,
    CommAlgCat.awayMap_awayDesc, e]

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H) {b : H'} (hb : (subgroupCoaction π).coact b = b ⊗ₜ[k] 1)

include hb in
/-- An invariant function takes the same value at the translates by the subgroup. -/
theorem invariant_apply_mul_precomp {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R)
    (s : HopfAlgebra.Points k H R) :
    ((g * pointsPrecomp π R s : HopfAlgebra.Points k H' R) : WithConv (H' →ₐ[k] R)).ofConv b =
      (g : WithConv (H' →ₐ[k] R)).ofConv b := by
  refine (AlgHom.congr_fun (act_subgroupCoaction π (g : WithConv (H' →ₐ[k] R)).ofConv s)
    b).symm.trans ?_
  rw [act_apply, hb]
  simp

/-- An invariant function on the cosets. -/
def cosetValue (R : CommAlgCat.{u} k) : (cosetFunctor π).obj R → R :=
  Quotient.lift (fun g : HopfAlgebra.Points k H' R => (g : WithConv (H' →ₐ[k] R)).ofConv b)
    fun g₁ g₂ h => by
      obtain ⟨s, hs⟩ := QuotientGroup.leftRel_apply.1 h
      rw [← mul_inv_cancel_left g₁ g₂, ← hs]
      exact (invariant_apply_mul_precomp π hb g₁ s).symm

/-- The value at the coset of a point. -/
theorem cosetValue_mk {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R) :
    cosetValue π hb R (QuotientGroup.mk g) = (g : WithConv (H' →ₐ[k] R)).ofConv b :=
  rfl

/-- The value is natural. -/
theorem cosetValue_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : (cosetFunctor π).obj R) :
    f.hom (cosetValue π hb R x) = cosetValue π hb S ((cosetFunctor π).map f x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- The cosets at which the function is invertible. -/
abbrev cosetLocus : CommAlgCat.{u} k ⥤ Type u :=
  FunctionLocus.locus (cosetValue π hb) (cosetValue_natural π hb)

variable {B : CommAlgCat.{u} k} (ι : B →ₐ[k] Localization.Away b)
  (hfib : ∀ (R : CommAlgCat.{u} k) (x₁ x₂ : Localization.Away b →ₐ[k] R), x₁.comp ι = x₂.comp ι ↔
    (HopfAlgebra.Points.ofAlgHom k H' (x₁.comp (IsScalarTower.toAlgHom k _ _)))⁻¹ *
      HopfAlgebra.Points.ofAlgHom k H' (x₂.comp (IsScalarTower.toAlgHom k _ _)) ∈ subgroupPoints π
        R)

/-- The point of the base under a point at which the function is invertible. -/
abbrev chartPoint {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R)
    (h : IsUnit ((pointAlgebraHom (R := R) g).hom b)) : B ⟶ R :=
  CommAlgCat.ofHom ι ≫ CommAlgCat.awayDesc (A := CommAlgCat.of k H') (pointAlgebraHom (R := R) g) h

include hfib in
/-- Two points lie over the same point of the base when they differ by the subgroup. -/
theorem chartPoint_eq_iff {R : CommAlgCat.{u} k} (g₁ g₂ : HopfAlgebra.Points k H' R)
    (h₁ : IsUnit ((pointAlgebraHom (R := R) g₁).hom b))
    (h₂ : IsUnit ((pointAlgebraHom (R := R) g₂).hom b)) :
    chartPoint ι g₁ h₁ = chartPoint ι g₂ h₂ ↔ g₁⁻¹ * g₂ ∈ subgroupPoints π R := by
  have hlift : ∀ (g : HopfAlgebra.Points k H' R) (h : IsUnit ((pointAlgebraHom (R := R) g).hom b)),
      HopfAlgebra.Points.ofAlgHom k H'
        ((CommAlgCat.awayDesc (A := CommAlgCat.of k H') (pointAlgebraHom (R := R) g) h).hom.comp
          (IsScalarTower.toAlgHom k _ _)) = g := fun g h =>
    Units.ext (ofConv_injective (congrArg CommAlgCat.Hom.hom
      (CommAlgCat.awayMap_awayDesc (A := CommAlgCat.of k H') (pointAlgebraHom (R := R) g) h) :))
  have key := hfib R (CommAlgCat.awayDesc (A := CommAlgCat.of k H') _ h₁).hom
    (CommAlgCat.awayDesc (A := CommAlgCat.of k H') _ h₂).hom
  rw [hlift, hlift] at key
  exact ⟨fun h => key.1 (congrArg CommAlgCat.Hom.hom h), fun h => CommAlgCat.hom_ext (key.2 h)⟩

/-- The point of the base under a coset at which the function is invertible. -/
def chartBase (R : CommAlgCat.{u} k) (x : (cosetLocus π hb).obj R) : B ⟶ R :=
  chartPoint ι (Quotient.out x.1) (by
    have h := x.2
    rw [← Quotient.out_eq x.1] at h
    exact h)

include hfib in
/-- It is that of any of its points. -/
theorem chartBase_eq {R : CommAlgCat.{u} k} (x : (cosetLocus π hb).obj R)
    (g : HopfAlgebra.Points k H' R) (hg : x.1 = QuotientGroup.mk g)
    (h : IsUnit ((pointAlgebraHom (R := R) g).hom b)) : chartBase π hb ι R x = chartPoint ι g h :=
  (chartPoint_eq_iff π ι hfib _ g _ h).2 (QuotientGroup.eq.1 ((QuotientGroup.out_eq' x.1).trans hg))

include hfib in
/-- The point of the base is natural. -/
theorem chartBase_map {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : (cosetLocus π hb).obj R) :
    chartBase π hb ι S ((cosetLocus π hb).map f x) = chartBase π hb ι R x ≫ f := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.1
  have h : IsUnit ((pointAlgebraHom (R := R) g).hom b) := by
    have h := x.2
    rwa [← hg] at h
  rw [chartBase_eq π hb ι hfib x g hg.symm h,
    chartBase_eq π hb ι hfib _ (HopfAlgebra.pointsMap k H' f.hom g)
      (congrArg ((cosetFunctor π).map f) hg).symm (h.map f.hom)]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (CommAlgCat.ofHom ι ≫ ·) (CommAlgCat.awayHom_ext ?_)
  refine ((CommAlgCat.awayMap_awayDesc (A := CommAlgCat.of k H') _ _).trans ?_).trans
    (Category.assoc _ _ _)
  exact ((congrArg (· ≫ f) (CommAlgCat.awayMap_awayDesc (A := CommAlgCat.of k H')
    (pointAlgebraHom (R := R) g) h)).trans rfl).symm

include hfib in
/-- The chart on the functors of points. -/
def chartTrans : cosetLocus π hb ⟶ coyoneda.obj (op B) where
  app R := TypeCat.ofHom (chartBase π hb ι R)
  naturality _ _ f := by
    ext x
    exact chartBase_map π hb ι hfib f x

include hfib in
/-- Cosets over one point of the base are equal. -/
theorem chartBase_injective (R : CommAlgCat.{u} k) : Function.Injective (chartBase π hb ι R) :=
  fun x y h => by
    refine Subtype.ext ?_
    rw [← QuotientGroup.out_eq' x.1, ← QuotientGroup.out_eq' y.1]
    exact QuotientGroup.eq.2 ((chartPoint_eq_iff π ι hfib _ _ _ _).1 h)

/-- The map to the points of the base. -/
abbrev chartToBase :
    (ClassicalPrestack.ofFunctor (cosetLocus π hb)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (chartTrans π hb ι hfib)

/-- **Universal maps of the base to derived stacks restrict to universal maps of the cosets at
which the function is invertible**, when points of the base lift etale locally. -/
theorem isUniversalMapTo_chartToBase_comp
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (x : Localization.Away b →ₐ[k] R'), f.hom.toRingHom.Etale ∧
        f.hom.toRingHom.FaithfullyFlat ∧ x.comp ι = (y ≫ f).hom)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {Z : Over (animatedAlgebras k)}
    {η : (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).animatedPoints ⟶ Z}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    IsUniversalMapTo IsDerivedStack
      (ClassicalPrestack.animatedPointsMap (chartToBase π hb ι hfib) ≫ η) := by
  have : (chartToBase π hb ι hfib).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ h => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h :)⟩
  have : (chartToBase π hb ι hfib).toFunctor.Full :=
    ⟨fun {a a'} f => by
      refine ⟨CategoryOfElements.homMk a a' f.1 (chartBase_injective π hb ι hfib a'.1 ?_),
        CategoryOfElements.ext _ _ _ rfl⟩
      have hf : chartBase π hb ι a.1 a.2 ≫ f.1 = chartBase π hb ι a'.1 a'.2 := f.2
      exact (chartBase_map π hb ι hfib f.1 a.2).trans hf⟩
  refine ClassicalPrestack.isUniversalMapTo_animatedPointsMap_comp hconerve _ (fun y => ?_) hη
  obtain ⟨R, y⟩ := y
  obtain ⟨S, f, x, h₁, h₂, hx⟩ := hcover R y
  let g : HopfAlgebra.Points k H' S :=
    HopfAlgebra.Points.ofAlgHom k H' (x.comp (IsScalarTower.toAlgHom k _ _))
  have hg : IsUnit ((pointAlgebraHom (R := S) g).hom b) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).map x
  refine ⟨⟨S, ⟨QuotientGroup.mk g, hg⟩⟩, CategoryOfElements.homMk _ _ f ?_, h₁, h₂⟩
  change y ≫ f = chartBase π hb ι S _
  rw [chartBase_eq π hb ι hfib _ g rfl hg]
  refine Eq.trans (CommAlgCat.hom_ext hx.symm : y ≫ f = CommAlgCat.ofHom ι ≫ CommAlgCat.ofHom x) ?_
  refine congrArg (CommAlgCat.ofHom ι ≫ ·)
    (CommAlgCat.awayHom_ext (A := CommAlgCat.of k H') ?_)
  rw [CommAlgCat.awayMap_awayDesc]
  rfl

variable (b) in
/-- The function at the inverse. -/
abbrev antipodeValue : CommAlgCat.of k H' := HopfAlgebra.antipode k b

variable (b) in
/-- Inversion between the loci. -/
abbrev awayAntipode : CommAlgCat.away (A := CommAlgCat.of k H') b ⟶
    CommAlgCat.away (A := CommAlgCat.of k H') (antipodeValue b) :=
  CommAlgCat.awayDesc (A := CommAlgCat.of k H')
    (CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') ≫ CommAlgCat.awayMap _)
    (CommAlgCat.isUnit_awayMap (antipodeValue b))

/-- The map from the base composed with inversion. -/
abbrev chartAntipode : B ⟶ CommAlgCat.away (A := CommAlgCat.of k H') (antipodeValue b) :=
  CommAlgCat.ofHom ι ≫ awayAntipode b

variable (b) in
/-- Inversion between the loci extends inversion. -/
theorem awayMap_awayAntipode : CommAlgCat.awayMap (A := CommAlgCat.of k H') b ≫ awayAntipode b =
    CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') ≫ CommAlgCat.awayMap (antipodeValue b) :=
  CommAlgCat.awayMap_awayDesc _ _

/-- The value of the function at the inverse is the one of the inverse function. -/
theorem pointAlgebraHom_inv_apply {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R) :
    (pointAlgebraHom (R := R) g⁻¹).hom b =
      (pointAlgebraHom (R := R) g).hom (antipodeValue b) :=
  congrArg (fun m => m.hom b) (pointAlgebraHom_inv (R := R) g)

/-- The map from the base composed with inversion and a point lies under the inverse point. -/
theorem chartAntipode_awayDesc {R : CommAlgCat.{u} k} (g : HopfAlgebra.Points k H' R)
    (h : IsUnit ((pointAlgebraHom (R := R) g).hom (antipodeValue b))) :
    chartAntipode ι ≫ CommAlgCat.awayDesc (A := CommAlgCat.of k H') (pointAlgebraHom (R := R) g) h =
      chartPoint ι g⁻¹ ((congrArg IsUnit (pointAlgebraHom_inv_apply g)).mpr h) := by
  exact (Category.assoc _ _ _).trans (congrArg (CommAlgCat.ofHom ι ≫ ·)
    (CommAlgCat.awayDesc_comp_awayDesc _ _ _ h _ (pointAlgebraHom_inv (R := R) g)))

/-- The map from the base composed with inversion is flat. -/
theorem flat_chartAntipode (hι : ι.toRingHom.Flat) : (chartAntipode ι).hom.toRingHom.Flat := by
  let back : CommAlgCat.away (A := CommAlgCat.of k H') (antipodeValue b) ⟶
      CommAlgCat.away (A := CommAlgCat.of k H') b :=
    CommAlgCat.awayDesc (A := CommAlgCat.of k H')
      (CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') ≫ CommAlgCat.awayMap _) (by
        change IsUnit ((CommAlgCat.awayMap (A := CommAlgCat.of k H') b).hom
          (HopfAlgebra.antipode k (HopfAlgebra.antipode k b)))
        rw [RightComodule.antipode_antipode_of_commRing]
        exact CommAlgCat.isUnit_awayMap (A := CommAlgCat.of k H') b)
  have hanti : CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') ≫
      CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k H') = 𝟙 (CommAlgCat.of k H') :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => RightComodule.antipode_antipode_of_commRing (k := k) a)
  have hback : CommAlgCat.awayMap (antipodeValue b) ≫ back = CommAlgCat.ofHom
      (HopfAlgebra.antipodeAlgHom k H') ≫ CommAlgCat.awayMap (A := CommAlgCat.of k H') b :=
    CommAlgCat.awayMap_awayDesc _ _
  have h₁ : awayAntipode b ≫ back = 𝟙 _ := CommAlgCat.awayHom_ext (by
    rw [← Category.assoc, awayMap_awayAntipode, Category.assoc, hback, ← Category.assoc, hanti,
      Category.id_comp, Category.comp_id])
  have h₂ : back ≫ awayAntipode b = 𝟙 _ := CommAlgCat.awayHom_ext (by
    rw [← Category.assoc, hback, Category.assoc, awayMap_awayAntipode, ← Category.assoc, hanti,
      Category.id_comp, Category.comp_id])
  refine hι.comp (RingHom.Flat.of_bijective (f := (awayAntipode b).hom.toRingHom) ?_)
  exact Function.bijective_iff_has_inverse.2 ⟨back.hom,
    fun a => congrArg (fun m => m.hom a) h₁, fun a => congrArg (fun m => m.hom a) h₂⟩

include hb in
/-- The inverse function is invertible on the subgroup when the function is at the unit. -/
theorem isUnit_antipodeValue_precomp (hb₁ : IsUnit (Coalgebra.counit (R := k) b))
    {R : CommAlgCat.{u} k} (s : HopfAlgebra.Points k H R) :
    IsUnit ((pointAlgebraHom (R := R) (pointsPrecomp π R s)).hom (antipodeValue b)) := by
  have e : (pointAlgebraHom (R := R) (pointsPrecomp π R s)).hom (antipodeValue b) =
      algebraMap k R (Coalgebra.counit b) := by
    refine (pointAlgebraHom_inv_apply (R := R) (pointsPrecomp π R s)).symm.trans ?_
    have h := invariant_apply_mul_precomp π hb (1 : HopfAlgebra.Points k H' R) s⁻¹
    rw [one_mul, map_inv] at h
    exact h.trans rfl
  exact e ▸ hb₁.map (algebraMap k R)

include hfib in
/-- **A closed subgroup is the fibre over the unit coset of the map from the base composed with
inversion.** -/
theorem isPushout_chartAntipode (hπ : Function.Surjective π)
    (hc₁ : IsUnit ((pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k))).hom
      (antipodeValue b)))
    (hcH : IsUnit ((groupHomComap (pointsPrecompHom π)).hom (antipodeValue b))) :
    IsPushout (chartAntipode ι)
      (chartAntipode ι ≫ CommAlgCat.awayDesc (A := CommAlgCat.of k H')
        (pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k))) hc₁)
      (CommAlgCat.awayDesc (A := CommAlgCat.of k H') (groupHomComap (pointsPrecompHom π)) hcH)
      (CommAlgCat.ofHom (Algebra.ofId k H)) := by
  let e := chartAntipode ι ≫ CommAlgCat.awayDesc (A := CommAlgCat.of k H')
    (pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k))) hc₁
  let p := CommAlgCat.awayDesc (A := CommAlgCat.of k H') (groupHomComap (pointsPrecompHom π)) hcH
  -- out of the ground ring
  have hunit : ∀ {R : CommAlgCat.{u} k} (m : CommAlgCat.of k k ⟶ R),
      ∃ h, e ≫ m = chartPoint ι (1 : HopfAlgebra.Points k H' R) h := fun {R} m => by
    have h : pointAlgebraHom (1 : (affineGroupFunctor k H').obj (CommAlgCat.of k k)) ≫ m =
        pointAlgebraHom (1 : (affineGroupFunctor k H').obj R) :=
      congrArg (pointAlgebraHom (R := R)) (map_one ((affineGroupFunctor k H').map m).hom)
    have hu : IsUnit ((pointAlgebraHom (R := R) (1 : HopfAlgebra.Points k H' R)).hom
        (antipodeValue b)) :=
      (congrArg (fun z => IsUnit (z.hom (antipodeValue b))) h).mp (hc₁.map m.hom)
    refine ⟨(congrArg (fun z => IsUnit ((pointAlgebraHom (R := R) z).hom b))
      (inv_one (G := HopfAlgebra.Points k H' R))).mp
        ((congrArg IsUnit (pointAlgebraHom_inv_apply (1 : HopfAlgebra.Points k H' R))).mpr hu), ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (chartAntipode ι ≫ ·)
      (CommAlgCat.awayHom_ext (f' := CommAlgCat.awayDesc (A := CommAlgCat.of k H') _ hu) ?_)).trans
      ((chartAntipode_awayDesc ι (1 : HopfAlgebra.Points k H' R) hu).trans ?_))
    · rw [← Category.assoc, CommAlgCat.awayMap_awayDesc, CommAlgCat.awayMap_awayDesc]
      exact h
    · exact (chartPoint_eq_iff π ι hfib _ _ _ _).2 (by simp)
  have comm : chartAntipode ι ≫ p = e ≫ CommAlgCat.ofHom (Algebra.ofId k H) := by
    let g : HopfAlgebra.Points k H' (CommAlgCat.of k H) :=
      pointsPrecomp π (CommAlgCat.of k H) (HopfAlgebra.universalPoint k H)
    have hp : groupHomComap (pointsPrecompHom π) = pointAlgebraHom (R := CommAlgCat.of k H) g :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    obtain ⟨h1, he1⟩ := hunit (CommAlgCat.ofHom (Algebra.ofId k H))
    rw [he1]
    have hg : IsUnit ((pointAlgebraHom (R := CommAlgCat.of k H) g).hom (antipodeValue b)) :=
      hp ▸ hcH
    refine (congrArg (chartAntipode ι ≫ ·)
      (CommAlgCat.awayHom_ext (f' := CommAlgCat.awayDesc (A := CommAlgCat.of k H') _ hg) ?_)).trans
      ((chartAntipode_awayDesc ι g hg).trans ((chartPoint_eq_iff π ι hfib _ _ _ _).2 ?_))
    · rw [CommAlgCat.awayMap_awayDesc, CommAlgCat.awayMap_awayDesc]
      exact hp
    · rw [inv_inv, mul_one]
      exact ⟨_, rfl⟩
  have key : ∀ s : PushoutCocone (chartAntipode ι) e,
      ∃ m : CommAlgCat.of k H ⟶ s.pt, p ≫ m = s.inl := fun s => by
    let g : HopfAlgebra.Points k H' s.pt :=
      HopfAlgebra.Points.ofAlgHom k H' (CommAlgCat.awayMap (antipodeValue b) ≫ s.inl).hom
    have hg : IsUnit ((pointAlgebraHom (R := s.pt) g).hom (antipodeValue b)) :=
      (CommAlgCat.isUnit_awayMap (antipodeValue b)).map s.inl.hom
    have hinl : s.inl = CommAlgCat.awayDesc (A := CommAlgCat.of k H') _ hg :=
      CommAlgCat.awayHom_ext ((CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl) :
          CommAlgCat.awayMap (antipodeValue b) ≫ s.inl = pointAlgebraHom (R := s.pt) g).trans
        (CommAlgCat.awayMap_awayDesc _ _).symm)
    obtain ⟨h1, he1⟩ := hunit s.inr
    have hs := ((congrArg (chartAntipode ι ≫ ·) hinl).trans
      (chartAntipode_awayDesc ι g hg)).symm.trans
      (s.condition.trans he1)
    obtain ⟨σ, hσ⟩ := (chartPoint_eq_iff π ι hfib _ _ _ _).1 hs
    rw [inv_inv, mul_one] at hσ
    refine ⟨CommAlgCat.ofHom σ.val.ofConv, ?_⟩
    rw [hinl]
    refine CommAlgCat.awayHom_ext ?_
    rw [← Category.assoc, CommAlgCat.awayMap_awayDesc, CommAlgCat.awayMap_awayDesc, ← hσ,
      groupHomComap_pointsPrecompHom]
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  choose m hm using key
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm m hm
    (fun s => CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
    fun s m' h _ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩⟩
  obtain ⟨y, rfl⟩ := hπ x
  have e' : CommAlgCat.awayMap (antipodeValue b) ≫ p ≫ m' =
      CommAlgCat.awayMap (antipodeValue b) ≫ p ≫ m s := by rw [h, hm s]
  rw [← Category.assoc, ← Category.assoc, CommAlgCat.awayMap_awayDesc,
    groupHomComap_pointsPrecompHom] at e'
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e') y

end SatakeTheory.RankOne.DerivedGeometry
