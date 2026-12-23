import Canon.Lemmas.InfinityCat.KeepsHomUniversal
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# Pushforward from trivial bundles

Universal arrows along affine maps are kept by base change.  So pullbacks along the first factor of
a product of a classifying stack with another prestack keep the universal arrows along the trivial
torsor: their images are universal along the trivial bundle on the other prestack.

## Main results

* `SatakeTheory.keepsHomUniversal_of_affine`: base change.
* `SatakeTheory.keepsHomUniversal_trivialBundle`: the trivial bundle.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A square that keeps universal arrows keeps them in homotopy categories. -/
theorem bijective_of_keepsHomUniversal {C D C' D' : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Quasicategory C'] [Quasicategory D'] {b : C ⟶ D} {b' : C' ⟶ D'} {a : C ⟶ C'} {a' : D ⟶ D'}
    (h : KeepsHomUniversal b b' a a') (w : b ≫ a' = a ≫ b') (x : hoFunctor.obj C)
    (y : hoFunctor.obj D) (α : (hoFunctor.map b).toFunctor.obj x ⟶ y)
    (hα : ∀ z, Function.Bijective fun f : z ⟶ x => (hoFunctor.map b).toFunctor.map f ≫ α)
    (e : (hoFunctor.map b').toFunctor.obj ((hoFunctor.map a).toFunctor.obj x) =
      (hoFunctor.map a').toFunctor.obj ((hoFunctor.map b).toFunctor.obj x))
    (β : (hoFunctor.map b').toFunctor.obj ((hoFunctor.map a).toFunctor.obj x) ⟶
      (hoFunctor.map a').toFunctor.obj y)
    (hβ : β = eqToHom e ≫ (hoFunctor.map a').toFunctor.map α) (z) :
    Function.Bijective fun f : z ⟶ (hoFunctor.map a).toFunctor.obj x =>
      (hoFunctor.map b').toFunctor.map f ≫ β := by
  subst hβ
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨d, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
  obtain ⟨α, rfl⟩ := TwoCells.exists_homMk_eq α
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) c
  have key := h α (fun z => hα _) ((α.map a').ofEq hc rfl) rfl z
  refine (congrArg Function.Bijective (funext fun f => congrArg (_ ≫ ·) ?_)).mpr key
  exact eqToHom_comp_homMk (α.map a') hc e

variable {k : Type u} [Field k] [CharZero k]

/-- Pullbacks along squares of prestacks that keep universal arrows. -/
theorem bijective_sheafPullback {P B Y Z : Prestack k} {p : P ⟶ B} {q : Y ⟶ Z} {f : Z ⟶ B}
    {a : Y ⟶ P} (h : KeepsHomUniversal (underlyingPullback p) (underlyingPullback q)
      (underlyingPullback f) (underlyingPullback a)) (w : q ≫ f = a ≫ p) (A : qcohHo.obj (op B))
    (N : qcohHo.obj (op P)) (α : (sheafPullback p).obj A ⟶ N)
    (hα : ∀ M, Function.Bijective fun g : M ⟶ A => (sheafPullback p).map g ≫ α)
    (e : (sheafPullback q).obj ((sheafPullback f).obj A) =
      (sheafPullback a).obj ((sheafPullback p).obj A))
    (β : (sheafPullback q).obj ((sheafPullback f).obj A) ⟶ (sheafPullback a).obj N)
    (hβ : β = eqToHom e ≫ (sheafPullback a).map α) (M) :
    Function.Bijective fun g : M ⟶ (sheafPullback f).obj A => (sheafPullback q).map g ≫ β := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_qcoh P
  have := quasicategory_qcoh B
  have := quasicategory_qcoh Y
  have := quasicategory_qcoh Z
  exact bijective_of_keepsHomUniversal h
    (by rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]) A N α hα e β hβ M

/-- **Base change**: pullback along squares of affine left fibrations keeps universal arrows. -/
theorem keepsHomUniversal_of_affine {P B Y Z : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p)) (f : Z ⟶ B)
    {a : Y ⟶ P} {p' : Y ⟶ Z} (w : a ≫ p = p' ≫ f)
    (hsq : IsPullback (Hom.points a) (Hom.points p') (Hom.points p) (Hom.points f)) :
    KeepsHomUniversal (underlyingPullback p) (underlyingPullback p') (underlyingPullback f)
      (underlyingPullback a) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hT := isEquivalence_toAnimated (k := k)
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  have hp' : leftFibrations (Hom.points p') :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base B
  have ha' : IsAffineMorphism (Hom.points p') := ha.of_isPullback_over hp B.property
    (by rw [Hom.points_proj f]; exact Z.property) hsq
  obtain ⟨G, adj, -, hP, -⟩ := exists_affinePushforward p (leftFibrations_dgPointsMap p hp)
    (isAffineMorphism_dgPointsMap p hp hT ha) (quasicategory_qcoh B) (quasicategory_qcoh P)
  obtain ⟨G', adj', -⟩ := exists_affinePushforward p' (leftFibrations_dgPointsMap p' hp')
    (isAffineMorphism_dgPointsMap p' hp' hT ha') (quasicategory_qcoh Z) (quasicategory_qcoh Y)
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback f ≫ underlyingPullback p' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  exact adj.keepsHomUniversal_of_isExchangeEquivalence adj'
    (a := ObjectProperty.homMk (underlyingPullback f))
    (b := ObjectProperty.homMk (underlyingPullback a)) hQ
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
      (ObjectProperty.homMk (underlyingPullback f)) (ObjectProperty.homMk (underlyingPullback a)) hQ
      fun d => isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ p hp hP adj f
        (isPullback_dgPointsMap_of_points hsq w) hQ d)

variable {B : Prestack k} (z : B.points _⦋0⦌) (hz : IsStronglyInitial (B.proj.app _ z))
  (ha : IsAffineMorphism (Hom.points (pointSlice.toBase B z)))

include hz ha in
/-- **The trivial bundle** on a prestack keeps the universal arrows along the slice under a
point. -/
theorem keepsHomUniversal_trivialBundle {K : Prestack k} (j : K ⟶ pointSlice B z) :
    KeepsHomUniversal (underlyingPullback (pointSlice.toBase B z))
      (underlyingPullback (prod.lift (j ≫ pointSlice.toBase B z) (𝟙 K)))
      (underlyingPullback (prod.fst B K)) (underlyingPullback j) := by
  have hp := pointSlice.leftFibrations_points B z
  have hsq := strictPullback.isPullback_points (prod.fst B K) _ hp
  let t : K ⟶ Prestack.prod B K := prod.lift (j ≫ pointSlice.toBase B z) (𝟙 K)
  let q := sliceProduct.toProd z K
  let a : sliceProduct z K ⟶ pointSlice B z := strictPullback.snd _ _ hp
  have ht : t ≫ prod.fst B K = j ≫ pointSlice.toBase B z := prod.lift_fst _ _
  obtain ⟨u, hu₁, hu₂⟩ : ∃ u : K ⟶ sliceProduct z K, u ≫ q = t ∧ u ≫ a = j := by
    refine ⟨ObjectProperty.homMk (Over.homMk (hsq.lift (Hom.points t) (Hom.points j)
      (congrArg Hom.points ht)) ?_), ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (hsq.lift_fst _ _ _)), ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (hsq.lift_snd _ _ _))⟩
    change hsq.lift _ _ _ ≫ Hom.points q ≫ (Prestack.prod B K).proj = K.proj
    rw [← Category.assoc, hsq.lift_fst, Hom.points_proj t]
  have hu : IsPointwiseEquivalence u := (isPointwiseEquivalence_sliceProduct z hz K).of_comp_right
    (by
      rw [← Category.assoc, hu₁, prod.lift_snd]
      exact isPointwiseEquivalence_id K)
  have h₁ := keepsHomUniversal_of_affine (pointSlice.toBase B z) hp ha (prod.fst B K)
    (strictPullback.condition _ _ hp).symm hsq.flip
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_qcoh K
  have := quasicategory_qcoh (Prestack.prod B K)
  have : (mapHomotopyCategory ((truncation 2).map (underlyingPullback u))).IsEquivalence :=
    hu.isEquivalence_qcohHo_map
  have : (mapHomotopyCategory ((truncation 2).map
      (𝟙 (QCoh (Prestack.prod B K) : SSet.{u + 1})))).IsEquivalence := by
    exact isEquivalence_hoFunctor_map (isEquivalence_of_isIso (𝟙 _))
  have w : underlyingPullback q ≫ underlyingPullback u = 𝟙 _ ≫ underlyingPullback t := by
    rw [← underlyingPullback_comp, hu₁, Category.id_comp]
  have h₂ : KeepsHomUniversal (underlyingPullback q) (underlyingPullback t) (𝟙 _)
      (underlyingPullback u) := fun c d α hα β hβ =>
    (isHomUniversal_iff_of_equivalences w α β hβ).2 hα
  have h := h₁.paste (by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp]
    exact congrArg underlyingPullback (strictPullback.condition _ _ hp).symm) h₂
  rwa [Category.comp_id, ← underlyingPullback_comp, hu₂] at h

end SatakeTheory
