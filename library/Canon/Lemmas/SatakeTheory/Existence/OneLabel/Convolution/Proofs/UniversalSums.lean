import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveCrystals

/-!
# Universal products of sums

Products of crystals are additive in each factor, and a coproduct has a universal arrow when its
summands have one.  So the universal products of all objects of the Satake category come from those
of the simple objects.

## Main results

* `SatakeTheory.OneLabel.exists_tensorCrystals`: products with a fixed crystal are additive.
* `SatakeTheory.OneLabel.hasUniversalProduct_of_simple`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsStatement HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh pullbackClass sheafClass)

namespace SatakeTheory

/-- Universal arrows out of the summands of a coproduct give one out of the coproduct. -/
theorem exists_isUniversalArrowTo_of_cofan {C D J : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {K : J → C} {Y : J → D} {c : Cofan K} (hc : IsColimit c) {d : Cofan Y} (hd : IsColimit d)
    (h : ∀ j, ∃ η : K j ⟶ G.obj (Y j), G.IsUniversalArrowTo η) :
    ∃ η : c.pt ⟶ G.obj d.pt, G.IsUniversalArrowTo η := by
  choose η hη using h
  have key (j : J) : c.inj j ≫ Cofan.IsColimit.desc hc (fun j => η j ≫ G.map (d.inj j)) =
      η j ≫ G.map (d.inj j) := Cofan.IsColimit.fac hc _ j
  refine ⟨Cofan.IsColimit.desc hc fun j => η j ≫ G.map (d.inj j), fun W =>
    ⟨fun φ ψ h => Cofan.IsColimit.hom_ext hd _ _ fun j => (hη j W).1 ?_, fun f => ?_⟩⟩
  · have e := congrArg (c.inj j ≫ ·) h
    simpa only [reassoc_of% key, ← G.map_comp] using e
  · choose φ hφ using fun j => (hη j W).2 (c.inj j ≫ f)
    refine ⟨Cofan.IsColimit.desc hd φ, Cofan.IsColimit.hom_ext hc _ _ fun j => ?_⟩
    rw [← Category.assoc, key, Category.assoc, ← G.map_comp, Cofan.IsColimit.fac]
    exact hφ j

namespace OneLabel

attribute [local instance] additiveCrystals

section

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveCrystals in
/-- **Products with a fixed crystal** are additive. -/
theorem exists_tensorCrystals {T : ClassicalPrestack k} (z : Crystals T) :
    ∃ Φ : Crystals T ⥤ Crystals T, Φ.Additive ∧
      ∀ x, sheafClass (Φ.obj x).as.as = sheafClass x.as.as * sheafClass z.as.as := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hst := Prestack.isStableCategory_qcoh T.deRham
  have := Prestack.quasicategory_qcoh T.deRham
  obtain ⟨μ, hμ⟩ := exists_tensorProduct (Prestack.qcohMonoidal hq T.deRham)
  let F : (QCoh T.deRham : SSet.{u + 1}) ⟶ (QCoh T.deRham : SSet.{u + 1}) :=
    lift (𝟙 _) (SSet.const z.as.as) ≫ μ
  have hF : SSet.PreservesSmallColimits.{u} F :=
    (Prestack.preservesColimitsInEachVariable_qcoh_of_field hq T.deRham hμ).1 _
  have hadd : (hoFunctor.map F).toFunctor.Additive :=
    additive_hoFunctor_map.{u} hst hst (Prestack.isCocomplete_qcoh _) hF
  refine ⟨(hoFunctor.map F).toFunctor, hadd, fun x => ?_⟩
  obtain ⟨i⟩ := nonempty_tensorRight_iso hμ z.as.as
  exact Prestack.sheafClass_eq_mul_iff.2 ⟨(i.app x).symm⟩

variable {C : Type*} [Category* C] [Preadditive C] {T T' T₁ : ClassicalPrestack k}
  {S : C ⥤ Crystals T₁} [S.Additive] {G : Crystals T' ⥤ Crystals T}
  {f g : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {r : ℕ} {A : Fin r → C} {b : Bicone A}
  (hb : b.IsBilimit)

include hb

/-- Universal arrows out of products with the summands give one out of the product with the sum. -/
theorem exists_isUniversalArrowTo_of_sum {Q : C ⥤ Crystals T'} [Q.Additive]
    {c : Prestack.SheafClasses T.deRham} (h : ∀ i (K : Crystals T),
      sheafClass K.as.as = pullbackClass (deRhamMap f) (sheafClass (S.obj (A i)).as.as) * c →
        ∃ η : K ⟶ G.obj (Q.obj (A i)), G.IsUniversalArrowTo η) {K : Crystals T}
    (hK : sheafClass K.as.as = pullbackClass (deRhamMap f) (sheafClass (S.obj b.pt).as.as) * c) :
    ∃ η : K ⟶ G.obj (Q.obj b.pt), G.IsUniversalArrowTo η := by
  obtain ⟨z, rfl⟩ := Prestack.exists_sheafClass_eq c
  obtain ⟨Φ, _, hΦ⟩ := exists_tensorCrystals (T := T) (hoObj z)
  obtain ⟨R, _, hR⟩ : ∃ R : Crystals T₁ ⥤ Crystals T, R.Additive ∧
      ∀ x, sheafClass (R.obj x).as.as = pullbackClass (deRhamMap f) (sheafClass x.as.as) :=
    ⟨crystalPullback f, additive_crystalPullback f, fun x =>
      (Prestack.pullbackClass_sheafClass _ _).symm⟩
  have e (A : C) := (hΦ (R.obj (S.obj A))).trans (congrArg (· * sheafClass z) (hR (S.obj A)))
  obtain ⟨i⟩ : Nonempty (K ≅ Φ.obj (R.obj (S.obj b.pt))) :=
    Prestack.sheafClass_eq_iff.1 (hK.trans (e _).symm)
  obtain ⟨η, hη⟩ := exists_isUniversalArrowTo_of_cofan (G := G)
    (isColimitCofanMkObjOfIsColimit (S ⋙ R ⋙ Φ) A b.ι hb.isColimit)
    (isColimitCofanMkObjOfIsColimit Q A b.ι hb.isColimit) fun i => h i _ (e _)
  exact ⟨i.hom ≫ η, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] {Q : Crystals T₁ ⥤ Crystals T'} [Q.Additive]

/-- Universal arrows out of products pass to sums in the first factor. -/
theorem exists_isUniversalArrowTo_sum_left {B : C} (h : ∀ i (K : Crystals T), sheafClass K.as.as =
      pullbackClass (deRhamMap f) (sheafClass (S.obj (A i)).as.as) *
        pullbackClass (deRhamMap g) (sheafClass (S.obj B).as.as) →
      ∃ η : K ⟶ G.obj (Q.obj (S.obj (A i ⊗ B))), G.IsUniversalArrowTo η) (K : Crystals T)
    (hK : sheafClass K.as.as = pullbackClass (deRhamMap f) (sheafClass (S.obj b.pt).as.as) *
      pullbackClass (deRhamMap g) (sheafClass (S.obj B).as.as)) :
    ∃ η : K ⟶ G.obj (Q.obj (S.obj (b.pt ⊗ B))), G.IsUniversalArrowTo η :=
  exists_isUniversalArrowTo_of_sum (Q := tensorRight B ⋙ S ⋙ Q) hb h hK

/-- Universal arrows out of products pass to sums in the second factor. -/
theorem exists_isUniversalArrowTo_sum_right {B : C} (h : ∀ i (K : Crystals T), sheafClass K.as.as =
      pullbackClass (deRhamMap f) (sheafClass (S.obj B).as.as) *
        pullbackClass (deRhamMap g) (sheafClass (S.obj (A i)).as.as) →
      ∃ η : K ⟶ G.obj (Q.obj (S.obj (B ⊗ A i))), G.IsUniversalArrowTo η) (K : Crystals T)
    (hK : sheafClass K.as.as = pullbackClass (deRhamMap f) (sheafClass (S.obj B).as.as) *
      pullbackClass (deRhamMap g) (sheafClass (S.obj b.pt).as.as)) :
    ∃ η : K ⟶ G.obj (Q.obj (S.obj (B ⊗ b.pt))), G.IsUniversalArrowTo η :=
  exists_isUniversalArrowTo_of_sum (Q := tensorLeft B ⋙ S ⋙ Q) hb
    (fun i K hK => h i K (hK.trans (mul_comm _ _))) (hK.trans (mul_comm _ _))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}

/-- **Universal products exist for all objects when they do for the simple ones.** -/
theorem hasUniversalProduct_of_simple [MonoidalCategory (ρ.SatakeCategory P)]
    [MonoidalPreadditive (ρ.SatakeCategory P)]
    (hL : ∀ n, (L.crystal n).Additive) (hss : ∀ A, ρ.IsSumOfIntersectionCohomology P A)
    (h : ∀ (l l' : X →+ ℤ) (A B : ρ.SatakeCategory P), P.IsDominant l → P.IsDominant l' →
      ρ.IsIntersectionCohomologySystem P l A → ρ.IsIntersectionCohomologySystem P l' B →
        HasUniversalProduct L A B) (A B : ρ.SatakeCategory P) : HasUniversalProduct L A B := by
  have : (satakeCrystal L).Additive := L.additive_toCrystals hL _ _ _ _
  have := additive_crystalPullback (framedToLoops k H 1)
  obtain ⟨r, l, S, hS, b, rfl, ⟨hb⟩⟩ := hss A
  obtain ⟨r', l', S', hS', b', rfl, ⟨hb'⟩⟩ := hss B
  exact exists_isUniversalArrowTo_sum_left hb fun i => exists_isUniversalArrowTo_sum_right hb'
    fun j => h _ _ _ _ (hS i).1 (hS' j).1 (hS i).2 (hS' j).2

end OneLabel

end SatakeTheory

end
