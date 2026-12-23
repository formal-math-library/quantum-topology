import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypeModifications
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteCovers
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.OrderedAgreement
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.ValuesOverZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoverInvariants

/-!
# Lines of invariants over ordered zeros

Permutations act on a sheaf over the scheme of ordered zeros of a section.  If stabilisers of
geometric points act trivially and the sheaf is, smooth locally, a line that comes from the base,
then its invariants are this line up to finite order.

## Main results

* `MainEquivalence.exists_point_fiberProduct`: points of 2-fibre products over affine schemes.
* `MainEquivalence.pullbackClass_eq_of_trivial_stabilisers`: the class of the invariants.
* `MainEquivalence.exists_pow_eq_of_isOrderedZeros`: over ordered zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsSpectral
open SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd)

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {S R : CommAlgCat.{u} k} {V : ClassicalPrestack k}
  (φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
  (π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)

/-- **Points of a 2-fibre product** over an extension of the algebra of a point. -/
theorem exists_point_fiberProduct {c : V.obj} {C : CommAlgCat.{u} k} {f : R ⟶ C}
    {g : V.p.obj c ⟶ C} (h : affineMap φ ≫ f = fromBase π c ≫ g) :
    ∃ (w : (fiberProduct φ π).obj) (m : c ⟶ (fiberProductSnd φ π).obj w)
      (e : (fiberProduct φ π).p.obj w = C), fromBase (fiberProductFst φ π) w ≫ eqToHom e = f ∧
        V.p.map m ≫ eqToHom ((fiberProductSnd φ π).w_obj w) ≫ eqToHom e = g := by
  obtain ⟨y, m, hm⟩ := V.exists_lift c g
  obtain rfl : V.p.obj y = C := IsHomLift.codomain_eq V.p g m
  have hg : V.p.map m = g := (IsHomLift.eq_of_isHomLift V.p g m).symm
  have hπ : affineMap φ ≫ f = fromBase π y := h.trans (hg ▸ fromBase_comp_map π m)
  let z : (affineBase R).obj := ⟨V.p.obj y, f⟩
  have hz : φ.obj z = π.obj y :=
    (obj_eq_fromBase φ z).trans ((congrArg (Sigma.mk _) ((fromBase_comp_affine (BasedFunctor.id _)
      φ z).trans ((congrArg (affineMap φ ≫ ·) (Category.comp_id f)).trans hπ))).trans
        (obj_eq_fromBase π y).symm)
  exact ⟨⟨z, y, eqToIso hz, IsHomLift.eqToHom_domain_lift_id hz (φ.w_obj z)⟩, m, rfl,
    (Category.comp_id _).trans (Category.comp_id _),
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((Category.comp_id _).trans hg)⟩

end Points

/-- A smooth extension of a smooth algebra is smooth. -/
theorem smooth_of_smooth_extension {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}
    [Algebra.Smooth k A] {f : A ⟶ B} (hf : f.hom.toRingHom.Smooth) : Algebra.Smooth k B := by
  rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap f.hom]
  exact (RingHom.smooth_algebraMap.2 inferInstance).comp hf

variable {k : Type u} [Field k] [CharZero k] {S R : CommAlgCat.{u} k}

/-- The class of a crystal on an affine scheme at points over it. -/
theorem pullbackClass_pointsTo_affine {V : ClassicalPrestack k}
    (π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (c : V.obj)
    (l : SheafClasses (affineBase S).deRham) :
    pullbackClass (deRhamMap ((pointsTo c).comp π)) l = alongMap (fromBase π c) l :=
  congrArg (fun f : (affineBase (V.p.obj c)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory =>
    pullbackClass (deRhamMap f) l) (pointsTo_comp_eq c π)

/-- The pullback of crystals along a map of affine schemes. -/
theorem pullbackClass_deRhamMap_affine
    (φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
    (l : SheafClasses (affineBase S).deRham) :
    pullbackClass (deRhamMap φ) l = alongMap (affineMap φ) l := by
  have h := pullbackClass_pointsTo_affine φ (basePoint R) l
  rwa [pointsTo_basePoint] at h

variable {V : ClassicalPrestack k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {H : Type*} [Group H] [Finite H]
  {a : H → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)} {haφ : ∀ σ, (a σ).comp φ = φ}
  (M : ActedSheaf (deRhamMap_moveFirst_comp ha haφ π)) {K : sheafColours V.deRham}
  {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ π))).obj K}
  (hφ : (affineMap φ).hom.toRingHom.Finite) (ha₁ : a 1 = BasedFunctor.id _)
  (hq : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
    (x x' : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory),
      x.comp φ = x'.comp φ → ∃ σ, x.comp (a σ) = x')
  (hκ : IsUniversalInvariant
    (fun _ : Unit => M.toBase fun σ => deRhamMap_moveFirst_snd π (haφ σ)) fun _ => κ)
  (hM : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
    (z : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory) (σ : H),
      z.comp (moveFirst π (haφ σ)) = z →
        ∃ h, (colourPullback (deRhamMap z)).map (M.move σ).hom = eqToHom h)

include hφ ha₁ hq hκ hM

/-- **The class of the invariants** is that of the sheaf if stabilisers act trivially. -/
theorem pullbackClass_eq_of_trivial_stabilisers (hS : Algebra.FiniteType k S) (hS' : IsReduced S)
    {c : V.obj} {w : (fiberProduct φ π).obj} (m : c ⟶ (fiberProductSnd φ π).obj w)
    [hw : Algebra.FiniteType k ((fiberProduct φ π).p.obj w)] :
    pullbackClass (deRhamMap (pointsTo w)) (toSkeleton M.obj) =
      alongMap (V.p.map m ≫ eqToHom ((fiberProductSnd φ π).w_obj w))
        (pullbackClass (deRhamMap (pointsTo c)) (toSkeleton K)) := by
  have := isIso_map_of_trivial_stabilisers (ha := ha) hφ ha₁ hS hS' hq M hκ
    (fun u _ => exists_finiteType_affineBase hw u) (pointsTo w) fun z σ h => hM _ σ h
  rw [alongMap_comp, alongMap_map, alongMap_obj, ← SatakeTheory.Tori.toSkeleton_colourPullback,
    LanglandsTheory.Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass,
    ← SatakeTheory.Tori.toSkeleton_colourPullback, ← SatakeTheory.Tori.toSkeleton_colourPullback]
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨asIso ((colourPullback (deRhamMap (pointsTo w))).map κ)⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsDomain S] [Algebra.Smooth k S] [Algebra.Smooth k R]

/-- **The class of the invariants over the ordered zeros of a section**, up to finite order, if the
class of the sheaf comes from the base, smooth locally. -/
theorem exists_pow_eq_of_isOrderedZeros {X T : Over (Spec (.of k))}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {ι : Type*} [Fintype ι] {p : T ⟶ (algSpec (.of k)).obj (op S)} {y : ι → (T ⟶ X)}
    {v : Equiv.Perm ι → (T ⟶ T)} (h : s.IsOrderedZeros p y v)
    (e : (algSpec (.of k)).obj (op R) ≅ T)
    (he : e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op) {c : V.obj}
    (hc : (fromBase π c).hom.toRingHom.Smooth) {l : SheafClasses (affineBase S).deRham}
    (hl : IsUnit l)
    (hcl : ∀ {w : (fiberProduct φ π).obj} (_ : c ⟶ (fiberProductSnd φ π).obj w)
      [Algebra.Smooth k ((fiberProduct φ π).p.obj w)],
        AgreeLocally (pullbackClass (deRhamMap (pointsTo w)) (toSkeleton M.obj))
          (alongMap (fromBase (fiberProductFst φ π) w) (pullbackClass (deRhamMap φ) l))) :
    ∃ r ≠ 0, pullbackClass (deRhamMap (pointsTo c)) (toSkeleton K) ^ r =
      pullbackClass (deRhamMap ((pointsTo c).comp π)) l ^ r := by
  obtain ⟨C, i, j, hC, -⟩ := ClassicalPrestack.exists_pushout (affineMap φ) (fromBase π c)
  have : Limits.PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of k)) :=
    preservesLimitsOfSize_algSpec
  have hS : Smooth ((algSpec (.of k)).map (fromBase π c).op).left :=
    HasRingHomProperty.Spec_iff.2 hc
  have hi' : i.hom.toRingHom.Smooth := HasRingHomProperty.Spec_iff.1
    (MorphismProperty.of_isPullback ((hC.op.map (algSpec (.of k))).map (Over.forget _)) hS)
  have := smooth_of_smooth_extension hc
  have : Algebra.Smooth k C := smooth_of_smooth_extension hi'
  obtain ⟨w, m, rfl, hi, hj⟩ := exists_point_fiberProduct φ π hC.w
  rw [eqToHom_refl, Category.comp_id] at hi hj
  have hw := hcl m
  rw [pullbackClass_eq_of_trivial_stabilisers (ha := ha) M hφ ha₁ hq hκ hM inferInstance
    inferInstance m, hj, hi, pullbackClass_deRhamMap_affine φ, ← alongMap_comp, hC.w, alongMap_comp,
    ← pullbackClass_pointsTo_affine] at hw
  have hP : IsPullback ((algSpec (.of k)).map i.op ≫ e.hom) ((algSpec (.of k)).map j.op) p
      ((algSpec (.of k)).map (fromBase π c).op) :=
    (hC.op.flip.map (algSpec (.of k))).of_iso (.refl _) e (.refl _) (.refl _) (by simp) (by simp)
      (by simp [he]) (by simp)
  exact h.exists_pow_eq_of_agreeLocally hP (hl.map _) hw

end MainEquivalence

end
