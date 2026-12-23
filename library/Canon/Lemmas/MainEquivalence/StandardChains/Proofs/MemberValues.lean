import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StepValues
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardSteps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WeightValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# The value of a tuple of half-twisted sheaves at a modification

Let a member of a tuple of half-twisted sheaves be the product of a sheaf on the curve and a crystal
with the windows of a dominant cocharacter `κ`.  At a step which is a modification by `κ` over a
smooth algebra its crystal is, smooth locally, the sheaf on the curve at the label of the step, in
the degree `⟨2ρ, κ⟩`.

## Main results

* `MainEquivalence.pullbackClass_pointsTo_of_images`: classes at two images of a point.
* `MainEquivalence.pullbackClass_localTransport_toMember`: the classes of a member of a tuple.
* `MainEquivalence.exists_class_eq_of_member`: the value at a modification by `κ`.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass schemeDeRham structureSheaf
  underlyingPullback)
open LanglandsStatement.FactorisationOperation (identity labelMap Label)
open LanglandsSpectral LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open SatakeTheory.LocalHecke
open SSet

namespace MainEquivalence

section Images

variable {k : Type u} [Field k] {W Z Z' : ClassicalPrestack k}
  {t : W.toBasedCategory ⥤ᵇ Z.toBasedCategory} {t' : W.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
  {b : W.obj}

variable (t') in
/-- Smooth covers of one image of a point give those of another one. -/
theorem exists_smooth_hom_of_images {w : Z.obj} (i : t.obj b ≅ w) (p : PrimeSpectrum (Z.p.obj w)) :
    ∃ p' : PrimeSpectrum (Z'.p.obj (t'.obj b)), ∀ {v' : Z'.obj} (m' : t'.obj b ⟶ v'),
      (Z'.p.map m').hom.toRingHom.Smooth →
      p' ∈ Set.range (PrimeSpectrum.comap (Z'.p.map m').hom.toRingHom) →
      ∃ (v : Z.obj) (m : w ⟶ v) (f : W.p.obj b ⟶ Z'.p.obj v') (e : Z'.p.obj v' ⟶ Z.p.obj v),
        (Z.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z.p.map m).hom.toRingHom) ∧
        Z'.p.IsHomLift f m' ∧ Z.p.IsHomLift (f ≫ e) (i.hom ≫ m) := by
  have e₁ : Z'.p.obj (t'.obj b) = W.p.obj b := t'.w_obj b
  have e₂ : Z.p.obj (t.obj b) = W.p.obj b := t.w_obj b
  let φ : Z.p.obj w ≅ Z'.p.obj (t'.obj b) := Z.p.mapIso i.symm ≪≫ eqToIso (e₂.trans e₁.symm)
  have hφ : φ.hom.hom.toRingHom.Smooth := .of_bijective (ConcreteCategory.bijective_of_isIso φ.hom)
  refine ⟨PrimeSpectrum.comap φ.inv.hom.toRingHom p, fun {v'} m' hm' hp => ?_⟩
  obtain ⟨q, hq⟩ := hp
  obtain ⟨v, m, e, hm, hm₁, hp⟩ := exists_smooth_map w (φ.hom ≫ Z'.p.map m') (hφ.comp hm') q
  refine ⟨v, m, eqToHom e₁.symm ≫ Z'.p.map m', eqToHom e, hm₁, ?_,
    IsHomLift.of_fac _ _ _ e₁ rfl (by simp), IsHomLift.of_fac _ _ _ e₂ rfl ?_⟩
  · have h : PrimeSpectrum.comap (φ.hom ≫ Z'.p.map m').hom.toRingHom q = p :=
      (congrArg (PrimeSpectrum.comap φ.hom.hom.toRingHom) hq).trans
        (congrArg (fun f : Z.p.obj w ⟶ Z.p.obj w => PrimeSpectrum.comap f.hom.toRingHom p)
          φ.hom_inv_id)
    exact h ▸ hp
  · rw [Functor.map_comp, hm]
    simp [φ]

variable [CharZero k]

/-- The classes at points under two images of a point. -/
theorem pullbackClass_pointsTo_of_images {v : Z.obj} {v' : Z'.obj} {m : t.obj b ⟶ v}
    {m' : t'.obj b ⟶ v'} {f : W.p.obj b ⟶ Z'.p.obj v'} {e : Z'.p.obj v' ⟶ Z.p.obj v}
    (h : Z.p.IsHomLift (f ≫ e) m) (h' : Z'.p.IsHomLift f m') {c : SheafClasses Z.deRham}
    {c' : SheafClasses Z'.deRham} (hc : pullbackClass (deRhamMap t) c =
      pullbackClass (deRhamMap t') c') : pullbackClass (deRhamMap (pointsTo v)) c =
        alongMap e (pullbackClass (deRhamMap (pointsTo v')) c') := by
  rw [← alongMap_pullbackClass_pointsTo h, ← alongMap_pullbackClass_pointsTo h', ← alongMap_comp]
  refine congrArg (alongMap (f ≫ e)) ?_
  rw [LanglandsTheory.Hecke.deRhamMap_comp, LanglandsTheory.Hecke.deRhamMap_comp,
    ← Prestack.pullbackClass_pullbackClass, hc, Prestack.pullbackClass_pullbackClass]

end Images

section Labels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ σ' : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} {o' : ρ ⟶ σ'}

/-- Sheaves on the curve at labels of two images of a chain. -/
theorem pullbackClass_labelPoint_of_images {i : Label σ} {i' : Label σ'}
    (hi : labelMap o i = labelMap o' i') {b : (localFibre hL ρ).obj} {v : (localFibre hL σ).obj}
    {v' : (localFibre hL σ').obj} {m : (localTransport hL o).obj b ⟶ v}
    {m' : (localTransport hL o').obj b ⟶ v'}
    {f : (localFibre hL ρ).p.obj b ⟶ (localFibre hL σ').p.obj v'}
    {e : (localFibre hL σ').p.obj v' ⟶ (localFibre hL σ).p.obj v}
    (h : (localFibre hL σ).p.IsHomLift (f ≫ e) m) (h' : (localFibre hL σ').p.IsHomLift f m')
    (l : SheafClasses (schemePrestack X).deRham) :
    pullbackClass (deRhamMap (pointOnCurve (labelPoint hL i v))) l =
      alongMap e (pullbackClass (deRhamMap (pointsTo v'))
        (pullbackClass (deRhamMap (curvePoint hL i')) l)) := by
  have h₁ : (localTransport hL o').comp (curvePoint hL i') =
      (localTransport hL o).comp (curvePoint hL i) :=
    (localTransport_comp_curvePoint hL _ _).trans ((congrArg (curvePoint hL) hi.symm).trans
      (localTransport_comp_curvePoint hL _ _).symm)
  refine pullbackClass_pointsTo_of_images (Z := schemePrestack X)
    (t := (localTransport hL o).comp (curvePoint hL i)) (v := (curvePoint hL i).obj v)
    (m := (curvePoint hL i).map m) ((curvePoint hL i).isHomLift_iff _ _ |>.2 h) h' ?_
  rw [← h₁, LanglandsTheory.Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass]

end Labels

section Members

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (automorphicFamily.proj k H X)] {S : FactorisationOperad.{u + 1}}
  {r : Fin (FactorisationOperad.toFinPtd.obj S).card} {x y : TwistedHo k H X} {θ : x ⟶ y}

include hH in
/-- **The classes on the chains over a member of a tuple** are those of the member alone. -/
theorem pullbackClass_localTransport_toMember
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap S r) θ)
    (hx : (twistedIndex k H X).obj x = S)
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (S.colour r)) :
    pullbackClass (deRhamMap (localTransport hL (toMember S r)))
        (pullbackClass (chainsIso hL _).hom (crystalClass hL hx r)) =
      pullbackClass (deRhamMap (localTransport hL (toAlone S r)))
        (pullbackClass (chainsIso hL _).hom (crystalClass hL hy (alone (S.colour r)))) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  rw [Prestack.pullbackClass_pullbackClass, ← chainsIso_pointTransport,
    ← Prestack.pullbackClass_pullbackClass, pullbackClass_toMember hL hH hA r hθ hx hy,
    Prestack.pullbackClass_pullbackClass, chainsIso_pointTransport,
    ← Prestack.pullbackClass_pullbackClass]

end Members

section Values

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}
  [InnerFibration (automorphicFamily.proj k H X)]

include hE hloc hpull hE₀ in
/-- **The value of a tuple at a modification by `κ`**: a member that is the product of a sheaf on
the curve and a crystal with the windows of `κ` has, smooth locally, the value of weight `κ` of the
sheaf at the label. -/
theorem exists_class_eq_of_member (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {l : SheafClasses (schemePrestack X).deRham} {n : ℕ} {x z : TwistedHo k H X}
    {j : Fin (n + 1)} {χ : x ⟶ z}
    (hχ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (n + 1)) j) χ)
    (hx : (twistedIndex k H X).obj x = steps (n + 1))
    (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0))
    (hzl : pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
      (crystalClass hL hz (alone (heckeColour.{u} 0))) =
        pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    {w : (localFibre hL (colourIdentity (steps.{u + 1} (n + 1)) j)).obj} {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hw : IsCocharacterStep T κ V w.1.chain) [Algebra.Smooth k ((localFibre hL _).p.obj w)]
    (p : PrimeSpectrum ((localFibre hL _).p.obj w)) :
    ∃ (v : (localFibre hL (colourIdentity (steps.{u + 1} (n + 1)) j)).obj) (m : w ⟶ v),
      ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
      pullbackClass (deRhamMap (pointsTo v)) (pullbackClass (chainsIso hL _).hom
        (crystalClass hL hx j)) = weightValue T κ l (labelPoint hL (0 : Fin 1) v) := by
  obtain ⟨b, hb, ⟨i⟩, hb'⟩ := exists_isCocharacterStep_toAlone hL hH (S := steps (n + 1)) (r := j)
    rfl hw
  let t : _ ⥤ᵇ (localFibre hL (identity (heckeColour.{u} 0))).toBasedCategory :=
    localTransport hL (toAlone (steps.{u + 1} (n + 1)) j)
  obtain ⟨q, hq⟩ := exists_smooth_hom_of_images t i p
  have : Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} 0))).p.obj (t.obj b)) := by
    rw [show (localFibre hL (identity (heckeColour.{u} 0))).p.obj (t.obj b) =
      (localFibre hL _).p.obj w from (t.w_obj b).trans hb]
    infer_instance
  obtain ⟨v', m', hm', hq', hv'⟩ := exists_class_eq_shift_of_isCocharacterStep hH 𝒜 F hσ hE hloc
    hpull hE₀ hκ hV hs (hJ hV hs) (w := t.obj b) hb' q
  obtain ⟨v, m, f, e, hm, hp, hf, hf'⟩ := hq m' hm' hq'
  have h₁ := pullbackClass_labelPoint_of_images hL (o := toMember (steps.{u + 1} (n + 1)) j)
    (o' := toAlone (steps.{u + 1} (n + 1)) j) (i := (0 : Fin 1)) (i' := (0 : Fin 1))
    (Subsingleton.elim (α := Fin 1) _ _) hf' hf l
  have h₂ := pullbackClass_pointsTo_of_images hf' hf
    ((pullbackClass_localTransport_toMember hL hH hχ hx hz).trans
      (congrArg (pullbackClass (deRhamMap t)) hzl))
  obtain ⟨r⟩ := RK1.nonempty_iso_hoPullback_shift
    (deRhamMap (ClassicalPrestack.ofFunctorMap (coyoneda.map e.op))) (-(κ T.twoRho))
  refine ⟨v, m, hm, hp, h₂.trans ?_⟩
  rw [map_mul, map_mul, hv']
  exact congrArg₂ (· * ·) h₁.symm
    ((Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 ⟨r⟩))

end Values

end MainEquivalence

end
