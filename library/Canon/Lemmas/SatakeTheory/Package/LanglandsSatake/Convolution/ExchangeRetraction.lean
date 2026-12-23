import Canon.Lemmas.LanglandsSatake.Convolution.LowestBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SupportFunctorSections

/-!
# A retraction from an exchange

Let `L A` be the cohomology in degree `-d` of `RΓ_E q^! A`, the only one for `A` in a class `Q` on
which `L` is fully faithful.  If `RΓ_E q^! q_*` is `f_* f^!` there for a map `f` smooth of relative
dimension `d` along which modules descend, then `H^{-d} q_*` undoes `L` on `Q`, naturally.

## Main results

* `LanglandsSatake.nonempty_retraction_of_exchange`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  SatakePackage.DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Conjugate

variable {A HB HZ HW DB DZ DW : Type*} [Category* A] [Category* HB] [Category* HZ] [Category* HW]
  [Category* DB] [Category* DZ] [Category* DW] {G₀ : A ⥤ HB} {pl : HB ⥤ HZ} {S : HZ ⥤ HZ}
  {ps : HZ ⥤ HB} {pl' : HZ ⥤ HW} {ps' : HW ⥤ HZ} {ιB : HB ⥤ DB} {ιZ : HZ ⥤ DZ} {ιW : HW ⥤ DW}
  {dq : DZ ⥤ DB} {sq : DB ⥤ DZ} {Γ : DZ ⥤ DZ} {sf : DZ ⥤ DW} {df : DW ⥤ DZ} {K : A ⥤ DZ}

/-- An exchange between functors read on the ambient categories. -/
def exchangeConjugateIso (ex : pl ⋙ S ⋙ ps ⋙ pl ⋙ S ≅ pl ⋙ S ⋙ pl' ⋙ ps')
    (h₁ : ps ⋙ ιB ≅ ιZ ⋙ dq) (h₂ : pl ⋙ ιZ ≅ ιB ⋙ sq) (h₃ : pl' ⋙ ιW ≅ ιZ ⋙ sf)
    (h₄ : ps' ⋙ ιZ ≅ ιW ⋙ df) (eS : S ⋙ ιZ ≅ ιZ ⋙ Γ) (eK : (G₀ ⋙ pl ⋙ S) ⋙ ιZ ≅ K) :
    K ⋙ dq ⋙ sq ⋙ Γ ≅ K ⋙ sf ⋙ df :=
  let a : K ⋙ dq ≅ (G₀ ⋙ pl ⋙ S ⋙ ps) ⋙ ιB :=
    Functor.isoWhiskerRight eK.symm dq ≪≫ (Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S) h₁).symm
  let b : K ⋙ dq ⋙ sq ⋙ Γ ≅ (G₀ ⋙ pl ⋙ S ⋙ ps ⋙ pl ⋙ S) ⋙ ιZ :=
    Functor.isoWhiskerRight a (sq ⋙ Γ) ≪≫
      Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ ps) (Functor.isoWhiskerRight h₂.symm Γ) ≪≫
      (Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ ps ⋙ pl) eS).symm
  let c : (G₀ ⋙ pl ⋙ S ⋙ pl' ⋙ ps') ⋙ ιZ ≅ K ⋙ sf ⋙ df :=
    Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ pl') h₄ ≪≫
      Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S) (Functor.isoWhiskerRight h₃ df) ≪≫
      Functor.isoWhiskerRight eK (sf ⋙ df)
  b ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft G₀ ex) ιZ ≪≫ c

/-- A lift followed by two functors read on the ambient categories. -/
def liftConjugateIso {F : A ⥤ DB} (h₀ : G₀ ⋙ ιB ≅ F) (h₂ : pl ⋙ ιZ ≅ ιB ⋙ sq)
    (eS : S ⋙ ιZ ≅ ιZ ⋙ Γ) (eB : F ⋙ sq ⋙ Γ ≅ K) : (G₀ ⋙ pl ⋙ S) ⋙ ιZ ≅ K :=
  Functor.isoWhiskerLeft (G₀ ⋙ pl) eS ≪≫
    Functor.isoWhiskerLeft G₀ (Functor.isoWhiskerRight h₂ Γ) ≪≫
    Functor.isoWhiskerRight h₀ (sq ⋙ Γ) ≪≫ eB

/-- A property of a value of a composite of functors. -/
private theorem prop_comp_obj {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {ι : A ⥤ C} {s : C ⥤ DB} {Γ : DZ ⥤ D} {H : D ⥤ E} {R : ObjectProperty E} (X : A)
    (h : R (H.obj (Γ.obj (sq.obj (s.obj (ι.obj X)))))) : R ((ι ⋙ s ⋙ sq ⋙ Γ ⋙ H).obj X) :=
  h

end Conjugate

section Retraction

variable {AB AZ AW : Type*} [Category* AB] [Abelian AB] [HasDerivedCategory AB] [Category* AZ]
  [Abelian AZ] [HasDerivedCategory AZ] [Category* AW] [Abelian AW] [HasDerivedCategory AW]
  {Q : ObjectProperty AB} [Q.IsClosedUnderIsomorphisms] {QC : ObjectProperty AZ}
  {sq : DerivedCategory AB ⥤ DerivedCategory AZ} {Γ : DerivedCategory AZ ⥤ DerivedCategory AZ}
  {dq : DerivedCategory AZ ⥤ DerivedCategory AB} {df : DerivedCategory AW ⥤ DerivedCategory AZ}
  [sq.CommShift ℤ] [sq.IsTriangulated] [Γ.CommShift ℤ] [Γ.IsTriangulated] [dq.CommShift ℤ]
  [df.CommShift ℤ] {T : AZ ⥤ AW} {L : AB ⥤ AZ} (d : ℕ)

/-- **The retraction, for functors of derived categories.** -/
theorem nonempty_retraction
    (hL : L = singleFunctor _ 0 ⋙ sq ⋙ Γ ⋙ homologyFunctor _ (-(d : ℤ)))
    (hzero : ∀ A, IsZero A → Q A)
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) →
      IsZero ((homologyFunctor _ i).obj (Γ.obj (sq.obj ((singleFunctor _ 0).obj A)))))
    (hfull : ∀ {A A'}, Q A → Q A' → Function.Bijective fun g : A ⟶ A' => L.map g)
    (hdf : ∀ M, (df.obj ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ)))
    (e : ((Q.ι ⋙ L) ⋙ singleFunctor _ (-(d : ℤ))) ⋙ dq ⋙ sq ⋙ Γ ≅
      (Q.ι ⋙ L) ⋙ (T ⋙ singleFunctor _ (-(2 * d : ℤ))) ⋙ df)
    (hQC : ∀ A : Q.FullSubcategory, QC ((Q.ι ⋙ L).obj A))
    (hK : ∀ A : Q.FullSubcategory, ∃ K, (∀ i, Q ((homologyFunctor _ i).obj (dq.obj K))) ∧
      (∃ a b, (dq.obj K).IsGE a ∧ (dq.obj K).IsLE b) ∧
        Nonempty (K ≅ ((Q.ι ⋙ L) ⋙ singleFunctor _ (-(d : ℤ))).obj A))
    (eD : QC.ι ⋙ T ⋙ singleFunctor _ 0 ⋙ df ⋙ homologyFunctor _ (-(d : ℤ)) ≅ QC.ι) :
    Nonempty (Q.ι ⋙ L ⋙ singleFunctor _ 0 ⋙ dq ⋙ homologyFunctor _ (-(d : ℤ)) ≅ Q.ι) := by
  subst hL
  let L := singleFunctor AB 0 ⋙ sq ⋙ Γ ⋙ homologyFunctor AZ (-(d : ℤ))
  let Ψ := (Q.ι ⋙ L) ⋙ singleFunctor _ (-(d : ℤ)) ⋙ dq
  have hrefl : ∀ A, Q A → IsZero (L.obj A) → IsZero A := fun A hA h =>
    (IsZero.iff_id_eq_zero _).2 ((hfull hA hA).1 (h.eq_of_src _ _))
  have hge : ∀ A, Q A → ((sq ⋙ Γ).obj ((singleFunctor _ 0).obj A)).IsGE (-(d : ℤ)) :=
    fun A hA => (isGE_iff _ _).2 fun i hi => hdeg A hA i hi.ne
  -- the cohomology of the direct image lies in the class, in degrees at least `-2d`
  have hΨ : ∀ A i, Q ((homologyFunctor _ i).obj (Ψ.obj A)) := fun A i => by
    obtain ⟨K, hK, -, ⟨eK⟩⟩ := hK A
    exact Q.prop_of_iso ((homologyFunctor _ i).mapIso (dq.mapIso eK)) (hK i)
  have hbdd : ∀ A, ∃ a b, (Ψ.obj A).IsGE a ∧ (Ψ.obj A).IsLE b := fun A => by
    obtain ⟨K, -, ⟨a, b, ha, hb⟩, ⟨eK⟩⟩ := hK A
    exact ⟨a, b, TStructure.t.isGE_of_iso (dq.mapIso eK) a,
      TStructure.t.isLE_of_iso (dq.mapIso eK) b⟩
  have hlow : ∀ A, (Ψ.obj A).IsGE (-(2 * d : ℤ)) := fun A => by
    obtain ⟨a, b, ha, hb⟩ := hbdd A
    refine isGE_of_isGE_obj (sq ⋙ Γ) Q (e := -(d : ℤ)) hge hzero hrefl _ (a := a) (b := b) (hΨ A) _
      ((isGE_iff _ _).2 fun i hi => ?_)
    obtain ⟨ei⟩ := nonempty_single_homology_iso df (-(2 * d : ℤ)) i (i + 2 * d) (by omega)
    have := hdf ((Q.ι ⋙ L ⋙ T).obj A)
    exact (isZero_of_isGE (df.obj ((singleFunctor _ 0).obj ((Q.ι ⋙ L ⋙ T).obj A)))
      (-(d : ℤ)) (i + 2 * d) (by omega)).of_iso ((homologyFunctor _ i).mapIso (e.app A) ≪≫ ei.app _)
  -- the lowest degree
  obtain ⟨l⟩ := nonempty_lowest_image_iso_of_degree (sq ⋙ Γ) Q (-(d : ℤ)) hge hzero Ψ
    (-(2 * d : ℤ)) hlow (fun A => (hbdd A).elim fun _ h => h.imp fun _ h => h.2) fun A i _ => hΨ A i
  rw [show (-(2 * d : ℤ)) + -(d : ℤ) = -(3 * d : ℤ) by ring] at l
  obtain ⟨ej⟩ := nonempty_single_homology_iso df (-(2 * d : ℤ)) (-(3 * d : ℤ)) (-(d : ℤ)) (by omega)
  let lQC : Q.FullSubcategory ⥤ QC.FullSubcategory := QC.lift (Q.ι ⋙ L) hQC
  let Φ : Q.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (Ψ ⋙ homologyFunctor _ (-(2 * d : ℤ))) fun A => hΨ A _
  have hΦ : Φ ⋙ Q.ι ≅ Ψ ⋙ homologyFunctor _ (-(2 * d : ℤ)) := ObjectProperty.liftCompιIso _ _ _
  let eΦ : Φ ⋙ Q.ι ⋙ L ≅ Q.ι ⋙ L :=
    Functor.isoWhiskerRight hΦ L ≪≫ l ≪≫
      Functor.isoWhiskerRight e (homologyFunctor _ (-(3 * d : ℤ))) ≪≫
      Functor.isoWhiskerLeft ((Q.ι ⋙ L) ⋙ T) ej ≪≫ Functor.isoWhiskerLeft lQC eD
  have hff : ∀ A A' : Q.FullSubcategory,
      Function.Bijective fun g : A ⟶ A' => (Q.ι ⋙ L).map g := fun A A' =>
    (hfull A.property A'.property).comp InducedCategory.homEquiv.bijective
  have : (Q.ι ⋙ L).Faithful := ⟨fun {A A'} _ _ h => (hff A A').1 h⟩
  have : (Q.ι ⋙ L).Full := ⟨fun {A A'} g => (hff A A').2 g⟩
  let eId : Φ ≅ 𝟭 _ :=
    Functor.fullyFaithfulCancelRight (Q.ι ⋙ L) (eΦ ≪≫ (Functor.leftUnitor (Q.ι ⋙ L)).symm)
  obtain ⟨eq⟩ := nonempty_single_homology_iso dq (-(d : ℤ)) (-(2 * d : ℤ)) (-(d : ℤ)) (by omega)
  exact ⟨Functor.isoWhiskerLeft (Q.ι ⋙ L) eq.symm ≪≫ hΦ.symm ≪≫
    Functor.isoWhiskerRight eId Q.ι ≪≫ Functor.leftUnitor Q.ι⟩

end Retraction

/-- A composite concentrated in one degree is its cohomology there. -/
theorem nonempty_comp_iso_homology_single {J A B C : Type*} [Category* J] [Category* A]
    [Category* B] [Category* C] [Abelian C] [HasDerivedCategory C] {ι : J ⥤ A} {F : A ⥤ B}
    {G₁ : B ⥤ DerivedCategory C} {G₂ : DerivedCategory C ⥤ DerivedCategory C} (n : ℤ)
    (h : ∀ j i, i ≠ n → IsZero ((homologyFunctor C i).obj (G₂.obj (G₁.obj (F.obj (ι.obj j)))))) :
    Nonempty ((ι ⋙ F) ⋙ G₁ ⋙ G₂ ≅
      (ι ⋙ F ⋙ G₁ ⋙ G₂ ⋙ homologyFunctor C n) ⋙ singleFunctor C n) :=
  nonempty_iso_homology_comp_singleFunctor _ n h

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z B W : SmoothVariety k}

omit [IsAlgClosed k] in
/-- Along a map smooth of relative dimension `d` the extraordinary inverse image of a module in
degree `n` is its inverse image in degree `n - d`, naturally. -/
theorem nonempty_singleFunctor_shriekPullback_iso (f : W ⟶ Z) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom f)] (n m : ℤ) (h : m + d = n) :
    Nonempty (singleFunctor _ n ⋙ shriekPullback f.hom ≅
      (transferBimodule f.hom).sheafTensorOnSheaves ⋙
        singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf W.obj)) m) := by
  have := W.property.1
  have := W.property.2.2
  have := Z.property.1
  have : SmoothOfRelativeDimension d f.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom f)›
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d _
  exact ⟨Functor.isoWhiskerLeft _ (shriekPullbackSmoothIso f.hom d) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedInverseImageSingleIso f.hom n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((singleFunctors _).shiftIso (d : ℤ) m n (by omega))⟩

variable (E : Closeds Z.obj.left.toTopCat) (D : Z.obj.left.Opens) (hD : D = E.compl) (d : ℕ)
  (q : Z ⟶ B) (f : W ⟶ Z) [SmoothOfRelativeDimension d (toSchemeHom f)]
  (Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj)))
  [Q.IsClosedUnderIsomorphisms] (hzero : ∀ A, IsZero A → Q A)
  (hQ : ∀ A, Q A → haveI := B.property.1; IsHolonomicDModule A)

/-- The lift of `B`-modules: the cohomology in degree `-d` of their sections with support. -/
abbrev sectionsLift :
    SheafOfModules.{u} (differentialOperatorSheaf B.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z.obj) :=
  singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙
    derivedSupportedSections E (differentialOperatorSheaf Z.obj) ⋙ homologyFunctor _ (-(d : ℤ))

include hQ hD in
omit [Q.IsClosedUnderIsomorphisms] in
set_option maxHeartbeats 400000 in
-- the composites of functors are compared up to associativity
/-- The exchange on the lifts, with the direct image in the class. -/
theorem exists_exchange_liftIso
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    (hex : Nonempty (P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPush q ⋙ P.holPull q ⋙
        supportFunctor I.operations D ≅
      P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPull f ⋙ P.holPush f)) :
    Nonempty (((Q.ι ⋙ sectionsLift E d q) ⋙ singleFunctor _ (-(d : ℤ))) ⋙ directImage q.hom ⋙
        shriekPullback q.hom ⋙ derivedSupportedSections E (differentialOperatorSheaf Z.obj) ≅
      (Q.ι ⋙ sectionsLift E d q) ⋙ ((transferBimodule f.hom).sheafTensorOnSheaves ⋙
        singleFunctor _ (-(2 * d : ℤ))) ⋙ directImage f.hom) ∧
    ∀ A : Q.FullSubcategory, isQuasicoherentDModule Z.obj ((Q.ι ⋙ sectionsLift E d q).obj A) ∧
      ∃ K : Hol.{w} Z, I.operations.vanishesOn Z D K ∧
        Nonempty (K.obj ≅ ((Q.ι ⋙ sectionsLift E d q) ⋙ singleFunctor _ (-(d : ℤ))).obj A) := by
  have := B.property.1
  have := Z.property.1
  have := W.property.1
  obtain ⟨eS⟩ := nonempty_supportFunctor_iso I E D hD
  obtain ⟨ex⟩ := hex
  obtain ⟨ef⟩ := nonempty_singleFunctor_shriekPullback_iso f d (-(d : ℤ)) (-(2 * d : ℤ)) (by omega)
  let G₀ : Q.FullSubcategory ⥤ Hol.{w} B := (holonomicComplexes B.obj).lift
    (Q.ι ⋙ singleFunctor _ 0) fun A => holonomicComplexes_single B.obj (hQ A.obj A.property)
  let L' := Q.ι ⋙ sectionsLift E d q
  -- the lift is the supported part of the inverse image, in its degree
  obtain ⟨eB⟩ := nonempty_comp_iso_homology_single (ι := Q.ι) (F := singleFunctor _ 0)
    (G₁ := shriekPullback q.hom)
    (G₂ := derivedSupportedSections E (differentialOperatorSheaf Z.obj)) (-(d : ℤ))
    fun A => hdeg (Q.ι.obj A) A.property
  let ιB := (holonomicComplexes B.obj).ι
  let ιZ := (holonomicComplexes Z.obj).ι
  let ιW := (holonomicComplexes W.obj).ι
  have h₁ : P.holPush q ⋙ ιB ≅ ιZ ⋙ directImage q.hom := ObjectProperty.liftCompιIso _ _ _
  have h₂ : P.holPull q ⋙ ιZ ≅ ιB ⋙ shriekPullback q.hom := ObjectProperty.liftCompιIso _ _ _
  have h₃ : P.holPull f ⋙ ιW ≅ ιZ ⋙ shriekPullback f.hom := ObjectProperty.liftCompιIso _ _ _
  have h₄ : P.holPush f ⋙ ιZ ≅ ιW ⋙ directImage f.hom := ObjectProperty.liftCompιIso _ _ _
  have h₀ : G₀ ⋙ ιB ≅ Q.ι ⋙ singleFunctor _ 0 :=
    ObjectProperty.liftCompιIso (holonomicComplexes B.obj) (Q.ι ⋙ singleFunctor _ 0) _
  let eK : (G₀ ⋙ P.holPull q ⋙ supportFunctor I.operations D) ⋙ (holonomicComplexes Z.obj).ι ≅
      L' ⋙ singleFunctor _ (-(d : ℤ)) :=
    liftConjugateIso (ιB := ιB) (ιZ := ιZ) (K := L' ⋙ singleFunctor _ (-(d : ℤ))) h₀ h₂ eS eB
  let e := exchangeConjugateIso (G₀ := G₀) ex h₁ h₂ h₃ h₄ eS eK
  exact ⟨⟨e ≪≫ Functor.associator L' (singleFunctor _ _) _ ≪≫
    Functor.isoWhiskerLeft L' ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ef (directImage f.hom))⟩, fun A =>
    ⟨prop_comp_obj (ι := Q.ι) A ((holonomicComplexes_derivedSupportedSections E
        (P.pull q _ (holonomicComplexes_single B.obj (hQ (Q.ι.obj A) A.property)))).2
          (-(d : ℤ))).isQuasicoherent,
      (G₀ ⋙ P.holPull q ⋙ supportFunctor I.operations D).obj A,
      (isSupportPart_supportι I.operations D _).vanishesOn, ⟨eK.app A⟩⟩⟩

include hzero hQ hD in
/-- **The retraction.** -/
theorem nonempty_retraction_of_exchange
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    (hfull : ∀ {A A'}, Q A → Q A' →
      Function.Bijective fun g : A ⟶ A' => (sectionsLift E d q).map g)
    (hpush : ∀ (K : Hol.{w} Z), I.operations.vanishesOn Z D K → ∀ i,
      Q ((homologyFunctor _ i).obj ((directImage q.hom).obj K.obj)))
    (hex : Nonempty (P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPush q ⋙ P.holPull q ⋙
        supportFunctor I.operations D ≅
      P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPull f ⋙ P.holPush f))
    (hdesc : Nonempty ((isQuasicoherentDModule Z.obj).ι ⋙
        (transferBimodule f.hom).sheafTensorOnSheaves ⋙ singleFunctor _ 0 ⋙ directImage f.hom ⋙
          homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Z.obj)) (-(d : ℤ)) ≅
      (isQuasicoherentDModule Z.obj).ι)) :
    Nonempty (Q.ι ⋙ sectionsLift E d q ⋙ singleFunctor _ 0 ⋙ directImage q.hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ)) ≅
      Q.ι) := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  obtain ⟨⟨e⟩, hL⟩ := exists_exchange_liftIso I E D hD d q f Q hQ hdeg hex
  obtain ⟨eD⟩ := hdesc
  let : (derivedSupportedSections E (differentialOperatorSheaf Z.obj)).CommShift ℤ :=
    kInjectiveDerivedCommShift (supportedSections E (differentialOperatorSheaf Z.obj))
  have : (derivedSupportedSections E (differentialOperatorSheaf Z.obj)).IsTriangulated :=
    isTriangulated_kInjectiveDerived (supportedSections E (differentialOperatorSheaf Z.obj))
  exact nonempty_retraction d rfl hzero hdeg hfull (isGE_directImage_single f.hom d) e
    (fun A => (hL A).1) (fun A => by
      obtain ⟨-, K, hK, eK⟩ := hL A
      obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := P.push q K.obj K.property
      exact ⟨K.obj, hpush K hK, ⟨a, b, ha, hb⟩, eK⟩) eD

end SatakePackage.LanglandsSatake

end
