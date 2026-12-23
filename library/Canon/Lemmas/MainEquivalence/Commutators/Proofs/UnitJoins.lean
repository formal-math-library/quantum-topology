import Canon.Lemmas.MainEquivalence.Commutators.Proofs.AdditiveJoins
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ProductCommutators
import Canon.Lemmas.MainEquivalence.Local.Proofs.AttachedColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.UnitOrders
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# Maps of colours and joins with the unit

The unit joined before a Hecke colour gives the colour back, naturally in the colour.  So a map of
Hecke colours is known from the map of joins that it gives with the unit as the other member.

## Main results

* `SatakeTheory.MainEquivalence.exists_toAdd`: a tuple of a colour and a value, as a colour with an
  added value.
* `SatakeTheory.MainEquivalence.MemberJoin.IsMap.eq_of_unit`: maps of members are known from the joins
  with a unit.
* `SatakeTheory.MainEquivalence.eq_of_isMap_unit`: Hecke colours.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement DerivedGeometry
  InfinityCat Simplicial SSet LanglandsTheory FactorisationOperad DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.LocalHecke
open FactorisationColour (whole)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Members

variable {s : ℕ} {ψ : Fin 1 → Fin (s + 1)} {h : AreJointlySurjective id ψ}

variable (h) in
/-- A step attached before a colour, as the join of two colours. -/
theorem comp_attachStep_first {g : pairColours.{w} s 0 ⟶ addStep (single (whole s true))}
    (h₀ : g ≫ forgetStep _ = positionMap (pairColours s 0) (0 : Fin 2))
    (h₁ : g ≫ addedStep _ = positionMap (pairColours s 0) (1 : Fin 2)) :
    g ≫ attachStep (c := whole s true) rfl (ψ 0) 1 = joinPair h (Equiv.swap 0 1) := by
  have hr (b : Fin 2) (p) : FollowsRank (positionMap (pairColours.{w} s 0) b) p :=
    followsRank_of_injective
      (fun _ _ _ h h' => (index_positionMap.1 h).trans (index_positionMap.1 h').symm) p
  refine hom_ext_of_sends (fun (a : Fin 2) => ?_) (fun a : Fin 2 => (Equiv.swap 0 1 a : Fin 2).val)
    (.attachStep rfl _ _ (h₀ ▸ hr 0 _) (h₁ ▸ hr 1 _) fun a a' h h' => ?_) fun _ _ _ _ h => h.2.2
  · match a with
    | 0 => exact fun i => ⟨(0 : Fin 1), i, .attachStep_of_forgetStep rfl _ _
        (h₀ ▸ sends_positionMap (Y := pairColours s 0) (0 : Fin 2) i 0), rfl, rfl⟩
    | 1 => exact fun i => ⟨(0 : Fin 1), ψ 0, .attachStep rfl _ _ (h₁ ▸ index_positionMap.2 rfl),
        rfl, congrArg ψ (Subsingleton.elim (α := Fin 1) _ _)⟩
  · rw [h₀] at h
    rw [h₁] at h'
    obtain rfl := index_positionMap.1 h
    obtain rfl := index_positionMap.1 h'
    exact ⟨fun h => absurd h (by decide), fun _ => Nat.one_pos⟩

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {C : Type*} [Category* C]
  [MonoidalCategory C] {F : OneLabelFunctor C P} {hP : HasTuples P} {U : C}

/-- A tuple of two colours, the second of which is a value, as a colour with an added value. -/
theorem exists_toAdd {T x y : 𝒳} {φ : T ⟶ x} {ψ : T ⟶ y}
    (hφ : P.IsStronglyCocartesian (positionMap (pairColours s 0) (0 : Fin 2)) φ)
    (hψ : P.IsStronglyCocartesian (positionMap (pairColours s 0) (1 : Fin 2)) ψ)
    (e : y ≅ F.toFunctor.obj U) (he : P.IsHomLift (𝟙 (steps 1)) e.hom) :
    ∃ (g : pairColours s 0 ⟶ addStep (single (whole s true))) (θ : T ⟶ F.add hP x U),
      P.IsStronglyCocartesian g θ ∧
        (g ≫ forgetStep _ = positionMap (pairColours s 0) (0 : Fin 2) ∧
          g ≫ addedStep _ = positionMap (pairColours s 0) (1 : Fin 2)) ∧
        θ ≫ F.base hP _ U = φ ∧ θ ≫ F.added hP _ U = ψ ≫ e.hom := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_toAddStep (positionMap (pairColours.{w} s 0) (0 : Fin 2))
    (positionMap (pairColours s 0) (1 : Fin 2)) fun a b h h' =>
      absurd ((index_positionMap.1 h).symm.trans (index_positionMap.1 h'))
        (show (0 : Fin 2) ≠ 1 by decide)
  have hx : P.obj x = single (whole s true) :=
    IsHomLift.codomain_eq P (positionMap (pairColours s 0) (0 : Fin 2)) φ
  have h₀ : P.IsStronglyCocartesian (g ≫ forgetStep _) φ := hg₀ ▸ hφ
  have h₁ : P.IsStronglyCocartesian (g ≫ addedStep _) (ψ ≫ e.hom) :=
    hg₁ ▸ isStronglyCocartesian_comp hψ (.of_isIso P (𝟙 (steps 1)) e.hom) (Category.comp_id _).symm
  obtain ⟨θ, ⟨hθ, e₀, e₁⟩, -⟩ := hP.existsUnique_added (F.isStronglyCocartesian_base hP hx)
    (F.isStronglyCocartesian_added hP hx) h₀.toIsHomLift h₁.toIsHomLift
  exact ⟨g, θ, hP.isStronglyCocartesian_added (F.isStronglyCocartesian_base hP hx)
    (F.isStronglyCocartesian_added hP hx) hθ (e₀.symm ▸ h₀) (e₁.symm ▸ h₁), ⟨hg₀, hg₁⟩, e₀, e₁⟩

/-- **A map of colours is known after a unit is joined before it.** -/
theorem MemberJoin.IsMap.eq_of_unit {M : ∀ b : Fin 2, b ≠ 0 → 𝒳}
    {J J' O O' : P.Fiber (single (whole s true))}
    {E : MemberJoin P (joinPair h (Equiv.swap 0 1)) (0 : Fin 2) M J O}
    {E' : MemberJoin P (joinPair h (Equiv.swap 0 1)) (0 : Fin 2) M J' O'}
    (e : M 1 one_ne_zero ≅ F.toFunctor.obj U) (he : P.IsHomLift (𝟙 (steps 1)) e.hom)
    {u : F.add hP J.1 U ⟶ J.1} {u' : F.add hP J'.1 U ⟶ J'.1}
    (hu : P.IsStronglyCocartesian (attachStep (c := whole s true) rfl (ψ 0) 1) u)
    (hu' : P.IsStronglyCocartesian (attachStep (c := whole s true) rfl (ψ 0) 1) u')
    (hn : ∀ r : J ⟶ J', F.addMap hP r.1 (𝟙 U) ≫ u' = u ≫ r.1) {r q : J ⟶ J'} {f : O ⟶ O'}
    (hr : E.IsMap E' r f) (hq : E.IsMap E' q f) : r = q := by
  obtain ⟨g, θ, hθ, hg, e₀, e₁⟩ := exists_toAdd (hP := hP) E.isStronglyCocartesian_member
    (E.isStronglyCocartesian_others 1 one_ne_zero) e he
  obtain ⟨g', θ', hθ', hg', e₀', e₁'⟩ := exists_toAdd (hP := hP) E'.isStronglyCocartesian_member
    (E'.isStronglyCocartesian_others 1 one_ne_zero) e he
  have hc : P.IsStronglyCocartesian (joinPair h (Equiv.swap 0 1)) (θ' ≫ u') :=
    isStronglyCocartesian_comp hθ' hu' (comp_attachStep_first h hg'.1 hg'.2).symm
  obtain ⟨v, -, hv⟩ := exists_fac (g := 𝟙 _) E'.isStronglyCocartesian_arrow hc.toIsHomLift
    (Category.comp_id _).symm
  have key {r : J ⟶ J'} (hr : E.IsMap E' r f) : (θ ≫ u) ≫ r.1 = E.arrow ≫ f.1 ≫ v := by
    obtain ⟨t, ⟨-, h₁, h₂⟩, h₃⟩ := hr
    have : θ ≫ F.addMap hP r.1 (𝟙 U) = t ≫ θ' := by
      refine OneLabelFunctor.add_ext ?_ ?_
      · simp [e₀', reassoc_of% e₀, h₁]
      · simp [e₁', e₁, reassoc_of% h₂ 1 one_ne_zero]
    rw [Category.assoc, ← hn, reassoc_of% this, ← hv, reassoc_of% h₃]
  exact Subtype.ext (eq_of_fac (isStronglyCocartesian_comp hθ hu
    (comp_attachStep_first h hg.1 hg.2).symm) r.2 q.2 ((key hr).trans (key hq).symm))

end Members

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}

/-- **A map of Hecke colours is known after the unit is joined before it.** -/
theorem eq_of_isMap_unit (θ : CanonicalSquareRoot X.hom) (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
    {B C : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    {E : SheafPair (spreadReading X BG) B (𝟙_ _)} {E' : SheafPair (spreadReading X BG) C (𝟙_ _)}
    {h : AreJointlySurjective (id : Fin 1 → Fin 1) id}
    {r q : (colourImage (spreadReading X BG) hΦ 0).obj B ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj C} {f}
    (hr : (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) r f)
    (hq : (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) q f) : r = q := by
  have hL := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hT : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hL (isPushforwardClosed_isHalfTwisted hH)
  have := hL.1
  have := hT.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hH
  have hI := keepsOperations_of_preservesValuesAndColimits hT hL hι
  let I := mapHo (automorphicFamily k H X).ι
  have : I.Faithful := (OneLabel.full_faithful_fullSubcomplex_ι
    {x : (localHeckeSheaves k H X) _⦋0⦌ | IsHalfTwisted x}).2
  have ht (x) : halfTwisted k H X (I.obj x) :=
    (vertex_mem_fullSubcomplex_iff x.as.as.1).1 x.as.as.2
  -- the unit is the value at the trivial representation
  have := hA.1
  obtain ⟨R, -, -, -, hR⟩ := exists_representationLabels X hη
  have h₁ : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule (𝟙_ (FDComod.{u, u} k A)))
      ((unitRepresentations X BG).app _ (nerveEquiv.symm (wholeObj.{u} 0))) :=
    isGivenByRepresentation_unitRepresentations X η 0 _ (Module.finrank_self k) fun _ _ => rfl
  rw [← fromSpreadSheaves_structureSheaf] at h₁
  obtain ⟨v, hv, hv'⟩ := hR (𝟙_ _)
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη h₁ hv'
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨o⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit
    (C := qcohMonoidal hm (spreadPrestack X BG (Labels.{u} 0)))
      ((isUnitVertex_structureSheaf _).isUnitObject (isSymmetricMonoidal_qcohProj hm _))
  let e' : ((spreadReading X BG).colour 0).obj (𝟙_ _) ≅ R.toFunctor.obj (𝟙_ _) :=
    ((spreadReading X BG).colour 0).mapIso o.symm ≪≫ eqToIso (obj_colour hm _) ≪≫ e ≪≫
      eqToIso hv.symm
  have he' : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) e'.hom := by
    have : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1))
      (((spreadReading X BG).colour 0).mapIso o.symm).hom :=
        (spreadReading X BG).isHomLift_colour o.inv
    have : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) e.hom := he
    simp only [e', Iso.trans_hom, eqToIso.hom]
    infer_instance
  obtain ⟨u, hu, hn⟩ := exists_dropUnit_of_isSatakeMap (hq := hL) θ hH hA hdual hη hR hS
    (preservesValuesAndColimits_comp hS.1 hι) (hasTuples_localHeckeSheaves hH) (c := whole 0 true)
      rfl (0 : Fin 1) 1
  exact Subtype.ext (I.map_injective (congrArg Subtype.val (MemberJoin.IsMap.eq_of_unit (ψ := id)
    (s := 0) (I.mapIso ((mapHo S).mapIso e')) (hI.isHomLift (hΦ.isHomLift he'))
      (hu _ (MemberJoin.mapFiber hI _).2 (ht _)) (hu _ (MemberJoin.mapFiber hI _).2 (ht _))
        (fun r => hn _ _ _ _ _ _ r.1 r.2) (hr.map hI) (hq.map hI))))

end SatakeTheory.MainEquivalence
