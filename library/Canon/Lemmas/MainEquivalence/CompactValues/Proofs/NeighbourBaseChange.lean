import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatBaseChange
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.CompositeExtension
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OrdinaryModules
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Base change of flat neighbours

Let `B → C → B` be maps of dg algebras that compose to the identity, and `C` flat over `Q`.  Along a
flat map `B → K` the pushout of `C` is flat over `Q`, and it is not zero if `K` is not.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_extendScalars`: extension of scalars along a map that is
  bijective on homology.
* `SatakeTheory.MainEquivalence.exists_neighbour_baseChange`: the pushout.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Extension of scalars along a map that is bijective on homology is an equivalence. -/
theorem isEquivalence_extendScalars {q : A.1 ⟶ B.1} (hq : IsHomologyBijective q) :
    (extendScalars q).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  let Y := Spec ((toAnimated k).app _ (algebraVertex A))
  have hl : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := quasicategory_of_leftFibrations hl
  have ha : (dgPoints.algebra Y).app _ (Spec.dgIdentityPoint (algebraVertex A)) =
    algebraVertex A := rfl
  obtain ⟨b, e, hb, he⟩ := exists_edge_algebraEdge ha q
  have hi : IsInvertibleEdge e := by
    refine (isInvertibleEdge_iff_edge _).2 (hl.isInvertibleEdge_of_map ?_)
    rw [he]
    exact (isInvertibleEdge_iff_edge _).1 (hq.isInvertibleEdge_algebraEdge (R := A) (S := B))
  obtain ⟨I⟩ := hi.nonempty_invStruct
  have := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory B)
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hb
      ((AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex A)).of_invStruct I))
  have := isEquivalence_pointValueFunctor A
  obtain ⟨i⟩ := nonempty_pointValueFunctor_iso ha hb e he
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (pointValueFunctor ha) _

/-- Maps of semifree algebras are extensions followed by maps that are bijective on homology and
have a section. -/
theorem exists_factorization_section (f : A.1 ⟶ B.1) :
    ∃ (E : CellExtension A.1) (q : E.total ⟶ B.1) (s : B.1 ⟶ E.total),
      E.incl ≫ q = f ∧ s ≫ q = 𝟙 _ ∧ IsHomologyBijective q := by
  have hneg (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (m : ℤ) (hm : m < 0) (a)
      (ha : a ∈ R.1.obj.deg m) : a = 0 := (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) a ha
  obtain ⟨E, q, hq, hsurj, hker⟩ := CellExtension.exists_factorization f (hneg A) (hneg B)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree B.2
  obtain ⟨s, hs⟩ := G.exists_lift (J := PUnit.{1}) (fun _ => q) (fun _ => 𝟙 B.1)
    (fun i => (hsurj _ _ (G.gen_mem i)).imp fun b hb => ⟨hb.1, fun _ => hb.2⟩)
    fun m b hb hb' hd => by
      obtain ⟨c, hc, hc', hcd⟩ := hker _ b hb (hb' ⟨⟩) hd
      exact ⟨c, by simpa using hc, fun _ => hc', hcd⟩
  exact ⟨E, q, s, hq, hs ⟨⟩, isHomologyBijective_of_surjective q
    (CommDGAlgCat.surjective_of_forall_mem q hsurj) (CommDGAlgCat.exists_kernel_primitive q hker)⟩

variable {Q C K : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : Q.1 ⟶ C.1} {χ : B.1 ⟶ C.1}
  {ψ : C.1 ⟶ B.1} {κ : B.1 ⟶ K.1}

/-- If extension of scalars along a composite is the identity, the composite is the identity on
functions. -/
theorem zeroHomologyMap_of_extendScalars (i : extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _)
    (b : zeroHomology B.1) : zeroHomologyMap ψ (zeroHomologyMap χ b) = b := by
  have h := i.hom.naturality (b • 𝟙 (freeModule B))
  rw [Functor.comp_map, extendScalars_smul_id, extendScalars_smul_id, Functor.id_map] at h
  refine (bijective_smul_id_freeModule (R := B)).1 ((cancel_epi (i.hom.app (freeModule B))).1 ?_)
  refine Eq.trans ?_ h
  rw [Linear.comp_smul, Linear.smul_comp]
  erw [Category.comp_id, Category.id_comp]

/-- Two functors that agree over a category agree over every functor out of it that factors through
an equivalence. -/
theorem nonempty_iso_of_comp_of_isEquivalence {T D₀ D₁ D₂ D₃ D₄ D₅ : Type*} [Category* T]
    [Category* D₀] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄] [Category* D₅]
    {L : T ⥤ D₀} {L' : T ⥤ D₁} {L'' : T ⥤ D₂} {P : D₀ ⥤ D₃} {X : D₁ ⥤ D₃} {N : D₁ ⥤ D₂}
    (i : L ⋙ P ≅ L' ⋙ X) (l : L' ⋙ N ≅ L'') {S : D₃ ⥤ D₄} {G : D₄ ⥤ D₅} {P' : D₀ ⥤ D₅}
    (a : P ⋙ S ⋙ G ≅ P') {F : D₄ ⥤ D₃} [F.IsEquivalence] (b : S ⋙ F ≅ 𝟭 D₃) {E : D₁ ⥤ D₄}
    (c : E ⋙ F ≅ X) {H : D₂ ⥤ D₅} (e : E ⋙ G ≅ N ⋙ H) : Nonempty (L ⋙ P' ≅ L'' ⋙ H) :=
  let b' : F ⋙ S ≅ 𝟭 D₄ :=
    Functor.isoWhiskerLeft F (Functor.isoWhiskerLeft S F.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerRight b F.inv) ≪≫ F.asEquivalence.unitIso.symm
  let d : X ⋙ S ≅ E := Functor.isoWhiskerRight c.symm S ≪≫ Functor.isoWhiskerLeft E b'
  ⟨Functor.isoWhiskerLeft L a.symm ≪≫ Functor.isoWhiskerRight i (S ⋙ G) ≪≫
    Functor.isoWhiskerLeft L' (Functor.isoWhiskerRight d G ≪≫ e) ≪≫ Functor.isoWhiskerRight l H⟩

/-- **Base change of a flat neighbour.**  Two functors to modules over `Q` and `B` that agree over
an algebra `C` that is flat over `Q` and has a map back to `B` agree over such an algebra after a
flat base change of `B`. -/
theorem exists_neighbour_baseChange {T : Type*} [Category* T]
    {L : T ⥤ StableHomotopy (isStableCategory_moduleCategory Q)}
    {L' : T ⥤ StableHomotopy (isStableCategory_moduleCategory B)}
    {L'' : T ⥤ StableHomotopy (isStableCategory_moduleCategory K)}
    (i : L ⋙ extendScalars φ ≅ L' ⋙ extendScalars χ) (hφ : IsFlatMap φ)
    (j : extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _) (l : L' ⋙ extendScalars κ ≅ L'')
    (hκ : IsFlatMap κ) [Nontrivial (zeroHomology K.1)] :
    ∃ (D : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ' : Q.1 ⟶ D.1) (χ' : K.1 ⟶ D.1),
      IsFlatMap φ' ∧ Nontrivial (zeroHomology D.1) ∧
        Nonempty (L ⋙ extendScalars φ' ≅ L'' ⋙ extendScalars χ') := by
  obtain ⟨E, q, s, hq, hs, hb⟩ := exists_factorization_section χ
  let B' : {R : CommDGAlgCat.{u} k // IsSemifree R} := E.semifreeTotal (B := B)
  let D : {R : CommDGAlgCat.{u} k // IsSemifree R} := (E.push κ).semifreeTotal (B := K)
  let s' : C.1 ⟶ B'.1 := s
  let q' : B'.1 ⟶ C.1 := q
  let g : B'.1 ⟶ D.1 := E.pushHom κ
  let h : K.1 ⟶ D.1 := (E.push κ).incl
  let t : B.1 ⟶ B'.1 := E.incl
  have hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.1.obj.deg m, a = 0 := eq_zero_of_isSemifree_of_neg B.2
  have hg : IsFlatMap g := E.isFlatMap_pushHom hB hκ
  have hs' : IsFlatMap s' := .of_comp_bijective hb
    (hs.symm ▸ isFlatMap_of_isHomologyBijective (isHomologyBijective_id C.1))
  refine ⟨D, φ ≫ s' ≫ g, h, hφ.comp (hs'.comp hg), ?_, ?_⟩
  · have hK : Nontrivial (zeroRing K.1) := (zeroClassEquiv K.1).symm.nontrivial
    have hj : zeroRingMap χ ≫ zeroRingMap ψ = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun b => by
      obtain ⟨b, rfl⟩ := (zeroClassEquiv B.1).surjective b
      change homologyZeroMap ψ (homologyZeroMap χ _) = _
      rw [← zeroClassEquiv_zeroHomologyMap, ← zeroClassEquiv_zeroHomologyMap,
        zeroHomologyMap_of_extendScalars j]
      rfl)
    have hD : Nontrivial D.1.homologyZero :=
      ((E.isPushout_homologyZero_push hB hκ).desc (𝟙 _)
        (zeroRingMap q ≫ zeroRingMap ψ ≫ zeroRingMap κ) (by
          rw [← Category.assoc, ← zeroRingMap_comp, hq, reassoc_of% hj]
          exact Category.comp_id _)).hom.domain_nontrivial
    exact (zeroClassEquiv D.1).nontrivial
  · have := isEquivalence_extendScalars (A := B') (B := C) hb
    obtain ⟨a₁⟩ := nonempty_extendScalars_comp_iso (A := Q) φ (s' ≫ g)
    obtain ⟨a₂⟩ := nonempty_extendScalars_comp_iso s' g
    obtain ⟨a₃⟩ := nonempty_extendScalars_comp_iso t q'
    obtain ⟨a₄⟩ := nonempty_extendScalars_comp_iso s' q'
    obtain ⟨a₅⟩ := nonempty_extendScalars_comp_iso t g
    obtain ⟨a₆⟩ := nonempty_extendScalars_comp_iso κ h
    obtain ⟨a₇⟩ := nonempty_extendScalars_id_iso C
    have e₁ : extendScalars (s' ≫ q') = extendScalars (𝟙 C.1) := congrArg _ hs
    have e₂ : extendScalars (t ≫ q') = extendScalars χ := congrArg _ hq
    have e₃ : extendScalars (t ≫ g) = extendScalars (κ ≫ h) := congrArg _ (E.incl_pushHom κ)
    exact nonempty_iso_of_comp_of_isEquivalence i l
      (Functor.isoWhiskerLeft (extendScalars φ) a₂ ≪≫ a₁) (a₄ ≪≫ eqToIso e₁ ≪≫ a₇)
      (a₃ ≪≫ eqToIso e₂) (a₅ ≪≫ eqToIso e₃ ≪≫ a₆.symm)

end SatakeTheory.MainEquivalence

end
