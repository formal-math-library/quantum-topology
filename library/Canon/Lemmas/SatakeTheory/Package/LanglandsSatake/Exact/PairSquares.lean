import Canon.Lemmas.LanglandsSatake.Exact.AmbientBaseChange
import Canon.Lemmas.LanglandsSatake.Exact.ProductSquares
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariancePush

/-!
# The diagonal action on a pair of lattice ambients

A family of matrices over an algebra moves the ambient over that algebra, and two families move
pairs. The source of the diagonal action is the product of one ambient with the other over the
algebra, and over the action and the projection of the second factor the diagonal action and the
projection are cartesian with the second projection. So a module which is the direct image of an
invariant complex on pairs is invariant.

## Main results

* `LanglandsSatake.exists_isPullback_pairAction`
* `LanglandsSatake.isInvariantAlong_familyAction_of_push`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Category

variable {C : Type*} [Category C] [HasBinaryProducts C]

/-- An automorphism of `A × T` over `T` gives one of `A × B'` over `B'` for a map `B' → T`. -/
theorem exists_prod_iso (A : C) {B' T : C} (π : B' ⟶ T) (Θ : A ⨯ T ≅ A ⨯ T)
    (h : Θ.hom ≫ prod.snd = prod.snd) :
    ∃ θ : A ⨯ B' ≅ A ⨯ B', θ.hom ≫ prod.snd = prod.snd ∧
      θ.hom ≫ prod.fst = prod.lift prod.fst (prod.snd ≫ π) ≫ Θ.hom ≫ prod.fst := by
  have h' : Θ.inv ≫ prod.snd = prod.snd := (Iso.inv_comp_eq Θ).2 h.symm
  have key : ∀ (φ ψ : A ⨯ T ⟶ A ⨯ T), φ ≫ prod.snd = prod.snd → φ ≫ ψ = 𝟙 _ →
      prod.lift (prod.lift prod.fst (prod.snd ≫ π) ≫ φ ≫ prod.fst) prod.snd ≫
        prod.lift (prod.lift prod.fst (prod.snd ≫ π) ≫ ψ ≫ prod.fst) (prod.snd : A ⨯ B' ⟶ B') =
          𝟙 _ := fun φ ψ hφ hφψ => by
    have hl : prod.lift (prod.lift prod.fst (prod.snd ≫ π) ≫ φ ≫ prod.fst)
        (prod.snd : A ⨯ B' ⟶ B') ≫ prod.lift prod.fst (prod.snd ≫ π) =
          prod.lift prod.fst (prod.snd ≫ π) ≫ φ := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst]
      · rw [Category.assoc, Category.assoc, hφ, prod.lift_snd, prod.lift_snd_assoc]
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, hl, Category.assoc, reassoc_of% hφψ,
        prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.id_comp]
  exact ⟨⟨_, _, key Θ.hom Θ.inv h Θ.hom_inv_id, key Θ.inv Θ.hom h' Θ.inv_hom_id⟩,
    prod.lift_snd _ _, prod.lift_fst _ _⟩

end Category

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (a b : ℕ) (K : Type u) [CommRing K] [Algebra k K]

/-- The ambient over an algebra, over `k`. -/
abbrev familySource (N : ℕ) : Over (Spec (CommRingCat.of k)) :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K)

/-- The map to the spectrum of the algebra. -/
abbrev familyParameter (N : ℕ) : familySource ρ K N ⟶ parameterSpace (k := k) K :=
  Over.homMk (ρ.latticeAmbient N K).hom rfl

/-- The ambient over an algebra is the product of the ambient with the spectrum. -/
theorem isIso_familySource_lift (N : ℕ) :
    IsIso (prod.lift (ρ.ambientProjection N K) (familyParameter ρ K N)) := by
  have hp := isPullback_ambientProjection ρ N K
  let f := prod.lift (ρ.ambientProjection N K) (familyParameter ρ K N)
  suffices h : IsIso f.left by
    have : IsIso ((Over.forget _).map f) := h
    exact isIso_of_reflects_iso f (Over.forget _)
  let e := Over.prodLeftIsoPullback (Y := ρ.latticeAmbient N k)
    (Z := parameterSpace (k := k) K)
  have : f.left = (show (familySource ρ K N).left ⟶ _ from hp.isoPullback.hom) ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, Over.prodLeftIsoPullback_hom_fst, ← Over.comp_left, prod.lift_fst]
      exact hp.isoPullback_hom_fst.symm
    · rw [Category.assoc, Over.prodLeftIsoPullback_hom_snd, ← Over.comp_left, prod.lift_snd]
      exact hp.isoPullback_hom_snd.symm
  rw [this]
  infer_instance

/-- **The diagonal action of a family on pairs.** With the projection it is cartesian, over the
second projection, with the action and the projection on the second ambient. -/
theorem exists_isPullback_pairAction
    (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K) (hC : ∀ j, ∃ D, C j * D = 1)
    (D : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K) (hD : ∀ j, ∃ E, D j * E = 1) :
    ∃ α : ρ.latticeAmbient a k ⨯ familySource ρ K b ⟶
        ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k,
      α ≫ prod.fst = prod.lift prod.fst (prod.snd ≫ familyParameter ρ K b) ≫
        @inv _ _ _ _ (prod.lift (ρ.ambientProjection a K) (familyParameter ρ K a))
          (isIso_familySource_lift ρ K a) ≫ ρ.familyAction a C hC ∧
      IsPullback α prod.snd prod.snd (ρ.familyAction b D hD) := zeta% reduceProj% clean% by
  let A := ρ.latticeAmbient a k
  let Z := familySource ρ K a
  let Φ := prod.lift (ρ.ambientProjection a K) (familyParameter ρ K a)
  have : IsIso Φ := isIso_familySource_lift ρ K a
  choose C' hC' using id hC
  have hC'' : ∀ j, C' j * C j = 1 := fun j => mul_eq_one_comm.1 (hC' j)
  have hi : ∀ j, ∃ E, C' j * E = 1 := fun j => ⟨C j, hC'' j⟩
  let θ : ∀ (M : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K), (∀ j, ∃ E, M j * E = 1) → (Z ⟶ Z) :=
    fun M hM => Over.homMk (ρ.ambientMap a (RingHom.id K) M hM) (by
      show ρ.ambientMap a (RingHom.id K) M hM ≫ (ρ.latticeAmbient a K).hom ≫ _ =
        (ρ.latticeAmbient a K).hom ≫ _
      rw [← Category.assoc, ρ.ambientMap_hom a,
        show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id])
  have hθ : ∀ (M M' : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K) (hM : ∀ j, ∃ E, M j * E = 1)
      (hM' : ∀ j, ∃ E, M' j * E = 1), (∀ j, M j * M' j = 1) → θ M hM ≫ θ M' hM' = 𝟙 _ := by
    intro M M' hM hM' h
    refine Over.OverMorphism.ext ?_
    have e : ∀ j, M j * (M' j).map (RingHom.id K) = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, h j]
    show ρ.ambientMap a _ M hM ≫ ρ.ambientMap a _ M' hM' = _
    rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
    exact (ρ.ambientMap_congr a rfl (funext e) _ fun j => ⟨1, mul_one 1⟩).trans
      (ρ.ambientMap_one a fun j => ⟨1, mul_one 1⟩)
  let Θ : A ⨯ parameterSpace (k := k) K ≅ A ⨯ parameterSpace (k := k) K :=
    (asIso Φ).symm ≪≫ ⟨θ C hC, θ C' hi, hθ C C' hC hi hC', hθ C' C hi hC hC''⟩ ≪≫ asIso Φ
  have hsnd : ∀ M hM, θ M hM ≫ familyParameter ρ K a = familyParameter ρ K a := fun M hM => by
    refine Over.OverMorphism.ext ?_
    show ρ.ambientMap a (RingHom.id K) M hM ≫ (ρ.latticeAmbient a K).hom = _
    rw [ρ.ambientMap_hom a, show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id,
      Category.comp_id]
    rfl
  obtain ⟨t, ht₂, ht₁⟩ := exists_prod_iso A (familyParameter ρ K b) Θ (by
    show ((asIso Φ).inv ≫ θ C hC ≫ Φ) ≫ prod.snd = prod.snd
    rw [Category.assoc, Category.assoc, prod.lift_snd, hsnd, asIso_inv, IsIso.inv_comp_eq,
      prod.lift_snd])
  refine ⟨t.hom ≫ prod.map (𝟙 A) (ρ.familyAction b D hD), ?_, ?_⟩
  · rw [Category.assoc, prod.map_fst, Category.comp_id, ht₁]
    refine congrArg (_ ≫ ·) ?_
    show ((asIso Φ).inv ≫ θ C hC ≫ Φ) ≫ prod.fst = _
    rw [Category.assoc, Category.assoc, prod.lift_fst, asIso_inv]
    refine congrArg (inv Φ ≫ ·) (Over.OverMorphism.ext ?_)
    show ρ.ambientMap a (RingHom.id K) C hC ≫ (ρ.ambientProjection a K).left =
      ρ.ambientMap a (algebraMap k K) C hC
    rw [MatrixRealisation.ambientProjection_left_eq_ambientMap]
    have e : ∀ j, C j * (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) K).map (RingHom.id K) = C j :=
      fun j => by rw [RingHom.coe_id, Matrix.map_id, mul_one]
    rw [ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨C' j, by rw [e j, hC' j]⟩]
    exact ρ.ambientMap_congr a (RingHom.id_comp _) (funext e) _ _
  · exact IsPullback.of_iso (isPullback_prod_map_id A (ρ.familyAction b D hD)) t.symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp) (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        exact ((Iso.inv_comp_eq t).2 ht₂.symm).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)

/-- A product of smooth varieties is one. -/
theorem smoothSeparated_prod {A B : Over (Spec (CommRingCat.of k))} (hA : smoothSeparated k A)
    (hB : smoothSeparated k B) : smoothSeparated k (A ⨯ B) := by
  have := hA.1
  have := hA.2.1
  have := hA.2.2
  have := hB.1
  have := hB.2.1
  have := hB.2.2
  have e : (A ⨯ B).hom = (Over.prodLeftIsoPullback A B).hom ≫ pullback.fst _ _ ≫ A.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

variable [CharZero k] [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- **A direct image from pairs is invariant.** Let `K` be a holonomic complex on pairs with one
inverse image along the diagonal action and the projection. A module that is its direct image to
the second ambient is invariant along the action and the projection. -/
theorem isInvariantAlong_familyAction_of_push {d : ℕ}
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (ha : smoothSeparated k (ρ.latticeAmbient a k)) (hb : smoothSeparated k (ρ.latticeAmbient b k))
    (hK' : smoothSeparated k (familySource ρ K b))
    (D : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K) (hD : ∀ j, ∃ E, D j * E = 1)
    (α : ρ.latticeAmbient a k ⨯ familySource ρ K b ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k)
    (hα : IsPullback α prod.snd prod.snd (ρ.familyAction b D hD))
    (L : Hol.{w} (⟨_, smoothSeparated_prod ha hb⟩ : SmoothVariety k))
    (hL : Nonempty ((derivedInverseImage α).obj L.obj ≅
      (derivedInverseImage (prod.map (𝟙 _) (ρ.ambientProjection b K))).obj L.obj))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : isQuasicoherentDModule _ M)
    (e : ((P.holPush (X := ⟨_, smoothSeparated_prod ha hb⟩) (Y := ⟨_, hb⟩)
        (ObjectProperty.homMk prod.snd)).obj L).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj M) :
    IsInvariantAlong (ρ.familyAction b D hD) (ρ.ambientProjection b K) M := by
  let X' : SmoothVariety k := ⟨_, smoothSeparated_prod ha hK'⟩
  let Y' : SmoothVariety k := ⟨_, hK'⟩
  have h₁ : SmoothOfRelativeDimension d (toSchemeHom (X := Y') (Y := ⟨ρ.latticeAmbient b k, hb⟩)
      (ObjectProperty.homMk (ρ.familyAction b D hD))) :=
    smoothOfRelativeDimension_familyAction ρ b hd D hD
  have h₂ : SmoothOfRelativeDimension d (toSchemeHom (X := Y') (Y := ⟨ρ.latticeAmbient b k, hb⟩)
      (ObjectProperty.homMk (ρ.ambientProjection b K))) :=
    smoothOfRelativeDimension_projection ρ b K hd
  exact isInvariantAlong_of_iso_push I (X := ⟨_, smoothSeparated_prod ha hb⟩)
    (Y := ⟨ρ.latticeAmbient b k, hb⟩) (X' := X') (Y' := Y')
    (ObjectProperty.homMk prod.snd) (ObjectProperty.homMk prod.snd)
    (ObjectProperty.homMk (ρ.familyAction b D hD))
    (ObjectProperty.homMk (ρ.ambientProjection b K))
    (ObjectProperty.homMk α) (ObjectProperty.homMk (prod.map (𝟙 _) (ρ.ambientProjection b K))) d
    (hα.map (Over.forget _))
    ((isPullback_prod_map_id _ (ρ.ambientProjection b K)).map (Over.forget _)) L hL hM e

end SatakePackage.LanglandsSatake

end
