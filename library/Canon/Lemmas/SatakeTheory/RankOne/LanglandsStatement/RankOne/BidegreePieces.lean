import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreePieceProduct

/-!
# Families of one degree, and pairs of line bundles by their degrees

A morphism to the Picard stack whose values have one degree `d` factors through the part of degree
`d`.  Sheaves on the product of a prestack with the de Rham prestack of pairs of line bundles are
determined by their restrictions to the pairs of each pair of degrees.

## Main definitions and results

* `LanglandsStatement.RankOne.degreePieceLift`;
* `LanglandsStatement.RankOne.bidegreePiece X de`;
* `LanglandsStatement.RankOne.nonempty_iso_of_bidegreePiece`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry ClassicalLanglands
  InfinityCat Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.CompleteOrthogonalIdempotents

/-- The products of two decompositions of one are a decomposition. -/
theorem mul_prod {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] {e : I → R} {f : J → R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun p : I × J => e p.1 * f p.2 := by
  refine ⟨⟨fun p => (he.idem p.1).mul (hf.idem p.2), fun p q h => ?_⟩, ?_⟩
  · change e p.1 * f p.2 * (e q.1 * f q.2) = 0
    rw [mul_mul_mul_comm]
    by_cases h₁ : p.1 = q.1
    · have h₂ : p.2 ≠ q.2 := fun h₂ => h (Prod.ext h₁ h₂)
      rw [show f p.2 * f q.2 = 0 from hf.ortho h₂, mul_zero]
    · rw [show e p.1 * e q.1 = 0 from he.ortho h₁, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hf.complete, mul_one]
    exact he.complete

end SatakeTheory.RankOne.CompleteOrthogonalIdempotents

namespace SatakeTheory.RankOne.IsIdempotentElem

/-- An idempotent that a map sends with a multiple to one goes to one. -/
theorem map_eq_one_of_map_mul_eq_one {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (g : F) {a b : R} (ha : IsIdempotentElem a) (h : g (a * b) = 1) :
    g a = 1 := by
  have h₁ : g a * g (a * b) = g (a * b) := by rw [← map_mul, ← mul_assoc, ha.eq]
  rwa [h, mul_one] at h₁

end SatakeTheory.RankOne.IsIdempotentElem

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {A B W : ClassicalPrestack k}
  (ι : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (hι : ∀ z z', Function.Bijective (ι.map : (z ⟶ z') → (ι.obj z ⟶ ι.obj z')))
  (G : W.toBasedCategory ⥤ᵇ B.toBasedCategory) (f : W.obj → A.obj)
  (hf : ∀ z, ι.obj (f z) = G.obj z)

/-- A morphism whose points lift along a fully faithful one, as one to its source. -/
def liftFullyFaithful : W.toBasedCategory ⥤ᵇ A.toBasedCategory where
  obj := f
  map {z z'} φ := Function.surjInv (hι (f z) (f z')).2
    (eqToHom (hf z) ≫ G.map φ ≫ eqToHom (hf z').symm)
  map_id z := (hι _ _).1 (by simp [Function.surjInv_eq])
  map_comp φ ψ := (hι _ _).1 (by simp [Function.surjInv_eq])
  w := by
    refine CategoryTheory.Functor.ext
      (fun z => (ι.w_obj (f z)).symm.trans ((congrArg B.p.obj (hf z)).trans (G.w_obj z)))
      fun z z' φ => ?_
    have h := Functor.congr_hom ι.w (Function.surjInv (hι (f z) (f z')).2
      (eqToHom (hf z) ≫ G.map φ ≫ eqToHom (hf z').symm))
    have h' := Functor.congr_hom G.w φ
    simp only [Functor.comp_map, Function.surjInv_eq, Functor.map_comp, eqToHom_map] at h h' ⊢
    rw [h'] at h
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
    have key : ∀ {a b a' b' c d : CommAlgCat.{u} k} (x : a ⟶ b) (y : a' ⟶ b') (p : c = a')
        (q : b' = d) (r : c = a) (s : b = d),
        eqToHom p ≫ y ≫ eqToHom q = eqToHom r ≫ x ≫ eqToHom s →
          x = eqToHom (r.symm.trans p) ≫ y ≫ eqToHom (q.trans s.symm) := by
      rintro a b a' b' c d x y rfl rfl rfl rfl h
      simpa using h.symm
    exact key _ _ _ _ _ _ h

/-- The lift is a lift. -/
theorem liftFullyFaithful_comp : (liftFullyFaithful ι hι G f hf).comp ι = G := by
  have ext : ∀ F F' : W.toBasedCategory ⥤ᵇ B.toBasedCategory,
      F.toFunctor = F'.toFunctor → F = F' := by
    rintro ⟨F, _⟩ ⟨F', _⟩ rfl
    rfl
  exact ext _ _ (CategoryTheory.Functor.ext hf fun z z' φ => Function.surjInv_eq (hι _ _).2 _)

/-- A morphism of prestacks carries elements of the algebras going to one to such. -/
theorem map_hom_eq_one (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {a b : A.obj} (φ : a ⟶ b)
    (x : B.p.obj (F.obj a))
    (h : (A.p.map φ).hom ((eqToHom (F.w_obj a) : B.p.obj (F.obj a) ⟶ A.p.obj a).hom x) = 1) :
    (B.p.map (F.map φ)).hom x = 1 :=
  (congrArg (fun g => g.hom x) (Functor.congr_hom F.w φ)).trans
    ((congrArg (eqToHom (F.w_obj b).symm : A.p.obj b ⟶ B.p.obj (F.obj b)).hom h).trans (map_one _))

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A point of the Picard stack has degree `d` on the fibres. -/
abbrev HasDegree (d : ℤ) (b : (picardPrestack X).obj) : Prop :=
  HasFibreDegree (X := X) (S := (algSpec (CommRingCat.of k)).obj (op b.base)) b.fiber.of.obj d

variable {W : ClassicalPrestack k} (G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
  {d : ℤ} (hG : ∀ z, HasDegree d (G.obj z))

/-- A point of degree `d` as one of the part of that degree. -/
abbrev degreePieceObj (b : (picardPrestack X).obj) (hb : HasDegree d b) : (degreePiece X d).obj :=
  ⟨b.base, ⟨b.fiber, hb⟩⟩

theorem degreePieceι_obj_degreePieceObj (b : (picardPrestack X).obj) (hb : HasDegree d b) :
    (degreePieceι X d).obj (degreePieceObj b hb) = b :=
  rfl

/-- A morphism to the Picard stack of one degree, as one to the part of that degree. -/
def degreePieceLift : W.toBasedCategory ⥤ᵇ (degreePiece X d).toBasedCategory :=
  DerivedGeometry.ClassicalPrestack.liftFullyFaithful (degreePieceι X d)
    (bijective_degreePieceι_map d) G
    (fun z => degreePieceObj (G.obj z) (hG z))
    fun z => degreePieceι_obj_degreePieceObj (G.obj z) (hG z)

/-- The lift is a lift. -/
theorem degreePieceLift_comp : (degreePieceLift G hG).comp (degreePieceι X d) = G :=
  DerivedGeometry.ClassicalPrestack.liftFullyFaithful_comp ..

variable (X)

/-- The pairs of line bundles of the pair of degrees `de` satisfy this. -/
abbrev HasBidegree (de : ℤ × ℤ) : ObjectProperty (picardSquare X).obj := fun a =>
  HasDegree de.1 ((picardSquareFst X).obj a) ∧ HasDegree de.2 ((picardSquareSnd X).obj a)

variable {X} in
/-- A pair of degrees passes to the targets of morphisms. -/
theorem hasBidegree_of_hom {de : ℤ × ℤ} {a b : (picardSquare X).obj} (φ : a ⟶ b)
    (h : HasBidegree X de a) : HasBidegree X de b :=
  ⟨hasFibreDegree_of_hom ((picardSquareFst X).map φ) h.1,
    hasFibreDegree_of_hom ((picardSquareSnd X).map φ) h.2⟩

/-- The pairs of line bundles of one pair of degrees. -/
def bidegreePiece (de : ℤ × ℤ) : ClassicalPrestack k :=
  ClassicalPrestack.restrictPoints (picardSquare X) (HasBidegree X de) hasBidegree_of_hom

/-- The inclusion of the pairs of one pair of degrees. -/
def bidegreePieceι (de : ℤ × ℤ) :
    (bidegreePiece X de).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
  ClassicalPrestack.restrictPointsι (picardSquare X) (HasBidegree X de) hasBidegree_of_hom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (S : Prestack k)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on `S × (Pic × Pic)_dR` are determined by their restrictions to the pairs of each
pair of degrees.** -/
theorem nonempty_iso_of_bidegreePiece
    {P P' : (Prestack.QCoh (Prestack.prod S (picardSquare X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ de, Nonempty (hoObj ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 S)
        (ClassicalPrestack.deRhamMap (bidegreePieceι X de)))).app (op ⦋0⦌) P) ≅
      hoObj ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 S)
        (ClassicalPrestack.deRhamMap (bidegreePieceι X de)))).app (op ⦋0⦌) P'))) :
    Nonempty (hoObj P ≅ hoObj P') := by
  have := fun de : ULift.{u + 1} (ℤ × ℤ) =>
    Prestack.quasicategory_qcoh (Prestack.prod S (bidegreePiece X de.down).deRham)
  refine InfinityCat.nonempty_iso_of_components_of_isEquivalence
    (ClassicalPrestack.isEquivalence_piLift_underlyingPullback_prod S
      (fun de : ULift.{u + 1} (ℤ × ℤ) => bidegreePieceι X de.down)
      (fun de z z' _ _ => ⟨fun f g e => ObjectProperty.hom_ext (HasBidegree X de.down) (f := f)
        (g := g) e,
        fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩) ?_ ?_)
    fun de => h de.down
  · rintro de de' z z' - hn ⟨φ⟩
    have : Nontrivial ((picardSquare X).p.obj z'.obj) := hn
    have h₁ : Nontrivial ((picardSquareFst X).obj ((bidegreePieceι X de'.down).obj z')).base :=
      (CommAlgCat.algEquivOfIso (eqToIso ((picardSquareFst X).w_obj z'.obj))).surjective.nontrivial
    have h₂ : Nontrivial ((picardSquareSnd X).obj ((bidegreePieceι X de'.down).obj z')).base :=
      (CommAlgCat.algEquivOfIso (eqToIso ((picardSquareSnd X).w_obj z'.obj))).surjective.nontrivial
    exact ULift.ext _ _ (Prod.ext
      (eq_of_hasFibreDegree (hasFibreDegree_of_hom ((picardSquareFst X).map φ) z.property.1)
        z'.property.1)
      (eq_of_hasFibreDegree (hasFibreDegree_of_hom ((picardSquareSnd X).map φ) z.property.2)
        z'.property.2))
  · intro a _
    obtain ⟨n, e, he, hd⟩ := exists_degree_cover ((picardSquareFst X).obj a)
    obtain ⟨n', e', he', hd'⟩ := exists_degree_cover ((picardSquareSnd X).obj a)
    let t₁ := CommAlgCat.algEquivOfIso (eqToIso ((picardSquareFst X).w_obj a))
    let t₂ := CommAlgCat.algEquivOfIso (eqToIso ((picardSquareSnd X).w_obj a))
    have hc := (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2
      ((he.map t₁.toRingEquiv.toRingHom).mul_prod (he'.map t₂.toRingEquiv.toRingHom))
    refine ⟨_, _, hc, fun l b φ _ hl => ?_⟩
    · obtain ⟨d₁, z₁, ⟨ψ₁⟩⟩ := hd _ ((picardSquareFst X).obj b) ((picardSquareFst X).map φ)
        (DerivedGeometry.ClassicalPrestack.map_hom_eq_one (picardSquareFst X) φ _
          (IsIdempotentElem.map_eq_one_of_map_mul_eq_one
            ((picardSquare X).p.map φ).hom ((he.map t₁.toRingEquiv.toRingHom).idem _) hl))
      obtain ⟨d₂, z₂, ⟨ψ₂⟩⟩ := hd' _ ((picardSquareSnd X).obj b) ((picardSquareSnd X).map φ)
        (DerivedGeometry.ClassicalPrestack.map_hom_eq_one (picardSquareSnd X) φ _
          (IsIdempotentElem.map_eq_one_of_map_mul_eq_one
            ((picardSquare X).p.map φ).hom ((he'.map t₂.toRingEquiv.toRingHom).idem _)
            (by rw [mul_comm]; exact hl)))
      exact ⟨⟨(d₁, d₂)⟩, ⟨b, hasFibreDegree_of_hom ψ₁ z₁.fiber.property,
        hasFibreDegree_of_hom ψ₂ z₂.fiber.property⟩, ⟨𝟙 b⟩⟩

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
