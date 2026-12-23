import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Stabilisation
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex

/-!
# The stabilisation functor

If the objects of a preadditive category are sent to factorizations with exact gradings of one
offset, and its maps to maps of the cokernels in level `0` compatibly with sums, identities and
composites, then lifting gives an additive functor to `hmf_w`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace MatrixFactorization

section Functor

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]

/-- What sends a preadditive category to factorizations with exact gradings: objects, and for each
map of objects a map of the cokernels in level `0`, given on representatives, compatibly with
sums, identities and composites. -/
structure StabilisationData (n : ℕ) (w : MvPolynomial σ ℚ) (𝒞 : Type*) [Category 𝒞]
    [Preadditive 𝒞] where
  /-- The factorization of an object. -/
  obj : 𝒞 → MatrixFactorization n w
  hasFiniteCohomology : ∀ X, (obj X).HasFiniteCohomology
  /-- The grading of the factorization of an object. -/
  grading : ∀ X, LevelGrading (obj X)
  /-- The common parity of level `0`. -/
  offset : ZMod 2
  offset_eq : ∀ X, (grading X).offset = offset
  isExact : ∀ X, (grading X).IsExact
  /-- The map in level `0` of a map. -/
  bottom : ∀ {X Y}, (X ⟶ Y) → ((obj X).Carrier →ₗ[MvPolynomial σ ℚ] (obj Y).Carrier)
  bottom_isHomogeneous : ∀ {X Y} (f : X ⟶ Y), IsHomogeneousMap
    (M := (obj X).toGradedFreeModule) (N := (obj Y).toGradedFreeModule) (bottom f) 0 0
  bottom_mem : ∀ {X Y} (f : X ⟶ Y) i, (grading X).level i = 0 →
    bottom f ((obj X).basis i) ∈ (obj Y).levelPart (grading Y).level 0
  bottom_lower : ∀ {X Y} (f : X ⟶ Y) i, (grading X).level i = 1 →
    bottom f ((grading X).lower ((obj X).basis i)) ∈ LinearMap.range (grading Y).lower
  bottom_id : ∀ X i, (grading X).level i = 0 →
    bottom (𝟙 X) ((obj X).basis i) - (obj X).basis i ∈ LinearMap.range (grading X).lower
  bottom_comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) i, (grading X).level i = 0 →
    bottom (f ≫ g) ((obj X).basis i) - bottom g (bottom f ((obj X).basis i)) ∈
      LinearMap.range (grading Z).lower
  bottom_add : ∀ {X Y} (f g : X ⟶ Y) i, (grading X).level i = 0 →
    bottom (f + g) ((obj X).basis i) - (bottom f ((obj X).basis i) + bottom g ((obj X).basis i)) ∈
      LinearMap.range (grading Y).lower

variable (D : StabilisationData n w 𝒞)

namespace StabilisationData

/-- The grading offsets of two objects agree. -/
lemma offset_eq_offset (X Y : 𝒞) : (D.grading X).offset = (D.grading Y).offset :=
  (D.offset_eq X).trans (D.offset_eq Y).symm

/-- A chosen lift of a map. -/
def lift {X Y : 𝒞} (f : X ⟶ Y) : D.obj X ⟶ D.obj Y :=
  (LevelGrading.exists_hom (D.offset_eq_offset X Y) (D.isExact Y) (D.bottom f)
    (D.bottom_isHomogeneous f) (D.bottom_mem f) (D.bottom_lower f)).choose

lemma lift_spec {X Y : 𝒞} (f : X ⟶ Y) :
    RaisesBy (D.grading X).level (D.grading Y).level (D.lift f).1 0 ∧
      ∀ i, (D.grading X).level i = 0 →
        levelComponent (D.grading X).level (D.grading Y).level (D.lift f).1 0
          ((D.obj X).basis i) = D.bottom f ((D.obj X).basis i) :=
  (LevelGrading.exists_hom (D.offset_eq_offset X Y) (D.isExact Y) (D.bottom f)
    (D.bottom_isHomogeneous f) (D.bottom_mem f) (D.bottom_lower f)).choose_spec

/-- A map of factorizations with the map of a morphism in level `0` is homotopic to its lift. -/
lemma isNullHomotopic_sub_lift {X Y : 𝒞} (f : X ⟶ Y) (φ : D.obj X ⟶ D.obj Y)
    (hr : RaisesBy (D.grading X).level (D.grading Y).level φ.1 0)
    (h0 : ∀ i, (D.grading X).level i = 0 →
      levelComponent (D.grading X).level (D.grading Y).level φ.1 0 ((D.obj X).basis i) -
        D.bottom f ((D.obj X).basis i) ∈ LinearMap.range (D.grading Y).lower) :
    IsNullHomotopic (φ - D.lift f) := by
  refine LevelGrading.isNullHomotopic_of_bottom (D.isExact Y) _ (hr.sub (D.lift_spec f).1)
    fun i hi => ?_
  show levelComponent _ _ (φ.1 - (D.lift f).1) 0 _ ∈ _
  rw [levelComponent_sub, LinearMap.sub_apply, (D.lift_spec f).2 i hi]
  exact h0 i hi

/-- The stabilisation functor. -/
def functor : 𝒞 ⥤ HMF n w where
  obj X := ⟨⟨D.obj X⟩, D.hasFiniteCohomology X⟩
  map f := ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map (D.lift f))
  map_id X := by
    apply ObjectProperty.hom_ext
    refine Eq.trans ?_ ((CategoryTheory.Quotient.functor _).map_id _)
    symm
    apply CategoryTheory.Quotient.sound
    refine D.isNullHomotopic_sub_lift (𝟙 X) (𝟙 _) raisesBy_id fun i hi => ?_
    show levelComponent _ _ LinearMap.id 0 _ - _ ∈ _
    rw [levelComponent_id, LinearMap.id_apply, ← neg_sub]
    exact Submodule.neg_mem _ (D.bottom_id X i hi)
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    refine Eq.trans ?_ ((CategoryTheory.Quotient.functor _).map_comp _ _)
    symm
    apply CategoryTheory.Quotient.sound
    refine D.isNullHomotopic_sub_lift (f ≫ g) (D.lift f ≫ D.lift g)
      (((D.lift_spec g).1.comp (D.lift_spec f).1).mono (t := 0) (by simp)) fun i hi => ?_
    show levelComponent _ _ ((D.lift g).1 ∘ₗ (D.lift f).1) 0 _ - _ ∈ _
    rw [levelComponent_comp' (D.lift_spec g).1 (D.lift_spec f).1 (add_zero _),
      LinearMap.comp_apply, (D.lift_spec f).2 i hi,
      apply_eq_of_mem_levelPart (D.lift_spec g).2 (D.bottom_mem f i hi), ← neg_sub]
    exact Submodule.neg_mem _ (D.bottom_comp f g i hi)

instance : D.functor.Additive where
  map_add {X Y f g} := by
    apply ObjectProperty.hom_ext
    refine Eq.trans (b := (CategoryTheory.Quotient.functor (homotopic n w)).map
        (D.lift f + D.lift g)) ?_ rfl
    symm
    apply CategoryTheory.Quotient.sound
    refine D.isNullHomotopic_sub_lift (f + g) (D.lift f + D.lift g)
      ((D.lift_spec f).1.add (D.lift_spec g).1) fun i hi => ?_
    show levelComponent _ _ ((D.lift f).1 + (D.lift g).1) 0 _ - _ ∈ _
    rw [levelComponent_add, LinearMap.add_apply, (D.lift_spec f).2 i hi, (D.lift_spec g).2 i hi,
      ← neg_sub]
    exact Submodule.neg_mem _ (D.bottom_add f g i hi)

/-- The functor sends a morphism to the class of any map of factorizations that has its map in
level `0`. -/
lemma functor_map_eq {X Y : 𝒞} (f : X ⟶ Y) (φ : D.obj X ⟶ D.obj Y)
    (hr : RaisesBy (D.grading X).level (D.grading Y).level φ.1 0)
    (h0 : ∀ i, (D.grading X).level i = 0 →
      levelComponent (D.grading X).level (D.grading Y).level φ.1 0 ((D.obj X).basis i) -
        D.bottom f ((D.obj X).basis i) ∈ LinearMap.range (D.grading Y).lower) :
    D.functor.map f =
      ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map φ) := by
  apply ObjectProperty.hom_ext
  exact (CategoryTheory.Quotient.sound _ (D.isNullHomotopic_sub_lift f φ hr h0)).symm

end StabilisationData

end Functor

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
