import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors out of categories generated under direct summands

This file is stated over Mathlib alone.

* `TensorCat.splitLift`: an additive functor to a category with split idempotents extends to the
  idempotent completion of its source; the extension is additive, linear when the functor is, full
  and faithful when the functor is, and essentially surjective when every object of the target is
  a direct summand of a value of the functor.
* `TensorCat.exists_retract_biproduct_of_sum`: a finite family of morphisms whose composites add up
  to an identity makes an object a direct summand of a finite direct sum.
* `TensorCat.bijective_whiskerLeft_of_retract`: if every object is a direct summand of a finite
  direct sum of values of a functor `T`, natural transformations of additive functors are the
  transformations between their composites with `T` that are natural for all morphisms between
  values of `T`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

universe w v v' u₁ u₂ u₃

section SplitLift

variable {A : Type u₁} [Category.{v} A] {E : Type u₂} [Category.{v'} E] [IsIdempotentComplete E]
  (F : A ⥤ E)

/-- The image of the idempotent `F p` of an object of the idempotent completion. -/
noncomputable def splitObj (P : Karoubi A) : E :=
  (IsIdempotentComplete.idempotents_split (F.obj P.X) (F.map P.p)
    (by rw [← F.map_comp, P.idem])).choose

/-- The inclusion of the image of `F p`. -/
noncomputable def splitInto (P : Karoubi A) : splitObj F P ⟶ F.obj P.X :=
  (IsIdempotentComplete.idempotents_split (F.obj P.X) (F.map P.p)
    (by rw [← F.map_comp, P.idem])).choose_spec.choose

/-- The projection onto the image of `F p`. -/
noncomputable def splitOnto (P : Karoubi A) : F.obj P.X ⟶ splitObj F P :=
  (IsIdempotentComplete.idempotents_split (F.obj P.X) (F.map P.p)
    (by rw [← F.map_comp, P.idem])).choose_spec.choose_spec.choose

/-- The inclusion is a section of the projection. -/
@[reassoc]
theorem splitInto_splitOnto (P : Karoubi A) : splitInto F P ≫ splitOnto F P = 𝟙 _ :=
  (IsIdempotentComplete.idempotents_split (F.obj P.X) (F.map P.p)
    (by rw [← F.map_comp, P.idem])).choose_spec.choose_spec.choose_spec.1

/-- The projection followed by the inclusion is the idempotent `F p`. -/
@[reassoc]
theorem splitOnto_splitInto (P : Karoubi A) : splitOnto F P ≫ splitInto F P = F.map P.p :=
  (IsIdempotentComplete.idempotents_split (F.obj P.X) (F.map P.p)
    (by rw [← F.map_comp, P.idem])).choose_spec.choose_spec.choose_spec.2

/-- The extension of a functor to the idempotent completion of its source, for a target with
split idempotents. -/
noncomputable def splitLift : Karoubi A ⥤ E where
  obj := splitObj F
  map {P Q} f := splitInto F P ≫ F.map f.f ≫ splitOnto F Q
  map_id P := by
    rw [Karoubi.id_f, ← splitOnto_splitInto F P, Category.assoc, splitInto_splitOnto,
      Category.comp_id, splitInto_splitOnto]
  map_comp {P Q R} f g := by
    simp only [Category.assoc, splitOnto_splitInto_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Karoubi.comp_p, Karoubi.comp_f]

/-- The extension to the idempotent completion restricts to the functor. -/
noncomputable def toKaroubiSplitLiftIso : toKaroubi A ⋙ splitLift F ≅ F :=
  NatIso.ofComponents
    (fun X =>
      { hom := splitInto F ((toKaroubi A).obj X)
        inv := splitOnto F ((toKaroubi A).obj X)
        hom_inv_id := splitInto_splitOnto F _
        inv_hom_id := (splitOnto_splitInto F _).trans (F.map_id X) })
    fun {X Y} f => by
      have h : splitOnto F ((toKaroubi A).obj Y) ≫ splitInto F ((toKaroubi A).obj Y) =
          𝟙 (F.obj Y) := (splitOnto_splitInto F _).trans (F.map_id Y)
      refine (Category.assoc _ _ _).trans (congrArg (fun t => splitInto F _ ≫ t) ?_)
      exact (Category.assoc _ _ _).trans ((F.map f ≫= h).trans (Category.comp_id _))

instance splitLift_faithful [F.Faithful] : (splitLift F).Faithful where
  map_injective {P Q f g} h := by
    have h1 : splitOnto F P ≫ (splitInto F P ≫ F.map f.f ≫ splitOnto F Q) ≫ splitInto F Q =
        splitOnto F P ≫ (splitInto F P ≫ F.map g.f ≫ splitOnto F Q) ≫ splitInto F Q :=
      congrArg (fun t => splitOnto F P ≫ t ≫ splitInto F Q) h
    simp only [Category.assoc, splitOnto_splitInto_assoc, splitOnto_splitInto, ← F.map_comp] at h1
    exact Karoubi.hom_ext _ _ (by simpa using F.map_injective h1)

instance splitLift_full [F.Full] : (splitLift F).Full where
  map_surjective {P Q} φ := by
    obtain ⟨f, hf⟩ := F.map_surjective (splitOnto F P ≫ φ ≫ splitInto F Q)
    refine ⟨⟨P.p ≫ f ≫ Q.p, by simp⟩, ?_⟩
    change splitInto F P ≫ F.map (P.p ≫ f ≫ Q.p) ≫ splitOnto F Q = φ
    simp only [F.map_comp, hf, ← splitOnto_splitInto, Category.assoc, splitInto_splitOnto_assoc,
      splitInto_splitOnto, Category.comp_id]
    exact (Category.assoc _ _ _).trans
      ((φ ≫= splitInto_splitOnto F Q).trans (Category.comp_id φ))

/-- The extension to the idempotent completion is essentially surjective when every object of
the target is a direct summand of a value of the functor. -/
theorem splitLift_essSurj [F.Full] [F.Faithful]
    (h : ∀ Z : E, ∃ (X : A) (i : Z ⟶ F.obj X) (r : F.obj X ⟶ Z), i ≫ r = 𝟙 Z) :
    (splitLift F).EssSurj where
  mem_essImage Z := by
    obtain ⟨X, i, r, hir⟩ := h Z
    let P : Karoubi A := ⟨X, F.preimage (r ≫ i), F.map_injective (by simp [reassoc_of% hir])⟩
    have hP : F.map P.p = r ≫ i := F.map_preimage _
    exact ⟨P, ⟨{ hom := splitInto F P ≫ r
                 inv := i ≫ splitOnto F P
                 hom_inv_id := by
                   change (splitInto F P ≫ r) ≫ i ≫ splitOnto F P = 𝟙 (splitObj F P)
                   rw [Category.assoc, reassoc_of% (hP.symm.trans (splitOnto_splitInto F P).symm),
                     splitInto_splitOnto, Category.comp_id, splitInto_splitOnto]
                 inv_hom_id := by
                   change (i ≫ splitOnto F P) ≫ splitInto F P ≫ r = 𝟙 Z
                   rw [Category.assoc, splitOnto_splitInto_assoc, hP, Category.assoc, hir,
                     Category.comp_id, hir] }⟩⟩

variable [Preadditive A] [Preadditive E]

instance splitLift_additive [F.Additive] : (splitLift F).Additive where
  map_add {P Q f g} := by
    change splitInto F P ≫ F.map (f + g).f ≫ splitOnto F Q = _
    rw [Idempotents.add_def]
    simp only [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

end SplitLift

section Summands

variable {E : Type u₂} [Category.{v'} E] [Preadditive E] [HasFiniteBiproducts E]

/-- A finite family of morphisms out of and into an object whose composites add up to the identity
makes the object a direct summand of the direct sum of the family. -/
theorem exists_retract_biproduct_of_sum {n : ℕ} {Z : E} {G : Fin n → E} (into : ∀ i, Z ⟶ G i)
    (back : ∀ i, G i ⟶ Z) (h : ∑ i, into i ≫ back i = 𝟙 Z) :
    ∃ (i : Z ⟶ ⨁ G) (r : ⨁ G ⟶ Z), i ≫ r = 𝟙 Z :=
  ⟨biproduct.lift into, biproduct.desc back, by rw [biproduct.lift_desc, h]⟩

/-- An object that is a direct summand of a finite direct sum has a finite family of morphisms out
of and into it whose composites add up to the identity. -/
theorem exists_sum_of_retract_biproduct {n : ℕ} {Z : E} {G : Fin n → E} (i : Z ⟶ ⨁ G)
    (r : ⨁ G ⟶ Z) (h : i ≫ r = 𝟙 Z) :
    ∃ (into : ∀ j, Z ⟶ G j) (back : ∀ j, G j ⟶ Z), ∑ j, into j ≫ back j = 𝟙 Z := by
  refine ⟨fun j => i ≫ biproduct.π G j, fun j => biproduct.ι G j ≫ r, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [Finset.sum_congr rfl fun j _ => (Category.assoc (biproduct.π G j) (biproduct.ι G j) r).symm,
    ← Preadditive.sum_comp, biproduct.total, Category.id_comp, h]

end Summands

section Transformations

variable {P : Type u₁} [Category.{v} P] {E : Type u₂} [Category.{v} E] [Preadditive E]
  {A : Type u₃} [Category.{v'} A] [Preadditive A]

/-- If every object of `E` is a direct summand of a finite direct sum of values of `T`, and every
transformation between `T ⋙ F` and `T ⋙ F'` is natural for all morphisms between values of `T`,
then restriction along `T` is a bijection on natural transformations from `F` to `F'`. -/
theorem bijective_whiskerLeft_of_retract (T : P ⥤ E) (F F' : E ⥤ A) [F.Additive] [F'.Additive]
    (hdec : ∀ Z : E, ∃ (n : ℕ) (x : Fin n → P) (p : ∀ i, Z ⟶ T.obj (x i))
      (s : ∀ i, T.obj (x i) ⟶ Z), ∑ i, p i ≫ s i = 𝟙 Z)
    (nat : ∀ (τ : T ⋙ F ⟶ T ⋙ F') {a b : P} (φ : T.obj a ⟶ T.obj b),
      F.map φ ≫ τ.app b = τ.app a ≫ F'.map φ) :
    Function.Bijective fun α : F ⟶ F' => Functor.whiskerLeft T α := by
  choose n x p s hps using hdec
  have hF : ∀ (G : E ⥤ A) [G.Additive] (Z : E),
      ∑ i, G.map (p Z i) ≫ G.map (s Z i) = 𝟙 (G.obj Z) := fun G _ Z => by
    simp only [← G.map_comp, ← G.map_sum, hps, G.map_id]
  constructor
  · intro α α' hα
    have happ : ∀ q : P, α.app (T.obj q) = α'.app (T.obj q) := fun q =>
      congrArg (fun τ : T ⋙ F ⟶ T ⋙ F' => τ.app q) hα
    ext Z
    have key : ∀ β : F ⟶ F', β.app Z =
        ∑ i, F.map (p Z i) ≫ β.app (T.obj (x Z i)) ≫ F'.map (s Z i) := fun β => by
      rw [← Category.id_comp (β.app Z), ← hF F Z, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, β.naturality]
    rw [key α, key α']
    exact Finset.sum_congr rfl fun i _ => by rw [happ]
  · intro τ
    refine ⟨{ app := fun Z => ∑ i, F.map (p Z i) ≫ τ.app (x Z i) ≫ F'.map (s Z i)
              naturality := fun Z Z' φ => ?_ }, ?_⟩
    · have hL : ∀ j, F.map φ ≫ F.map (p Z' j) =
          ∑ i, F.map (p Z i) ≫ F.map (s Z i ≫ φ ≫ p Z' j) := fun j => by
        rw [← Category.id_comp (F.map φ), ← hF F Z, Preadditive.sum_comp, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by simp only [Functor.map_comp, Category.assoc]
      have hR : ∀ i, F'.map (s Z i) ≫ F'.map φ =
          ∑ j, F'.map (s Z i ≫ φ ≫ p Z' j) ≫ F'.map (s Z' j) := fun i => by
        rw [← Category.comp_id (F'.map φ), ← hF F' Z', Preadditive.comp_sum,
          Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Functor.map_comp, Category.assoc]
      calc F.map φ ≫ ∑ j, F.map (p Z' j) ≫ τ.app (x Z' j) ≫ F'.map (s Z' j)
          = ∑ j, ∑ i, F.map (p Z i) ≫ τ.app (x Z i) ≫ F'.map (s Z i ≫ φ ≫ p Z' j) ≫
              F'.map (s Z' j) := by
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Category.assoc, hL, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, ← Category.assoc (F.map (s Z i ≫ φ ≫ p Z' j)), nat τ,
              Category.assoc]
        _ = ∑ i, ∑ j, F.map (p Z i) ≫ τ.app (x Z i) ≫ F'.map (s Z i ≫ φ ≫ p Z' j) ≫
              F'.map (s Z' j) := Finset.sum_comm
        _ = (∑ i, F.map (p Z i) ≫ τ.app (x Z i) ≫ F'.map (s Z i)) ≫ F'.map φ := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, Category.assoc, hR, Preadditive.comp_sum, Preadditive.comp_sum]
    · ext q
      change ∑ i, F.map (p (T.obj q) i) ≫ τ.app (x (T.obj q) i) ≫ F'.map (s (T.obj q) i) = τ.app q
      have h2 : ∀ i, F.map (p (T.obj q) i) ≫ τ.app (x (T.obj q) i) ≫ F'.map (s (T.obj q) i) =
          (F.map (p (T.obj q) i) ≫ F.map (s (T.obj q) i)) ≫ τ.app q := fun i => by
        rw [Category.assoc, nat τ]
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.sum_comp, hF F, Category.id_comp]

end Transformations

end TensorCat
