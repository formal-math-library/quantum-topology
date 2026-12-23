/-
The tube category, completed under finite sums and idempotents, is the Drinfeld centre.
-/
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.TubeCenter
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The completion of the tube category is the Drinfeld centre

Here `k` is a field of characteristic zero that is algebraically closed and `C` a fusion
category over `k` with a spherical structure. The functor `TensorCat.CutNetCat.toCenter` from
the tube category of `C` to the Drinfeld centre of `C` is additive, full and faithful, and
every object of the centre is a retract of an object in its image. Hence it extends to an
equivalence from the completion of the tube category under finite direct sums and idempotents.

* `TensorCat.matExtension`: the extension of an additive functor to the completion under finite
  direct sums, for a target whose morphisms may live in another universe than those of the
  source; it is full and faithful when the functor is.
* `TensorCat.TubeCat.exists_fullyFaithful_toCenter`: a fully faithful additive functor from the
  tube category to the Drinfeld centre of which every object of the centre is a retract.
* `TensorCat.TubeCat.exists_karoubi_mat_equivalence`: the completion of the tube category under
  finite direct sums and idempotents is equivalent to the Drinfeld centre, and the equivalence
  gives a bijection between the isomorphism classes of simple objects (Kirillov, *String-net
  model of Turaev–Viro invariants*, Theorem 6.4).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section MatExtension

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The extension of an additive functor to the completion under finite direct sums: a finite
family of objects goes to the direct sum of its images and a matrix of morphisms to the
morphism of direct sums with the images as entries. This is Mathlib's `Mat_.lift` for a target
whose objects and morphisms may live in other universes than those of the source. -/
noncomputable def matExtension (F : A ⥤ E) [F.Additive] : Mat_ A ⥤ E where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    ext i j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  map_comp f g := by
    ext i j
    simp [biproduct.lift_desc, Mat_.comp_apply, Functor.map_sum]

/-- For a target whose morphisms live in the universe of those of the source, `matExtension` is
`TensorCat.matLift`. -/
theorem matExtension_eq_matLift {E' : Type u₂} [Category.{v₁} E'] [Preadditive E']
    [HasFiniteBiproducts E'] (F : A ⥤ E') [F.Additive] : matExtension F = matLift F :=
  rfl

/-- The extension of a faithful additive functor to the completion under finite direct sums is
faithful. -/
instance matExtension_faithful (F : A ⥤ E) [F.Additive] [F.Faithful] :
    (matExtension F).Faithful where
  map_injective {M N f g} h := by
    ext i j
    apply F.map_injective
    have h1 : biproduct.matrix (fun i j => F.map (f i j)) =
        biproduct.matrix fun i j => F.map (g i j) := h
    have h2 := congrArg (fun φ => biproduct.ι _ i ≫ φ ≫ biproduct.π _ j) h1
    simpa using h2

/-- The extension of a full additive functor to the completion under finite direct sums is
full. -/
instance matExtension_full (F : A ⥤ E) [F.Additive] [F.Full] : (matExtension F).Full where
  map_surjective {M N} φ := by
    let ψ : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) := φ
    refine ⟨fun i j => F.preimage (biproduct.components ψ i j), ?_⟩
    change biproduct.matrix (fun i j => F.map (F.preimage (biproduct.components ψ i j))) = ψ
    simp

/-- An object that is a retract of a value of an additive functor is a retract of a value of
its extension to the completion under finite direct sums. -/
theorem exists_retract_matExtension (F : A ⥤ E) [F.Additive]
    (hF : ∀ Y : E, ∃ (X : A) (i : Y ⟶ F.obj X) (π : F.obj X ⟶ Y), i ≫ π = 𝟙 Y) (Y : E) :
    ∃ (M : Mat_ A) (i : Y ⟶ (matExtension F).obj M) (π : (matExtension F).obj M ⟶ Y),
      i ≫ π = 𝟙 Y := by
  obtain ⟨X, i, π, hiπ⟩ := hF Y
  have key : (i ≫ biproduct.ι (fun _ : PUnit => F.obj X) PUnit.unit) ≫
      biproduct.π (fun _ : PUnit => F.obj X) PUnit.unit ≫ π = 𝟙 Y := by
    rw [Category.assoc, biproduct.ι_π_self_assoc, hiπ]
  exact ⟨(Mat_.embedding A).obj X, _, _, key⟩

end MatExtension

section Tube

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- When `k` has characteristic zero and is algebraically closed and the fusion category `C`
over `k` is spherical, there is an additive, full and faithful functor from the tube category of
`C` to the Drinfeld centre of `C` such that every object of the centre is a retract of an object
in its image: the induction of the tensor product of the colours of a family of points. -/
theorem TubeCat.exists_fullyFaithful_toCenter :
    ∃ G : TubeCat k C ⥤ DrinfeldCenter C, G.Additive ∧ G.Full ∧ G.Faithful ∧
      ∀ Y : DrinfeldCenter C, ∃ (L : TubeCat k C) (i : Y ⟶ G.obj L) (π : G.obj L ⟶ Y),
        i ≫ π = 𝟙 Y := by
  have hC : IsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k hC
  exact ⟨CutNetCat.toCenter k h, CutNetCat.toCenter_additive k h, CutNetCat.toCenter_full k h,
    CutNetCat.toCenter_faithful k h, CutNetCat.exists_retract_toCenter k h
      fun φ => DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero k φ⟩

/-- **The completion of the tube category is the Drinfeld centre** (Kirillov, Theorem 6.4).
When `k` has characteristic zero and is algebraically closed and the fusion category `C` over
`k` is spherical, the tube category of `C`, completed under finite direct sums and idempotents,
is equivalent to the Drinfeld centre of `C`, and the equivalence gives a bijection between the
isomorphism classes of simple objects of the two categories. -/
theorem TubeCat.exists_karoubi_mat_equivalence :
    ∃ e : Idempotents.Karoubi (Mat_ (TubeCat k C)) ≌ DrinfeldCenter C,
      ∃ b : SimpleClass (Idempotents.Karoubi (Mat_ (TubeCat k C))) ≃
          SimpleClass (DrinfeldCenter C),
        ∀ a, Nonempty (e.functor.obj a.out ≅ (b a).out) := by
  obtain ⟨G, hadd, hfull, hfaith, hG⟩ := TubeCat.exists_fullyFaithful_toCenter k C
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have hequiv : ((Idempotents.functorExtension (Mat_ (TubeCat k C)) (DrinfeldCenter C)).obj
      (matExtension G)).IsEquivalence :=
    Idempotents.functorExtension_obj_isEquivalence (matExtension G)
      (exists_retract_matExtension G hG)
  let e : Idempotents.Karoubi (Mat_ (TubeCat k C)) ≌ DrinfeldCenter C :=
    ((Idempotents.functorExtension (Mat_ (TubeCat k C)) (DrinfeldCenter C)).obj
      (matExtension G)).asEquivalence
  refine ⟨e, SimpleClass.equivOfEquivalence e, fun a => ?_⟩
  obtain ⟨f⟩ := SimpleClass.nonempty_out_map_iso e.functor a
  exact ⟨f.symm⟩

end Tube

end TensorCat
