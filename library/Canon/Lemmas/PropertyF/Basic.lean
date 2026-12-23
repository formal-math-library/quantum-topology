import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Canon.PropertyF.Basic
import Canon.TensorCat.Basic
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.FSymbol.Fibonacci
import Canon.Lemmas.FSymbol.Realization
import Canon.Lemmas.PointedCenter.BraidImage
import Canon.Lemmas.PointedCenter.OfPointed
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Lemmas on finite braid group images and property F

* Finite braid group images is a condition on at least two strands, and says that the braid
  group actions factor through finite groups; it passes along braided functors and holds in
  symmetric categories; it implies property F.
* It is a property of objects: it passes to full monoidal subcategories, holds as soon as every
  object lies in a full monoidal subcategory that has it, and can be checked on a class of
  objects of which every object is a retract.
* In a braided fusion category an automorphism of a tensor power is determined
  by its composites with the inclusions of the simple summands, so property F gives back finite
  braid group images and the two properties agree. The same holds with the projections to the
  simple summands, so property F may as well be read on the morphism spaces out of the tensor
  powers.
* Graded lines with braiding a bicharacter `χ` have finite braid group images exactly when
  every `χ(a, a)` has finite order; over a field every line is simple, so they are not a fusion
  category and do not have property F.
* The Drinfeld centre of a pointed fusion category over an algebraically closed field has
  finite braid group images; a braided category maps to its centre by a faithful braided
  functor, so a pointed braided fusion category has finite braid group images as well.
* A braided linear category over a field of characteristic zero that contains Fibonacci anyons
  (an object `τ` with `τ ⊗ τ = 1 ⊕ τ` and the Fibonacci F-matrix) has neither property, whatever
  its braiding: the hexagon axiom ties the two eigenvalues of the braiding of `τ ⊗ τ` to the
  golden ratio, and the braid group on three strands has infinite image on `Hom(τ, τ^{⊗3})`.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory

universe w v v₁ v₂ u u₁ u₂

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- Finite braid group images is a condition on at least two strands only. -/
theorem hasFiniteBraidGroupImages_iff_two_le :
    HasFiniteBraidGroupImages C ↔
      ∀ (X : C) (n : ℕ), 2 ≤ n → (Set.range (BraidRep.rep X n)).Finite := by
  constructor
  · intro h X n _
    exact h X n
  · intro h X n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [BraidRep.range_rep_of_le_one X (by omega)]
      exact Set.finite_singleton 1
    · exact h X n hn

/-- Finite braid group images says that for all `n ≥ 2` the action of the braid group `B_n` on
every tensor power `X^{⊗n}` factors through a finite group. -/
theorem hasFiniteBraidGroupImages_iff_exists_factor :
    HasFiniteBraidGroupImages C ↔
      ∀ (X : C) (n : ℕ), 2 ≤ n → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (p : Braid.BraidGroup n →* G) (q : G →* Aut (BraidRep.tensorPow X n)),
        BraidRep.rep X n = q.comp p := by
  rw [hasFiniteBraidGroupImages_iff_two_le]
  exact forall_congr' fun X => forall_congr' fun n => imp_congr_right fun _ =>
    MonoidHom.finite_range_iff_exists_factor (BraidRep.rep X n)

/-- A category has finite braid group images as soon as it has a faithful braided functor to a
category with finite braid group images. -/
theorem HasFiniteBraidGroupImages.of_faithful (F : C ⥤ D) [F.Braided] [F.Faithful]
    (h : HasFiniteBraidGroupImages D) : HasFiniteBraidGroupImages C :=
  fun X n => BraidRep.finite_range_rep_of_map F X n (h (F.obj X) n)

/-- Finite braid group images pass along an essentially surjective braided functor. -/
theorem HasFiniteBraidGroupImages.of_essSurj (F : C ⥤ D) [F.Braided] [F.EssSurj]
    (h : HasFiniteBraidGroupImages C) : HasFiniteBraidGroupImages D :=
  fun Y n => BraidRep.finite_range_rep_of_iso (F.objObjPreimageIso Y) n
    (BraidRep.finite_range_rep_map F (F.objPreimage Y) n (h _ n))

/-- Finite braid group images is invariant under braided equivalences. -/
theorem hasFiniteBraidGroupImages_iff_of_equivalence (F : C ⥤ D) [F.Braided]
    [F.IsEquivalence] : HasFiniteBraidGroupImages C ↔ HasFiniteBraidGroupImages D :=
  ⟨fun h => h.of_essSurj F, fun h => h.of_faithful F⟩

/-- A symmetric monoidal category has finite braid group images: the braid groups act through
the symmetric groups. -/
theorem hasFiniteBraidGroupImages_of_symmetric (S : Type u₁) [Category.{v₁} S]
    [MonoidalCategory S] [SymmetricCategory S] : HasFiniteBraidGroupImages S :=
  fun X n => BraidRep.finite_range_rep_of_symmetric X n

/-- Finite braid group images pass to full monoidal subcategories. -/
theorem HasFiniteBraidGroupImages.fullSubcategory (h : HasFiniteBraidGroupImages C)
    (P : ObjectProperty C) [P.IsMonoidal] : HasFiniteBraidGroupImages P.FullSubcategory :=
  h.of_faithful P.ι

/-- Finite braid group images is a property of objects: a category has it exactly when every
object lies in a full monoidal subcategory that has it. -/
theorem hasFiniteBraidGroupImages_iff_forall_fullSubcategory :
    HasFiniteBraidGroupImages C ↔
      ∀ X : C, ∃ (P : ObjectProperty C) (_ : P.IsMonoidal), P X ∧
        HasFiniteBraidGroupImages P.FullSubcategory := by
  constructor
  · intro h X
    have hP : (⊤ : ObjectProperty C).IsMonoidal :=
      { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial }
    exact ⟨⊤, hP, trivial, h.fullSubcategory ⊤⟩
  · intro h X n
    obtain ⟨P, _, hX, hP⟩ := h X
    exact BraidRep.finite_range_rep_map P.ι ⟨X, hX⟩ n (hP ⟨X, hX⟩ n)

/-- Finite braid group images can be checked on a class of objects of which every object is a
retract: the braid group image on a tensor power of a retract of `X` is a quotient of the image
on the tensor power of `X`. -/
theorem hasFiniteBraidGroupImages_of_retract
    (h : ∀ Y : C, ∃ (X : C) (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧
      ∀ n, (Set.range (BraidRep.rep X n)).Finite) : HasFiniteBraidGroupImages C := by
  intro Y n
  obtain ⟨X, i, p, hip, hX⟩ := h Y
  exact BraidRep.finite_range_rep_of_retract i p hip n (hX n)

end Braided

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property F says that the representations of the braid groups on the morphism spaces from
the simple objects to the tensor powers factor through finite groups. -/
theorem hasPropertyF_iff_exists_factor :
    HasPropertyF k C ↔ TensorCat.IsFusion k C ∧
      ∀ (X : C) (m : ℕ) (a : C), Simple a → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (p : Braid.BraidGroup m →* G) (q : G →* Module.End k (a ⟶ BraidRep.tensorPow X m)),
        BraidRep.homRep k a X m = q.comp p :=
  and_congr Iff.rfl <| forall_congr' fun X => forall_congr' fun m => forall_congr' fun a =>
    imp_congr_right fun _ => MonoidHom.finite_range_iff_exists_factor (BraidRep.homRep k a X m)

/-- In a braided fusion category, finite braid group images imply property F. -/
theorem HasFiniteBraidGroupImages.hasPropertyF [hC : TensorCat.IsFusion k C]
    (h : HasFiniteBraidGroupImages C) : HasPropertyF k C :=
  ⟨hC, fun X m a _ => BraidRep.finite_range_homRep k a X m (h X m)⟩

end Linear

end PropertyF

namespace PropertyF

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- If `X^{⊗n}` is a direct sum of objects `S j` and the braid group has finite image on each
morphism space `Hom(S j, X^{⊗n})`, then it has finite image in the automorphisms of `X^{⊗n}`. -/
theorem finite_range_rep_of_bicone (X : C) (n : ℕ) {r : ℕ} {S : Fin r → C} (b : Bicone S)
    (hb : b.IsBilimit) (e : BraidRep.tensorPow X n ≅ b.pt)
    (h : ∀ j, (Set.range (BraidRep.homRep k (S j) X n)).Finite) :
    (Set.range (BraidRep.rep X n)).Finite := by
  let Φ : Aut (BraidRep.tensorPow X n) → (∀ j, S j ⟶ BraidRep.tensorPow X n) :=
    fun g j => (b.ι j ≫ e.inv) ≫ g.hom
  have htotal : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = 𝟙 (BraidRep.tensorPow X n) := by
    have h1 : ∀ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv :=
      fun j => by simp only [Category.assoc]
    simp only [h1]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      Iso.hom_inv_id]
  have hΦ : Function.Injective Φ := by
    intro g g' hgg'
    apply Iso.ext
    have h2 : ∀ j, (b.ι j ≫ e.inv) ≫ g.hom = (b.ι j ≫ e.inv) ≫ g'.hom :=
      fun j => congrFun hgg' j
    calc g.hom = (∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv)) ≫ g.hom := by
          rw [htotal, Category.id_comp]
      _ = ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) ≫ g.hom := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
      _ = ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) ≫ g'.hom := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [h2 j]
      _ = (∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv)) ≫ g'.hom := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
      _ = g'.hom := by rw [htotal, Category.id_comp]
  have hfin : (Set.pi Set.univ fun j =>
      (fun ρ : Module.End k (S j ⟶ BraidRep.tensorPow X n) => ρ (b.ι j ≫ e.inv)) ''
        Set.range (BraidRep.homRep k (S j) X n)).Finite :=
    Set.Finite.pi fun j => (h j).image _
  refine Set.Finite.of_finite_image (hfin.subset ?_) hΦ.injOn
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ j _
  exact ⟨BraidRep.homRep k (S j) X n c, ⟨c, rfl⟩, rfl⟩

/-- If `X^{⊗n}` is a direct sum of objects `S j` and the braid group acts through finitely many
maps on each morphism space `Hom(X^{⊗n}, S j)`, by composition before the morphism, then it has
finite image in the automorphisms of `X^{⊗n}`. -/
theorem finite_range_rep_of_bicone_leftComp (X : C) (n : ℕ) {r : ℕ} {S : Fin r → C}
    (b : Bicone S) (hb : b.IsBilimit) (e : BraidRep.tensorPow X n ≅ b.pt)
    (h : ∀ j, (Set.range fun c : Braid.BraidGroup n =>
      Linear.leftComp k (S j) (BraidRep.rep X n c).hom).Finite) :
    (Set.range (BraidRep.rep X n)).Finite := by
  let Φ : Aut (BraidRep.tensorPow X n) → (∀ j, BraidRep.tensorPow X n ⟶ S j) :=
    fun g j => g.hom ≫ (e.hom ≫ b.π j)
  have htotal : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = 𝟙 (BraidRep.tensorPow X n) := by
    have h1 : ∀ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv :=
      fun j => by simp only [Category.assoc]
    simp only [h1]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      Iso.hom_inv_id]
  have hΦ : Function.Injective Φ := by
    intro g g' hgg'
    apply Iso.ext
    have h2 : ∀ j, g.hom ≫ (e.hom ≫ b.π j) = g'.hom ≫ (e.hom ≫ b.π j) :=
      fun j => congrFun hgg' j
    calc g.hom = g.hom ≫ ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) := by
          rw [htotal, Category.comp_id]
      _ = ∑ j, (g.hom ≫ (e.hom ≫ b.π j)) ≫ (b.ι j ≫ e.inv) := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = ∑ j, (g'.hom ≫ (e.hom ≫ b.π j)) ≫ (b.ι j ≫ e.inv) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [h2 j]
      _ = g'.hom ≫ ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = g'.hom := by rw [htotal, Category.comp_id]
  have hfin : (Set.pi Set.univ fun j =>
      (fun ρ : (BraidRep.tensorPow X n ⟶ S j) →ₗ[k] (BraidRep.tensorPow X n ⟶ S j) =>
          ρ (e.hom ≫ b.π j)) ''
        Set.range fun c : Braid.BraidGroup n =>
          Linear.leftComp k (S j) (BraidRep.rep X n c).hom).Finite :=
    Set.Finite.pi fun j => (h j).image _
  refine Set.Finite.of_finite_image (hfin.subset ?_) hΦ.injOn
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ j _
  exact ⟨Linear.leftComp k (S j) (BraidRep.rep X n c).hom, ⟨c, rfl⟩, rfl⟩

end PropertyF

namespace PropertyF

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property F gives back finite braid group images, every object of a fusion category being a
direct sum of finitely many simple objects. -/
theorem HasPropertyF.hasFiniteBraidGroupImages (h : HasPropertyF k C) :
    HasFiniteBraidGroupImages C := by
  obtain ⟨hC, h⟩ := h
  intro X n
  obtain ⟨r, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple k (BraidRep.tensorPow X n)
  exact finite_range_rep_of_bicone k X n b hb e (fun j => h X n (S j) (hS j))

/-- In a braided fusion category property F and finite braid group images are the same
property. -/
theorem hasPropertyF_iff_hasFiniteBraidGroupImages [TensorCat.IsFusion k C] :
    HasPropertyF k C ↔ HasFiniteBraidGroupImages C :=
  ⟨fun h => h.hasFiniteBraidGroupImages k, fun h => h.hasPropertyF k⟩

/-- In a braided fusion category property F can be read on the morphism spaces out of the tensor
powers as well: it holds exactly when, for every object `X`, every `m` and every simple object
`a`, the braid group `B_m` acts on `Hom(X^{⊗m}, a)`, by composition before the morphism, through
finitely many maps. -/
theorem hasPropertyF_iff_finite_range_leftComp [TensorCat.IsFusion k C] :
    HasPropertyF k C ↔ ∀ (X : C) (m : ℕ) (a : C), Simple a →
      (Set.range fun c : Braid.BraidGroup m =>
        Linear.leftComp k a (BraidRep.rep X m c).hom).Finite := by
  rw [hasPropertyF_iff_hasFiniteBraidGroupImages k]
  constructor
  · intro h X m a _
    refine ((h X m).image fun g : Aut (BraidRep.tensorPow X m) =>
      Linear.leftComp k a g.hom).subset ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨BraidRep.rep X m c, ⟨c, rfl⟩, rfl⟩
  · intro h X n
    obtain ⟨r, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple k (BraidRep.tensorPow X n)
    exact finite_range_rep_of_bicone_leftComp k X n b hb e (fun j => h X n (S j) (hS j))

end PropertyF

namespace GradedLines

open CategoryTheory MonoidalCategory

universe u w

variable {A : Type u} [AddCommMonoid A]

/-- Graded lines have finite braid group images exactly when every `χ(a, a)` has finite
order. -/
theorem hasFiniteBraidGroupImages_lines_iff {k : Type w} [CommRing k]
    (χ : A →+ A →+ Additive kˣ) :
    PropertyF.HasFiniteBraidGroupImages (Lines χ) ↔ ∀ a : A, IsOfFinOrder (braidUnit χ a a) := by
  constructor
  · intro h a
    exact (Lines.finite_range_rep_iff (Lines.of χ a) 0).mp (h _ 2)
  · intro h
    rw [PropertyF.hasFiniteBraidGroupImages_iff_two_le]
    intro X n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (Lines.finite_range_rep_iff X m).mpr (h X.deg)

variable {k : Type w} [Field k] {χ : A →+ A →+ Additive kˣ}

/-- Over a field every graded line is a simple object. -/
theorem Lines.simple_of_field (X : Lines χ) : Simple X := by
  refine ⟨fun {Y} f _ => ⟨?_, ?_⟩⟩
  · intro hf h0
    have h1 : Lines.scalar (inv f ≫ f) = 1 := by rw [IsIso.inv_hom_id, Lines.scalar_id]
    have h2 : Lines.scalar f = 0 := by rw [h0, Lines.scalar_zero]
    rw [Lines.scalar_comp, h2, mul_zero] at h1
    exact zero_ne_one h1
  · intro hf
    have hs : Lines.scalar f ≠ 0 := by
      intro h0
      apply hf
      apply Lines.hom_ext
      rw [h0, Lines.scalar_zero]
    have hd : Y.deg = X.deg := by
      by_contra hd
      exact hs (Lines.scalar_eq_zero f hd)
    have hfe : f = (Lines.isoOfUnit hd (Units.mk0 (Lines.scalar f) hs)).hom := by
      apply Lines.hom_ext
      rw [Lines.scalar_isoOfUnit_hom, Units.val_mk0]
    rw [hfe]
    infer_instance

/-- Graded lines over a field have no zero object, so they are not a fusion category and do not
have property F, whatever the braiding. -/
theorem not_hasPropertyF_lines (χ : A →+ A →+ Additive kˣ) :
    ¬ PropertyF.HasPropertyF k (Lines χ) := fun h => by
  have := h.1
  obtain ⟨hab, -⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := Lines χ)
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := Lines χ)
  have := Lines.simple_of_field Z
  exact id_nonzero Z (hZ.eq_of_src _ _)

end GradedLines

namespace PropertyF

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

/-- The Drinfeld centre of a pointed fusion category over an algebraically closed field has
finite braid group images. -/
theorem hasFiniteBraidGroupImages_center_of_isPointed {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [TensorCat.IsFusion k D] (hD : TensorCat.IsPointed D) :
    HasFiniteBraidGroupImages (Center D) := by
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨G, _, _, P, hP⟩ := PointedCenter.exists_groupFamily_of_isPointed k D hD
  intro Z n
  exact PointedCenter.finite_range_rep_center P Z (hP Z.1) n

section OfBraided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor from a braided category to its centre, with the braiding as half-braiding, is a
braided functor. -/
@[instance_reducible]
noncomputable def ofBraidedBraided : (Center.ofBraided C).Braided where
  braided X Y := by
    ext
    simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The functor from a braided category to its centre is faithful. -/
theorem faithful_ofBraided : (Center.ofBraided C).Faithful :=
  ⟨fun h => congrArg Center.Hom.f h⟩

/-- A braided category has finite braid group images as soon as its centre has. -/
theorem HasFiniteBraidGroupImages.of_center (h : HasFiniteBraidGroupImages (Center C)) :
    HasFiniteBraidGroupImages C := by
  let _ := ofBraidedBraided C
  have := faithful_ofBraided C
  exact h.of_faithful (Center.ofBraided C)

end OfBraided

/-- A pointed braided fusion category over an algebraically closed field has finite braid group
images. -/
theorem hasFiniteBraidGroupImages_of_isPointed {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C] (hC : TensorCat.IsPointed C) :
    HasFiniteBraidGroupImages C :=
  (hasFiniteBraidGroupImages_center_of_isPointed (k := k) hC).of_center C

end PropertyF

namespace PropertyF

open CategoryTheory MonoidalCategory FSymbol FSymbol.Fibonacci

universe w v u

variable {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] (R : Realization k C fusion) {a b : k}

/-- A braided linear category over a field of characteristic zero that contains Fibonacci anyons
does not have finite braid group images: an object `τ` that realises the Fibonacci fusion rules
with the F-matrix `[[a, b], [b, -a]]` has infinite braid group image on `τ^{⊗3}`. -/
theorem not_hasFiniteBraidGroupImages_of_fibonacci (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) : ¬ HasFiniteBraidGroupImages C := fun h =>
  BraidRep.Fibonacci.not_finite_range_homRep R ha hb hF
    (BraidRep.finite_range_homRep k (R.X 1) (R.X 1) 3 (h (R.X 1) 3))

/-- A braided linear category over a field of characteristic zero that contains Fibonacci anyons,
with `τ` simple, does not have property F. -/
theorem not_hasPropertyF_of_fibonacci (hτ : Simple (R.X 1)) (ha : a * a + a = 1)
    (hb : b * b = a) (hF : R.fSymbol = fSymbol a b) : ¬ HasPropertyF k C := fun h =>
  BraidRep.Fibonacci.not_finite_range_homRep R ha hb hF (h.2 (R.X 1) 3 (R.X 1) hτ)

end PropertyF
