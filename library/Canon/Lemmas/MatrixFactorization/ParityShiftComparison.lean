import Canon.Lemmas.MatrixFactorization.HmfHomology
import Canon.MatrixFactorization.ComplexCategory
import Canon.StandardForms.KhovanovRozansky

/-!
# The shift `⟨1⟩` of `K_w` inside the complexes over all factorizations

The category `K_w` of Khovanov and Rozansky, *Matrix factorizations and link homology*, section 7,
has the bounded complexes of factorizations with finite-dimensional cohomology for its objects. It
is a full subcategory of the homotopy category of all complexes over all graded factorizations, and
the shift `⟨1⟩` of the latter restricts to the shift `⟨1⟩` of `K_w`.

* `StandardForms.KhovanovRozansky.exists_fullyFaithful_parityShift`: this comparison.
-/

open CategoryTheory MatrixFactorization

namespace StandardForms.KhovanovRozansky

variable (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)

/-- For variables of degree `2`, the inclusion of the category `hmf_w` into the homotopy category
of all graded factorizations. -/
noncomputable def hmfToAll : hmf ι n w (fun _ => 2) ⥤ hmfAll ι n w :=
  ObjectProperty.ι _ ⋙ Weighted.toHmfAll ι n w

instance : (hmfToAll ι n w).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨g, rfl⟩ := ObjectProperty.homMk_surjective g
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective g
    exact (toHmfAll ι n w).map_add

instance : (Weighted.toHmfAll ι n w).Full where
  map_surjective {X Y} f := by
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
    exact ⟨(Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map
      (X := X.as) (Y := Y.as) f, rfl⟩

instance : (Weighted.toHmfAll ι n w).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective g
    exact CategoryTheory.Quotient.sound _ ((toHmfAll_map_eq_iff _ _).1 h)

instance : (hmfToAll ι n w).Full := inferInstanceAs (ObjectProperty.ι _ ⋙ _).Full

instance : (hmfToAll ι n w).Faithful := inferInstanceAs (ObjectProperty.ι _ ⋙ _).Faithful

/-- The inclusion of `hmf_w` carries the shift of `hmf_w` to the shift of all factorizations. -/
theorem nonempty_hmfShift_comp_hmfToAll :
    Nonempty (hmfShift ι n w (fun _ => 2) ⋙ hmfToAll ι n w ≅
      hmfToAll ι n w ⋙ hmfAllShift ι n w) :=
  ⟨NatIso.ofComponents (fun X => Iso.refl _) fun {X Y} f => by
    obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective f.hom
    obtain rfl : ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map g) = f :=
      ObjectProperty.hom_ext _ hg
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- **The shift `⟨1⟩` of `K_w`.** The category `K_w` of bounded complexes of graded factorizations
with finite-dimensional cohomology is a full subcategory of the homotopy category of complexes over
all graded factorizations, every complex keeping its terms, and `parityShift` restricts to the shift
`⟨1⟩` of `K_w`. -/
theorem exists_fullyFaithful_parityShift :
    ∃ J : (complexCategory ι n w (fun _ => 2)).1 ⥤
        _root_.HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ),
      J.Full ∧ J.Faithful ∧
        (∀ K i, ((J.obj K).as.X i).as = complexCategory.term K i) ∧
        Nonempty (complexCategory.parityShift ι n w (fun _ => 2) ⋙ J ≅
          J ⋙ KhovanovRozansky.parityShift ι n w) := by
  obtain ⟨e⟩ := nonempty_hmfShift_comp_hmfToAll ι n w
  let I : BoundedHomotopyCategory (hmf ι n w (fun _ => 2)) ⥤
      _root_.HomotopyCategory (hmf ι n w (fun _ => 2)) (ComplexShape.up ℤ) := ObjectProperty.ι _
  let F := (hmfToAll ι n w).mapHomotopyCategory (ComplexShape.up ℤ)
  exact ⟨I ⋙ F, (inferInstance : (I ⋙ F).Full), (inferInstance : (I ⋙ F).Faithful),
    fun _ _ => rfl, ⟨Functor.isoWhiskerLeft I
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (hmfToAll ι n w ⋙ hmfAllShift ι n w))
          (ComplexShape.up ℤ)).symm)⟩⟩

end StandardForms.KhovanovRozansky
