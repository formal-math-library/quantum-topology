import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate
import Canon.Lemmas.TensorCat.GradingDual

/-!
# Families of labels for the state sum of a graded category

The state sum of a fusion category graded by a group `G` has as labels simple objects with a
degree.  Only finitely many degrees occur on a triangulation, so the labels form a finite family;
this file collects what such a family provides.

* `StateSum.Graded.IsLabelFamily`: objects with scalar endomorphisms and given degrees, with no
  non-zero morphisms between different members.
* `StateSum.Graded.Covers`: the members of degree `g` cover every object of degree `g`.
* `StateSum.Graded.IsLabelFamily.exists_star`: the permutation of duals, which inverts degrees.
* `StateSum.Graded.IsLabelFamily.exists_equiv`: two such families with the same covered degrees
  correspond up to isomorphism.
* `StateSum.Graded.label`: the family of given representatives over a finite set of degrees.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u z z'

noncomputable section

namespace StateSum.Graded

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (γ : Grading G C)
  {J : Type z} (deg : J → G) (S : J → C)

/-- The members are simple of the given degrees and have no non-zero morphisms between different
ones. -/
structure IsLabelFamily : Prop where
  /-- A member has its degree. -/
  mem : ∀ j, γ.component (deg j) (S j)
  /-- The endomorphisms of a member are the scalars. -/
  isSimpleObject : ∀ j, IsSimpleObject k (S j)
  /-- There is no non-zero morphism between different members. -/
  eq_zero : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0

/-- The identity of every object of degree `g` is a sum of composites through the members of
degree `g`. -/
def Covers (g : G) : Prop :=
  ∀ X : C, γ.component g X → ∃ (n : ℕ) (a : Fin n → Σ j : {j : J // deg j = g},
    (X ⟶ S j.1) × (S j.1 ⟶ X)), ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X

variable {k γ deg S}

namespace IsLabelFamily

variable (hS : IsLabelFamily k γ deg S)

include hS

/-- Every endomorphism of a member is a multiple of the identity. -/
theorem exists_smul_id_eq (j : J) (f : S j ⟶ S j) : ∃ a : k, a • 𝟙 (S j) = f :=
  (hS.isSimpleObject j).exists_smul_id_eq f

/-- Isomorphic members are equal. -/
theorem eq_of_iso {i j : J} (h : Nonempty (S i ≅ S j)) : i = j := by
  by_contra hij
  obtain ⟨e⟩ := h
  exact (hS.isSimpleObject i).id_ne_zero
    (by rw [← e.hom_inv_id, hS.eq_zero i j hij e.hom, zero_comp])

/-- A simple object of a covered degree is isomorphic to a member of that degree. -/
theorem exists_iso_of_covers {g : G} (hg : Covers γ deg S g) {X : C} (hX : γ.component g X)
    (hX' : IsSimpleObject k X) : ∃ j, deg j = g ∧ Nonempty (X ≅ S j) := by
  obtain ⟨n, a, ha⟩ := hg X hX
  obtain ⟨m, hm⟩ : ∃ m, (a m).2.1 ≫ (a m).2.2 ≠ 0 := by
    by_contra h
    exact hX'.id_ne_zero (ha.symm.trans (Finset.sum_eq_zero fun m _ =>
      not_ne_iff.1 (not_exists.1 h m)))
  obtain ⟨c, hc⟩ := hX'.exists_smul_id_eq ((a m).2.1 ≫ (a m).2.2)
  obtain ⟨d, hd⟩ := hS.exists_smul_id_eq _ ((c⁻¹ • (a m).2.2) ≫ (a m).2.1)
  have hc0 : c ≠ 0 := fun h => hm (by rw [← hc, h, zero_smul])
  have h1 : (a m).2.1 ≫ (c⁻¹ • (a m).2.2) = 𝟙 X := by
    rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hp : (a m).2.1 ≠ 0 := fun h => hm (by rw [h, zero_comp])
  have hd1 : d = 1 := smul_left_injective k hp (by
    show d • (a m).2.1 = (1 : k) • (a m).2.1
    calc d • (a m).2.1 = (a m).2.1 ≫ (d • 𝟙 _) := by rw [Linear.comp_smul, Category.comp_id]
      _ = ((a m).2.1 ≫ (c⁻¹ • (a m).2.2)) ≫ (a m).2.1 := by rw [hd, Category.assoc]
      _ = (1 : k) • (a m).2.1 := by rw [h1, Category.id_comp, one_smul])
  refine ⟨(a m).1.1, (a m).1.2, ⟨⟨(a m).2.1, c⁻¹ • (a m).2.2, h1, ?_⟩⟩⟩
  rw [← hd, hd1, one_smul]

/-- A covered degree is the degree of a member. -/
theorem exists_deg_eq [RightRigidCategory C] [PivotalCategoryB C] (hγ : γ.IsGFusion k) {g : G} (hg : Covers γ deg S g) : ∃ j, deg j = g := by
  obtain ⟨n, T, hT⟩ := hγ.exists_simples g
  obtain ⟨j, hj, -⟩ :=
    hS.exists_iso_of_covers hg (hT.mem ⟨0, hT.nonempty⟩) (hT.end_scalar ⟨0, hT.nonempty⟩)
  exact ⟨j, hj⟩

variable {J' : Type z'} {deg' : J' → G} {S' : J' → C}

/-- Two families whose degrees are covered by each other are in bijection, with isomorphic
members of equal degree. -/
theorem exists_equiv (hS' : IsLabelFamily k γ deg' S') (h : ∀ j, Covers γ deg' S' (deg j))
    (h' : ∀ j, Covers γ deg S (deg' j)) :
    ∃ e : J ≃ J', ∀ j, deg' (e j) = deg j ∧ Nonempty (S j ≅ S' (e j)) := by
  choose f hf hfi using fun j => hS'.exists_iso_of_covers (h j) (hS.mem j) (hS.isSimpleObject j)
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun j' => ?_⟩, fun j => ⟨hf j, hfi j⟩⟩
  · exact hS.eq_of_iso ⟨(hfi i).some ≪≫ eqToIso (congrArg S' hij) ≪≫ (hfi j).some.symm⟩
  · obtain ⟨j, -, ⟨e⟩⟩ := hS.exists_iso_of_covers (h' j') (hS'.mem j') (hS'.isSimpleObject j')
    exact ⟨j, hS'.eq_of_iso ⟨(hfi j).some.symm ≪≫ e.symm⟩⟩

section Dual

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- When the covered degrees contain the inverse of every degree, the duals of the members are
the members again, up to a permutation that inverts the degrees. -/
theorem exists_star (hinv : ∀ j, Covers γ deg S (deg j)⁻¹) :
    ∃ star : J ≃ J, ∀ j, deg (star j) = (deg j)⁻¹ ∧ Nonempty (S (star j) ≅ ((S j)ᘁ : C)) := by
  obtain ⟨star, hstar⟩ := exists_equiv_rightDual_of_exists (fun i j => hS.eq_of_iso)
    fun j => by
      obtain ⟨j', -, hj'⟩ := hS.exists_iso_of_covers (hinv j)
        (γ.of_exactPairing_right (S j) ((S j)ᘁ : C) (hS.mem j))
        (isSimpleObject_rightDual (hS.isSimpleObject j))
      exact ⟨j', hj'⟩
  refine ⟨star, fun j => ⟨?_, hstar j⟩⟩
  obtain ⟨e⟩ := hstar j
  refine γ.eq_of_mem_of_mem (fun h => (hS.isSimpleObject (star j)).id_ne_zero (h.eq_of_src _ _))
    (hS.mem _) (γ.of_iso e.symm (γ.of_exactPairing_right (S j) ((S j)ᘁ : C) (hS.mem j)))

end Dual

end IsLabelFamily

/-! ### Representatives over a finite set of degrees -/

/-- The representatives `T` over the degrees in `F`, as one finite family. -/
abbrev label {n : G → ℕ} (T : ∀ g, Fin (n g) → C) (F : Finset G) (j : Σ g : F, Fin (n g)) : C :=
  T j.1 j.2

/-- The degree of a member of `StateSum.Graded.label`. -/
abbrev labelDeg {n : G → ℕ} (F : Finset G) (j : Σ g : F, Fin (n g)) : G :=
  j.1

variable {n : G → ℕ} {T : ∀ g, Fin (n g) → C} (hT : ∀ g, γ.IsRepresentativeSimples k g (T g))
  (F : Finset G)

include hT

/-- Representatives over a finite set of degrees are a family of labels. -/
theorem isLabelFamily_label : IsLabelFamily k γ (labelDeg F) (label T F) where
  mem j := (hT _).mem _
  isSimpleObject j := (hT _).end_scalar _
  eq_zero := by
    rintro ⟨g, i⟩ ⟨h, j⟩ hne f
    by_cases hgh : g = h
    · subst hgh
      exact (hT _).eq_zero i j (fun hij => hne (by rw [hij])) f
    · exact γ.eq_zero_of_ne (fun h' => hgh (Subtype.ext h')) ((hT _).mem i) ((hT _).mem j) f

/-- Representatives cover the degrees over which they are taken. -/
theorem covers_label {g : G} (hg : g ∈ F) : Covers γ (labelDeg F) (label T F) g := fun X hX => by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := (hT g).exists_decomposition X hX
  refine ⟨m, fun l => ⟨⟨⟨⟨g, hg⟩, s l⟩, rfl⟩, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
  calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [IsBilimit.total hb]; simp

end StateSum.Graded
