/-
Gradings of graded vector spaces with twisted associator.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Gradings of `Vec_G^ω`

A homomorphism `φ : G →* Z` of groups grades the category `TensorCat.VecG k ω` by `Z`: an
object is homogeneous of degree `z` when `φ` maps the degrees of all its basis vectors to
`z`. Over a field every grading arises in this way.

* `TensorCat.VecG.gradingOfHom φ`: the grading defined by `φ`, over a non-trivial ring;
  `TensorCat.VecG.gradingOfHom_isFaithful_iff`: it is faithful exactly when `φ` is
  surjective.
* `TensorCat.VecG.degHom γ`: the homomorphism `G →* Z` of the degrees of the
  one-dimensional objects in a grading `γ` by `Z`, over a field;
  `TensorCat.VecG.component_iff_degHom`: the grading `γ` is the grading defined by it;
  `TensorCat.VecG.degHom_surjective`: it is surjective when `γ` is faithful.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- The objects all of whose basis vectors have degree in the fibre of `φ` over `z`. -/
def fibre (φ : G →* Z) (z : Z) : ObjectProperty (VecG k ω) :=
  fun X => ∀ i : X.ι, φ (X.deg i) = z

theorem fibre_iff (φ : G →* Z) (z : Z) (X : VecG k ω) :
    fibre φ z X ↔ ∀ i : X.ι, φ (X.deg i) = z := Iff.rfl

theorem fibre_single (φ : G →* Z) (g : G) : fibre φ (φ g) (single k ω g) := fun _ => rfl

theorem fibre_tensor (φ : G →* Z) {z z' : Z} {X Y : VecG k ω} (hX : fibre φ z X)
    (hY : fibre φ z' Y) : fibre φ (z * z') (X ⊗ Y) := by
  intro p
  have h : (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 := rfl
  rw [h, map_mul, hX p.1, hY p.2]

theorem fibre_unit (φ : G →* Z) : fibre φ 1 (𝟙_ (VecG k ω)) := fun _ => map_one φ

theorem eq_zero_of_fibre_ne (φ : G →* Z) {z z' : Z} (h : z ≠ z') {X Y : VecG k ω}
    (hX : fibre φ z X) (hY : fibre φ z' Y) (f : X ⟶ Y) : f = 0 := by
  apply hom_ext
  intro i j
  refine mat_eq_zero f fun hij => h ?_
  rw [← hX i, ← hY j, hij]

/-- Every object is a direct sum, indexed by an initial segment of the natural numbers, of
one-dimensional objects. -/
theorem exists_decomposition_single (X : VecG k ω) :
    ∃ (n : ℕ) (g : Fin n → G) (b : Bicone fun a => single k ω (g a)),
      (∀ a, ∃ i : X.ι, g a = X.deg i) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  let e := (Fintype.equivFin X.ι).symm
  let b : Bicone fun a : Fin (Fintype.card X.ι) => single k ω (X.deg (e a)) :=
    { pt := X
      π := fun a => proj X (e a)
      ι := fun a => incl X (e a)
      ι_π := fun a a' => by
        by_cases h : a = a'
        · subst h
          simp [incl_proj]
        · rw [dif_neg h]
          exact incl_proj_of_ne X fun h' => h (e.injective h') }
  refine ⟨_, fun a => X.deg (e a), b, fun a => ⟨e a, rfl⟩, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  rw [← proj_incl_total X]
  exact Equiv.sum_comp e (fun i => proj X i ≫ incl X i)

theorem fibre_of_isBilimit [Nontrivial k] (φ : G →* Z) (z : Z) {n : ℕ}
    {Y : Fin n → VecG k ω} (b : Bicone Y) (hb : b.IsBilimit) (hY : ∀ a, fibre φ z (Y a)) :
    fibre φ z b.pt := by
  intro i
  have h1 : mat (∑ a, b.π a ≫ b.ι a) i i = 1 := by
    rw [IsBilimit.total hb, mat_id_apply_self]
  rw [mat_sum_apply] at h1
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, mat (b.π a ≫ b.ι a) i i ≠ 0 := by
    by_contra hne
    rw [Finset.sum_eq_zero fun a ha => not_not.1 fun h => hne ⟨a, ha, h⟩] at h1
    exact zero_ne_one h1
  rw [mat_comp_apply] at ha
  obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, mat (b.π a) i l * mat (b.ι a) l i ≠ 0 := by
    by_contra hne
    exact ha (Finset.sum_eq_zero fun l hl => not_not.1 fun h => hne ⟨l, hl, h⟩)
  have h2 : b.pt.deg i = (Y a).deg l := deg_eq_of_mat_ne_zero (b.π a) (left_ne_zero_of_mul hl)
  rw [h2]
  exact hY a l

/-- The grading of `Vec_G^ω` by a group `Z` defined by a homomorphism `φ : G →* Z`: an
object is homogeneous of degree `z` when the degrees of all its basis vectors are mapped
to `z`. -/
def gradingOfHom [Nontrivial k] (φ : G →* Z) : Grading Z (VecG k ω) :=
  Grading.ofTensorAdditive (fibre φ)
    (tensor_mem := fibre_tensor φ)
    (eq_zero_of_ne := eq_zero_of_fibre_ne φ)
    (exists_decomposition := fun X => by
      obtain ⟨n, g, b, -, hb, e⟩ := exists_decomposition_single X
      exact ⟨n, fun a => φ (g a), _, b, fun a => fibre_single φ (g a), hb, e⟩)
    (biproduct_mem := fun z _ _ b hb hY => fibre_of_isBilimit φ z b hb hY)

theorem gradingOfHom_component [Nontrivial k] (φ : G →* Z) (z : Z) (X : VecG k ω) :
    (gradingOfHom φ).component z X ↔ ∀ i : X.ι, φ (X.deg i) = z := Iff.rfl

theorem not_isZero_single [Nontrivial k] (g : G) : ¬ IsZero (single k ω g) := fun h =>
  id_single_ne_zero g ((IsZero.iff_id_eq_zero _).1 h)

theorem nonempty_ι_of_not_isZero {X : VecG k ω} (hX : ¬ IsZero X) : Nonempty X.ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  refine hX ((IsZero.iff_id_eq_zero _).2 ?_)
  apply hom_ext
  intro i
  exact isEmptyElim i

/-- The grading defined by a homomorphism is faithful exactly when the homomorphism is
surjective. -/
theorem gradingOfHom_isFaithful_iff [Nontrivial k] (φ : G →* Z) :
    (gradingOfHom (k := k) (ω := ω) φ).IsFaithful ↔ Function.Surjective φ := by
  constructor
  · intro h z
    obtain ⟨X, hX, hX0⟩ := h z
    obtain ⟨i⟩ := nonempty_ι_of_not_isZero hX0
    exact ⟨X.deg i, hX i⟩
  · intro h z
    obtain ⟨g, rfl⟩ := h z
    exact ⟨single k ω g, fibre_single φ g, not_isZero_single g⟩

/-- The tensor product of two one-dimensional objects is the one-dimensional object of the
product of the degrees. -/
def singleTensorIso (g h : G) : single k ω g ⊗ single k ω h ≅ single k ω (g * h) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)

section Field

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- In any grading of `Vec_G^ω` the one-dimensional objects are homogeneous. -/
theorem exists_component_single (γ : Grading Z (VecG k ω)) (g : G) :
    ∃ z, γ.component z (single k ω g) := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (single k ω g)
  have h1 : ∑ a, e.hom ≫ b.π a ≫ b.ι a ≫ e.inv = 𝟙 (single k ω g) := by
    calc ∑ a, e.hom ≫ b.π a ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 _ := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  have h2 := mat_sum_apply (X := single k ω g) (Y := single k ω g) Finset.univ
    (fun a => e.hom ≫ b.π a ≫ b.ι a ≫ e.inv) PUnit.unit PUnit.unit
  rw [h1, mat_id_apply_self] at h2
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ,
      mat (e.hom ≫ b.π a ≫ b.ι a ≫ e.inv) PUnit.unit PUnit.unit ≠ 0 := by
    by_contra hne
    rw [Finset.sum_eq_zero fun a ha => not_not.1 fun h => hne ⟨a, ha, h⟩] at h2
    exact one_ne_zero h2
  set c := mat (e.hom ≫ b.π a ≫ b.ι a ≫ e.inv) PUnit.unit PUnit.unit with hc
  have h3 : e.hom ≫ b.π a ≫ b.ι a ≫ e.inv = c • 𝟙 (single k ω g) :=
    single_hom_eq_smul_id _
  refine ⟨d a, γ.of_retract (e.hom ≫ b.π a) (c⁻¹ • (b.ι a ≫ e.inv)) ?_ (hY a)⟩
  rw [Linear.comp_smul, Category.assoc, h3, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- The degree, in a grading of `Vec_G^ω` by a group `Z`, of the one-dimensional object of
degree `g`. -/
noncomputable def degOfGrading (γ : Grading Z (VecG k ω)) (g : G) : Z :=
  (exists_component_single γ g).choose

theorem component_degOfGrading (γ : Grading Z (VecG k ω)) (g : G) :
    γ.component (degOfGrading γ g) (single k ω g) :=
  (exists_component_single γ g).choose_spec

theorem degOfGrading_eq (γ : Grading Z (VecG k ω)) {g : G} {z : Z}
    (h : γ.component z (single k ω g)) : degOfGrading γ g = z :=
  γ.eq_of_mem_of_mem (not_isZero_single g) (component_degOfGrading γ g) h

theorem degOfGrading_one (γ : Grading Z (VecG k ω)) : degOfGrading γ (1 : G) = 1 :=
  degOfGrading_eq γ γ.unit_mem

theorem degOfGrading_mul (γ : Grading Z (VecG k ω)) (g h : G) :
    degOfGrading γ (g * h) = degOfGrading γ g * degOfGrading γ h :=
  degOfGrading_eq γ (γ.of_iso (singleTensorIso g h)
    (γ.tensor_mem (component_degOfGrading γ g) (component_degOfGrading γ h)))

/-- The degrees of the one-dimensional objects in a grading of `Vec_G^ω` by `Z`, as a
homomorphism from `G` to `Z`. -/
noncomputable def degHom (γ : Grading Z (VecG k ω)) : G →* Z where
  toFun := degOfGrading γ
  map_one' := degOfGrading_one γ
  map_mul' := degOfGrading_mul γ

theorem degHom_apply (γ : Grading Z (VecG k ω)) (g : G) : degHom γ g = degOfGrading γ g := rfl

/-- Every grading of `Vec_G^ω` is the grading defined by a homomorphism: an object is
homogeneous of degree `z` exactly when the degree homomorphism maps the degrees of all its
basis vectors to `z`. -/
theorem component_iff_degHom (γ : Grading Z (VecG k ω)) (z : Z) (X : VecG k ω) :
    γ.component z X ↔ ∀ i : X.ι, degHom γ (X.deg i) = z := by
  constructor
  · intro hX i
    exact degOfGrading_eq γ (γ.of_retract (incl X i) (proj X i) (incl_proj X i) hX)
  · intro h
    obtain ⟨n, g, b, hg, ⟨hb⟩, ⟨e⟩⟩ := exists_decomposition_single X
    refine γ.of_iso e.symm (γ.biproduct_mem z b hb fun a => ?_)
    obtain ⟨i, hi⟩ := hg a
    rw [hi, ← h i]
    exact component_degOfGrading γ (X.deg i)

theorem component_eq_gradingOfHom (γ : Grading Z (VecG k ω)) :
    γ.component = (gradingOfHom (degHom γ)).component := by
  funext z
  ext X
  exact component_iff_degHom γ z X

/-- The degree homomorphism of a faithful grading is surjective. -/
theorem degHom_surjective (γ : Grading Z (VecG k ω)) (hγ : γ.IsFaithful) :
    Function.Surjective (degHom γ) := by
  intro z
  obtain ⟨X, hX, hX0⟩ := hγ z
  obtain ⟨i⟩ := nonempty_ι_of_not_isZero hX0
  exact ⟨X.deg i, (component_iff_degHom γ z X).1 hX i⟩

end Field

end VecG

end TensorCat
