/-
Graded vector spaces in the matrix model: direct sums, the one-dimensional objects, and the
decomposition of every object into one-dimensional ones.
-/
import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.TensorCat.VecG.Basic
import Canon.Lemmas.TensorCat.VecG.Rigid
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Direct sums and simple objects of `Vec_G^ω`

* `TensorCat.VecG.sigmaObj F`: the direct sum of a finite family, on the disjoint union of
  the index types; the category `Vec_G^ω` has finite biproducts.
* `TensorCat.VecG.decompBicone X`: every object is the biproduct of the one-dimensional
  objects `single k ω (X.deg i)` over its basis vectors `i`.
* Over a field the objects `single k ω g` are simple, pairwise non-isomorphic, their
  endomorphisms are the scalars, and every simple object is isomorphic to one of them.
* Over a field the morphism spaces are finite-dimensional (`TensorCat.VecG.finite_hom`),
  every object is a finite biproduct of one-dimensional objects
  (`TensorCat.VecG.exists_bicone_single`), and the endomorphisms of the unit object are the
  scalars (`TensorCat.VecG.unit_end`).

These facts use Mathlib and `Canon.TensorCat.VecG` only; the fusion category structure is
derived from them in `Canon.Lemmas.TensorCat.VecG.Fusion`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

attribute [local ext (iff := false)] hom_ext

section Sigma

variable {J : Type} [Fintype J] [DecidableEq J] (F : J → VecG k ω)

/-- The direct sum of a finite family of objects: the disjoint union of the bases. -/
abbrev sigmaObj : VecG k ω :=
  Obj.of k ω (Σ j, (F j).ι) fun p => (F p.1).deg p.2

/-- The inclusion of a summand into the direct sum. -/
def sigmaι (j : J) : F j ⟶ sigmaObj F :=
  ofMat (Matrix.of fun i p => if (⟨j, i⟩ : Σ j, (F j).ι) = p then 1 else 0) (by
    intro i p h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

/-- The projection of the direct sum onto a summand. -/
def sigmaπ (j : J) : sigmaObj F ⟶ F j :=
  ofMat (Matrix.of fun p i => if p = (⟨j, i⟩ : Σ j, (F j).ι) then 1 else 0) (by
    intro p i h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

theorem mat_sigmaι (j : J) (i : (F j).ι) (p : Σ j, (F j).ι) :
    mat (sigmaι F j) i p = if (⟨j, i⟩ : Σ j, (F j).ι) = p then 1 else 0 := rfl

theorem mat_sigmaπ (j : J) (p : Σ j, (F j).ι) (i : (F j).ι) :
    mat (sigmaπ F j) p i = if p = (⟨j, i⟩ : Σ j, (F j).ι) then 1 else 0 := rfl

theorem sigmaι_sigmaπ_self (j : J) : sigmaι F j ≫ sigmaπ F j = 𝟙 (F j) := by
  ext i i'
  rw [mat_comp_apply, Finset.sum_eq_single (⟨j, i⟩ : Σ j, (F j).ι), mat_id_apply]
  · simp [mat_sigmaι, mat_sigmaπ]
  · intro p _ hp
    rw [mat_sigmaι, if_neg (Ne.symm hp), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sigmaι_sigmaπ_of_ne {j j' : J} (h : j ≠ j') : sigmaι F j ≫ sigmaπ F j' = 0 := by
  ext i i'
  rw [mat_comp_apply, mat_zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mat_sigmaι, mat_sigmaπ]
  by_cases h1 : (⟨j, i⟩ : Σ j, (F j).ι) = p
  · subst h1
    have h2 : (⟨j, i⟩ : Σ j, (F j).ι) ≠ ⟨j', i'⟩ := fun h2 => h (congrArg Sigma.fst h2)
    rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]

/-- The direct sum of a finite family, with its inclusions and projections. -/
def sigmaBicone : Bicone F where
  pt := sigmaObj F
  π := sigmaπ F
  ι := sigmaι F
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      simp [sigmaι_sigmaπ_self]
    · rw [dif_neg h]
      exact sigmaι_sigmaπ_of_ne F h

theorem sigma_total : ∑ j, sigmaπ F j ≫ sigmaι F j = 𝟙 (sigmaObj F) := by
  ext ⟨j₀, i₀⟩ q
  rw [mat_sum_apply, mat_id_apply, Finset.sum_eq_single j₀]
  · rw [mat_comp_apply, Finset.sum_eq_single i₀]
    · simp [mat_sigmaι, mat_sigmaπ]
    · intro i _ hi
      have : (⟨j₀, i₀⟩ : Σ j, (F j).ι) ≠ ⟨j₀, i⟩ := fun h => hi (by simpa using h.symm)
      simp [mat_sigmaπ, this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [mat_comp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (⟨j₀, i₀⟩ : Σ j, (F j).ι) ≠ ⟨j, i⟩ := fun h => hj (congrArg Sigma.fst h).symm
    simp [mat_sigmaπ, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The direct sum of a finite family is a biproduct. -/
def sigmaIsBilimit : (sigmaBicone F).IsBilimit :=
  isBilimitOfTotal _ (sigma_total F)

end Sigma

instance instHasFiniteBiproducts : HasFiniteBiproducts (VecG k ω) where
  out _ := ⟨fun F => HasBiproduct.mk ⟨sigmaBicone F, sigmaIsBilimit F⟩⟩

section Single

variable (X : VecG k ω)

/-- The inclusion of the line spanned by the basis vector `i`. -/
def incl (i : X.ι) : single k ω (X.deg i) ⟶ X :=
  ofMat (Matrix.of fun _ j => if i = j then 1 else 0) (by
    intro u j h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

/-- The coordinate along the basis vector `i`. -/
def proj (i : X.ι) : X ⟶ single k ω (X.deg i) :=
  ofMat (Matrix.of fun j _ => if j = i then 1 else 0) (by
    intro j u h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

theorem mat_incl (i j : X.ι) (u : PUnit) : mat (incl X i) u j = if i = j then 1 else 0 := rfl

theorem mat_proj (i j : X.ι) (u : PUnit) : mat (proj X i) j u = if j = i then 1 else 0 := rfl

theorem mat_incl_comp {Y : VecG k ω} (i : X.ι) (f : X ⟶ Y) (u : PUnit) (j : Y.ι) :
    mat (incl X i ≫ f) u j = mat f i j := by
  rw [mat_comp_apply]
  simp [mat_incl]

theorem mat_comp_proj {Y : VecG k ω} (f : Y ⟶ X) (i : X.ι) (j : Y.ι) (u : PUnit) :
    mat (f ≫ proj X i) j u = mat f j i := by
  rw [mat_comp_apply]
  simp [mat_proj]

theorem incl_proj (i : X.ι) : incl X i ≫ proj X i = 𝟙 (single k ω (X.deg i)) := by
  ext u v
  rw [mat_incl_comp, mat_proj, mat_id_apply_self, if_pos rfl]

theorem incl_proj_of_ne {i j : X.ι} (h : i ≠ j) : incl X i ≫ proj X j = 0 := by
  ext u v
  rw [mat_incl_comp, mat_proj, if_neg h, mat_zero_apply]

/-- Every object is the direct sum of the lines spanned by its basis vectors. -/
def decompBicone : Bicone (fun i : X.ι => single k ω (X.deg i)) where
  pt := X
  π := proj X
  ι := incl X
  ι_π i j := by
    by_cases h : i = j
    · subst h
      simp [incl_proj]
    · rw [dif_neg h]
      exact incl_proj_of_ne X h

theorem mat_proj_comp_incl (i a b : X.ι) :
    mat (proj X i ≫ incl X i) a b = if a = i then (if i = b then 1 else 0) else 0 := by
  rw [mat_comp_apply, Fintype.sum_unique, mat_proj, mat_incl]
  split_ifs <;> simp

theorem proj_incl_total : ∑ i, proj X i ≫ incl X i = 𝟙 X := by
  ext a b
  rw [mat_sum_apply, mat_id_apply, Finset.sum_eq_single a]
  · rw [mat_proj_comp_incl, if_pos rfl]
  · intro c _ hc
    rw [mat_proj_comp_incl, if_neg (Ne.symm hc)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The decomposition of an object into lines is a biproduct. -/
def decompIsBilimit : (decompBicone X).IsBilimit :=
  isBilimitOfTotal _ (proj_incl_total X)

theorem single_hom_eq_zero {g h : G} (hgh : g ≠ h) (f : single k ω g ⟶ single k ω h) :
    f = 0 := by
  ext u v
  exact mat_eq_zero f hgh

theorem single_hom_eq_smul_id {g : G} (f : single k ω g ⟶ single k ω g) :
    f = mat f PUnit.unit PUnit.unit • 𝟙 (single k ω g) := by
  ext u v
  rw [mat_smul_apply, mat_id_apply, if_pos rfl, mul_one]

theorem mat_smul_id_single (g : G) (a : k) :
    mat (a • 𝟙 (single k ω g)) PUnit.unit PUnit.unit = a := by
  rw [mat_smul_apply, mat_id_apply_self, mul_one]

/-- An endomorphism of a one-dimensional object is a scalar. -/
def singleEndEquiv (g : G) : (single k ω g ⟶ single k ω g) ≃ₗ[k] k where
  toFun f := mat f PUnit.unit PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a • 𝟙 (single k ω g)
  left_inv f := (single_hom_eq_smul_id f).symm
  right_inv a := mat_smul_id_single g a

theorem id_single_ne_zero [Nontrivial k] (g : G) : 𝟙 (single k ω g) ≠ 0 := by
  intro h
  have h1 := congrArg (fun t => mat t PUnit.unit PUnit.unit) h
  simp only [mat_id_apply_self, mat_zero_apply] at h1
  exact one_ne_zero h1

end Single

section Field

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The one-dimensional objects of distinct degrees are not isomorphic. -/
theorem single_iso_iff {g h : G} : Nonempty (single k ω g ≅ single k ω h) ↔ g = h := by
  constructor
  · rintro ⟨e⟩
    by_contra hgh
    have h1 : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
    rw [single_hom_eq_zero hgh e.hom, zero_comp] at h1
    exact id_single_ne_zero g h1.symm
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- A non-zero morphism between one-dimensional objects is an isomorphism. -/
theorem isIso_of_ne_zero_single {g h : G} (f : single k ω g ⟶ single k ω h) (hf : f ≠ 0) :
    IsIso f := by
  have hgh : g = h := by
    by_contra hgh
    exact hf (single_hom_eq_zero hgh f)
  subst hgh
  obtain ⟨c, rfl⟩ : ∃ c : k, f = c • 𝟙 (single k ω g) := ⟨_, single_hom_eq_smul_id f⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact hf (zero_smul _ _)
  refine ⟨⟨c⁻¹ • 𝟙 _, ?_, ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

/-- Every object is covered by one-dimensional objects, indexed by an initial segment of the
natural numbers. -/
theorem exists_cover_single (X : VecG k ω) :
    ∃ (n : ℕ) (S : Fin n → VecG k ω) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, ∃ g, S a = single k ω g) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  refine ⟨Fintype.card X.ι, fun a => single k ω (X.deg ((Fintype.equivFin X.ι).symm a)),
    fun a => incl X ((Fintype.equivFin X.ι).symm a),
    fun a => proj X ((Fintype.equivFin X.ι).symm a), fun a => ⟨_, rfl⟩, ?_⟩
  rw [← proj_incl_total X]
  exact Equiv.sum_comp (Fintype.equivFin X.ι).symm (fun i => proj X i ≫ incl X i)

/-- The one-dimensional objects are simple. -/
instance single_simple (g : G) : Simple (single k ω g) :=
  SemisimpleAbelian.simple_of_schur (fun S => ∃ g, S = single k ω g)
    (by
      rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩ t ht
      exact isIso_of_ne_zero_single t ht)
    exists_cover_single ⟨g, rfl⟩
    (fun h => id_single_ne_zero g ((IsZero.iff_id_eq_zero _).1 h))

/-- A simple object is isomorphic to a one-dimensional object, by the inclusion of any of
its basis vectors. -/
theorem exists_iso_single_of_simple (X : VecG k ω) [Simple X] :
    ∃ i : X.ι, IsIso (incl X i) := by
  have hne : Nonempty X.ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : 𝟙 X = 0 := by
      ext i j
      exact isEmptyElim i
    exact id_nonzero X this
  obtain ⟨i⟩ := hne
  refine ⟨i, ?_⟩
  have : Mono (incl X i) := mono_of_mono_fac (incl_proj X i)
  rw [Simple.mono_isIso_iff_nonzero]
  intro h
  have h2 := congrArg (fun t => mat t PUnit.unit i) h
  simp [mat_incl] at h2

end Field

end VecG

end TensorCat

/-!
## Morphism spaces, decompositions and the unit object
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The morphisms between two objects form a finite-dimensional vector space. -/
theorem finite_hom (X Y : VecG k ω) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective (matLinear X Y) matLinear_injective

/-- Every object is a finite biproduct of one-dimensional objects. -/
theorem exists_bicone_single (X : VecG k ω) :
    ∃ (n : ℕ) (c : Fin n → G) (b : Bicone fun a => single k ω (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨Fintype.card X.ι, fun t => X.deg ((Fintype.equivFin X.ι).symm t),
    (decompBicone X).whisker (Fintype.equivFin X.ι).symm,
    ⟨(Bicone.whiskerIsBilimitIff (decompBicone X) (Fintype.equivFin X.ι).symm).2
      (decompIsBilimit X)⟩, ⟨Iso.refl _⟩⟩

/-- The endomorphisms of the unit object are the scalars. -/
theorem unit_end : Function.Bijective (algebraMap k (End (𝟙_ (VecG k ω)))) := by
  have h : ∀ a : k, algebraMap k (End (𝟙_ (VecG k ω))) a = (singleEndEquiv 1).symm a := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have h' : ⇑(algebraMap k (End (𝟙_ (VecG k ω)))) = ⇑(singleEndEquiv (ω := ω) 1).symm :=
    funext h
  rw [h']
  exact (singleEndEquiv 1).symm.bijective

end VecG

end TensorCat
