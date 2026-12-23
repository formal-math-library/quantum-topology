import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Canon.Lemmas.Semisimple.Faithful

/-!
# Cell modules of an endomorphism ring in a linear category

Let `Z` be an object of a `k`-linear category with finite-dimensional endomorphism ring, `X i`
objects with endomorphisms `e i`, and `N i` submodules of `Hom(X i, Z)` over `End Z`. Assume

* `e i ≫ x = 0` for `x ∈ N i`, and `e i ≫ x - x ∈ N i` for every `x : X i ⟶ Z`;
* every `b ≫ e i` with `b : X i ⟶ X i` is a scalar multiple of `e i`;
* `w ≫ e i ≫ x ∈ N j` for `i ≠ j` and `w : X j ⟶ X i`;
* the identity of `Z` is a combination of morphisms `y ≫ e i ≫ x`;
* `N i` is a proper submodule.

Then the cell modules `Hom(X i, Z) ⧸ N i` are simple and pairwise non-isomorphic, `End Z` is
semisimple, and every simple module is isomorphic to a cell module. This is the generic case of
the theory of cellular algebras in the form met in diagram categories, where `e i` are the
Jones–Wenzl idempotents and `N i` is spanned by the diagrams with fewer through strands.

## Main results

* `CellCategory.isSimpleModule`
* `CellCategory.isEmpty_linearEquiv`
* `CellCategory.eq_zero_of_forall_smul_eq_zero`
* `CellCategory.isSemisimpleRing`
* `CellCategory.exists_linearEquiv`
-/

open CategoryTheory

namespace CellCategory

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A submodule of `Hom(X, Z)` over the endomorphism ring of `Z` in an `R`-linear category is
closed under multiplication by scalars of `R`. -/
theorem smul_mem {R : Type*} [CommRing R] [Linear R C] {X Z : C}
    (N : Submodule (End Z) (X ⟶ Z)) (c : R) {x : X ⟶ Z} (hx : x ∈ N) : c • x ∈ N := by
  have h : c • x = (show End Z from c • 𝟙 Z) • x := by
    rw [End.smul_right, Linear.comp_smul, Category.comp_id]
  rw [h]
  exact N.smul_mem _ hx

variable {k : Type*} [Field k] [Linear k C]
variable {ι : Type w} {X : ι → C} {Z : C} {e : ∀ i, X i ⟶ X i}
  {N : ∀ i, Submodule (End Z) (X i ⟶ Z)}

section

variable (h3 : ∀ i (b : X i ⟶ X i), ∃ c : k, b ≫ e i = c • e i)
  (h4 : ∀ i j, i ≠ j → ∀ (w : X j ⟶ X i) (x : X i ⟶ Z), w ≫ e i ≫ x ∈ N j)
  (h5 : (𝟙 Z : Z ⟶ Z) ∈ Submodule.span k
    (⋃ i, Set.range fun p : (Z ⟶ X i) × (X i ⟶ Z) => p.1 ≫ e i ≫ p.2))

include h3 h4 h5

/-- A morphism outside the submodule `N i` can be composed into a nonzero multiple of `e i`. -/
theorem exists_comp_eq_smul {i : ι} {z : X i ⟶ Z} (hz : z ∉ N i) :
    ∃ (y : Z ⟶ X i) (c : k), c ≠ 0 ∧ z ≫ y ≫ e i = c • e i := by
  by_contra hcon
  have h0 : ∀ y : Z ⟶ X i, z ≫ y ≫ e i = 0 := by
    intro y
    obtain ⟨c, hc⟩ := h3 i (z ≫ y)
    rw [Category.assoc] at hc
    by_cases hc0 : c = 0
    · rw [hc, hc0, zero_smul]
    · exact absurd ⟨y, c, hc0, hc⟩ hcon
  apply hz
  let Nk : Submodule k (X i ⟶ Z) :=
    { carrier := N i
      add_mem' := fun ha hb => (N i).add_mem ha hb
      zero_mem' := (N i).zero_mem
      smul_mem' := fun c _ hx => smul_mem (N i) c hx }
  have hle : Submodule.span k
      (⋃ j, Set.range fun p : (Z ⟶ X j) × (X j ⟶ Z) => p.1 ≫ e j ≫ p.2) ≤
      Nk.comap (Linear.leftComp k Z z) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, ⟨⟨y, x⟩, rfl⟩⟩
    change z ≫ y ≫ e j ≫ x ∈ N i
    by_cases hj : j = i
    · subst hj
      rw [← Category.assoc, ← Category.assoc, Category.assoc z, h0, Limits.zero_comp]
      exact (N j).zero_mem
    · have := h4 j i hj (z ≫ y) x
      rwa [Category.assoc] at this
  have := hle h5
  change z ≫ 𝟙 Z ∈ N i at this
  rwa [Category.comp_id] at this

variable (h2 : ∀ i (x : X i ⟶ Z), e i ≫ x - x ∈ N i) (h6 : ∀ i, N i ≠ ⊤)

include h2 h6

/-- The cell modules `Hom(X i, Z) ⧸ N i` are simple modules over the endomorphism ring of `Z`. -/
theorem isSimpleModule (i : ι) : IsSimpleModule (End Z) ((X i ⟶ Z) ⧸ N i) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨Submodule.Quotient.nontrivial_iff.2 (h6 i), fun z hz x => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz' : z ∉ N i := fun h => hz ((Submodule.Quotient.mk_eq_zero _).2 h)
  obtain ⟨y, c, hc, hy⟩ := exists_comp_eq_smul h3 h4 h5 hz'
  refine ⟨(c⁻¹ • (y ≫ e i ≫ x) : Z ⟶ Z), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    End.smul_right, Linear.comp_smul, ← Category.assoc, ← Category.assoc, Category.assoc z, hy,
    Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact h2 i x

/-- Distinct cell modules are not isomorphic. -/
theorem isEmpty_linearEquiv {i j : ι} (hij : i ≠ j) :
    IsEmpty (((X i ⟶ Z) ⧸ N i) ≃ₗ[End Z] ((X j ⟶ Z) ⧸ N j)) := by
  obtain ⟨z, hz⟩ : ∃ z : X i ⟶ Z, z ∉ N i := by
    by_contra hcon
    exact h6 i (eq_top_iff.2 fun x _ => by_contra fun hx => hcon ⟨x, hx⟩)
  obtain ⟨y, c, hc, hy⟩ := exists_comp_eq_smul h3 h4 h5 hz
  refine ⟨fun E => ?_⟩
  have h1 : ((y ≫ e i ≫ z : Z ⟶ Z) : End Z) • (Submodule.Quotient.mk z : (X i ⟶ Z) ⧸ N i) ≠ 0 := by
    rw [← Submodule.Quotient.mk_smul, Ne, Submodule.Quotient.mk_eq_zero, End.smul_right,
      ← Category.assoc, ← Category.assoc, Category.assoc z, hy, Linear.smul_comp]
    intro hmem
    apply hz
    have h' : c⁻¹ • c • (e i ≫ z) - (e i ≫ z - z) ∈ N i :=
      (N i).sub_mem (smul_mem (N i) c⁻¹ hmem) (h2 i z)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, sub_sub_cancel] at h'
  apply h1
  apply E.injective
  rw [map_smul, map_zero]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (E (Submodule.Quotient.mk z))
  rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, End.smul_right]
  have := h4 i j hij (w ≫ y) z
  rwa [Category.assoc] at this

end

/-- Only zero acts by zero on all cell modules. -/
theorem eq_zero_of_forall_smul_eq_zero (h1 : ∀ i, ∀ x ∈ N i, e i ≫ x = 0)
    (h5 : (𝟙 Z : Z ⟶ Z) ∈ Submodule.span k
      (⋃ i, Set.range fun p : (Z ⟶ X i) × (X i ⟶ Z) => p.1 ≫ e i ≫ p.2))
    (a : End Z) (ha : ∀ i (v : (X i ⟶ Z) ⧸ N i), a • v = 0) : a = 0 := by
  have ha' : ∀ i (x : X i ⟶ Z), x ≫ a ∈ N i := by
    intro i x
    have := ha i (Submodule.Quotient.mk x)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, End.smul_right] at this
  have hle : Submodule.span k
      (⋃ j, Set.range fun p : (Z ⟶ X j) × (X j ⟶ Z) => p.1 ≫ e j ≫ p.2) ≤
      LinearMap.ker (Linear.rightComp k Z (a : Z ⟶ Z)) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, ⟨⟨y, x⟩, rfl⟩⟩
    change (y ≫ e j ≫ x) ≫ a = 0
    rw [Category.assoc, Category.assoc, h1 j _ (ha' j x), Limits.comp_zero]
  have := hle h5
  change 𝟙 Z ≫ a = 0 at this
  rwa [Category.id_comp] at this

section semisimple

variable [FiniteDimensional k (End Z)]
  (h1 : ∀ i, ∀ x ∈ N i, e i ≫ x = 0)
  (h2 : ∀ i (x : X i ⟶ Z), e i ≫ x - x ∈ N i)
  (h3 : ∀ i (b : X i ⟶ X i), ∃ c : k, b ≫ e i = c • e i)
  (h4 : ∀ i j, i ≠ j → ∀ (w : X j ⟶ X i) (x : X i ⟶ Z), w ≫ e i ≫ x ∈ N j)
  (h5 : (𝟙 Z : Z ⟶ Z) ∈ Submodule.span k
    (⋃ i, Set.range fun p : (Z ⟶ X i) × (X i ⟶ Z) => p.1 ≫ e i ≫ p.2))
  (h6 : ∀ i, N i ≠ ⊤)

include h1 h2 h3 h4 h5 h6

/-- The endomorphism ring of `Z` is semisimple. -/
theorem isSemisimpleRing : IsSemisimpleRing (End Z) :=
  haveI := fun i => isSimpleModule h3 h4 h5 h2 h6 i
  FaithfulSemisimple.isSemisimpleRing_of_finiteDimensional k (fun i => (X i ⟶ Z) ⧸ N i)
    (eq_zero_of_forall_smul_eq_zero h1 h5)

/-- Every simple module over the endomorphism ring of `Z` is isomorphic to a cell module. -/
theorem exists_linearEquiv (S : Type*) [AddCommGroup S] [Module (End Z) S]
    [IsSimpleModule (End Z) S] : ∃ i, Nonempty (S ≃ₗ[End Z] ((X i ⟶ Z) ⧸ N i)) :=
  haveI := fun i => isSimpleModule h3 h4 h5 h2 h6 i
  FaithfulSemisimple.exists_linearEquiv_of_finiteDimensional k (fun i => (X i ⟶ Z) ⧸ N i)
    (eq_zero_of_forall_smul_eq_zero h1 h5) S

end semisimple

end CellCategory
