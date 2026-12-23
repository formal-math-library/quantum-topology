/-
Right exact functors that are fully faithful on a family of projective objects covering
everything are equivalences.
-/
import Canon.Lemmas.TensorCat.Finite.Morita

/-!
# Recognising an equivalence at a projective generator

A right exact functor `G : C ⥤ D` between abelian categories is an equivalence as soon as there
is a family of projective objects of `C` with projective images such that `G` is bijective on
the morphisms between them, every object of `C` is a quotient of one of them, and every object of
`D` is a quotient of one of their images.

* `TensorCat.isEquivalence_of_projective_family`: this statement.
* `TensorCat.isEquivalence_of_projective_generator`: for linear categories with
  finite-dimensional morphism spaces one projective object that detects zero objects is enough,
  if its image is such an object as well and `G` is bijective on its endomorphisms.
* `TensorCat.isIso_of_isIso_app_projective`: a natural transformation between right exact functors
  is an isomorphism if it is one at a projective generator.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (G : C ⥤ D) [G.Additive]

/-- If every object is a quotient of a member of the family `s`, every object is the cokernel of a
morphism between two members. -/
theorem exists_exact_of_forall_exists_epi {ι : Type*} {s : ι → C}
    (hs : ∀ X : C, ∃ (i : ι) (q : s i ⟶ X), Epi q) (X : C) :
    ∃ (i j : ι) (t : s j ⟶ s i) (q : s i ⟶ X) (w : t ≫ q = 0),
      Epi q ∧ (ShortComplex.mk t q w).Exact := by
  obtain ⟨i, q, hq⟩ := hs X
  obtain ⟨j, r, hr⟩ := hs (kernel q)
  refine ⟨i, j, r ≫ kernel.ι q, q, by simp, hq, ?_⟩
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  convert hr
  simp [← cancel_mono (kernel.ι q)]

variable [PreservesFiniteColimits G]

/-- **Recognising an equivalence on a family of projective objects.** -/
theorem isEquivalence_of_projective_family {ι : Type*} (s : ι → C) [∀ i, Projective (s i)]
    [∀ i, Projective (G.obj (s i))]
    (hbij : ∀ i j, Function.Bijective (G.map : (s i ⟶ s j) → _))
    (hC : ∀ X : C, ∃ (i : ι) (q : s i ⟶ X), Epi q)
    (hD : ∀ Y : D, ∃ (i : ι) (q : G.obj (s i) ⟶ Y), Epi q) : G.IsEquivalence := by
  -- the functor is bijective on morphisms out of the family
  have key (i : ι) (X : C) : Function.Bijective (G.map : (s i ⟶ X) → _) := by
    obtain ⟨j, l, t, q, w, hq, hex⟩ := exists_exact_of_forall_exists_epi hC X
    refine ⟨(injective_iff_map_eq_zero G.mapAddHom).2 fun f hf => ?_, fun φ => ?_⟩
    · have hG := hex.map_of_epi_of_preservesCokernel G hq inferInstance
      have h0 : G.map (Projective.factorThru f q) ≫ G.map q = 0 := by
        rw [← G.map_comp, Projective.factorThru_comp]
        exact hf
      obtain ⟨a, ha⟩ := (hbij i l).2 (hG.liftFromProjective _ h0)
      have ht : a ≫ t = Projective.factorThru f q := (hbij i j).1 (by
        rw [G.map_comp, ha]
        exact hG.liftFromProjective_comp _ h0)
      rw [← Projective.factorThru_comp f q, ← ht, Category.assoc, w, comp_zero]
    · obtain ⟨a, ha⟩ := (hbij i j).2 (Projective.factorThru φ (G.map q))
      exact ⟨a ≫ q, by rw [G.map_comp, ha, Projective.factorThru_comp]⟩
  have : G.Faithful := ⟨fun {X Y f g} h => by
    obtain ⟨i, q, hq⟩ := hC X
    rw [← cancel_epi q]
    exact (key i Y).1 (by rw [G.map_comp, G.map_comp, h])⟩
  have : G.Full := ⟨fun {X Y} φ => by
    obtain ⟨i, j, t, q, w, hq, hex⟩ := exists_exact_of_forall_exists_epi hC X
    obtain ⟨a, ha⟩ := (key i Y).2 (G.map q ≫ φ)
    have ht : t ≫ a = 0 := (key j Y).1 (by
      rw [G.map_comp, ha, ← G.map_comp_assoc, w, G.map_zero, G.map_zero, zero_comp])
    refine ⟨hex.desc a ht, ?_⟩
    rw [← cancel_epi (G.map q), ← G.map_comp, ← ha]
    exact congrArg _ (hex.g_desc a ht)⟩
  have : G.EssSurj := ⟨fun Y => by
    obtain ⟨i, j, t, q, w, hq, hex⟩ := exists_exact_of_forall_exists_epi hD Y
    obtain ⟨a, rfl⟩ := (hbij j i).2 t
    exact ⟨cokernel a, ⟨PreservesCokernel.iso G a ≪≫
      (cokernelIsCokernel (G.map a)).coconePointUniqueUpToIso hex.gIsCokernel⟩⟩⟩
  exact { }

attribute [local instance] Abelian.hasFiniteBiproducts

omit [PreservesFiniteColimits G] in
/-- An additive functor that is bijective on the morphisms between the members of two finite
families is bijective on the morphisms between their direct sums. -/
theorem bijective_map_biproduct {m n : ℕ} (f : Fin m → C) (g : Fin n → C)
    (h : ∀ i j, Function.Bijective (G.map : (f i ⟶ g j) → _)) :
    Function.Bijective (G.map : (⨁ f ⟶ ⨁ g) → _) := by
  refine ⟨(injective_iff_map_eq_zero G.mapAddHom).2 fun t ht => ?_, fun φ => ?_⟩
  · have ht : G.map t = 0 := ht
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => (h i j).1 ?_
    simp [ht]
  · choose a ha using fun (i : Fin m) (j : Fin n) =>
      (h i j).2 (G.map (biproduct.ι f i) ≫ φ ≫ G.map (biproduct.π g j))
    refine ⟨biproduct.matrix a, ?_⟩
    have h1 {l : ℕ} (x : Fin l → C) : 𝟙 (G.obj (⨁ x)) =
        ∑ i, G.map (biproduct.π x i) ≫ G.map (biproduct.ι x i) := by
      rw [← G.map_id, ← biproduct.total, G.map_sum]
      simp
    have h2 (ψ : G.obj (⨁ f) ⟶ G.obj (⨁ g)) : ψ = ∑ i, ∑ j, G.map (biproduct.π f i) ≫
        (G.map (biproduct.ι f i) ≫ ψ ≫ G.map (biproduct.π g j)) ≫ G.map (biproduct.ι g j) := by
      conv_lhs => rw [← Category.id_comp ψ, ← Category.comp_id ψ, h1 f, h1 g]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      exact Finset.sum_comm
    rw [h2 (G.map _), h2 φ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← ha, ← G.map_comp, ← G.map_comp, biproduct.matrix_π, biproduct.ι_desc]

/-- If a projective object `Z` detects zero objects, every object with finitely generated morphisms
from `Z` is a quotient of a finite direct sum of copies of `Z`. -/
theorem exists_epi_of_projective_detecting (k : Type w) [Field k] [Linear k C] {Z : C}
    [Projective Z] (hZ : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) (X : C)
    [Module.Finite k (Z ⟶ X)] : ∃ (n : ℕ) (q : (⨁ fun _ : Fin n => Z) ⟶ X), Epi q := by
  let b := Module.finBasis k (Z ⟶ X)
  refine ⟨_, biproduct.desc b, Preadditive.epi_of_isZero_cokernel _ (hZ _ fun g => ?_)⟩
  rw [← Projective.factorThru_comp g (cokernel.π (biproduct.desc b)),
    ← b.sum_repr (Projective.factorThru g _), Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Linear.smul_comp, ← biproduct.ι_desc b i, Category.assoc, cokernel.condition, comp_zero,
    smul_zero]

/-- **Recognising an equivalence at a projective generator.** Let `G` be a right exact additive
functor between linear abelian categories with finite-dimensional morphism spaces. If `Z` and
`G.obj Z` are projective and detect zero objects and `G` is bijective on the endomorphisms of `Z`,
then `G` is an equivalence. -/
theorem isEquivalence_of_projective_generator (k : Type w) [Field k] [Linear k C] [Linear k D]
    (hC : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hD : ∀ X Y : D, Module.Finite k (X ⟶ Y)) {Z : C}
    [Projective Z] (hZ : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) [Projective (G.obj Z)]
    (hGZ : ∀ X : D, (∀ g : G.obj Z ⟶ X, g = 0) → IsZero X)
    (hbij : Function.Bijective (G.map : (Z ⟶ Z) → _)) : G.IsEquivalence := by
  let e (n : ℕ) : (⨁ fun _ : Fin n => G.obj Z) ≅ G.obj (⨁ fun _ : Fin n => Z) :=
    (G.mapBiproduct _).symm
  have (n : ℕ) : Projective (⨁ fun _ : Fin n => Z) := projective_biproduct _
  have (n : ℕ) : Projective (G.obj (⨁ fun _ : Fin n => Z)) :=
    Projective.of_iso (e n) (projective_biproduct _)
  refine isEquivalence_of_projective_family G (fun n : ℕ => ⨁ fun _ : Fin n => Z)
    (fun m n => bijective_map_biproduct G _ _ fun _ _ => hbij)
    (fun X => exists_epi_of_projective_detecting k hZ X) fun Y => ?_
  obtain ⟨n, q, hq⟩ := exists_epi_of_projective_detecting k hGZ Y
  exact ⟨n, (e n).inv ≫ q, epi_comp _ _⟩

section Transformation

variable {D : Type u'} [Category.{v'} D] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  (α : F ⟶ G)

/-- A natural transformation between additive functors that is an isomorphism at the members of a
finite family is an isomorphism at their direct sum. -/
theorem isIso_app_biproduct {n : ℕ} (s : Fin n → C) [∀ i, IsIso (α.app (s i))] :
    IsIso (α.app (⨁ s)) := by
  refine ⟨∑ i, G.map (biproduct.π s i) ≫ inv (α.app (s i)) ≫ F.map (biproduct.ι s i), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← α.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp]
    rw [← F.map_sum, biproduct.total, F.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc,
      ← G.map_comp]
    rw [← G.map_sum, biproduct.total, G.map_id]

/-- A natural transformation between right exact functors is an isomorphism if it is one at a
projective generator. -/
theorem isIso_of_isIso_app_projective (k : Type w) [Field k] [Linear k C]
    (hC : ∀ X Y : C, Module.Finite k (X ⟶ Y)) [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] {Z : C} [Projective Z]
    (hZ : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) [IsIso (α.app Z)] : IsIso α := by
  have (n : ℕ) : IsIso (α.app (⨁ fun _ : Fin n => Z)) := isIso_app_biproduct α _
  have key (X : C) : IsIso (α.app X) := by
    obtain ⟨i, j, t, q, w, hq, hex⟩ := exists_exact_of_forall_exists_epi
      (fun X => exists_epi_of_projective_detecting k hZ X) X
    let hF := isColimitCoforkMapOfIsColimit' F w hex.gIsCokernel
    let hG := isColimitCoforkMapOfIsColimit' G w hex.gIsCokernel
    have ht : G.map t ≫ inv (α.app _) = inv (α.app _) ≫ F.map t := by
      rw [IsIso.comp_inv_eq, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc]
    obtain ⟨β, hβ⟩ := CokernelCofork.IsColimit.desc' hG (inv (α.app _) ≫ F.map q) (by
      rw [reassoc_of% ht, ← F.map_comp, w, F.map_zero, comp_zero])
    have hβ : G.map q ≫ β = inv (α.app _) ≫ F.map q := hβ
    refine ⟨β, Cofork.IsColimit.hom_ext hF ?_, Cofork.IsColimit.hom_ext hG ?_⟩
    · change F.map q ≫ α.app X ≫ β = F.map q ≫ 𝟙 _
      rw [α.naturality_assoc, hβ, IsIso.hom_inv_id_assoc, Category.comp_id]
    · change G.map q ≫ β ≫ α.app X = G.map q ≫ 𝟙 _
      rw [reassoc_of% hβ, α.naturality, IsIso.inv_hom_id_assoc, Category.comp_id]
  exact NatIso.isIso_of_isIso_app α

end Transformation

end TensorCat
