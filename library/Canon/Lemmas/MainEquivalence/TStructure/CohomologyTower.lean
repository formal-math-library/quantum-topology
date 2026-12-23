import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.MainEquivalence.TStructure.LiftedTriangles
import Mathlib.Data.Int.LeastGreatest

/-!
# The tower of a bounded complex

A nonzero bounded complex is built from its cohomology in finitely many steps, which start with the
lowest degree that has cohomology.

## Main results

* `DerivedCategory.exists_tower`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **The first step of the tower.** The lowest cohomology maps to the complex, and the cone of this
map has the remaining cohomology. -/
theorem exists_lowest_step (X : DerivedCategory C) (n : ℤ) (hX : X.IsGE n) :
    ∃ Y : DerivedCategory C, Y.IsGE (n + 1) ∧
      (∃ (f : (singleFunctor C n).obj ((homologyFunctor C n).obj X) ⟶ X) (g : X ⟶ Y) (h : _),
        Triangle.mk f g h ∈ distTriang _) ∧
      ∀ i, n < i → Nonempty ((homologyFunctor C i).obj Y ≅ (homologyFunctor C i).obj X) := by
  obtain ⟨A, Y, hA, hY, f, g, h, hT⟩ := TStructure.t.exists_triangle X n (n + 1) rfl
  have hA : A.IsLE n := ⟨hA⟩
  have hY : Y.IsGE (n + 1) := ⟨hY⟩
  have h₁ (j : ℤ) (hj : n < j) : IsZero ((homologyFunctor C j).obj A) := isZero_of_isLE A n j hj
  have h₃ (j : ℤ) (hj : j ≤ n) : IsZero ((homologyFunctor C j).obj Y) :=
    isZero_of_isGE Y (n + 1) j (by lia)
  have hf (j : ℤ) (hj : j ≤ n) : Mono ((homologyFunctor C j).map f) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (j - 1) j).2 ((h₃ _ (by lia)).eq_of_src _ _)
  have hA' : A.IsGE n := (isGE_iff _ _).2 fun j hj =>
    have := hf j hj.le
    (isZero_of_isGE X n j hj).of_mono ((homologyFunctor C j).map f)
  have := hf n le_rfl
  have : Epi ((homologyFunctor C n).map f) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hT n).2 ((h₃ n le_rfl).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((homologyFunctor C n).map f)
  obtain ⟨e₀⟩ := nonempty_iso_single_homology A n
  let e : A ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) :=
    e₀ ≪≫ (singleFunctor C n).mapIso (asIso ((homologyFunctor C n).map f))
  refine ⟨Y, hY, exists_distTriang_of_isos e (Iso.refl _) (Iso.refl _) ⟨f, g, h, hT⟩,
    fun i hi => ?_⟩
  have : Mono ((homologyFunctor C i).map g) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2 ((h₁ i hi).eq_of_src _ _)
  have : Epi ((homologyFunctor C i).map g) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)).2 ((h₁ _ (by lia)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((homologyFunctor C i).map g)
  exact ⟨(asIso ((homologyFunctor C i).map g)).symm⟩

/-- **The tower of a bounded complex.** -/
theorem exists_tower {R : DerivedCategory C} (hb : TStructure.t.bounded R) (h0 : ¬ IsZero R) :
    ∃ (T : ℕ → DerivedCategory C) (n : ℕ) (a : ℤ), T 0 = R ∧ IsZero (T (n + 1)) ∧
      ¬ IsZero ((homologyFunctor C a).obj R) ∧ ∀ i : ℕ, (T i).IsGE (a + i) ∧
        ∃ (f : (singleFunctor C (a + i)).obj ((homologyFunctor C (a + i)).obj R) ⟶ T i)
          (g : T i ⟶ T (i + 1)) (h : _), Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨⟨a₀, ha₀⟩, b, hb⟩ := hb
  have hne : ∃ i, ¬ IsZero ((homologyFunctor C i).obj R) := by
    by_contra! h
    have := (isGE_iff R (b + 1)).2 fun i _ => h i
    exact h0 (TStructure.t.isZero R b (b + 1) (by lia))
  obtain ⟨a, ha, hmin⟩ := Int.exists_least_of_bdd ⟨a₀, fun i hi =>
    not_lt.1 fun h => hi (isZero_of_isGE R a₀ i h)⟩ hne
  have hR : R.IsGE a := (isGE_iff R a).2 fun i hi => not_not.1 fun h => hi.not_ge (hmin i h)
  choose Y hY hT e using exists_lowest_step (C := C)
  let T : ∀ i : ℕ, {X : DerivedCategory C // X.IsGE (a + i)} := Nat.rec ⟨R, by simpa using hR⟩
    fun i X => ⟨Y X.1 (a + i) X.2, by simpa [add_assoc] using hY X.1 (a + i) X.2⟩
  have hH (i : ℕ) : ∀ j : ℤ, a + i ≤ j →
      Nonempty ((homologyFunctor C j).obj (T i).1 ≅ (homologyFunctor C j).obj R) := by
    induction i with
    | zero => exact fun _ _ => ⟨Iso.refl _⟩
    | succ i ih =>
      intro j hj
      obtain ⟨e₁⟩ := e (T i).1 (a + i) (T i).2 j (by lia)
      exact (ih j (by lia)).map e₁.trans
  refine ⟨fun i => (T i).1, (b - a).toNat, a, rfl, ?_, ha, fun i => ⟨(T i).2, ?_⟩⟩
  · have h₁ := (T ((b - a).toNat + 1)).2
    have h₂ : (T ((b - a).toNat + 1)).1.IsLE b := (isLE_iff _ _).2 fun j hj => by
      by_cases h : a + ((b - a).toNat + 1 : ℕ) ≤ j
      · obtain ⟨e⟩ := hH _ j h
        exact (isZero_of_isLE R b j hj).of_iso e
      · exact isZero_of_isGE _ _ j (not_le.1 h)
    exact TStructure.t.isZero _ b (a + ((b - a).toNat + 1 : ℕ)) (by lia)
  · obtain ⟨e⟩ := hH i (a + i) le_rfl
    exact exists_distTriang_of_isos ((singleFunctor C (a + i)).mapIso e) (Iso.refl _) (Iso.refl _)
      (hT _ _ (T i).2)

end DerivedCategory
