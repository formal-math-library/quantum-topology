import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Transformations of right exact functors out of a category with a projective generator

Let `U` be a projective object of an abelian category such that every object is a quotient of a
finite sum of copies of it. A natural transformation of right exact additive functors out of the
category is determined by its component at `U`, and every morphism there that commutes with the
endomorphisms of `U` extends to one.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] {U : C}

/-- The sum of `n` copies of `U`. -/
private noncomputable abbrev copies (U : C) (n : ℕ) : C :=
  have := Abelian.hasFiniteBiproducts (C := C)
  ⨁ fun _ : Fin n ↦ U

/-- Natural transformations out of a right exact functor agree if they agree at a projective
generator. -/
theorem natTrans_ext_of_generator {S T : C ⥤ A} [S.Additive] [PreservesFiniteColimits S]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Y : C} (f g : X ⟶ Y),
      (∀ i, s i ≫ f = s i ≫ g) → f = g) {η θ : S ⟶ T} (h : η.app U = θ.app U) : η = θ := by
  have := Abelian.hasFiniteBiproducts (C := C)
  ext X
  obtain ⟨n, s, hs⟩ := hgen X
  let e : copies U n ⟶ X := biproduct.desc s
  have : Epi e := ⟨fun f g hfg ↦ hs f g fun i ↦ by
    simpa [e] using congrArg (biproduct.ι (fun _ : Fin n ↦ U) i ≫ ·) hfg⟩
  rw [← cancel_epi (S.map e)]
  have he : S.map e = ∑ i, S.map (biproduct.π (fun _ : Fin n ↦ U) i) ≫ S.map (s i) := by
    simp only [← S.map_comp, ← S.map_sum]
    exact congrArg S.map biproduct.desc_eq
  simp [he, Preadditive.sum_comp, η.naturality, θ.naturality, h]

/-- A morphism at a projective generator that commutes with its endomorphisms extends to a
natural transformation of right exact functors. -/
theorem exists_natTrans_of_projective_generator {S T : C ⥤ A} [S.Additive] [T.Additive]
    [PreservesFiniteColimits S] [Projective U]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Y : C} (f g : X ⟶ Y),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (φ : S.obj U ⟶ T.obj U) (hφ : ∀ r : U ⟶ U, S.map r ≫ φ = φ ≫ T.map r) :
    ∃ η : S ⟶ T, η.app U = φ := by
  have := Abelian.hasFiniteBiproducts (C := C)
  choose n s hs using hgen
  have he : ∀ X, Epi (biproduct.desc (s X)) := fun X ↦ ⟨fun f g hfg ↦ hs X f g fun i ↦ by
    simpa using congrArg (biproduct.ι (fun _ : Fin (n X) ↦ U) i ≫ ·) hfg⟩
  -- the transformation on sums of copies
  let app : ∀ m, S.obj (copies U m) ⟶ T.obj (copies U m) := fun m ↦
    ∑ i, S.map (biproduct.π (fun _ : Fin m ↦ U) i) ≫ φ ≫
      T.map (biproduct.ι (fun _ : Fin m ↦ U) i)
  have hπ : ∀ m i, app m ≫ T.map (biproduct.π (fun _ : Fin m ↦ U) i) =
      S.map (biproduct.π (fun _ : Fin m ↦ U) i) ≫ φ := fun m i ↦ by
    simp only [app, Preadditive.sum_comp, Category.assoc, ← T.map_comp]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [biproduct.ι_π_ne _ hj]
    · simp
  have : ∀ m, Projective (copies U m) := fun m ↦
    ⟨fun g e _ ↦ ⟨biproduct.desc fun i ↦
        Projective.factorThru (biproduct.ι (fun _ : Fin m ↦ U) i ≫ g) e,
      biproduct.hom_ext' _ _ fun i ↦ by
        rw [biproduct.ι_desc_assoc, Projective.factorThru_comp]⟩⟩
  have ext' : ∀ {m : ℕ} {Z : A} (g g' : Z ⟶ T.obj (copies U m)),
      (∀ i, g ≫ T.map (biproduct.π (fun _ : Fin m ↦ U) i) =
        g' ≫ T.map (biproduct.π (fun _ : Fin m ↦ U) i)) → g = g' := fun g g' h ↦ by
    rw [← Category.comp_id g, ← Category.comp_id g', ← T.map_id, ← biproduct.total, T.map_sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [T.map_comp, reassoc_of% h i]
  have happ : ∀ {a b : ℕ} (f : copies U a ⟶ copies U b), S.map f ≫ app b = app a ≫ T.map f := by
    intro a b f
    refine ext' _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, hπ, ← T.map_comp, ← S.map_comp_assoc,
      show f ≫ biproduct.π (fun _ : Fin b ↦ U) i = ∑ j,
          biproduct.π (fun _ : Fin a ↦ U) j ≫
            (biproduct.ι (fun _ : Fin a ↦ U) j ≫ f ≫ biproduct.π (fun _ : Fin b ↦ U) i) by
        simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]]
    simp only [S.map_sum, T.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.map_comp, Category.assoc, hφ, T.map_comp (biproduct.π _ _), reassoc_of% hπ a j]
  have kill : ∀ X, S.map (kernel.ι (biproduct.desc (s X))) ≫ app (n X) ≫
      T.map (biproduct.desc (s X)) = 0 := fun X ↦ by
    let K := kernel (biproduct.desc (s X))
    have := he K
    rw [← cancel_epi (S.map (biproduct.desc (s K))), comp_zero, ← S.map_comp_assoc,
      reassoc_of% happ (biproduct.desc (s K) ≫ kernel.ι (biproduct.desc (s X))), ← T.map_comp,
      Category.assoc, kernel.condition, comp_zero, T.map_zero, comp_zero]
  have hcok : ∀ X, IsColimit ((CokernelCofork.ofπ _
      (kernel.condition (biproduct.desc (s X)))).map S) := fun X ↦ by
    have := he X
    exact CokernelCofork.mapIsColimit _
      ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel
        (ShortComplex.mk _ _ (kernel.condition (biproduct.desc (s X))))).1
        ⟨ShortComplex.exact_kernel _, he X⟩).some S
  choose η hη using fun X ↦
    (CokernelCofork.IsColimit.desc' (hcok X) (app (n X) ≫ T.map (biproduct.desc (s X))) (kill X))
      |> fun d ↦ (⟨d.1, d.2⟩ : ∃ d : S.obj X ⟶ T.obj X, S.map (biproduct.desc (s X)) ≫ d =
        app (n X) ≫ T.map (biproduct.desc (s X)))
  let α : S ⟶ T :=
    { app := η
      naturality := fun X Y f ↦ by
        have := he X
        have := he Y
        rw [← cancel_epi (S.map (biproduct.desc (s X))), ← S.map_comp_assoc,
          ← Projective.factorThru_comp (biproduct.desc (s X) ≫ f) (biproduct.desc (s Y)),
          S.map_comp, Category.assoc, hη, reassoc_of% happ _, ← T.map_comp,
          Projective.factorThru_comp, T.map_comp, reassoc_of% hη X] }
  refine ⟨α, ?_⟩
  have := he U
  rw [← cancel_epi (S.map (biproduct.desc (s U))), hη]
  have e : biproduct.desc (s U) = ∑ i, biproduct.π _ i ≫ s U i := biproduct.desc_eq
  rw [e, T.map_sum, S.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.map_comp, ← Category.assoc, hπ, Category.assoc, ← hφ, S.map_comp, Category.assoc]

/-- An isomorphism at a projective generator that commutes with its endomorphisms extends to a
natural isomorphism of right exact functors. -/
theorem exists_natIso_of_projective_generator {S T : C ⥤ A} [S.Additive] [T.Additive]
    [PreservesFiniteColimits S] [PreservesFiniteColimits T] [Projective U]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Y : C} (f g : X ⟶ Y),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (φ : S.obj U ≅ T.obj U) (hφ : ∀ r : U ⟶ U, S.map r ≫ φ.hom = φ.hom ≫ T.map r) :
    ∃ η : S ≅ T, η.hom.app U = φ.hom := by
  obtain ⟨η, hη⟩ := exists_natTrans_of_projective_generator hgen φ.hom hφ
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_projective_generator hgen φ.inv fun r ↦ by
    rw [← cancel_epi φ.hom, ← reassoc_of% hφ r, φ.hom_inv_id, φ.hom_inv_id_assoc,
      Category.comp_id]
  exact ⟨⟨η, θ, natTrans_ext_of_generator hgen (by simp [hη, hθ]),
    natTrans_ext_of_generator hgen (by simp [hη, hθ])⟩, hη⟩

end Canon
