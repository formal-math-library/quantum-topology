import Canon.Other.Proofs.Category.RightExactLinear
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Right exact functors out of a category with a projective generator

Let `U` be a projective object of a linear abelian category such that every object is a quotient
of a finite sum of copies of it. An object `Y` of a linear abelian category with a linear action
of the endomorphisms of `U` is the value at `U` of a right exact linear functor, which takes `X`
to the tensor product of the morphisms from `U` to `X` with `Y` over the endomorphisms of `U`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] [Linear k A] {U : C} {Y : A}

/-- A linear family of morphisms out of `Y`, indexed by the morphisms out of `U` and equivariant
for the endomorphisms of `U`. -/
private def IsEquivariant (φ : (U ⟶ U) →ₗ[k] (Y ⟶ Y)) {X : C} {Z : A}
    (ψ : (U ⟶ X) →ₗ[k] (Y ⟶ Z)) : Prop :=
  ∀ r t, ψ (r ≫ t) = φ r ≫ ψ t

/-- Every object has a universal equivariant family. -/
private theorem exists_universal_family [Projective U]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Z : C} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (φ : (U ⟶ U) →ₗ[k] (Y ⟶ Y)) (hmul : ∀ r r', φ (r ≫ r') = φ r ≫ φ r') (hone : φ (𝟙 U) = 𝟙 Y)
    (X : C) :
    ∃ (Q : A) (θ : (U ⟶ X) →ₗ[k] (Y ⟶ Q)), IsEquivariant φ θ ∧
      ∀ (Z : A) (ψ : (U ⟶ X) →ₗ[k] (Y ⟶ Z)), IsEquivariant φ ψ →
        ∃! u : Q ⟶ Z, ∀ t, θ t ≫ u = ψ t := by
  have := Abelian.hasFiniteBiproducts (C := C)
  have := Abelian.hasFiniteBiproducts (C := A)
  obtain ⟨m, s, hs⟩ := hgen X
  let F : C := ⨁ fun _ : Fin m ↦ U
  let e : F ⟶ X := biproduct.desc s
  have : Epi e := ⟨fun f g hfg ↦ hs f g fun i ↦ by
    simpa [e] using congrArg (biproduct.ι (fun _ : Fin m ↦ U) i ≫ ·) hfg⟩
  obtain ⟨p, c, hc⟩ := hgen (kernel e)
  let a : Fin p → (U ⟶ F) := fun j ↦ c j ≫ kernel.ι e
  let ι : Fin m → (Y ⟶ ⨁ fun _ : Fin m ↦ Y) := biproduct.ι _
  -- the image of a morphism into the free object
  let T : (U ⟶ F) →ₗ[k] (Y ⟶ ⨁ fun _ : Fin m ↦ Y) :=
    ∑ i, (Linear.rightComp k Y (ι i)) ∘ₗ φ ∘ₗ
      (Linear.rightComp k U (biproduct.π (fun _ : Fin m ↦ U) i))
  have hT : ∀ r t, T (r ≫ t) = φ r ≫ T t := fun r t ↦ by
    simp [T, LinearMap.sum_apply, Preadditive.comp_sum, hmul]
  let d : (⨁ fun _ : Fin p ↦ Y) ⟶ ⨁ fun _ : Fin m ↦ Y := biproduct.desc fun j ↦ T (a j)
  let q := cokernel.π d
  have hTa : ∀ j, T (a j) ≫ q = 0 := fun j ↦ by
    have : biproduct.ι (fun _ : Fin p ↦ Y) j ≫ d ≫ q = 0 := by
      rw [cokernel.condition, comp_zero]
    rwa [biproduct.ι_desc_assoc] at this
  have hker : ∀ g : U ⟶ F, g ≫ e = 0 → T g ≫ q = 0 := fun g hg ↦ by
    have : Epi (biproduct.desc c) := ⟨fun f g hfg ↦ hc f g fun i ↦ by
      simpa using congrArg (biproduct.ι (fun _ : Fin p ↦ U) i ≫ ·) hfg⟩
    obtain ⟨h, hh⟩ : ∃ h : U ⟶ ⨁ fun _ : Fin p ↦ U, h ≫ biproduct.desc c = kernel.lift e g hg :=
      ⟨_, Projective.factorThru_comp _ _⟩
    have : g = ∑ j, (h ≫ biproduct.π (fun _ : Fin p ↦ U) j) ≫ a j := by
      rw [← kernel.lift_ι e g hg, ← hh, biproduct.desc_eq, Preadditive.comp_sum,
        Preadditive.sum_comp]
      simp [a]
    rw [this, map_sum, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hT, Category.assoc, hTa, comp_zero]
  let L : (U ⟶ X) → (U ⟶ F) := fun t ↦ Projective.factorThru t e
  have hL : ∀ t, L t ≫ e = t := fun t ↦ Projective.factorThru_comp t e
  have hwd : ∀ g g' : U ⟶ F, g ≫ e = g' ≫ e → T g ≫ q = T g' ≫ q := fun g g' h ↦ by
    rw [← sub_eq_zero, ← Preadditive.sub_comp, ← map_sub]
    exact hker _ (by rw [Preadditive.sub_comp, h, sub_self])
  let θ : (U ⟶ X) →ₗ[k] (Y ⟶ cokernel d) :=
    { toFun := fun t ↦ T (L t) ≫ q
      map_add' := fun t t' ↦ by
        rw [← Preadditive.add_comp, ← map_add]
        exact hwd _ _ (by rw [Preadditive.add_comp, hL, hL, hL])
      map_smul' := fun r t ↦ by
        rw [RingHom.id_apply, ← Linear.smul_comp, ← map_smul]
        exact hwd _ _ (by rw [Linear.smul_comp, hL, hL]) }
  have hθ : IsEquivariant φ θ := fun r t ↦ by
    change T (L (r ≫ t)) ≫ q = φ r ≫ T (L t) ≫ q
    rw [← Category.assoc, ← hT]
    exact hwd _ _ (by rw [Category.assoc, hL, hL])
  refine ⟨cokernel d, θ, hθ, fun Z ψ hψ ↦ ?_⟩
  let b : (⨁ fun _ : Fin m ↦ Y) ⟶ Z := biproduct.desc fun i ↦ ψ (s i)
  have hTb : ∀ g : U ⟶ F, T g ≫ b = ψ (g ≫ e) := fun g ↦ by
    have hg : g ≫ e = ∑ i, (g ≫ biproduct.π (fun _ : Fin m ↦ U) i) ≫ s i := by
      simp [e, biproduct.desc_eq, Preadditive.comp_sum]
    simp only [hg, T, b, ι, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
      Preadditive.sum_comp, map_sum, Category.assoc, biproduct.ι_desc, ← hψ _ _]
  let u : cokernel d ⟶ Z := cokernel.desc d b (biproduct.hom_ext' _ _ fun j ↦ by
    rw [biproduct.ι_desc_assoc, hTb, Category.assoc, kernel.condition, comp_zero, map_zero,
      comp_zero])
  refine ⟨u, fun t ↦ ?_, fun u' hu' ↦ ?_⟩
  · change (T (L t) ≫ q) ≫ u = ψ t
    rw [Category.assoc, cokernel.π_desc, hTb, hL]
  · refine coequalizer.hom_ext ?_
    refine (biproduct.hom_ext' _ _ fun i ↦ ?_).trans (cokernel.π_desc d b _).symm
    have hTi : T (biproduct.ι (fun _ : Fin m ↦ U) i) = φ (𝟙 U) ≫ ι i := by
      classical
      simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply]
      rw [Finset.sum_eq_single i]
      · rw [biproduct.ι_π_self]
      · intro j _ hj
        rw [biproduct.ι_π_ne _ hj.symm, map_zero, zero_comp]
      · simp
    have h1 : φ (𝟙 U) ≫ ι i ≫ q ≫ u' = ψ (s i) := by
      rw [← hu' (s i), ← Category.assoc, ← hTi]
      change _ = (T (L (s i)) ≫ q) ≫ u'
      rw [← Category.assoc, hwd _ (L (s i)) (by rw [hL]; exact biproduct.ι_desc _ _)]
    rw [biproduct.ι_desc, ← h1, hone, Category.id_comp]

/-- An object with a linear action of the endomorphisms of a projective generator is the value
there of a right exact linear functor. -/
theorem exists_functor_of_projective_generator [Projective U]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Z : C} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (φ : (U ⟶ U) →ₗ[k] (Y ⟶ Y)) (hmul : ∀ r r', φ (r ≫ r') = φ r ≫ φ r')
    (hone : φ (𝟙 U) = 𝟙 Y) :
    ∃ (G : C ⥤ A) (i : G.obj U ≅ Y), IsRightExactLinear k G ∧
      ∀ r : U ⟶ U, G.map r ≫ i.hom = i.hom ≫ φ r := by
  choose Q θ hθ huniv using exists_universal_family hgen φ hmul hone
  have hext : ∀ {X : C} {Z : A} (u u' : Q X ⟶ Z), (∀ t, θ X t ≫ u = θ X t ≫ u') → u = u' :=
    fun {X Z} u u' h ↦ (huniv X Z ((Linear.rightComp k Y u') ∘ₗ θ X) fun r t ↦ by
      simp [hθ X r t]).unique h fun _ ↦ rfl
  have hmap : ∀ {X X' : C} (g : X ⟶ X'), ∃ u : Q X ⟶ Q X', ∀ t, θ X t ≫ u = θ X' (t ≫ g) :=
    fun {X X'} g ↦ (huniv X (Q X') ((θ X') ∘ₗ Linear.rightComp k U g) fun r t ↦ by
      simp [← hθ X' r (t ≫ g)]).exists
  choose M hM using @hmap
  let G : C ⥤ A :=
    { obj := Q
      map := M
      map_id := fun X ↦ hext _ _ fun t ↦ by rw [hM, Category.comp_id, Category.comp_id]
      map_comp := fun f g ↦ hext _ _ fun t ↦ by
        rw [hM, ← Category.assoc (θ _ t), hM, hM, Category.assoc] }
  have : G.Additive := ⟨fun {X X' f g} ↦ hext _ _ fun t ↦ by
    change θ X t ≫ M (f + g) = θ X t ≫ (M f + M g)
    rw [hM, Preadditive.comp_add, Preadditive.comp_add, hM, hM, map_add]⟩
  have : G.Linear k := ⟨fun {X X'} f r ↦ hext _ _ fun t ↦ by
    change θ X t ≫ M (r • f) = θ X t ≫ (r • M f)
    rw [hM, Linear.comp_smul, Linear.comp_smul, hM, map_smul]⟩
  have hexact : PreservesFiniteColimits G := by
    refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).2 fun S hS ↦ ?_
    have := hS.epi_g
    have := hS.mono_f
    let L : (U ⟶ S.X₃) → (U ⟶ S.X₂) := fun t ↦ Projective.factorThru t S.g
    have hL : ∀ t, L t ≫ S.g = t := fun t ↦ Projective.factorThru_comp t S.g
    have key : ∀ {Z : A} (u : Q S.X₂ ⟶ Z), M S.f ≫ u = 0 →
        ∀ g g', g ≫ S.g = g' ≫ S.g → θ S.X₂ g ≫ u = θ S.X₂ g' ≫ u := fun {Z} u hu g g' h ↦ by
      rw [← sub_eq_zero, ← Preadditive.sub_comp, ← map_sub,
        ← hS.exact.lift_f (g - g') (by rw [Preadditive.sub_comp, h, sub_self]), ← hM,
        Category.assoc, hu, comp_zero]
    have hdesc : ∀ {Z : A} (u : Q S.X₂ ⟶ Z), M S.f ≫ u = 0 →
        ∃ v, ∀ t, θ S.X₃ t ≫ v = θ S.X₂ (L t) ≫ u := fun {Z} u hu ↦
      (huniv S.X₃ Z
        { toFun := fun t ↦ θ S.X₂ (L t) ≫ u
          map_add' := fun t t' ↦ by
            rw [← Preadditive.add_comp, ← map_add]
            exact key u hu _ _ (by rw [Preadditive.add_comp, hL, hL, hL])
          map_smul' := fun r t ↦ by
            rw [RingHom.id_apply, ← Linear.smul_comp, ← map_smul]
            exact key u hu _ _ (by rw [Linear.smul_comp, hL, hL]) } fun r t ↦ by
        change θ S.X₂ (L (r ≫ t)) ≫ u = φ r ≫ θ S.X₂ (L t) ≫ u
        rw [← Category.assoc, ← hθ]
        exact key u hu _ _ (by rw [Category.assoc, hL, hL])).exists
    choose v hv using @hdesc
    have hcok := CokernelCofork.IsColimit.ofπ (f := (S.map G).f) (S.map G).g (S.map G).zero
      (fun {Z} u hu ↦ v u hu)
      (fun {Z} u hu ↦ hext _ _ fun t ↦ by
        change θ S.X₂ t ≫ M S.g ≫ v u hu = θ S.X₂ t ≫ u
        rw [← Category.assoc, hM]
        exact (hv u hu _).trans (key u hu _ _ (hL _)))
      (fun {Z} u hu m hm ↦ hext _ _ fun t ↦ by
        refine Eq.trans ?_ (hv u hu t).symm
        rw [← hm]
        change θ S.X₃ t ≫ m = θ S.X₂ (L t) ≫ M S.g ≫ m
        exact (congrArg (· ≫ m) ((hM S.g (L t)).trans (congrArg (θ S.X₃) (hL t)))).symm.trans
          (Category.assoc _ _ _))
    exact ⟨(ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).2 ⟨hcok⟩ |>.1,
      (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).2 ⟨hcok⟩ |>.2⟩
  obtain ⟨i, hi, -⟩ := huniv U Y φ hmul
  refine ⟨G, ⟨i, θ U (𝟙 U), hext _ _ fun t ↦ ?_, ?_⟩, ⟨inferInstance, inferInstance, hexact⟩,
    fun r ↦ hext _ _ fun t ↦ ?_⟩
  · rw [← Category.assoc, hi, Category.comp_id, ← hθ U t (𝟙 U), Category.comp_id]
  · rw [hi, hone]
  · change θ U t ≫ M r ≫ i = θ U t ≫ i ≫ φ r
    rw [← Category.assoc, hM, hi, hmul, ← Category.assoc, hi]

end Canon
