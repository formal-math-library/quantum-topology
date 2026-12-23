import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Adjoints of linear functors out of semisimple categories with a generator

Let every object of a linear abelian category `C` be projective and let every identity be a sum of
composites through one object `U`, as in a semisimple category with finitely many simple objects,
and let the spaces of morphisms of `C` be finite-dimensional. Then every linear functor out of `C`
into a linear category with finite-dimensional spaces of morphisms has adjoints on both sides, is
right exact, and its adjoints are linear.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

section Exact

variable {E : Type u₂} [Category.{v₂} E] [Abelian E]

/-- An additive functor is right exact if all objects of its source are projective. -/
theorem preservesFiniteColimits_of_forall_projective (hC : ∀ X : C, Projective X) (F : C ⥤ E)
    [F.Additive] : PreservesFiniteColimits F :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2 fun S hS ↦ by
    have := hS.epi_g
    have := hC S.X₃
    have := ((ShortComplex.Splitting.ofExactOfSection S hS.exact
      (Projective.factorThru (𝟙 _) S.g)
          (Projective.factorThru_comp _ _) hS.mono_f).map F).shortExact
    exact ⟨this.exact, this.epi_g⟩

end Exact

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- A linear functor out of a semisimple category with a generator has a right adjoint. -/
theorem isLeftAdjoint_of_forall_projective (hC : ∀ X : C, Projective X) (U : C)
    (hU : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ U)) (s : Fin n → (U ⟶ X)), ∑ i, p i ≫ s i = 𝟙 X)
    (F : C ⥤ D) [F.Additive] [F.Linear k] : F.IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun Y ↦ ?_
  have := Abelian.hasFiniteBiproducts (C := C)
  let b := Module.finBasis k (F.obj U ⟶ Y)
  let R₀ : C := ⨁ fun _ : Fin (Module.finrank k (F.obj U ⟶ Y)) ↦ U
  let ev : F.obj R₀ ⟶ Y := ∑ i, F.map (biproduct.π _ i) ≫ b i
  have hι : ∀ i, F.map (biproduct.ι (fun _ : Fin (Module.finrank k (F.obj U ⟶ Y)) ↦ U) i) ≫ ev =
      b i := fun i ↦ by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j _ hj
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ hj.symm, F.map_zero, zero_comp]
    · simp
  let K : Submodule k (U ⟶ R₀) :=
    LinearMap.ker ((Linear.rightComp k (F.obj U) ev) ∘ₗ F.mapLinearMap k)
  let c := Module.finBasis k K
  let f : (⨁ fun _ : Fin (Module.finrank k K) ↦ U) ⟶ R₀ := biproduct.desc fun j ↦ (c j : U ⟶ R₀)
  have hf : F.map f ≫ ev = 0 := by
    have hc : ∀ j, F.map (c j : U ⟶ R₀) ≫ ev = 0 := fun j ↦ LinearMap.mem_ker.1 (c j).2
    rw [show f = ∑ j, biproduct.π _ j ≫ (c j : U ⟶ R₀) from biproduct.desc_eq, F.map_sum,
      Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [F.map_comp, Category.assoc, hc, comp_zero]
  let π := cokernel.π f
  have hR := hC (cokernel f)
  have hI := hC (Abelian.image f)
  let σ : cokernel f ⟶ R₀ := Projective.factorThru (𝟙 _) π
  have hσ : σ ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let r : R₀ ⟶ Abelian.image f := kernel.lift π (𝟙 R₀ - π ≫ σ) (by simp [hσ])
  let q : Abelian.image f ⟶ _ := Projective.factorThru (𝟙 _) (Abelian.factorThruImage f)
  have hq : q ≫ f = Abelian.image.ι f :=
    calc q ≫ f = q ≫ Abelian.factorThruImage f ≫ Abelian.image.ι f := by rw [Abelian.image.fac]
      _ = _ := by rw [← Category.assoc, Projective.factorThru_comp, Category.id_comp]
  have hev : F.map π ≫ F.map σ ≫ ev = ev := by
    have : F.map (𝟙 R₀ - π ≫ σ) ≫ ev = 0 := by
      rw [← kernel.lift_ι π (𝟙 R₀ - π ≫ σ) (by simp [hσ])]
      change F.map (r ≫ Abelian.image.ι f) ≫ ev = 0
      rw [← hq, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hf, comp_zero, comp_zero]
    rw [F.map_sub, Preadditive.sub_comp, F.map_id, Category.id_comp, sub_eq_zero, F.map_comp,
      Category.assoc] at this
    exact this.symm
  have hkill : ∀ g : U ⟶ R₀, F.map g ≫ ev = 0 → g ≫ π = 0 := fun g hg ↦ by
    have hfc : ∀ j, (c j : U ⟶ R₀) ≫ π = 0 := fun j ↦ by
      have : biproduct.ι (fun _ : Fin (Module.finrank k K) ↦ U) j ≫ f ≫ π = 0 := by
        rw [cokernel.condition, comp_zero]
      rwa [biproduct.ι_desc_assoc] at this
    have h := congrArg (fun x : K ↦ ((Linear.rightComp k U π) (x : U ⟶ R₀)))
      (c.sum_repr ⟨g, LinearMap.mem_ker.2 hg⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Linear.rightComp_apply,
      hfc, smul_zero, Finset.sum_const_zero] at h
    exact h.symm
  let T : CostructuredArrow F Y := CostructuredArrow.mk (F.map σ ≫ ev)
  have hmap : ∀ {X : C} (g : F.obj X ⟶ Y), ∃ h : X ⟶ cokernel f, F.map h ≫ F.map σ ≫ ev = g := by
    intro X g
    obtain ⟨n, p, s, hps⟩ := hU X
    have hg : ∀ i, ∃ h : U ⟶ R₀, F.map h ≫ ev = F.map (s i) ≫ g := fun i ↦
      ⟨∑ j, b.repr (F.map (s i) ≫ g) j •
        biproduct.ι (fun _ : Fin (Module.finrank k (F.obj U ⟶ Y)) ↦ U) j, by
        rw [F.map_sum, Preadditive.sum_comp]
        simp only [F.map_smul, Linear.smul_comp, hι]
        exact b.sum_repr _⟩
    choose h hh using hg
    refine ⟨(∑ i, p i ≫ h i) ≫ π, ?_⟩
    rw [F.map_comp, Category.assoc, hev, F.map_sum, Preadditive.sum_comp]
    simp only [F.map_comp, Category.assoc, hh]
    simp only [← F.map_comp_assoc]
    rw [← Preadditive.sum_comp, ← F.map_sum, hps, F.map_id, Category.id_comp]
  have huniq : ∀ {X : C} (h : X ⟶ cokernel f), F.map h ≫ F.map σ ≫ ev = 0 → h = 0 := by
    intro X h hh
    obtain ⟨n, p, s, hps⟩ := hU X
    have : ∀ i, s i ≫ h = 0 := fun i ↦ by
      have h0 := hkill ((s i ≫ h) ≫ σ) (by
        rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hh, comp_zero])
      rwa [Category.assoc, hσ, Category.comp_id] at h0
    rw [← Category.id_comp h, ← hps, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Category.assoc, this, comp_zero]
  have ht : IsTerminal T := IsTerminal.ofUniqueHom
    (fun A ↦ CostructuredArrow.homMk (hmap A.hom).choose (hmap A.hom).choose_spec)
    fun A m ↦ by
      refine CostructuredArrow.hom_ext _ _ (sub_eq_zero.1 (huniq _ ?_))
      rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero]
      exact (CostructuredArrow.w m).trans (hmap A.hom).choose_spec.symm
  exact ht.hasTerminal

/-- A linear functor out of a semisimple category with a generator has a left adjoint. -/
theorem isRightAdjoint_of_forall_projective (hC : ∀ X : C, Projective X) (U : C)
    (hU : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ U)) (s : Fin n → (U ⟶ X)), ∑ i, p i ≫ s i = 𝟙 X)
    (F : C ⥤ D) [F.Additive] [F.Linear k] : F.IsRightAdjoint := by
  refine isRightAdjoint_iff_hasInitial_structuredArrow.2 fun Y ↦ ?_
  have := Abelian.hasFiniteBiproducts (C := C)
  let b := Module.finBasis k (Y ⟶ F.obj U)
  let R₀ : C := ⨁ fun _ : Fin (Module.finrank k (Y ⟶ F.obj U)) ↦ U
  let co : Y ⟶ F.obj R₀ :=
    ∑ i, b i ≫ F.map
      (biproduct.ι (fun _ : Fin (Module.finrank k (Y ⟶ F.obj U)) ↦ U) i)
  have hπ : ∀ i, co ≫ F.map (biproduct.π (fun _ : Fin (Module.finrank k (Y ⟶ F.obj U)) ↦ U) i) =
      b i := fun i ↦ by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ hj, F.map_zero, comp_zero]
    · simp
  let K : Submodule k (R₀ ⟶ U) :=
    LinearMap.ker ((Linear.leftComp k (F.obj U) co) ∘ₗ F.mapLinearMap k)
  let c := Module.finBasis k K
  let f : R₀ ⟶ ⨁ fun _ : Fin (Module.finrank k K) ↦ U := biproduct.lift fun j ↦ (c j : R₀ ⟶ U)
  have hf : co ≫ F.map f = 0 := by
    have hc : ∀ j, co ≫ F.map (c j : R₀ ⟶ U) = 0 := fun j ↦ LinearMap.mem_ker.1 (c j).2
    rw [show f = ∑ j, (c j : R₀ ⟶ U) ≫
        biproduct.ι (fun _ : Fin (Module.finrank k K) ↦ U) j from biproduct.lift_eq, F.map_sum,
      Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [F.map_comp, ← Category.assoc, hc, zero_comp]
  let ι := kernel.ι f
  have hQ := hC (cokernel ι)
  let s' : cokernel ι ⟶ R₀ := Projective.factorThru (𝟙 _) (cokernel.π ι)
  have hs : s' ≫ cokernel.π ι = 𝟙 _ := Projective.factorThru_comp _ _
  let ρ : R₀ ⟶ kernel f := Abelian.monoLift ι (𝟙 R₀ - cokernel.π ι ≫ s') (by simp [hs])
  have hρι : ρ ≫ ι = 𝟙 R₀ - cokernel.π ι ≫ s' := Abelian.monoLift_comp _ _ _
  have hρ : ι ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hρι, Preadditive.comp_sub, Category.comp_id,
      cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
  have hco : co ≫ F.map ρ ≫ F.map ι = co := by
    let u : cokernel ι ⟶ _ := cokernel.desc ι f (kernel.condition f)
    have : Mono u := inferInstanceAs (Mono (Abelian.factorThruCoimage f))
    have hI := hC (cokernel u)
    let t : cokernel u ⟶ _ := Projective.factorThru (𝟙 _) (cokernel.π u)
    have ht : t ≫ cokernel.π u = 𝟙 _ := Projective.factorThru_comp _ _
    let v : _ ⟶ cokernel ι := Abelian.monoLift u (𝟙 _ - cokernel.π u ≫ t) (by simp [ht])
    have hv : u ≫ v = 𝟙 _ := by
      rw [← cancel_mono u, Category.assoc, Abelian.monoLift_comp, Preadditive.comp_sub,
        Category.comp_id, cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
    have h : cokernel.π ι ≫ s' = f ≫ v ≫ s' := by
      calc cokernel.π ι ≫ s' = cokernel.π ι ≫ (u ≫ v) ≫ s' := by rw [hv, Category.id_comp]
        _ = f ≫ v ≫ s' := by simp [u]
    rw [← F.map_comp, hρι, F.map_sub, Preadditive.comp_sub, F.map_id, Category.comp_id, h,
      F.map_comp, ← Category.assoc, hf, zero_comp, sub_zero]
  have hkill : ∀ g : R₀ ⟶ U, co ≫ F.map g = 0 → ι ≫ g = 0 := fun g hg ↦ by
    have hfc : ∀ j, ι ≫ (c j : R₀ ⟶ U) = 0 := fun j ↦ by
      have : (ι ≫ f) ≫ biproduct.π (fun _ : Fin (Module.finrank k K) ↦ U) j = 0 := by
        rw [kernel.condition, zero_comp]
      rwa [Category.assoc, biproduct.lift_π] at this
    have h := congrArg (fun x : K ↦ ((Linear.leftComp k U ι) (x : R₀ ⟶ U)))
      (c.sum_repr ⟨g, LinearMap.mem_ker.2 hg⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Linear.leftComp_apply,
      hfc, smul_zero, Finset.sum_const_zero] at h
    exact h.symm
  let T : StructuredArrow Y F := StructuredArrow.mk (co ≫ F.map ρ)
  have hmap : ∀ {X : C} (g : Y ⟶ F.obj X), ∃ h : kernel f ⟶ X, (co ≫ F.map ρ) ≫ F.map h = g := by
    intro X g
    obtain ⟨n, p, s, hps⟩ := hU X
    have hg : ∀ i, ∃ h : R₀ ⟶ U, co ≫ F.map h = g ≫ F.map (p i) := fun i ↦
      ⟨∑ j, b.repr (g ≫ F.map (p i)) j •
        biproduct.π (fun _ : Fin (Module.finrank k (Y ⟶ F.obj U)) ↦ U) j, by
        rw [F.map_sum, Preadditive.comp_sum]
        simp only [F.map_smul, Linear.comp_smul, hπ]
        exact b.sum_repr _⟩
    choose h hh using hg
    refine ⟨ι ≫ ∑ i, h i ≫ s i, ?_⟩
    rw [F.map_comp, Category.assoc, ← Category.assoc (F.map ρ), ← Category.assoc co, hco,
      F.map_sum, Preadditive.comp_sum]
    simp only [F.map_comp, ← Category.assoc, hh]
    simp only [Category.assoc, ← F.map_comp]
    rw [← Preadditive.comp_sum, ← F.map_sum, hps, F.map_id, Category.comp_id]
  have huniq : ∀ {X : C} (h : kernel f ⟶ X), (co ≫ F.map ρ) ≫ F.map h = 0 → h = 0 := by
    intro X h hh
    obtain ⟨n, p, s, hps⟩ := hU X
    have : ∀ i, h ≫ p i = 0 := fun i ↦ by
      have h0 := hkill (ρ ≫ h ≫ p i) (by
        rw [F.map_comp, ← Category.assoc, F.map_comp, ← Category.assoc, hh, zero_comp])
      rwa [← Category.assoc, hρ, Category.id_comp] at h0
    rw [← Category.comp_id h, ← hps, Preadditive.comp_sum]
    simp [reassoc_of% this]
  have ht : IsInitial T := IsInitial.ofUniqueHom
    (fun A ↦ StructuredArrow.homMk (hmap A.hom).choose (hmap A.hom).choose_spec)
    fun A m ↦ by
      refine StructuredArrow.hom_ext _ _ (sub_eq_zero.1 (huniq _ ?_))
      rw [F.map_sub, Preadditive.comp_sub, sub_eq_zero]
      exact (StructuredArrow.w m).trans (hmap A.hom).choose_spec.symm
  exact ht.hasInitial

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
/-- A right adjoint of a linear functor is linear. -/
theorem linear_of_rightAdjoint {F : C ⥤ D} [F.Additive] [F.Linear k] {G : D ⥤ C} [G.Additive]
    (adj : F ⊣ G) : G.Linear k where
  map_smul {X Y} f r := by
    apply (adj.homEquiv _ _).symm.injective
    simp [adj.homEquiv_counit, Linear.comp_smul]

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
/-- A left adjoint of a linear functor is linear. -/
theorem linear_of_leftAdjoint {F : C ⥤ D} [F.Additive] [F.Linear k] {G : D ⥤ C} [G.Additive]
    (adj : G ⊣ F) : G.Linear k where
  map_smul {X Y} f r := by
    apply (adj.homEquiv _ _).injective
    simp [adj.homEquiv_unit, Linear.smul_comp]

end Canon
