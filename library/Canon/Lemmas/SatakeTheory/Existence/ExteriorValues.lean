import Canon.Lemmas.SatakeTheory.Existence.Joins.StratifiedMembers
import Canon.Lemmas.SatakeTheory.Existence.SeparateFunctor

/-!
# Exterior products of an algebra over one label

An algebra over one label extends to a functor on the tuples with separate labels.  If the members
of its tuples are universal images, this functor sends every map that only regroups labels to a
universal arrow: its values are exterior products of the algebra.

## Main results

* `SatakeTheory.StepAlgebra.isStronglyCocartesian_separateFunctor_map`: exterior products.
* `SatakeTheory.StepAlgebra.isExteriorFunctor_separateFunctor`: the values are families.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {p q : ℕ}

/-- One position of several steps. -/
theorem positionMap_steps (i : Fin q) : positionMap (steps.{w} q) i = singleStep i := by
  refine stepsHom_ext (fun a => Option.ext fun c => ?_) fun a a' =>
    iff_of_false (fun ⟨_, h⟩ => h) not_precedes_selectSteps
  rw [output_selectSteps]
  exact ⟨fun h => (eq_of_positionIndex h).symm, fun h => h ▸ positionIndex_self _ _⟩

/-- A map of steps in which every output has one input selects these inputs. -/
theorem exists_eq_selectSteps {g : steps.{w} p ⟶ steps q}
    (h : ∀ c, ∃! a, output g a = some c) : ∃ ε : Fin q ↪ Fin p, g = selectSteps ε := by
  choose ε hε hu using h
  refine ⟨⟨ε, fun c c' e => ?_⟩, stepsHom_ext (fun a => Option.ext fun c => ?_) fun a a' => ?_⟩
  · exact Option.some_injective _ ((hε c).symm.trans ((congrArg (output g) e).trans (hε c')))
  · rw [output_selectSteps]
    exact ⟨fun ha => (hu c a ha).symm, fun ha => ha ▸ hε c⟩
  · refine iff_of_false (fun hlt => ?_) not_precedes_selectSteps
    obtain ⟨c, ha, ha'⟩ := hlt.exists_output
    exact Precedes.irrefl a' (((hu c a ha).trans (hu c a' ha').symm) ▸ hlt)

namespace StepAlgebra

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} (A : StepAlgebra P)

/-- The product along one step alone is this member. -/
theorem map_selectSteps_comp (ε : Fin q ↪ Fin p) (i : Fin q) :
    A.map (selectSteps ε) ≫ A.member i = A.member (ε i) := by
  have : P.IsHomLift (singleStep (ε i)) (A.map (selectSteps ε) ≫ A.member i) :=
    selectSteps_singleStep ε i ▸ comp_isHomLift (A.isHomLift_map _) (A.isHomLift_member i)
  have := A.isHomLift_member (ε i)
  exact (A.isProduct_map (selectSteps ε) i).unique (.member (ε i)) (singleStep (ε i))

/-- **Some of several steps** are the universal image of all. -/
theorem isStronglyCocartesian_map_selectSteps (hP : HasMembers P) (himg : HasImages P)
    (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i))
    (ε : Fin q ↪ Fin p) : P.IsStronglyCocartesian (selectSteps ε) (A.map (selectSteps ε)) := by
  obtain ⟨F, φ, hφ⟩ := himg (selectSteps ε) (A.tuple p) (A.obj_tuple p)
  have hF : P.obj F = steps q := IsHomLift.codomain_eq P (selectSteps ε) φ
  choose E μ hμ using fun i : Fin q => himg (positionMap (steps q) i) F hF
  have hφμ : ∀ i, P.IsStronglyCocartesian (singleStep (ε i)) (φ ≫ μ i) := fun i => by
    have : P.IsStronglyCocartesian (singleStep i) (μ i) := positionMap_steps i ▸ hμ i
    exact selectSteps_singleStep ε i ▸ (inferInstance :
      P.IsStronglyCocartesian (selectSteps ε ≫ singleStep i) (φ ≫ μ i))
  have hm := fun {p : ℕ} (i : Fin p) => A.isHomLift_member i
  have hobj : P.obj A.obj = steps 1 := IsHomLift.codomain_eq P (singleStep (0 : Fin 1))
    (A.member (0 : Fin 1))
  obtain ⟨χ, hχ, e⟩ := exists_factor (g := 𝟙 _) hφ (ψ := A.map (selectSteps ε)) inferInstance
  choose τ hτ eτ using fun i => exists_factor (g := 𝟙 _) (hA (ε i)) (ψ := φ ≫ μ i)
    (have := (hφμ i).toIsHomLift; inferInstance)
  choose τ' hτ' eτ' using fun i => exists_factor (g := 𝟙 _) (hφμ i) (ψ := A.member (ε i))
    inferInstance
  have hμ' : ∀ i, P.IsHomLift (singleStep i) (μ i) := fun i =>
    positionMap_steps i ▸ (hμ i).toIsHomLift
  have hχm : ∀ i, φ ≫ χ ≫ A.member i = A.member (ε i) := fun i => by
    rw [← Category.assoc, e, A.map_selectSteps_comp]
  have hχμ : ∀ i, χ ≫ A.member i = μ i ≫ τ' i := fun i =>
    eq_of_factor (g := singleStep i) hφ inferInstance inferInstance
      ((hχm i).trans ((eτ' i).symm.trans (Category.assoc _ _ _)))
  have hττ' : ∀ i, τ i ≫ τ' i = 𝟙 _ := fun i => by
    refine eq_of_factor (g := 𝟙 _) (hA (ε i)) inferInstance (IsHomLift.id hobj) ?_
    rw [← Category.assoc, eτ, eτ', Category.comp_id]
  obtain ⟨ψ, ⟨hψ, hψμ⟩, -⟩ := hP (𝟙 (steps q)) (A.obj_tuple q) hF μ hμ
    (fun i => A.member i ≫ τ i) fun i => by
      have h : P.IsHomLift (singleStep i) (A.member i ≫ τ i) := inferInstance
      rw [Category.id_comp, positionMap_steps i]
      exact h
  have h₁ : χ ≫ ψ = 𝟙 F := by
    refine eq_of_factor (g := 𝟙 _) hφ inferInstance (IsHomLift.id hF) ?_
    rw [Category.comp_id]
    refine (hP (selectSteps ε) (A.obj_tuple p) hF μ hμ (fun i => φ ≫ μ i) fun i =>
      comp_isHomLift hφ.toIsHomLift (hμ i).toIsHomLift).unique ⟨?_, fun i => ?_⟩
        ⟨hφ.toIsHomLift, fun _ => rfl⟩
    · infer_instance
    · rw [Category.assoc, Category.assoc, hψμ, ← Category.assoc χ, ← Category.assoc, hχm, eτ]
  have h₂ : ψ ≫ χ = 𝟙 (A.tuple q) := by
    have := IsHomLift.id (p := P) (A.obj_tuple q)
    refine A.hom_ext (𝟙 (steps q)) fun i => ?_
    rw [Category.assoc, hχμ, ← Category.assoc, hψμ, Category.assoc, hττ', Category.comp_id,
      Category.id_comp]
  have : IsIso χ := ⟨ψ, h₁, h₂⟩
  have hc : P.IsStronglyCocartesian (selectSteps ε ≫ 𝟙 _) (φ ≫ χ) := inferInstance
  rwa [e, Category.comp_id] at hc

variable {S : SeparateTuple.{w} → 𝒳} (s : ∀ X : SeparateTuple.{w}, A.tuple (labelCount X.obj) ⟶ S X)
  [hs : ∀ X, P.IsStronglyCocartesian (joinLabels X.obj) (s X)]

/-- **Exterior products of an algebra are universal**: its value at a map of separate labels is
universal if each label of Hecke kind of the target comes from one of the source. -/
theorem isStronglyCocartesian_separateFunctor_map (hP : HasMembers P) (himg : HasImages P)
    (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i))
    {U V : SeparateTuple.{w}} (f : U ⟶ V)
    (hf : ∀ c, (V.obj.colour c).isHecke = true → ∀ j, ∃! x : HeckeLabel U.obj,
      ∃ h : f.hom.index x.1.1 = some c, f.hom.label x.1.1 c h x.2 = j) :
    P.IsStronglyCocartesian f.hom ((A.separateFunctor s).map f) := by
  obtain ⟨g, hg, -⟩ := existsUnique_comp_joinLabels (joinLabels U.obj ≫ f.hom) V.2
  obtain ⟨ε, rfl⟩ := exists_eq_selectSteps (g := g) fun c => by
    obtain ⟨c, hc, j, rfl⟩ := exists_eq_numberOf c
    obtain ⟨x, hx, hu⟩ := hf c hc j
    have key : ∀ a, output g a = some (numberOf c hc j) ↔
        ∃ h : f.hom.index (ofLex (labelOrder U.obj a)).1.1 = some c,
          f.hom.label _ c h (ofLex (labelOrder U.obj a)).2 = j := fun a => by
      rw [output_comp_joinLabels, hg]
      have hl := fun h => Hom.comp_label (joinLabels U.obj) f.hom (a := a)
        (b := labelPosition U.obj a) (c := c) rfl h (0 : Fin 1)
      exact exists_congr fun h => ⟨(hl h).symm.trans, (hl h).trans⟩
    refine ⟨(labelOrder U.obj).symm (toLex x), (key _).2 ?_, fun a ha => ?_⟩
    · rwa [OrderIso.apply_symm_apply]
    · rw [← hu _ ((key a).1 ha)]
      exact ((labelOrder U.obj).symm_apply_apply a).symm
  have := A.isStronglyCocartesian_map_selectSteps hP himg hA ε
  have h : P.IsStronglyCocartesian (selectSteps ε ≫ joinLabels V.obj)
    (A.map (selectSteps ε) ≫ s V) := inferInstance
  rw [hg, ← A.comp_separateFunctor_map s f _ hg] at h
  exact isStronglyCocartesian_of_comp (hs U) h (A.isHomLift_separateFunctor_map s f)

/-- **The functor of an algebra on separate labels has families as values.** -/
theorem isExteriorFunctor_separateFunctor (hP : HasMembers P) (himg : HasImages P)
    (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i)) :
    IsExteriorFunctor P (A.separateFunctor s) where
  isHomLift_map := A.isHomLift_separateFunctor_map s
  isStronglyCocartesian_map U b := by
    refine A.isStronglyCocartesian_separateFunctor_map s hP himg hA (V := separateColour U b)
      (ObjectProperty.homMk (positionMap U.obj b))
      fun c hc j => ⟨⟨⟨b, hc⟩, j⟩, ⟨positionIndex_self b c, rfl⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, i⟩ ⟨h, rfl⟩
    obtain rfl := eq_of_positionIndex h
    rfl
  isStronglyCocartesian_select {p q} ε := by
    refine A.isStronglyCocartesian_separateFunctor_map s hP himg hA (U := separateSteps p)
      (V := separateSteps q) (ObjectProperty.homMk (selectSteps ε))
      fun (c : Fin q) hc j => ⟨⟨⟨ε c, rfl⟩, j⟩, ⟨selectSteps_index.{w} ε c, rfl⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, i⟩ ⟨h, rfl⟩
    obtain rfl := eq_of_selectSteps_index h
    rfl

end StepAlgebra

end SatakeTheory
