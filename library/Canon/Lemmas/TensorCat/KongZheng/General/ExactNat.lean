/-
Natural transformations out of an exact functor with projective values on simple objects.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Natural transformations out of exact functors with projective values

Let `Φ : B ⥤ V` be an exact linear functor between linear abelian categories that sends simple
objects to projective ones, where every object of `B` has finite length. For a projective cover
`π : P ⟶ S` of a simple object the epimorphism `Φ π` has a section `j`, and `Φ` is the direct sum
of the functors `Hom (P, -) ⊗ Φ S`. So a natural transformation out of `Φ` is the same as a
family of morphisms `Φ S ⟶ Ψ P`.

* `TensorCat.ExactNat.existsUnique_natTrans`: this statement.
* `TensorCat.ExactNat.exists_lift`: natural transformations out of `Φ` lift along natural
  transformations that are epimorphisms at projective objects.
* `TensorCat.ExactNat.isZero_of_forall_eq_zero`: if there is no natural transformation `Φ ⟶ Ψ`
  but zero, every `Φ S` detects zero objects and `Ψ` is right exact, then `Ψ` is zero.
-/

noncomputable section

namespace TensorCat.ExactNat

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Abelian B] [Linear k B]
  {V : Type u'} [Category.{v'} V] [Abelian V] [Linear k V]

/-- Projective covers `π i : P i ⟶ S i` of representatives of the simple objects: every simple
object is isomorphic to some `S i`, and the morphisms `P i ⟶ S i'` are the multiples of `π i` if
`i = i'` and zero otherwise. -/
structure Covers (k : Type w) [Field k] [Linear k B] {ι : Type*} {S P : ι → B}
    (π : ∀ i, P i ⟶ S i) : Prop where
  projective : ∀ i, Projective (P i)
  simple : ∀ i, Simple (S i)
  epi : ∀ i, Epi (π i)
  exists_iso : ∀ X : B, Simple X → ∃ i, Nonempty (S i ≅ X)
  eq_zero : ∀ {i i' : ι} (g : P i ⟶ S i'), i ≠ i' → g = 0
  exists_smul : ∀ {i : ι} (g : P i ⟶ S i), ∃ c : k, g = c • π i

variable (k B) in
/-- A finite linear abelian category over an algebraically closed field has projective covers of
representatives of its simple objects. -/
theorem exists_covers [IsAlgClosed k] [IsFiniteAbelian k B] :
    ∃ (P : SimpleClass B → B) (π : ∀ i : SimpleClass B, P i ⟶ i.out), Covers k π := by
  choose P π hP hπ hcov using fun i : SimpleClass B =>
    IsFiniteAbelian.exists_projectiveCover k i.out
  have hfin : ∀ X Y : B, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have key : ∀ {i : SimpleClass B} {X : B} [Simple X] (g : P i ⟶ X), g ≠ 0 →
      ∃ e : i.out ≅ X, g = π i ≫ e.hom := by
    intro i X _ g hg
    have : Epi g := epi_of_nonzero_to_simple hg
    have h0 : kernel.ι g ≫ π i = 0 := by
      by_contra h
      have : Epi (kernel.ι g ≫ π i) := epi_of_nonzero_to_simple h
      have : Epi (kernel.ι g) := hcov i _ _ this
      exact hg ((cancel_epi (kernel.ι g)).1 (by simp))
    let φ : X ⟶ i.out := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel g)).desc
      (CokernelCofork.ofπ (π i) h0)
    have hφ : g ≫ φ = π i :=
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel g)).fac _ WalkingParallelPair.one
    have hφ0 : φ ≠ 0 := by
      intro h
      have h1 : π i = 0 := by rw [← hφ, h, comp_zero]
      exact Simple.not_isZero i.out ((IsZero.iff_id_eq_zero _).2 ((cancel_epi (π i)).1
        (by simp [h1])))
    have : IsIso φ := isIso_of_hom_simple hφ0
    exact ⟨(asIso φ).symm, by simp [← hφ]⟩
  refine ⟨P, π, hP, fun i => inferInstance, hπ, fun X hX => ?_, fun {i i'} g hne => ?_,
    fun {i} g => ?_⟩
  · obtain ⟨i, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
    exact ⟨i, ⟨e.symm⟩⟩
  · by_contra hg
    obtain ⟨e, -⟩ := key g hg
    exact hne (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩)
  · by_cases hg : g = 0
    · exact ⟨0, by simp [hg]⟩
    · obtain ⟨e, he⟩ := key g hg
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k e.hom
      exact ⟨c, by rw [he, ← hc, Linear.comp_smul, Category.comp_id]⟩

variable {ι : Type*} {S P : ι → B} {π : ∀ i, P i ⟶ S i} {Φ : B ⥤ V} [Φ.Additive] [Φ.Linear k]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {j : ∀ i, Φ.obj (S i) ⟶ Φ.obj (P i)}

/-- The value `Φ b` at an object of finite length is the direct sum of copies of the objects
`Φ (S i)`, indexed by the morphisms `P i ⟶ b`. -/
theorem bijective_of_hasFiniteLength (hπ : Covers k π) (hj : ∀ i, j i ≫ Φ.map (π i) = 𝟙 _)
    (hΦ : ∀ s, Simple s → Projective (Φ.obj s)) {b : B} (hb : HasFiniteLength b) :
    ∀ v : V, (∀ h : Φ.obj b ⟶ v, (∀ (i : ι) (f : P i ⟶ b), j i ≫ Φ.map f ≫ h = 0) → h = 0) ∧
      ∀ φ : ∀ i, (P i ⟶ b) →ₗ[k] (Φ.obj (S i) ⟶ v),
        ∃ h : Φ.obj b ⟶ v, ∀ (i : ι) (f : P i ⟶ b), j i ≫ Φ.map f ≫ h = φ i f := by
  induction hb with
  | zero X hX =>
    have hΦX : IsZero (Φ.obj X) := Φ.map_isZero hX
    refine fun v => ⟨fun h _ => hΦX.eq_of_src _ _, fun φ => ⟨0, fun i f => ?_⟩⟩
    rw [hX.eq_of_tgt f 0]
    simp
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have hpe : Epi p := ⟨fun a b hab => Cofork.IsColimit.hom_ext hp hab⟩
    have hex : (ShortComplex.mk i p w).ShortExact :=
      { exact := (ShortComplex.mk i p w).exact_of_g_is_cokernel hp
        mono_f := hi
        epi_g := hpe }
    have hΦex := hex.map Φ
    have hΦe : Epi (Φ.map p) := hΦex.epi_g
    have hΦm : Mono (Φ.map i) := hΦex.mono_f
    have hΦw : Φ.map i ≫ Φ.map p = 0 := by rw [← Φ.map_comp, w, Φ.map_zero]
    have hZp : Projective (Φ.obj Z) := hΦ Z hZ
    obtain ⟨i₀, ⟨e⟩⟩ := hπ.exists_iso Z hZ
    have := hπ.projective
    -- a lift of the cover to `Y`
    let f₀ : P i₀ ⟶ Y := Projective.factorThru (π i₀ ≫ e.hom) p
    have hf₀ : f₀ ≫ p = π i₀ ≫ e.hom := Projective.factorThru_comp _ _
    intro v
    refine ⟨fun h hh => ?_, fun φ => ?_⟩
    · have h1 : Φ.map i ≫ h = 0 := (ih v).1 _ fun i' f => by
        have := hh i' (f ≫ i)
        rwa [Φ.map_comp, Category.assoc] at this
      have hcok := hΦex.gIsCokernel
      let h2 : Φ.obj Z ⟶ v := hcok.desc (CokernelCofork.ofπ h h1)
      have h3 : Φ.map p ≫ h2 = h := hcok.fac _ WalkingParallelPair.one
      have h4 : Φ.map e.hom ≫ h2 = 0 := by
        have := hh i₀ f₀
        rw [← h3, ← Φ.map_comp_assoc, hf₀, Φ.map_comp_assoc, reassoc_of% (hj i₀)] at this
        exact this
      have h5 : h2 = 0 := by
        rw [← cancel_epi (Φ.map e.hom), h4, comp_zero]
      rw [← h3, h5, comp_zero]
    · obtain ⟨h', hh'⟩ := (ih v).2 fun i' => φ i' ∘ₗ Linear.rightComp k (P i') i
      -- split the sequence `Φ X ⟶ Φ Y ⟶ Φ Z`
      let t : Φ.obj Z ⟶ Φ.obj Y := Projective.factorThru (𝟙 (Φ.obj Z)) (Φ.map p)
      have ht : t ≫ Φ.map p = 𝟙 _ := Projective.factorThru_comp _ _
      obtain ⟨r, hr⟩ : ∃ r : Φ.obj Y ⟶ Φ.obj X, Φ.map i ≫ r = 𝟙 _ :=
        ⟨_, (ShortComplex.Splitting.ofExactOfSection _ hΦex.exact t ht hΦm).f_r⟩
      let ψ : ∀ i', (P i' ⟶ Y) → (Φ.obj (S i') ⟶ v) :=
        fun i' f => φ i' f - j i' ≫ Φ.map f ≫ r ≫ h'
      have hψ : ∀ {i'} (f : P i' ⟶ Y), f ≫ p = 0 → ψ i' f = 0 := by
        intro i' f hf
        let f' : P i' ⟶ X := hex.fIsKernel.lift (KernelFork.ofι f hf)
        have hf' : f' ≫ i = f := hex.fIsKernel.fac _ WalkingParallelPair.zero
        have := hh' i' f'
        simp only [ψ, ← hf', Φ.map_comp, Category.assoc, reassoc_of% hr]
        rw [this]
        simp
      have hψ_sub : ∀ {i'} (f g : P i' ⟶ Y), ψ i' (f - g) = ψ i' f - ψ i' g := by
        intro i' f g
        simp only [ψ, map_sub, Φ.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]
        abel
      have hψ_smul : ∀ {i'} (c : k) (f : P i' ⟶ Y), ψ i' (c • f) = c • ψ i' f := by
        intro i' c f
        simp only [ψ, map_smul, Φ.map_smul, Linear.smul_comp, Linear.comp_smul, smul_sub]
      refine ⟨r ≫ h' + Φ.map p ≫ Φ.map e.inv ≫ ψ i₀ f₀, fun i' f => ?_⟩
      rw [Preadditive.comp_add, Preadditive.comp_add, ← eq_sub_iff_add_eq']
      change _ = ψ i' f
      rw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
      by_cases hi' : i' = i₀
      · subst hi'
        obtain ⟨c, hc⟩ := hπ.exists_smul (f ≫ p ≫ e.inv)
        have h1 : (f - c • f₀) ≫ p = 0 := by
          rw [Preadditive.sub_comp, Linear.smul_comp, hf₀, ← Linear.smul_comp, ← hc]
          simp
        have h2 := hψ _ h1
        rw [hψ_sub, hψ_smul, sub_eq_zero] at h2
        rw [h2, Category.assoc, hc, Φ.map_smul, Linear.smul_comp, Linear.comp_smul,
          reassoc_of% (hj i')]
      · have h1 : f ≫ p ≫ e.inv = 0 := hπ.eq_zero _ hi'
        have h2 : f ≫ p = 0 := by
          have := congrArg (· ≫ e.hom) h1
          simpa using this
        rw [hψ _ h2, Category.assoc, h1]
        simp

/-- **Natural transformations** `Φ ⟶ Ψ` are families of morphisms `Φ (S i) ⟶ Ψ (P i)`. -/
theorem existsUnique_natTrans [IsFiniteAbelian k B] (hπ : Covers k π)
    (hj : ∀ i, j i ≫ Φ.map (π i) = 𝟙 _) (hΦ : ∀ s, Simple s → Projective (Φ.obj s)) {Ψ : B ⥤ V}
    [Ψ.Additive] [Ψ.Linear k] (g : ∀ i, Φ.obj (S i) ⟶ Ψ.obj (P i)) :
    ∃! β : Φ ⟶ Ψ, ∀ i, j i ≫ β.app (P i) = g i := by
  have hb := fun b : B => bijective_of_hasFiniteLength hπ hj hΦ
    (IsLocallyFinite.hasFiniteLength (k := k) b)
  choose β hβ using fun b : B => (hb b (Ψ.obj b)).2 fun i =>
    Linear.leftComp k _ (g i) ∘ₗ Functor.mapLinearMap k Ψ
  have hβ' : ∀ (b : B) (i : ι) (f : P i ⟶ b), j i ≫ Φ.map f ≫ β b = g i ≫ Ψ.map f := hβ
  refine ⟨{ app := β, naturality := fun b b' t => ?_ }, fun i => ?_, fun β' h => ?_⟩
  · rw [← sub_eq_zero]
    refine (hb b _).1 _ fun i f => ?_
    rw [Preadditive.comp_sub, Preadditive.comp_sub, reassoc_of% (hβ' b i f), ← Φ.map_comp_assoc,
      hβ', Ψ.map_comp, sub_self]
  · have := hβ' (P i) i (𝟙 _)
    simpa using this
  · ext b
    rw [← sub_eq_zero]
    refine (hb b _).1 _ fun i f => ?_
    change j i ≫ Φ.map f ≫ (β'.app b - β b) = 0
    rw [Preadditive.comp_sub, Preadditive.comp_sub, hβ', β'.naturality, reassoc_of% (h i),
      sub_self]

omit [Abelian V] [Linear k V] [Φ.Additive] [Φ.Linear k] [PreservesFiniteLimits Φ] in
/-- If `Φ` has projective values on simple objects, the epimorphisms `Φ (π i)` have sections. -/
theorem exists_sections (hπ : Covers k π)
    (hΦ : ∀ s, Simple s → Projective (Φ.obj s)) :
    ∃ j : ∀ i, Φ.obj (S i) ⟶ Φ.obj (P i), ∀ i, j i ≫ Φ.map (π i) = 𝟙 _ := by
  choose j hj using fun i => by
    have := hΦ _ (hπ.simple i)
    have := hπ.epi i
    exact (⟨Projective.factorThru (𝟙 _) (Φ.map (π i)), Projective.factorThru_comp _ _⟩ :
      ∃ j : Φ.obj (S i) ⟶ Φ.obj (P i), j ≫ Φ.map (π i) = 𝟙 _)
  exact ⟨j, hj⟩

variable [IsAlgClosed k] [IsFiniteAbelian k B]

/-- **Lifting.** Natural transformations out of an exact functor with projective values on simple
objects lift along natural transformations with epimorphic components. -/
theorem exists_lift (hΦ : ∀ s, Simple s → Projective (Φ.obj s)) {Ψ Ψ' : B ⥤ V} [Ψ.Additive]
    [Ψ.Linear k] [Ψ'.Additive] [Ψ'.Linear k] (ν : Ψ ⟶ Ψ') (hν : ∀ b, Epi (ν.app b)) (β : Φ ⟶ Ψ') :
    ∃ β' : Φ ⟶ Ψ, β' ≫ ν = β := by
  obtain ⟨P, π, hπ⟩ := exists_covers k B
  obtain ⟨j, hj⟩ := exists_sections hπ hΦ
  have := fun i => hΦ _ (hπ.simple i)
  obtain ⟨β', hβ', -⟩ := existsUnique_natTrans hπ hj hΦ (Ψ := Ψ) fun i =>
    Projective.factorThru (j i ≫ β.app (P i)) (ν.app (P i))
  refine ⟨β', (existsUnique_natTrans hπ hj hΦ fun i => j i ≫ β.app (P i)).unique (fun i => ?_)
    fun i => rfl⟩
  rw [NatTrans.comp_app, ← Category.assoc, hβ', Projective.factorThru_comp]

/-- **Detection.** If `Φ s` detects zero objects for every simple `s`, and zero is the only natural
transformation from `Φ` to a right exact functor `Ψ`, then `Ψ` is zero. -/
theorem isZero_of_forall_eq_zero (hΦ : ∀ s, Simple s → Projective (Φ.obj s))
    (hdet : ∀ s, Simple s → ∀ v : V, (∀ h : Φ.obj s ⟶ v, h = 0) → IsZero v) {Ψ : B ⥤ V}
    [Ψ.Additive] [Ψ.Linear k] [PreservesFiniteColimits Ψ] (h : ∀ β : Φ ⟶ Ψ, β = 0) (b : B) :
    IsZero (Ψ.obj b) := by
  classical
  obtain ⟨P, π, hπ⟩ := exists_covers k B
  obtain ⟨j, hj⟩ := exists_sections hπ hΦ
  have hS : ∀ i, IsZero (Ψ.obj (P i)) := fun i => hdet _ (hπ.simple i) _ fun g => by
    obtain ⟨β, hβ, -⟩ := existsUnique_natTrans hπ hj hΦ (Ψ := Ψ) fun i' =>
      if hi : i' = i then eqToHom (by rw [hi]) ≫ g ≫ eqToHom (by rw [hi]) else 0
    have := hβ i
    rw [h β] at this
    simpa using this.symm
  have hsimple : ∀ s, Simple s → IsZero (Ψ.obj s) := fun s hs => by
    obtain ⟨i, ⟨e⟩⟩ := hπ.exists_iso s hs
    have := hπ.epi i
    exact ((hS i).of_epi (Ψ.map (π i))).of_iso (Ψ.mapIso e.symm)
  have hb := IsLocallyFinite.hasFiniteLength (k := k) b
  induction hb with
  | zero X hX => exact Ψ.map_isZero hX
  | @step X Y Z i p w _ hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have hc := CokernelCofork.mapIsColimit _ hp Ψ
    have h0 : Ψ.map i ≫ 𝟙 (Ψ.obj Y) = 0 := ih.eq_of_src _ _
    have h1 : Ψ.map p ≫ hc.desc (CokernelCofork.ofπ (𝟙 (Ψ.obj Y)) h0) = 𝟙 _ :=
      hc.fac _ WalkingParallelPair.one
    exact (IsZero.iff_id_eq_zero _).2 (by
      rw [← h1, (hsimple Z hZ).eq_of_src (hc.desc _) 0, comp_zero])

end TensorCat.ExactNat
