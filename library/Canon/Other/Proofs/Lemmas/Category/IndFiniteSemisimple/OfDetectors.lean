import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.OfGenerators
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian

/-!
# Recognising ind-completions of finite semisimple categories without kernels

A cocomplete linear category with finitely many compact objects whose endomorphism rings are
division rings, which have no nonzero morphisms between different ones and which detect
isomorphisms, is abelian and is the ind-completion of a finite semisimple category.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MulOpposite

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasColimitsOfSize.{v, v} C] {J : Type} [Finite J] (G : J → C)
  (hGc : ∀ j, IsFinitelyPresentable.{v} (G j)) (hG0 : ∀ j, 𝟙 (G j) ≠ 0)
  (hunit : ∀ j (f : G j ⟶ G j), f ≠ 0 → IsIso f)
  (horth : ∀ i j, i ≠ j → ∀ f : G i ⟶ G j, f = 0)
  (hiso : ∀ {X Y : C} (f : X ⟶ Y),
    (∀ j, Function.Bijective fun h : G j ⟶ X ↦ h ≫ f) → IsIso f)

omit [Linear k C] [Finite J] in
include hGc hG0 hunit horth hiso in
/-- Every morphism has a generalised inverse, and it vanishes if it vanishes after every morphism
from a detecting object. -/
theorem exists_generalisedInverse_of_detectors {X Y : C} (f : X ⟶ Y) :
    (∃ g, f ≫ g ≫ f = f) ∧ ((∀ j (h : G j ⟶ X), h ≫ f = 0) → f = 0) := by
  classical
  have : HasColimitsOfSize.{0, 0} C := hasSmallestColimitsOfHasColimits C
  let _ : ∀ j, DivisionRing (End (G j)) := fun j ↦
    have : Nontrivial (End (G j)) := ⟨⟨𝟙 _, 0, hG0 j⟩⟩
    DivisionRing.ofIsUnitOrEqZero fun a ↦ (eq_or_ne a 0).symm.imp_left fun h ↦
      (isUnit_iff_isIso a).2 (hunit j a h)
  let mod : ∀ j (Z : C), Module (End (G j))ᵐᵒᵖ (G j ⟶ Z) := fun j Z ↦
    { smul := fun d h ↦ (d.unop : G j ⟶ G j) ≫ h
      one_smul := fun h ↦ Category.id_comp h
      mul_smul := fun d d' h ↦ Category.assoc (d.unop : G j ⟶ G j) (d'.unop : G j ⟶ G j) h
      smul_zero := fun _ ↦ comp_zero
      smul_add := fun _ _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun _ _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      zero_smul := fun _ ↦ zero_comp }
  let _ := mod
  let post : ∀ {Z W : C} (x : Z ⟶ W) j, (G j ⟶ Z) →ₗ[(End (G j))ᵐᵒᵖ] (G j ⟶ W) := fun x j ↦
    { toFun := fun h ↦ h ≫ x
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun d h ↦ Category.assoc (d.unop : G j ⟶ G j) h x }
  have key : ∀ Z : C, ∃ (I : Type v) (p : I → J) (e : ∐ (fun i ↦ G (p i)) ≅ Z),
      ∀ (W : C) (ψ : ∀ j, (G j ⟶ Z) →ₗ[(End (G j))ᵐᵒᵖ] (G j ⟶ W)),
        ∃ y : Z ⟶ W, ∀ j (h : G j ⟶ Z), h ≫ y = ψ j h := fun Z ↦ by
    let b := fun j ↦ Module.Basis.ofVectorSpace (End (G j))ᵐᵒᵖ (G j ⟶ Z)
    let I := Σ j : J, ↥(Module.Basis.ofVectorSpaceIndex (End (G j))ᵐᵒᵖ (G j ⟶ Z))
    let F : I → C := fun i ↦ G i.1
    let hc : IsColimit (Cofan.mk (∐ F) (Sigma.ι F)) := coproductIsCoproduct F
    let Φ : ∐ F ⟶ Z := Sigma.desc fun i ↦ b i.1 i.2
    have hsurj : ∀ j (h : G j ⟶ Z), ∃ g, g ≫ Φ = h := fun j h ↦ by
      refine ⟨((b j).repr h).sum fun i d ↦ (d.unop : G j ⟶ G j) ≫ Sigma.ι F ⟨j, i⟩, ?_⟩
      conv_rhs => rw [← (b j).linearCombination_repr h, Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, Preadditive.sum_comp, Category.assoc, Φ, Sigma.ι_desc]
      rfl
    have hinj : ∀ j (g : G j ⟶ ∐ F), g ≫ Φ = 0 → g = 0 := fun j g hg ↦ by
      have := hGc j
      obtain ⟨t, ht⟩ := exists_finset_eq_sum_cofanProj hc g
      have hzero : ∀ i : I, i.1 ≠ j → g ≫ cofanProj hc i = 0 := fun i hi ↦
        horth _ _ hi.symm _
      refine eq_zero_of_comp_cofanProj hc g fun i ↦ ?_
      by_cases hi : i ∈ t; swap
      · rw [ht, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Category.assoc, Category.assoc,
          inj_cofanProj_ne hc (show l ≠ i from fun e ↦ hi (e ▸ hl)), comp_zero, comp_zero]
      obtain ⟨j', i⟩ := i
      by_cases hj : j' = j; swap
      · exact hzero ⟨j', i⟩ hj
      subst hj
      let p := t.preimage (Sigma.mk j') sigma_mk_injective.injOn
      have hsum : ∑ l ∈ p, (op (g ≫ cofanProj hc ⟨j', l⟩) : (End (G j'))ᵐᵒᵖ) • b j' l = 0 := by
        have hp := Finset.sum_preimage (Sigma.mk j') t sigma_mk_injective.injOn
          (fun i : I ↦ (g ≫ cofanProj hc i) ≫ b i.1 i.2) (fun x _ hx ↦ by
            rw [hzero x fun e ↦ hx (by obtain ⟨a, x⟩ := x; subst e; exact ⟨x, rfl⟩), zero_comp])
        refine hp.trans ?_
        conv_rhs => rw [← hg, ht]
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [Φ, F]
      exact congrArg unop (linearIndependent_iff'.1 (b j').linearIndependent p _ hsum i
        (Finset.mem_preimage.2 hi))
    have : IsIso Φ := hiso Φ fun j ↦ ⟨(injective_iff_map_eq_zero (post Φ j)).2 (hinj j), hsurj j⟩
    refine ⟨I, Sigma.fst, asIso Φ, fun W ψ ↦
      ⟨inv Φ ≫ Sigma.desc fun i ↦ ψ i.1 (b i.1 i.2), fun j h ↦ ?_⟩⟩
    have : post (inv Φ ≫ Sigma.desc fun i ↦ ψ i.1 (b i.1 i.2)) j = ψ j :=
      (b j).ext fun i ↦ by
        change b j i ≫ inv Φ ≫ _ = _
        rw [show b j i = Sigma.ι F ⟨j, i⟩ ≫ Φ by simp [Φ], Category.assoc,
          IsIso.hom_inv_id_assoc, Sigma.ι_desc]
        simp [Φ]
    exact LinearMap.congr_fun this h
  have hext : ∀ {Z W : C} (a a' : Z ⟶ W), (∀ j (h : G j ⟶ Z), h ≫ a = h ≫ a') → a = a' :=
    fun {Z W} a a' h ↦ by
      obtain ⟨I, p, e, -⟩ := key Z
      rw [← cancel_epi e.hom]
      exact Sigma.hom_ext _ _ fun i ↦ by simpa using h (p i) (Sigma.ι (fun i ↦ G (p i)) i ≫ e.hom)
  refine ⟨?_, fun h ↦ hext f 0 fun j x ↦ (h j x).trans comp_zero.symm⟩
  have hψ : ∀ j, ∃ ψ : (G j ⟶ Y) →ₗ[(End (G j))ᵐᵒᵖ] (G j ⟶ X),
      ∀ h, post f j (ψ (post f j h)) = post f j h := fun j ↦ by
    obtain ⟨σ, hσ⟩ := (post f j).rangeRestrict.exists_rightInverse_of_surjective
      (post f j).range_rangeRestrict
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend σ
    refine ⟨ψ, fun h ↦ ?_⟩
    have h₁ : ψ (post f j h) = σ ⟨post f j h, LinearMap.mem_range_self _ h⟩ :=
      LinearMap.congr_fun hψ ⟨post f j h, LinearMap.mem_range_self _ h⟩
    rw [h₁]
    exact congrArg Subtype.val
      (LinearMap.congr_fun hσ ⟨post f j h, LinearMap.mem_range_self _ h⟩)
  choose ψ hψ using hψ
  obtain ⟨-, -, -, hY⟩ := key Y
  obtain ⟨g, hg⟩ := hY X ψ
  exact ⟨g, hext _ _ fun j h ↦ by
    rw [← Category.assoc, ← Category.assoc, hg j (h ≫ f)]
    exact hψ j h⟩

include hGc hG0 hunit horth hiso in
/-- A cocomplete linear category with finitely many compact objects with finite-dimensional
spaces of morphisms whose endomorphisms form division rings, which are orthogonal and detect
isomorphisms, is abelian and is the ind-completion of a finite semisimple category. -/
theorem exists_isIndFiniteSemisimple_of_detectors
    (hGfin : ∀ i j, Module.Finite k (G i ⟶ G j)) :
    ∃ h : IsAbelianCategory C,
      letI := h.abelian
      IsIndFiniteSemisimple k C := by
  have : HasColimitsOfSize.{0, 0} C := hasSmallestColimitsOfHasColimits C
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : IsIdempotentComplete C :=
    (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2
    fun X p hp ↦ by
      obtain ⟨q, i, r, hir, hri⟩ : ∃ (q : C) (i : q ⟶ X) (r : X ⟶ q),
          i ≫ r = 𝟙 q ∧ r ≫ i = 𝟙 X - p := by
        let e := 𝟙 X - p
        have he : e ≫ e = e := by simp [e, Preadditive.sub_comp, Preadditive.comp_sub, hp]
        refine ⟨coequalizer (𝟙 X) e, coequalizer.desc e (by simp [he]), coequalizer.π _ _,
          coequalizer.hom_ext ?_, coequalizer.π_desc _ _⟩
        rw [coequalizer.π_desc_assoc, Category.comp_id]
        exact (coequalizer.condition (𝟙 X) e).symm.trans (Category.id_comp _)
      exact ⟨⟨KernelFork.ofι i (by
          rw [← Category.id_comp (i ≫ p), ← hir, Category.assoc, reassoc_of% hri]
          simp [Preadditive.sub_comp, hp]),
        KernelFork.IsLimit.ofι _ _ (fun {_} x _ ↦ x ≫ r) (fun {_} x hx ↦ by
          rw [Category.assoc, hri, Preadditive.comp_sub, hx, Category.comp_id, sub_zero])
          fun {_} x _ y hy ↦ by rw [← hy, Category.assoc, hir, Category.comp_id]⟩⟩
  let A : Abelian C := abelianOfGeneralisedInverse _ fun f ↦
    (exists_generalisedInverse_of_detectors G hGc hG0 hunit horth hiso f).1
  have h : IsAbelianCategory C :=
    { toIsNormalMonoCategory := A.toIsNormalMonoCategory
      toIsNormalEpiCategory := A.toIsNormalEpiCategory
      hasFiniteProducts := inferInstance
      hasKernels := inferInstance
      hasCokernels := inferInstance }
  refine ⟨h, ?_⟩
  let _ := h.abelian
  exact isIndFiniteSemisimple_of_generators k G hGc hGfin
    (fun {X Y} f hf ↦ by
      by_contra hall
      push Not at hall
      exact hf ((exists_generalisedInverse_of_detectors G hGc hG0 hunit horth hiso f).2 hall))
    fun f ↦ (exists_generalisedInverse_of_detectors G hGc hG0 hunit horth hiso f).1

end Canon
