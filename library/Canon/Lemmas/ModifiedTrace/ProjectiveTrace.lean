/-
The modified trace on the projective objects of a unimodular finite ribbon category.
-/
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.TensorCat.DualProjective
import Canon.Lemmas.TensorCat.RadfordFourth.SerreExistence
import Canon.TensorCat.DistinguishedInvertible
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The trace on the projective objects of a unimodular category

Let `C` be a finite tensor category with a ribbon structure `θ` and simple unit over an
algebraically closed field, and suppose that the socle of the projective cover `p : P₀ ⟶ 𝟙` is
the unit, `i : 𝟙 ⟶ P₀`. For projective `P` the morphism `p ▷ P` has a section `s`; the closure
of `f ≫ s` for an endomorphism `f` of `P` is a multiple of `i`, and this multiple is a right
trace. It is nonzero, and every right trace is a multiple of it.

* `ModifiedTrace.isIdeal_isProjective`: the projective objects form an ideal.
* `ModifiedTrace.exists_isRightTrace_isProjective`: existence and uniqueness of the trace.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- In a braided category with duals the projective objects form an ideal. -/
theorem isIdeal_isProjective : IsIdeal (isProjective C) := by
  have hr : ∀ X Y : C, Projective X → Projective (X ⊗ Y) := fun X Y _ =>
    TensorCat.projective_tensor_of_exactPairing X Y Yᘁ (Yᘁ : C)ᘁ
  refine ⟨⟨fun {X Y} r hY => ?_⟩, fun X Y hX => ⟨hr X Y hX, ?_⟩⟩
  · have : Projective Y := hY
    exact ⟨fun {E B} f e _ => ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by simp⟩⟩
  · exact Projective.of_iso (β_ X Y) (hr X Y hX)

/-- The closure of `u : P ⟶ V ⊗ P` over `P`. -/
private theorem closure_eq (θ : 𝟭 C ≅ 𝟭 C) {P V : C} (u : P ⟶ V ⊗ P) :
    rightPartialTrace θ P ((λ_ P).hom ≫ u) =
      η_ P Pᘁ ≫ u ▷ (Pᘁ : C) ≫ (α_ V P Pᘁ).hom ≫ V ◁ twistedEvaluation θ P ≫ (ρ_ V).hom := by
  dsimp only [rightPartialTrace]
  monoidal

variable [Abelian C] [MonoidalPreadditive C]

/-- The twisted evaluation of a nonzero object is an epimorphism onto a simple unit. -/
private theorem epi_twistedEvaluation [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) {P : C}
    (hP : 𝟙 P ≠ 0) : Epi (twistedEvaluation θ P) := by
  refine epi_of_nonzero_to_simple fun h => hP ?_
  let _ := TensorCat.twistedPairing θ P
  have h0 : ε_ (Pᘁ : C) P = 0 := (twistedEvaluation_eq_evaluation θ P).symm.trans h
  have h1 := ExactPairing.coevaluation_evaluation (Pᘁ : C) P
  rw [h0, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at h1
  calc 𝟙 P = (ρ_ P).inv ≫ ((ρ_ P).hom ≫ (λ_ P).inv) ≫ (λ_ P).hom := by simp
    _ = 0 := by rw [← h1]; simp

/-- Let `X` be a left dual of the cover `p : P₀ ⟶ 𝟙` such that every morphism `X ⟶ P₀` killed by
`p` kills the mate of `p`. A morphism `u : P ⟶ P₀ ⊗ P` out of a projective object that is killed
by `p ▷ P` has closure zero. -/
private theorem closure_eq_zero (θ : 𝟭 C ≅ 𝟭 C) {P₀ X P : C} [ExactPairing X P₀] [Projective P]
    {p : P₀ ⟶ 𝟙_ C} [Epi p]
    (hX : ∀ ψ : X ⟶ P₀, ψ ≫ p = 0 → η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ ψ = 0)
    {u : P ⟶ P₀ ⊗ P} (hu : u ≫ p ▷ P = 0) :
    rightPartialTrace θ P ((λ_ P).hom ≫ u) = 0 := by
  have := TensorCat.projective_tensor_of_exactPairing P (Pᘁ : C) (Pᘁ : C)ᘁ ((Pᘁ : C)ᘁ : C)ᘁ
  let φ : P ⊗ Pᘁ ⟶ P₀ := Projective.factorThru (twistedEvaluation θ P) p
  have hφ : φ ≫ p = twistedEvaluation θ P := Projective.factorThru_comp _ _
  let v : 𝟙_ C ⟶ P₀ ⊗ P₀ := η_ P Pᘁ ≫ u ▷ (Pᘁ : C) ≫ (α_ P₀ P Pᘁ).hom ≫ P₀ ◁ φ
  let ψ : X ⟶ P₀ := (λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X P₀ P₀).symm v
  have hψ : η_ X P₀ ≫ ψ ▷ P₀ = v := (tensorRightHomEquiv (𝟙_ C) X P₀ P₀).symm.injective (by
    rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight]
    exact Iso.hom_inv_id_assoc _ _)
  have hv : v ≫ p ▷ P₀ = 0 := by
    have h : (u ≫ p ▷ P) ▷ (Pᘁ : C) = 0 := by rw [hu, MonoidalPreadditive.zero_whiskerRight]
    rw [comp_whiskerRight] at h
    simp only [v, Category.assoc, whisker_exchange]
    rw [← associator_naturality_left_assoc, reassoc_of% h, zero_comp, comp_zero]
  have hψp : ψ ≫ p = 0 := by
    have h : η_ X P₀ ≫ (ψ ≫ p) ▷ P₀ = η_ X P₀ ≫ (0 : X ⟶ 𝟙_ C) ▷ P₀ := by
      rw [comp_whiskerRight, reassoc_of% hψ, hv, MonoidalPreadditive.zero_whiskerRight, comp_zero]
    have h' := congrArg (tensorRightHomEquiv (𝟙_ C) X P₀ (𝟙_ C)).symm h
    rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, cancel_epi] at h'
  rw [closure_eq, ← hφ, whiskerLeft_comp, Category.assoc]
  calc _ = v ≫ P₀ ◁ p ≫ (ρ_ P₀).hom := by simp only [v, Category.assoc]
    _ = η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ ψ := by
      rw [← hψ, Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    _ = 0 := hX ψ hψp

/-- The closure over the cover of the unit is not zero on all morphisms. -/
private theorem exists_closure_ne_zero [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) {P₀ X : C}
    [ExactPairing X P₀] [Projective P₀] {p : P₀ ⟶ 𝟙_ C} (hp : p ≠ 0) (χ : X ⟶ P₀)
    (hχ : η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ χ ≠ 0) :
    ∃ u : P₀ ⟶ P₀ ⊗ P₀, rightPartialTrace θ P₀ ((λ_ P₀).hom ≫ u) ≠ 0 := by
  have := epi_twistedEvaluation θ (P := P₀) fun h => hp (by rw [← Category.id_comp p, h, zero_comp])
  let φ : P₀ ⟶ P₀ ⊗ P₀ᘁ := Projective.factorThru p (twistedEvaluation θ P₀)
  have hφ : φ ≫ twistedEvaluation θ P₀ = p := Projective.factorThru_comp _ _
  let v : 𝟙_ C ⟶ (P₀ ⊗ P₀) ⊗ P₀ᘁ := η_ X P₀ ≫ χ ▷ P₀ ≫ P₀ ◁ φ ≫ (α_ P₀ P₀ P₀ᘁ).inv
  let u : P₀ ⟶ P₀ ⊗ P₀ :=
    (λ_ P₀).inv ≫ (tensorRightHomEquiv (𝟙_ C) P₀ P₀ᘁ (P₀ ⊗ P₀)).symm v
  have hu : η_ P₀ P₀ᘁ ≫ u ▷ (P₀ᘁ : C) = v :=
    (tensorRightHomEquiv (𝟙_ C) P₀ P₀ᘁ (P₀ ⊗ P₀)).symm.injective (by
      rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight]
      exact Iso.hom_inv_id_assoc _ _)
  refine ⟨u, ?_⟩
  rw [closure_eq, reassoc_of% hu]
  simp only [v, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hφ, ← whisker_exchange_assoc, rightUnitor_naturality]
  exact hχ

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]

omit [BraidedCategory C] [RightRigidCategory C] in
include k in
/-- When the unit is the socle of its projective cover `P₀`, the left dual `X` of `P₀` maps to
`P₀` such that the mate of the cover survives, and is killed by all the morphisms that the cover
kills. -/
private theorem exists_dual_hom_cover [IsAlgClosed k] [Simple (𝟙_ C)] {P₀ : C}
    {p : P₀ ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p) {i : 𝟙_ C ⟶ P₀} (hi : Mono i)
    (hsoc : ∀ f : 𝟙_ C ⟶ P₀, ∃ c : k, f = c • i) :
    ∃ (X : C) (_ : ExactPairing X P₀) (χ : X ⟶ P₀),
      η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ χ ≠ 0 ∧
      ∀ ψ : X ⟶ P₀, ψ ≫ p = 0 → η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ ψ = 0 := by
  obtain ⟨X, hXP, ι, hXI, hιm, hess⟩ := TensorCat.exists_injectiveHull_unit k hp
  have := hp.projective
  have := hp.epi
  have hp0 : p ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    have := hp.epi
    rw [h] at this
    exact IsZero.of_epi_zero P₀ _)
  have hi0 : i ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    rw [h] at hi
    exact IsZero.of_mono_zero _ P₀)
  have : Injective P₀ := IsFiniteTensorCategory.injective_of_projective k P₀
  let χ : X ⟶ P₀ := Injective.factorThru i ι
  have hιχ : ι ≫ χ = i := Injective.comp_factorThru _ _
  have : Mono χ := hess χ (by rwa [hιχ])
  let r : P₀ ⟶ X := Injective.factorThru (𝟙 X) χ
  have hχr : χ ≫ r = 𝟙 X := Injective.comp_factorThru _ _
  have : IsIso χ := by
    let a : End P₀ := r ≫ χ
    have ha : IsIdempotentElem a := show (r ≫ χ) ≫ r ≫ χ = r ≫ χ by
      rw [Category.assoc, reassoc_of% hχr]
    rcases hp.isUnit_or_isNilpotent k a with h | h
    · exact ⟨r, hχr, (IsIdempotentElem.iff_eq_one_of_isUnit h).1 ha⟩
    · refine absurd ?_ hi0
      have h0 : r ≫ χ = 0 := ha.eq_zero_of_isNilpotent h
      rw [← hιχ, ← Category.id_comp χ, ← hχr, Category.assoc, h0, comp_zero, comp_zero]
  refine ⟨X, hXP, χ, fun h => ?_, fun ψ hψ => ?_⟩
  · have h1 : η_ X P₀ ≫ X ◁ p = η_ X P₀ ≫ X ◁ (0 : P₀ ⟶ 𝟙_ C) := by
      rw [← cancel_mono ((ρ_ X).hom ≫ χ)]
      simpa using h
    have h2 := congrArg (tensorLeftHomEquiv (𝟙_ C) X P₀ (𝟙_ C)).symm h1
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
      tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, cancel_epi] at h2
    exact hp0 h2
  · let a : End P₀ := inv χ ≫ ψ
    have hap : a ≫ p = 0 := by simp [a, hψ]
    obtain ⟨c, hc⟩ := hsoc (η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ χ)
    obtain ⟨d, hd⟩ := hsoc (i ≫ a)
    have hψ' : η_ X P₀ ≫ X ◁ p ≫ (ρ_ X).hom ≫ ψ = c • d • i := by
      rw [← hd, ← Linear.smul_comp, ← hc]
      simp [a]
    rcases hp.isUnit_or_isNilpotent k a with h | ⟨n, hn⟩
    · have : IsIso (inv χ ≫ ψ) := (isUnit_iff_isIso a).1 h
      exact absurd ((cancel_epi (inv χ ≫ ψ)).1 (hap.trans comp_zero.symm)) hp0
    · have hpow : ∀ j : ℕ, i ≫ (a ^ j : End P₀) = d ^ j • i := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, End.mul_def, ← Category.assoc, hd, Linear.smul_comp, ih, smul_smul,
            pow_succ, mul_comm]
      have h0 := hpow n
      rw [hn, comp_zero, eq_comm, smul_eq_zero_iff_left hi0] at h0
      rw [hψ', eq_zero_of_pow_eq_zero h0, zero_smul, smul_zero]

/-- **The modified trace of a unimodular finite ribbon category.** When the unit is its own
distinguished invertible object, the projective objects carry a nonzero right trace, and every
other one is a multiple of it. -/
theorem exists_isRightTrace_isProjective [IsAlgClosed k] [Simple (𝟙_ C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) :
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      t ≠ 0 ∧ IsRightTrace θ (isProjective C) t ∧
      ∀ t', IsRightTrace θ (isProjective C) t' → t' ≠ 0 → ∃ c : k, c ≠ 0 ∧ t' = c • t := by
  obtain ⟨P₀, p, hp, i, hi, hfac, -⟩ := hu
  have := hp.projective
  have := hp.epi
  have hi0 : i ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    rw [h] at hi
    exact IsZero.of_mono_zero _ P₀)
  have hp0 : p ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    have := hp.epi
    rw [h] at this
    exact IsZero.of_epi_zero P₀ _)
  have hsoc : ∀ f : 𝟙_ C ⟶ P₀, ∃ c : k, f = c • i := fun f => by
    by_cases hf : f = 0
    · exact ⟨0, by rw [hf, zero_smul]⟩
    obtain ⟨g, hg⟩ := hfac (𝟙_ C) f inferInstance (mono_of_nonzero_from_simple hf)
    have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) :=
      IsFiniteAbelian.finiteDimensional_hom (k := k) (𝟙_ C) (𝟙_ C)
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k g
    exact ⟨c, by rw [← hg, ← hc, Linear.smul_comp, Category.id_comp]⟩
  obtain ⟨κ, hκ⟩ := Module.Projective.exists_dual_eq_one k hi0
  have hκ' : ∀ f : 𝟙_ C ⟶ P₀, f = κ f • i := fun f => by
    obtain ⟨c, rfl⟩ := hsoc f
    simp [hκ]
  obtain ⟨X, _, χ, hχ, hX⟩ := exists_dual_hom_cover k hp hi hsoc
  have hepi : ∀ P : C, Epi (p ▷ P ≫ (λ_ P).hom) := fun P => by
    have := (IsFiniteTensorCategory.mono_epi_whiskerRight k p P).2 inferInstance
    infer_instance
  have hproj : ∀ P : (isProjective C).FullSubcategory, Projective P.obj := fun P => P.property
  let s : ∀ P : (isProjective C).FullSubcategory, P.obj ⟶ P₀ ⊗ P.obj := fun P =>
    Projective.factorThru (𝟙 P.obj) (p ▷ P.obj ≫ (λ_ P.obj).hom)
  have hs : ∀ P, s P ≫ p ▷ P.obj ≫ (λ_ P.obj).hom = 𝟙 P.obj := fun P =>
    Projective.factorThru_comp _ _
  have key : ∀ (P : (isProjective C).FullSubcategory) (a b : P.obj ⟶ P₀ ⊗ P.obj),
      a ≫ p ▷ P.obj ≫ (λ_ P.obj).hom = b ≫ p ▷ P.obj ≫ (λ_ P.obj).hom →
      rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ a) =
        rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ b) := by
    intro P a b h
    have h' : (a - b) ≫ p ▷ P.obj = 0 := by
      rw [← cancel_mono (λ_ P.obj).hom, Preadditive.sub_comp, Preadditive.sub_comp,
        Category.assoc, Category.assoc, h, sub_self, zero_comp]
    have hadd : ∀ x y : P.obj ⟶ P₀ ⊗ P.obj,
        rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ (x + y)) =
          rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ x) +
            rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ y) := fun x y => by
      simp [rightPartialTrace]
    have h1 := hadd (a - b) b
    rwa [sub_add_cancel, closure_eq_zero θ hX h', zero_add] at h1
  let t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k := fun P =>
    κ ∘ₗ
      { toFun := fun f => rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ s P)
        map_add' := fun f g => by simp [rightPartialTrace]
        map_smul' := fun c f => by simp [rightPartialTrace] }
  have ht : ∀ P f, t P f = κ (rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ s P)) :=
    fun _ _ => rfl
  refine ⟨t, fun h => ?_, ⟨hθ, isIdeal_isProjective, fun V W f g => ?_, fun V W h f => ?_⟩,
    fun t' ht' ht'0 => ?_⟩
  · obtain ⟨u, hu⟩ := exists_closure_ne_zero θ hp0 χ hχ
    let Q : (isProjective C).FullSubcategory := ⟨P₀, hp.projective⟩
    have h1 := LinearMap.congr_fun (congrFun h Q) (u ≫ p ▷ P₀ ≫ (λ_ P₀).hom)
    rw [ht, key Q _ u (by simp only [Category.assoc, hs]; simp [Q])] at h1
    exact hu (by rw [hκ' (rightPartialTrace θ P₀ _)]; exact (congrArg (· • i) h1).trans (zero_smul k i))
  · rw [ht, ht, key V ((f ≫ g) ≫ s V) (f ≫ s W ≫ P₀ ◁ g) (by
      simp only [Category.assoc, hs, Category.comp_id]
      rw [whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hs W])]
    have hd := rightPartialTrace_whiskerLeft_comp θ g ((λ_ V.obj).hom ≫ f ≫ s W)
    rw [leftUnitor_naturality_assoc] at hd
    simp only [Category.assoc] at hd ⊢
    rw [hd]
  · let Q : (isProjective C).FullSubcategory := ⟨V.obj ⊗ W, h⟩
    rw [ht, ht, key Q (f ≫ s Q) (f ≫ s V ▷ W ≫ (α_ P₀ V.obj W).hom) (by
      simp only [Category.assoc, hs]
      rw [← associator_naturality_left_assoc, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight, ← comp_whiskerRight, hs]
      simp [Q]), rightPartialTrace_tensor hθ.1]
    congr 2
    calc _ = rightPartialTrace θ W ((λ_ V.obj).hom ▷ W ≫ f ≫ s V ▷ W) := by
          congr 1
          simp only [Q, Category.assoc, Iso.hom_inv_id, Category.comp_id, leftUnitor_whiskerRight]
      _ = _ := by rw [rightPartialTrace_whiskerRight_comp, rightPartialTrace_comp_whiskerRight]
  · let Q : (isProjective C).FullSubcategory := ⟨P₀, hp.projective⟩
    have heq : t' = t' Q (p ≫ i) • t := by
      funext P
      ext f
      let R : (isProjective C).FullSubcategory :=
        ⟨P₀ ⊗ P.obj, (isIdeal_isProjective.2 P₀ P.obj hp.projective).1⟩
      calc t' P f = t' P ((f ≫ s P) ≫ p ▷ P.obj ≫ (λ_ P.obj).hom) := by
            rw [Category.assoc, hs, Category.comp_id]
        _ = t' R ((p ▷ P.obj ≫ (λ_ P.obj).hom) ≫ f ≫ s P) := ht'.2.2.1 P R (f ≫ s P) _
        _ = t' Q (rightPartialTrace θ P.obj (p ▷ P.obj ≫ (λ_ P.obj).hom ≫ f ≫ s P)) := by
            rw [Category.assoc]
            exact ht'.2.2.2 Q P.obj R.property _
        _ = t' Q (p ≫ ((t P f : k) • i : 𝟙_ C ⟶ P₀)) := by
            rw [rightPartialTrace_whiskerRight_comp, ht]
            exact congrArg (fun x => t' Q (p ≫ x)) (hκ' _)
        _ = _ := by
            rw [Linear.comp_smul, map_smul, smul_eq_mul, mul_comm]
            rfl
    exact ⟨_, fun hc => ht'0 (by rw [heq, hc, zero_smul]), heq⟩

end ModifiedTrace
