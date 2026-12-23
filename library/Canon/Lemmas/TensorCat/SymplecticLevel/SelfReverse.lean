/-
The even part of a category of symplectic type at equal rank and level is braided equivalent to
its reverse.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionClassified
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Reverse
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SymplecticLevel.Labelled

/-!
# The even part at equal rank and level is its own reverse

In a category labelled by `symplecticLabels N N` the parameters satisfy `r² = -1`.  Reversing
the braiding, negating it on two odd objects where needed and transposing the labels gives a
category with the same eigenvalues, hence a braided equivalent one; on the even part this is a
braided equivalence with the reverse.

* `TensorCat.SymplecticLevel.sq_eq_neg_one_of_isFusionTriple`: `r² = -1`;
* `TensorCat.SymplecticLevel.exists_reversingFunctor_of_transpose`: transposing the labels and
  reversing the braiding, for any label set closed under transposition;
* `TensorCat.SymplecticLevel.exists_reversingFunctor`: a monoidal self-equivalence that
  reverses the braiding on even objects and exchanges the two diagrams of two boxes;
* `TensorCat.SymplecticLevel.isBraidedEquivalent_component_one_revBraided`: the equivalence.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits KazhdanWenzl TubaWenzl
  groupCohomology

namespace TensorCat.SymplecticLevel

universe w v u

/-- The parameter pairs of the symplectic label set at rank and level `N` have `r² = -1`. -/
theorem sq_eq_neg_one_of_isFusionParameter {N : ℕ} (hN : 3 ≤ N) {q r : ℂ}
    (h : IsFusionParameter (symplecticLabels N N) q r) : r ^ 2 = -1 := by
  rw [← labelSet_false_false] at h
  obtain ⟨l, hl, ⟨hl', hr⟩, -, hr'⟩ := exists_bounds_of_isFusionParameter hN hN h
  have hq : q ≠ 0 := by
    rintro rfl
    have := hl.ne_zero (by omega)
    simp at this
  have hr0 : r ≠ 0 := by rw [hr]; exact neg_ne_zero.2 (pow_ne_zero _ hq)
  rw [← hr] at hr'
  field_simp at hr'
  linear_combination -hr'

/-- The fusion triples of the symplectic label set at rank and level `N` have `r² = -1`. -/
theorem sq_eq_neg_one_of_isFusionTriple {N : ℕ} (hN : 3 ≤ N) {q r γ : ℂ}
    (h : IsFusionTriple (symplecticLabels N N) q r γ) : r ^ 2 = -1 := by
  rcases h.2.2.2.2.2 with hp | hp
  · exact sq_eq_neg_one_of_isFusionParameter hN hp
  · simpa using sq_eq_neg_one_of_isFusionParameter hN hp

section Restrict

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {G : Type*} [Group G]

/-- A monoidal self-equivalence preserving the degrees, which takes the braiding to the inverse
braiding on objects of degree one, restricts to a braided equivalence of the component of degree
one with its reverse. -/
theorem isBraidedEquivalent_component_one_of_functor (γ : Grading G C) (F : C ⥤ C) [F.Monoidal]
    [F.IsEquivalence] [F.Additive] [F.Linear k]
    (hF : ∀ g (Y : C), γ.component g Y → γ.component g (F.obj Y))
    (hβ : ∀ X Y : C, γ.component 1 X → γ.component 1 Y →
      Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
        (β_ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X) :
    IsBraidedEquivalent k (γ.component 1).FullSubcategory
      (RevBraided (γ.component 1).FullSubcategory) := by
  let P := γ.component 1
  let i : P.FullSubcategory ⥤ C := P.ι ⋙ F
  have hi : ∀ X, P (i.obj X) := fun X => hF 1 X.obj X.property
  let Φ : P.FullSubcategory ⥤ RevBraided P.FullSubcategory := P.lift i hi
  let _ : Φ.Monoidal := liftMonoidal P i hi
  let _ : Φ.Braided :=
    { braided := fun X Y => P.ι.map_injective (by
        change Functor.LaxMonoidal.μ i X Y ≫ i.map (β_ X Y).hom =
          (β_ (i.obj Y) (i.obj X)).inv ≫ Functor.LaxMonoidal.μ i Y X
        rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
        simp [i, P]
        exact hβ X.obj Y.obj X.property Y.property) }
  have : Φ.Faithful :=
    ⟨fun {X Y} f g hfg => i.map_injective (congrArg (fun m => m.hom) hfg)⟩
  have : Φ.Full :=
    ⟨fun {X Y} f => ⟨i.preimage f.hom, by
      apply P.ι.map_injective
      exact i.map_preimage f.hom⟩⟩
  have : Φ.EssSurj := ⟨fun Z => by
    obtain ⟨Y, ⟨e⟩⟩ := (inferInstance : F.EssSurj).mem_essImage Z.obj
    obtain ⟨n, g, W, b, hW, ⟨hb⟩, ⟨eY⟩⟩ := γ.exists_decomposition Y
    have hY : P Y := by
      refine γ.of_iso eY.symm (γ.biproduct_mem 1 b hb fun j => ?_)
      by_cases hg : g j = 1
      · exact hg ▸ hW j
      · have h1 : P (F.obj (W j)) :=
          γ.of_retract (F.map (b.ι j ≫ eY.inv) ≫ e.hom) (e.inv ≫ F.map (eY.hom ≫ b.π j))
            (by simp [← Functor.map_comp]) Z.property
        have h0 : IsZero (F.obj (W j)) := γ.isZero_of_mem_of_mem hg (hF _ _ (hW j)) h1
        refine γ.of_isZero 1 ?_
        rw [IsZero.iff_id_eq_zero]
        apply F.map_injective
        rw [CategoryTheory.Functor.map_id, Functor.map_zero]
        exact (IsZero.iff_id_eq_zero _).1 h0
    exact ⟨⟨Y, hY⟩, ⟨P.isoMk e⟩⟩⟩
  have : Φ.IsEquivalence := { }
  have : Φ.Additive := ⟨fun {X Y f g} => P.ι.map_injective (F.map_add (f := f.hom) (g := g.hom))⟩
  have : Φ.Linear k := ⟨fun {X Y} f r => P.ι.map_injective (Functor.map_smul F r f.hom)⟩
  exact ⟨Φ, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Restrict

/-- An additive functor on a labelled category, monoidal and fixing the one-box object,
preserves the parity. -/
theorem component_obj_of_fix {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [HasKernels C] [∀ Y Z : C, FiniteDimensional ℂ (Y ⟶ Z)] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [IsSemisimple C] {S : Set YoungDiagram}
    {X : YoungDiagram → C} (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    (γ : Grading (Multiplicative (ZMod 2)) C)
    (h1 : γ.component (Multiplicative.ofAdd 1) (X oneBox))
    (F : C ⥤ C) [F.Monoidal] [F.Additive] (e : F.obj (X oneBox) ≅ X oneBox)
    (g : Multiplicative (ZMod 2)) (Y : C) (hY : γ.component g Y) :
    γ.component g (F.obj Y) := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨eY⟩⟩ := IsSemisimple.isSemisimpleObject Y
  refine γ.of_iso (F.mapIso eY).symm (γ.biproduct_mem g (F.mapBicone b)
    (isBilimitOfPreserves F hb) fun j => ?_)
  have := hT j
  obtain ⟨m, ⟨r⟩⟩ := exists_retract_lpow ℂ h hS (T j) (hT j)
  have hTg : γ.component g (T j) :=
    γ.of_retract (b.ι j ≫ eY.inv) (eY.hom ≫ b.π j) (by simp) hY
  rw [← γ.eq_of_mem_of_mem (Simple.not_isZero (T j)) (component_of_retract_lpow γ h1 r) hTg]
  obtain ⟨i⟩ := nonempty_obj_lpow_iso F e m
  exact component_of_retract_lpow γ h1 ((r.map F).trans (Retract.ofIso i))

/-- A braided equivalence fixing `X` takes the summand of the first eigenvalue of the braiding
of `X` with itself to the summand of that eigenvalue. -/
theorem nonempty_obj_iso_of_hasEigenvalues {C D : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [Category.{v} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [IsTensor ℂ D] [IsSemisimple D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] {X A B : C}
    {X' A' B' : D} (hA : Simple A) (hA1 : IsEmpty (𝟙_ C ≅ A))
    (hsq : HasThreeSummandSquare X' A' B') (e : F.obj X ≅ X') {a b c : ℂ} (hab : a ≠ b)
    (h : HasEigenvalues X A B a b c) (h' : HasEigenvalues X' A' B' a b c) :
    Nonempty (F.obj A ≅ A') := by
  have := hA
  have := hsq.simple_left
  have := hsq.simple_right
  have : Simple (𝟙_ D) := TensorCat.simple_unit ℂ
  have : Simple (F.obj A) := simple_obj F A
  have := IsLocallyFinite.hasKernels ℂ D
  obtain ⟨⟨hnt, hea⟩, -⟩ := h
  obtain ⟨f, hf⟩ := exists_ne (0 : A ⟶ X ⊗ X)
  obtain ⟨-, ⟨-, heb⟩, -⟩ := h'
  obtain ⟨sA, rA, sB, rB, s, r, -, -, -, -, -, -, -, -, -, hsum⟩ := hsq.exists_retracts ℂ
  set t : F.obj A ⟶ X' ⊗ X' :=
    F.map f ≫ Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) with ht
  have hkey : F.map (β_ X X).hom ≫ Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) =
      Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) ≫ (β_ X' X').hom := by
    rw [Functor.map_braiding, BraidedCategory.braiding_naturality]
    simp
  have htb : t ≫ (β_ X' X').hom = a • t := by
    have hfa : f ≫ (β_ X X).hom = a • f := by
      simpa [rSymbol] using LinearMap.congr_fun hea f
    rw [ht, Category.assoc, Category.assoc, ← hkey, ← Category.assoc (F.map f), ← F.map_comp,
      hfa, Functor.map_smul, Linear.smul_comp]
  have ht0 : t ≠ 0 := fun h0 => hf (F.map_injective (by
    have := congrArg (fun x => x ≫ (e.inv ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ F X X) h0
    simpa [ht] using this))
  by_cases h1 : t ≫ rA = 0
  · exfalso
    by_cases h2 : t ≫ rB = 0
    · have h3 : t ≫ r ≠ 0 := fun h3 => ht0 (by
        rw [← Category.comp_id t, ← hsum, Preadditive.comp_add, Preadditive.comp_add,
          reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
        simp)
      have := isIso_of_hom_simple h3
      exact hA1.false
        (F.preimageIso ((Functor.Monoidal.εIso F).symm ≪≫ (asIso (t ≫ r)).symm))
    · have := isIso_of_hom_simple h2
      set g := asIso (t ≫ rB) with hg
      have hb' : (g.inv ≫ t) ≫ (β_ X' X').hom = b • (g.inv ≫ t) := by
        simpa [rSymbol] using LinearMap.congr_fun heb (g.inv ≫ t)
      rw [Category.assoc, htb, Linear.comp_smul] at hb'
      refine hab (smul_left_injective ℂ (fun h0 : g.inv ≫ t = 0 => ht0 ?_) hb')
      rw [← g.hom_inv_id_assoc t, h0, comp_zero]
  · have := isIso_of_hom_simple h1
    exact ⟨asIso (t ≫ rA)⟩

/-- **Transposition and reversal.**  Let a category be labelled by a label set that is closed
under transposition and contains `[2]` and `[1, 1]`, with eigenvalues `g q ≠ -g q⁻¹`, `g r⁻¹`
and `r² = -1`, and suppose that any category with the same labels and eigenvalues receives a
braided equivalence from it fixing the one-box object.  Then a monoidal self-equivalence keeps
the parities, reverses the braiding on even objects and takes `[2]` to `[1, 1]`. -/
theorem exists_reversingFunctor_of_transpose {A : Type w} [Ring A] {B : Set A}
    {S : Set YoungDiagram} (hS : IsConnectedBelow S) (hSt : YoungDiagram.transpose ⁻¹' S = S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling S X)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (hγ : ∀ μ ∈ S, γ.component (boxParity μ) (X μ))
    {q r g : ℂ} (hr : r ^ 2 = -1) (hg : g = 1 ∨ g = Complex.I) (hq1 : g * q ≠ -g * q⁻¹)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (g * q) (-g * q⁻¹) (g * r⁻¹))
    (key : ∀ (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' : YoungDiagram → 𝒞'.C),
      IsBoxRuleLabelling S X' →
      HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (g * q) (-g * q⁻¹) (g * r⁻¹) →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox)) :
    ∃ (F : 𝒞.C ⥤ 𝒞.C) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      (∀ g (Y : 𝒞.C), γ.component g Y → γ.component g (F.obj Y)) ∧
      (∀ U V : 𝒞.C, γ.component 1 U → γ.component 1 V →
        Functor.LaxMonoidal.μ F U V ≫ F.map (β_ U V).hom =
          (β_ (F.obj V) (F.obj U)).inv ≫ Functor.LaxMonoidal.μ F V U) ∧
      Nonempty (F.obj (X twoRow) ≅ X twoCol) := by
  have := 𝒞.isTensor.toIsMultitensor
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  have hodd : γ.component (Multiplicative.ofAdd 1) (X oneBox) := by
    have := hγ oneBox hX.2.1
    rwa [show boxParity oneBox = Multiplicative.ofAdd 1 by decide] at this
  have hT : IsBoxRuleLabelling S fun μ => X μ.transpose := by
    have := hX.transpose
    rwa [hSt] at this
  have hev : HasEigenvalues (k := ℂ) (C := 𝒞.reverse.C) (X oneBox.transpose)
      (X twoRow.transpose) (X twoCol.transpose) (-g⁻¹ * q) (g⁻¹ * q⁻¹) (g⁻¹ * r) := by
    rw [oneBox_transpose, twoRow_transpose, twoCol_transpose]
    obtain ⟨⟨n1, e1⟩, ⟨n2, e2⟩, n3, e3⟩ := he
    refine ⟨⟨n2, (𝒞.rSymbol_reverse_iff _ _ _).2 (e2.trans (congrArg (· • _) ?_))⟩,
      ⟨n1, (𝒞.rSymbol_reverse_iff _ _ _).2 (e1.trans (congrArg (· • _) ?_))⟩,
      n3, (𝒞.rSymbol_reverse_iff _ _ _).2 (e3.trans (congrArg (· • _) ?_))⟩
    · rw [mul_inv, inv_neg, inv_inv]
    · rw [mul_inv, inv_inv, inv_inv]
    · rw [mul_inv, inv_inv]
  have hsimple : Simple (X twoRow) := hX.2.2.2.1 _ h₂
  have hne1 : IsEmpty (𝟙_ 𝒞.C ≅ X twoRow) :=
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁).unit_left
  rcases hg with hg | hg
  · subst hg
    have hev' : HasEigenvalues (k := ℂ) (C := (𝒞.reverse.negate γ).C) (X oneBox.transpose)
        (X twoRow.transpose) (X twoCol.transpose) (1 * q) (-1 * q⁻¹) (1 * r⁻¹) := by
      have hodd' : γ.component (Multiplicative.ofAdd 1) (X oneBox.transpose) := by
        rwa [oneBox_transpose]
      obtain ⟨⟨n1, e1⟩, ⟨n2, e2⟩, n3, e3⟩ := hev
      refine ⟨⟨n1, ?_⟩, ⟨n2, ?_⟩, n3, ?_⟩
      · have h := (𝒞.reverse.rSymbol_negate_iff γ _ _ hodd' _).2 e1
        rw [show -(-(1 : ℂ)⁻¹ * q) = 1 * q by simp] at h
        exact h
      · have h := (𝒞.reverse.rSymbol_negate_iff γ _ _ hodd' _).2 e2
        rw [show -((1 : ℂ)⁻¹ * q⁻¹) = -1 * q⁻¹ by simp] at h
        exact h
      · have h := (𝒞.reverse.rSymbol_negate_iff γ _ _ hodd' _).2 e3
        have hrinv : r⁻¹ = -r := inv_eq_of_mul_eq_one_right (by linear_combination -hr)
        rw [show -((1 : ℂ)⁻¹ * r) = 1 * r⁻¹ by simp [hrinv]] at h
        exact h
    obtain ⟨F, hFb, ⟨hT', hFe⟩, ⟨e⟩⟩ := key (𝒞.reverse.negate γ)
      (fun μ => X μ.transpose) hT hev'
    have := hT'.1
    have := hT'.2.1
    let F₀ : 𝒞.C ⥤ 𝒞.C := F
    let _ : F₀.Monoidal := hFb.toMonoidal
    have : F₀.Additive := hT'.1
    have : F₀.Linear ℂ := hT'.2.1
    have : F₀.IsEquivalence := hFe
    have e₀ : F₀.obj (X oneBox) ≅ X oneBox := e ≪≫ eqToIso (congrArg X oneBox_transpose)
    have hrow : Nonempty (F₀.obj (X twoRow) ≅ X twoCol) := by
      obtain ⟨i⟩ := nonempty_obj_iso_of_hasEigenvalues F hsimple hne1
        (IsBoxRuleLabelling.hasThreeSummandSquare (C := (𝒞.reverse.negate γ).C) ℂ hT h₂ h₁₁)
        e hq1 he hev'
      exact ⟨i ≪≫ eqToIso (congrArg X twoRow_transpose)⟩
    refine ⟨F₀, inferInstance, inferInstance, inferInstance, inferInstance,
      component_obj_of_fix hX hS γ hodd F₀ e₀, fun U V hU hV => ?_, hrow⟩
    have hb := hFb.braided U V
    refine hb.trans ?_
    congr 1
    have hU' := component_obj_of_fix hX hS γ hodd F₀ e₀ 1 U hU
    have hV' := component_obj_of_fix hX hS γ hodd F₀ e₀ 1 V hV
    have hc : cyclicBraid (-1 : ℂˣ) (1 : Multiplicative (ZMod 2)) 1 = 1 := pow_zero _
    let b : BraidedCategory 𝒞.C := reverseBraiding 𝒞.C
    have key' : (@BraidedCategory.braiding _ _ _ b (F₀.obj U) (F₀.obj V)).hom =
        (letI := b; (γ.twistBraiding (cyclicBraid (-1 : ℂˣ)) (F₀.obj U) (F₀.obj V)).hom) := by
      let _ : BraidedCategory 𝒞.C := b
      rw [Grading.twistBraiding_hom_of_mem γ _ hU' hV', hc, Units.val_one, one_smul]
    exact key'.symm
  · subst hg
    have hev' : HasEigenvalues (k := ℂ) (C := 𝒞.reverse.C) (X oneBox.transpose)
        (X twoRow.transpose) (X twoCol.transpose) (Complex.I * q) (-Complex.I * q⁻¹)
        (Complex.I * r⁻¹) := by
      convert hev using 1
      · rw [Complex.inv_I, neg_neg]
      · rw [Complex.inv_I]
      · rw [Complex.inv_I, inv_eq_of_mul_eq_one_right (b := -r) (by linear_combination -hr)]
        ring
    obtain ⟨F, hFb, ⟨hT', hFe⟩, ⟨e⟩⟩ := key 𝒞.reverse (fun μ => X μ.transpose) hT hev'
    have := hT'.1
    have := hT'.2.1
    let F₀ : 𝒞.C ⥤ 𝒞.C := F
    let _ : F₀.Monoidal := hFb.toMonoidal
    have : F₀.Additive := hT'.1
    have : F₀.Linear ℂ := hT'.2.1
    have : F₀.IsEquivalence := hFe
    have e₀ : F₀.obj (X oneBox) ≅ X oneBox := e ≪≫ eqToIso (congrArg X oneBox_transpose)
    have hrow : Nonempty (F₀.obj (X twoRow) ≅ X twoCol) := by
      obtain ⟨i⟩ := nonempty_obj_iso_of_hasEigenvalues F hsimple hne1
        (IsBoxRuleLabelling.hasThreeSummandSquare (C := 𝒞.reverse.C) ℂ hT h₂ h₁₁)
        e hq1 he hev'
      exact ⟨i ≪≫ eqToIso (congrArg X twoRow_transpose)⟩
    exact ⟨F₀, inferInstance, inferInstance, inferInstance, inferInstance,
      component_obj_of_fix hX hS γ hodd F₀ e₀, fun U V _ _ => hFb.braided U V, hrow⟩

/-- **The reversing functor**: a monoidal self-equivalence which keeps the parities, reverses the
braiding on even objects and takes the diagram `[2]` to `[1, 1]`. -/
theorem exists_reversingFunctor {A : Type w} [Ring A] {B : Set A}
    {N : ℕ} (hN : 3 ≤ N) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling (symplecticLabels N N) X)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (hγ : ∀ μ ∈ symplecticLabels N N, γ.component (boxParity μ) (X μ)) :
    ∃ (F : 𝒞.C ⥤ 𝒞.C) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
      (∀ g (Y : 𝒞.C), γ.component g Y → γ.component g (F.obj Y)) ∧
      (∀ U V : 𝒞.C, γ.component 1 U → γ.component 1 V →
        Functor.LaxMonoidal.μ F U V ≫ F.map (β_ U V).hom =
          (β_ (F.obj V) (F.obj U)).inv ≫ Functor.LaxMonoidal.μ F V U) ∧
      Nonempty (F.obj (X twoRow) ≅ X twoCol) := by
  have := 𝒞.isTensor.toIsMultitensor
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  have h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet false false N N := fun μ hμ => by
    rw [labelSet_false_false]
    exact three_mem_symplecticLabels hN hN hμ
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  have hS := isConnectedBelow_symplecticLabels N N
  have hX' : IsBoxRuleLabelling (labelSet false false N N) X := by rwa [labelSet_false_false]
  obtain ⟨q, r, g, hok, he⟩ := exists_isFusionTriple_of_labelling h3 𝒞 X hX'
  have hr : r ^ 2 = -1 := by
    refine sq_eq_neg_one_of_isFusionTriple hN (q := q) (γ := g) ?_
    rwa [← labelSet_false_false]
  have hq1 : g * q ≠ -g * q⁻¹ := by
    intro heq
    refine IsBoxRuleLabelling.eigenvalue_ne ℂ hX' h₂ h₁₁ (Or.inr (Or.inr
      ⟨h3 _ (by decide), h3 _ (by decide), h3 _ (by decide)⟩)) he ?_
    linear_combination heq
  exact exists_reversingFunctor_of_transpose hS
    (Set.ext fun μ => transpose_mem_labels_iff N N μ)
    (labelSet_false_false N N ▸ h₂) (labelSet_false_false N N ▸ h₁₁) 𝒞 hX γ hγ hr hok.1 hq1 he
    fun 𝒞' _ hY he' => fusion_equivalence h3 hS (labelSet_false_false N N).subset
      (labelSet_false_false N N ▸ exists_reference_fusion.{w, v, u} h3) 𝒞 𝒞' hX hY hok he he'

/-- **The even part at equal rank and level is braided equivalent to its reverse.** -/
theorem isBraidedEquivalent_component_one_revBraided {A : Type w} [Ring A] {B : Set A}
    {N : ℕ} (hN : 3 ≤ N) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling (symplecticLabels N N) X)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (hγ : ∀ μ ∈ symplecticLabels N N, γ.component (boxParity μ) (X μ)) :
    IsBraidedEquivalent ℂ (γ.component 1).FullSubcategory
      (RevBraided (γ.component 1).FullSubcategory) := by
  obtain ⟨F, _, _, _, _, hF, hβ, -⟩ := exists_reversingFunctor hN 𝒞 hX γ hγ
  exact isBraidedEquivalent_component_one_of_functor γ F hF hβ

end TensorCat.SymplecticLevel
