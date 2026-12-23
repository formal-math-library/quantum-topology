import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FreeMod.Forget
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.TensorCat.Condensable
import Canon.TensorCat.Modular

/-!
# The dimension of a condensable algebra is not zero

Let `A` be a condensable algebra of a braided fusion category `C`.

* `TensorCat.IsCondensable.eq_zero_of_comp_mul_comp`: for a counit `e : A ⟶ 𝟙` of the unit, the
  form `μ ≫ e` on `A` is non-degenerate: `x : X ⟶ A` with `x ▷ A ≫ μ ≫ e = 0` is zero.  Indeed
  the module map `X ⊗ A ⟶ A` given by `x` has a section when it is not zero, as morphisms of free
  modules are regular and the unit module has scalar endomorphisms only.
* `TensorCat.IsCondensable.exists_copairing`: a separability section of the multiplication,
  rescaled, gives a central copairing `κ : 𝟙 ⟶ A ⊗ A` of that form, with `κ ≫ μ` a non-zero
  multiple of the unit.
* `TensorCat.IsCondensable.ribbonScalarDim_ne_zero`: when `θ_A = 𝟙` that multiple is the
  dimension of `A`, so the dimension of `A` is not zero.
* `TensorCat.ribbonDim_eq_of_zigzag`: one zigzag identity suffices to compute a dimension.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

section Zigzag

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Morphisms `c : 𝟙 ⟶ X ⊗ N` and `e : N ⊗ X ⟶ 𝟙` that satisfy one zigzag identity compute the
dimension of `X`: it is `c`, the twist on `X`, the braiding and `e`. -/
theorem ribbonDim_eq_of_zigzag (θ : 𝟭 C ≅ 𝟭 C) {X N : C} (c : 𝟙_ C ⟶ X ⊗ N)
    (e : N ⊗ X ⟶ 𝟙_ C) (h : c ▷ X ≫ (α_ X N X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv) :
    ribbonDim θ X = c ≫ θ.hom.app X ▷ N ≫ (β_ X N).hom ≫ e := by
  let φ : N ⟶ (Xᘁ : C) :=
    (ρ_ N).inv ≫ N ◁ η_ X (Xᘁ : C) ≫ (α_ N X (Xᘁ : C)).inv ≫ e ▷ (Xᘁ : C) ≫ (λ_ _).hom
  let ψ : (Xᘁ : C) ⟶ N :=
    (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ c ≫ (α_ (Xᘁ : C) X N).inv ≫ ε_ X (Xᘁ : C) ▷ N ≫ (λ_ N).hom
  have hφ : φ ▷ X ≫ ε_ X (Xᘁ : C) = e := by
    calc φ ▷ X ≫ ε_ X (Xᘁ : C)
        = 𝟙 _ ⊗≫ N ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ (e ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫
            𝟙 _ := by
          simp only [φ]; monoidal
      _ = 𝟙 _ ⊗≫ N ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ e := by
          rw [← whisker_exchange]; monoidal
      _ = e := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hψ : η_ X (Xᘁ : C) ≫ X ◁ ψ = c := by
    calc η_ X (Xᘁ : C) ≫ X ◁ ψ
        = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ 𝟙_ C ≫ (X ⊗ (Xᘁ : C)) ◁ c) ⊗≫
            X ◁ ε_ X (Xᘁ : C) ▷ N ⊗≫ 𝟙 _ := by
          simp only [ψ]; monoidal
      _ = c ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ N ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = c := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hz : ψ ≫ φ = 𝟙 (Xᘁ : C) := by
    refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) ?_
    rw [comp_whiskerRight, Category.assoc, hφ, id_whiskerRight, Category.id_comp]
    calc ψ ▷ X ≫ e
        = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ c ▷ X ⊗≫ (ε_ X (Xᘁ : C) ▷ (N ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
          simp only [ψ]; monoidal
      _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (c ▷ X ≫ (α_ X N X).hom ≫ X ◁ e) ⊗≫ ε_ X (Xᘁ : C) := by
          rw [← whisker_exchange]; monoidal
      _ = ε_ X (Xᘁ : C) := by
          rw [h]; monoidal
  have hmid : ∀ t : X ⟶ X, X ◁ ψ ≫ t ▷ N ≫ (β_ X N).hom ≫ φ ▷ X =
      t ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom := by
    intro t
    rw [← BraidedCategory.braiding_naturality_right, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hz, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  calc ribbonDim θ X
      = η_ X (Xᘁ : C) ≫ (𝟙 X ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫
          ε_ X (Xᘁ : C) := ribbonTrace_eq_of_exactPairing θ X (Xᘁ : C) (𝟙 X)
    _ = η_ X (Xᘁ : C) ≫ (X ◁ ψ ≫ θ.hom.app X ▷ N ≫ (β_ X N).hom ≫ φ ▷ X) ≫
          ε_ X (Xᘁ : C) := by
      erw [hmid (θ.hom.app X)]
      simp only [Category.id_comp, Category.assoc]
    _ = _ := by
      simp only [Category.assoc]
      rw [← Category.assoc, hψ, hφ]

end Zigzag

namespace IsCondensable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- The unit of a condensable algebra is not zero. -/
theorem one_ne_zero [MonoidalPreadditive C] (hA : IsCondensable k A) : η[A] ≠ 0 := by
  intro h0
  have hA0 : 𝟙 A = 0 := by
    rw [← cancel_epi (λ_ A).hom, ← MonObj.one_mul, h0]
    simp
  have : Subsingleton (𝟙_ C ⟶ A) :=
    ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, hA0, comp_zero, comp_zero]⟩
  have h := hA.2.2
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

/-- Every morphism from the unit object to a condensable algebra is a multiple of the unit. -/
theorem exists_smul_one_eq [MonoidalPreadditive C] (hA : IsCondensable k A) (f : 𝟙_ C ⟶ A) :
    ∃ c : k, c • η[A] = f :=
  (finrank_eq_one_iff_of_nonzero' _ hA.one_ne_zero).1 hA.2.2 f

variable [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- In a fusion category the unit of a condensable algebra has a left inverse `A ⟶ 𝟙`. -/
theorem exists_counit (hA : IsCondensable k A) : ∃ e : A ⟶ 𝟙_ C, η[A] ≫ e = 𝟙 (𝟙_ C) := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k η[A]
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (η[A] ≫ g)
  have h1 : c • η[A] = (1 : k) • η[A] := by
    rw [one_smul]
    conv_rhs => rw [← hg, ← Category.assoc, ← hc, Linear.smul_comp, Category.id_comp]
  exact ⟨g, by rw [← hc, smul_left_injective k hA.one_ne_zero h1, one_smul]⟩

/-- A non-zero module map `X ⊗ A ⟶ A` from a free module to a condensable algebra, given by
`x : X ⟶ A`, has a section: a morphism `s : 𝟙 ⟶ X ⊗ A` that it carries to the unit. -/
theorem exists_comp_mul_eq_one (hA : IsCondensable k A) {X : C} {x : X ⟶ A} (hx : x ≠ 0) :
    ∃ s : 𝟙_ C ⟶ X ⊗ A, s ≫ x ▷ A ≫ μ[A] = η[A] := by
  let f : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of (𝟙_ C) := ⟨x ≫ (λ_ A).inv⟩
  obtain ⟨g, hg⟩ := FreeMod.exists_comp_comp_eq hA.2.1
    (fun h => SemisimpleAbelian.exists_regular_of_isSemisimple k h) f
  have key : f.hom ▷ A ≫ FreeMod.act A (𝟙_ C) = x ▷ A ≫ μ[A] ≫ (λ_ A).inv := by
    simp only [f, FreeMod.act]
    monoidal
  have hunit : FreeMod.unit A (𝟙_ C) = η[A] ≫ (λ_ A).inv := by
    rw [FreeMod.unit, leftUnitor_inv_naturality, unitors_inv_equal]
  obtain ⟨c, hc⟩ := hA.exists_smul_one_eq (g.hom ≫ x ▷ A ≫ μ[A])
  have he : (g ≫ f).hom = c • FreeMod.unit A (𝟙_ C) := by
    rw [FreeMod.comp_hom, key, hunit, ← Linear.smul_comp, hc]
    simp only [Category.assoc]
  have hfe : (f ≫ g ≫ f).hom = c • f.hom := by
    rw [FreeMod.comp_hom, he, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, FreeMod.unit_whiskerRight_act, Category.comp_id]
  rw [hg] at hfe
  have hf : f.hom ≠ 0 := fun h => hx ((cancel_mono (λ_ A).inv).1 (h.trans zero_comp.symm))
  have hc1 : c = 1 := (smul_left_injective k hf
    (show (1 : k) • f.hom = c • f.hom by rw [one_smul, ← hfe])).symm
  exact ⟨g.hom, by rw [← hc, hc1, one_smul]⟩

/-- **The form of a condensable algebra is non-degenerate**: if `η ≫ e = 𝟙` and `x : X ⟶ A`
has `x ▷ A ≫ μ ≫ e = 0`, then `x = 0`. -/
theorem eq_zero_of_comp_mul_comp (hA : IsCondensable k A) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) {X : C} {x : X ⟶ A} (h : x ▷ A ≫ μ[A] ≫ e = 0) : x = 0 := by
  by_contra hx
  obtain ⟨s, hs⟩ := hA.exists_comp_mul_eq_one hx
  have h1 : η[A] ≫ e = 0 := by
    rw [← hs]
    simp only [Category.assoc, h, comp_zero]
  exact id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
    (he.symm.trans h1)

/-- **The copairing of a condensable algebra.**  For a left inverse `e` of the unit there are a
morphism `κ : 𝟙 ⟶ A ⊗ A` and a non-zero scalar `d` with `κ ≫ μ = d • η`, with `κ` commuting
with multiplication from the outside, and inverse to the form `μ ≫ e`. -/
theorem exists_copairing [RightRigidCategory C] (hA : IsCondensable k A) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) :
    ∃ (κ : 𝟙_ C ⟶ A ⊗ A) (d : k), d ≠ 0 ∧ κ ≫ μ[A] = d • η[A] ∧
      (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
        (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ∧
      κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv := by
  obtain ⟨s, hs1, hsL, hsR⟩ := hA.2.1
  let x : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ s
  obtain ⟨c, hc⟩ := hA.exists_smul_one_eq (x ≫ A ◁ e ≫ (ρ_ A).hom)
  have hxμ : x ≫ μ[A] = η[A] := by simp [x, hs1]
  have hL : A ◁ x ≫ (α_ A A A).inv ≫ μ[A] ▷ A = (ρ_ A).hom ≫ s := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hsL, ← Category.assoc, MonObj.mul_one]
  have hR : x ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = (λ_ A).hom ≫ s := by
    rw [comp_whiskerRight, Category.assoc, hsR, ← Category.assoc, MonObj.one_mul]
  have hw : s ≫ A ◁ e = c • (ρ_ A).inv := by
    rw [← cancel_mono (ρ_ A).hom, Category.assoc, Linear.smul_comp, Iso.inv_hom_id,
      ← cancel_epi (ρ_ A).hom, ← Category.assoc (ρ_ A).hom s, ← hL, Linear.comp_smul,
      Category.comp_id]
    conv_rhs => rw [← MonObj.mul_one A]
    calc (A ◁ x ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ A ◁ e ≫ (ρ_ A).hom
        = A ◁ x ≫ (α_ A A A).inv ≫ (μ[A] ▷ A ≫ A ◁ e) ≫ (ρ_ A).hom := by
          simp only [Category.assoc]
      _ = A ◁ (x ≫ A ◁ e ≫ (ρ_ A).hom) ≫ μ[A] := by
          rw [← whisker_exchange]; monoidal
      _ = c • (A ◁ η[A] ≫ μ[A]) := by
          rw [← hc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  have hz : x ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = c • ((λ_ A).hom ≫ (ρ_ A).inv) := by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hR, hw, Linear.comp_smul]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hz
    let u : (Aᘁ : C) ⟶ A :=
      (ρ_ _).inv ≫ (Aᘁ : C) ◁ x ≫ (α_ _ A A).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom
    have hu : u = 0 := by
      refine hA.eq_zero_of_comp_mul_comp he ?_
      calc u ▷ A ≫ μ[A] ≫ e
          = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ x ▷ A ⊗≫
              (ε_ A (Aᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (μ[A] ≫ e)) ⊗≫ 𝟙 _ := by
            simp only [u]; monoidal
        _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (x ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e)) ⊗≫
              ε_ A (Aᘁ : C) := by
            rw [← whisker_exchange]; monoidal
        _ = 0 := by
            rw [hz]; simp [monoidalComp]
    have hxu : x = η_ A (Aᘁ : C) ≫ A ◁ u := by
      symm
      calc η_ A (Aᘁ : C) ≫ A ◁ u
          = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ 𝟙_ C ≫ (A ⊗ (Aᘁ : C)) ◁ x) ⊗≫
              A ◁ ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by
            simp only [u]; monoidal
        _ = x ⊗≫ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
        _ = x := by
            rw [ExactPairing.evaluation_coevaluation'']; monoidal
    rw [hu, MonoidalPreadditive.whiskerLeft_zero, comp_zero] at hxu
    exact hA.one_ne_zero (by rw [← hxμ, hxu, zero_comp])
  refine ⟨c⁻¹ • x, c⁻¹, inv_ne_zero hc0, by rw [Linear.smul_comp, hxμ], ?_, ?_⟩
  · simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    rw [hL, hR, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hz, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- With a copairing `κ` and `θ_A = 𝟙`, the dimension of the algebra is the multiple of the
unit that `κ ≫ μ` is. -/
theorem ribbonScalarDim_eq [RightRigidCategory C] (hA : IsCondensable k A) {θ : 𝟭 C ≅ 𝟭 C}
    (hθA : θ.hom.app A = 𝟙 A) {e : A ⟶ 𝟙_ C} (he : η[A] ≫ e = 𝟙 (𝟙_ C)) {κ : 𝟙_ C ⟶ A ⊗ A}
    {d : k} (hκ : κ ≫ μ[A] = d • η[A])
    (hzig : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv) :
    ribbonScalarDim k θ A = d := by
  have := hA.1
  have h : ribbonDim θ A = d • 𝟙 (𝟙_ C) :=
    calc ribbonDim θ A = κ ≫ θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ e :=
          ribbonDim_eq_of_zigzag θ κ (μ[A] ≫ e) hzig
      _ = d • 𝟙 (𝟙_ C) := by
          rw [hθA]
          erw [id_whiskerRight, Category.id_comp]
          rw [← Category.assoc (β_ A A).hom, IsCommMonObj.mul_comm, ← Category.assoc, hκ,
            Linear.smul_comp, he]
  rw [ribbonScalarDim, h]
  exact endScalar_smul_id k
    (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))) d

/-- **The dimension of a condensable algebra is not zero** when the twist is trivial on it. -/
theorem ribbonScalarDim_ne_zero [RightRigidCategory C] (hA : IsCondensable k A)
    {θ : 𝟭 C ≅ 𝟭 C} (hθA : θ.hom.app A = 𝟙 A) : ribbonScalarDim k θ A ≠ 0 := by
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, hd, hκ, -, hzig⟩ := hA.exists_copairing he
  rwa [hA.ribbonScalarDim_eq hθA he hκ hzig]

end IsCondensable

end TensorCat
