/-
Modules over an algebra with an action of a group, and the functions on a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.Separability
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample

/-!
# Modules with an action of a group are free on their invariants

Let a finite group `G`, whose order is invertible, act on an algebra `A` and on an `A`-module `M` of
a linear monoidal category. The invariants `X` of `M` split off. If `A` has the properties of the
algebra of functions on `G`, the action of `A` gives an isomorphism `A ⊗ X ≅ M`.

* `Published5.isIso_act`: the isomorphism `A ⊗ X ≅ M`.
* `Published5.exists_whiskerLeft_eq`: the morphisms of free modules that commute with the actions of
  `G` come from morphisms of objects.
* `Published5.regularSep`, `Published5.regularSum`: the morphisms `δ_g ↦ δ_g ⊗ δ_g` and
  `f ↦ ∑ g, f g` for the algebra of functions on `G`.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory

section Descent

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]

/-- If the order of the group is invertible, the invariants of an action on an object split off. -/
theorem exists_invariants [IsIdempotentComplete D] {M : D} {v : G → (M ⟶ M)}
    (hv : ∀ g h, v h ≫ v g = v (g * h)) {c : k} (hc : c * Fintype.card G = 1) :
    ∃ (X : D) (i : X ⟶ M) (q : M ⟶ X), i ≫ q = 𝟙 X ∧ q ≫ i = c • ∑ g, v g ∧ ∀ g, i ≫ v g = i := by
  have h1 (g : G) : (∑ h, v h) ≫ v g = ∑ h, v h := by
    simp only [Preadditive.sum_comp, hv]
    exact Equiv.sum_comp (Equiv.mulLeft g) v
  have h2 : (c • ∑ g, v g) ≫ (c • ∑ g, v g) = c • ∑ g, v g := by
    rw [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul,
      mul_assoc, hc, mul_one]
  obtain ⟨X, i, q, hi, hq⟩ := IsIdempotentComplete.idempotents_split M _ h2
  refine ⟨X, i, q, hi, hq, fun g => ?_⟩
  have h3 : i ≫ (c • ∑ g, v g) = i := by rw [← hq, reassoc_of% hi]
  rw [← h3, Category.assoc, Linear.smul_comp, h1]

variable [DecidableEq G] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {A : D} [MonObj A] {r : G → (A ⟶ A)} {s : A ⟶ A ⊗ A} {t : A ⟶ 𝟙_ D}
  (h₁ : ∀ g, s ≫ A ◁ r g ≫ MonObj.mul = if g = 1 then 𝟙 A else 0)
  (h₂ : ∑ g, r g = t ≫ MonObj.one)
  (h₃ : MonObj.mul ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul)
  {M X : D} {a : A ⊗ M ⟶ M} {v : G → (M ⟶ M)}
  (ha : A ◁ a ≫ a = (α_ A A M).inv ≫ MonObj.mul ▷ M ≫ a) (ha' : MonObj.one ▷ M ≫ a = (λ_ M).hom)
  (hv : ∀ g, a ≫ v g = (r g ⊗ₘ v g) ≫ a) {i : X ⟶ M} {q : M ⟶ X}
  (hi : i ≫ q = 𝟙 X) (hiv : ∀ g, i ≫ v g = i) {c : k} (hq : q ≫ i = c • ∑ g, v g)

include h₁ ha ha' hv hq in
/-- The map `m ↦ ∑ g, δ_g ⊗ q (δ_g m)` is a section of the action `a ⊗ x ↦ a x` on the invariants,
up to the factor `c`. -/
theorem section_act (hv1 : v 1 = 𝟙 M) : ((λ_ M).inv ≫ (MonObj.one ≫ s) ▷ M ≫ (α_ A A M).hom ≫
    A ◁ (a ≫ q)) ≫ A ◁ i ≫ a = c • 𝟙 M := by
  have h (g : G) : (λ_ M).inv ≫ (MonObj.one ≫ s) ▷ M ≫ (α_ A A M).hom ≫ A ◁ (a ≫ v g) ≫ a =
      if g = 1 then 𝟙 M else 0 := by
    rw [hv, whiskerLeft_comp_assoc, ha, ← MonoidalCategory.id_tensorHom,
      ← associator_naturality_assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight_assoc,
      MonoidalCategory.id_tensorHom, whiskerRight_comp_tensorHom_assoc, Category.assoc, h₁]
    split_ifs with hg
    · subst hg
      simp [hv1, ha']
    · simp
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, Category.assoc, hq]
  simp only [Linear.comp_smul, Preadditive.comp_sum, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_sum, Linear.smul_comp, Preadditive.sum_comp, h]
  simp

omit [Group G] [DecidableEq G] [MonoidalLinear k D] in
include h₂ ha' hv hi hiv hq in
/-- The projection to the invariants takes `a x`, for an invariant `x`, to a multiple of `x`. -/
theorem act_invariants : A ◁ i ≫ a ≫ q = c • (t ▷ X ≫ (λ_ X).hom) := by
  have h (g : G) : A ◁ i ≫ a ≫ v g ≫ q = (r g ⊗ₘ i) ≫ a ≫ q := by
    rw [reassoc_of% hv, whiskerLeft_comp_tensorHom_assoc, hiv]
  have h' : A ◁ i ≫ a ≫ q = A ◁ i ≫ a ≫ (q ≫ i) ≫ q := by
    rw [Category.assoc, hi, Category.comp_id]
  rw [h', hq]
  simp only [Linear.comp_smul, Preadditive.comp_sum, Linear.smul_comp, Preadditive.sum_comp, h]
  rw [← Preadditive.sum_comp, ← sum_tensor, h₂, ← whiskerRight_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% ha', leftUnitor_naturality_assoc,
    hi, Category.comp_id]

include h₁ h₂ h₃ ha ha' hv hi hiv hq in
/-- The map `m ↦ ∑ g, δ_g ⊗ q (δ_g m)` is a retraction of the action `a ⊗ x ↦ a x` on the
invariants, up to the factor `c`. -/
theorem act_retraction : (A ◁ i ≫ a) ≫ (λ_ M).inv ≫ (MonObj.one ≫ s) ▷ M ≫ (α_ A A M).hom ≫
    A ◁ (a ≫ q) = c • 𝟙 (A ⊗ X) := by
  have h4 : s = (λ_ A).inv ≫ (MonObj.one ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul := by
    rw [comp_whiskerRight_assoc, ← h₃, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  have h5 : a ≫ (λ_ M).inv ≫ (MonObj.one ≫ s) ▷ M ≫ (α_ A A M).hom ≫ A ◁ a =
      s ▷ M ≫ (α_ A A M).hom ≫ A ◁ a := by
    conv_rhs => rw [h4]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ha]
    monoidal
  have h6 := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => h₁ g
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, h₂] at h6
  have h7 : s ≫ A ◁ t ≫ (ρ_ A).hom = 𝟙 A := by simpa using h6
  rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, reassoc_of% h5, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, act_invariants h₂ ha' hv hi hiv hq,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
  refine congrArg (c • ·) (Eq.trans ?_ ((congrArg (· ▷ X) h7).trans (id_whiskerRight _ _)))
  monoidal

include h₁ h₂ h₃ ha ha' hv hi hiv hq in
/-- The action of `A` on the invariants gives an isomorphism `A ⊗ X ≅ M`. -/
theorem isIso_act (hv1 : v 1 = 𝟙 M) (hc : c ≠ 0) : IsIso (A ◁ i ≫ a) :=
  ⟨c⁻¹ • ((λ_ M).inv ≫ (MonObj.one ≫ s) ▷ M ≫ (α_ A A M).hom ≫ A ◁ (a ≫ q)), by
    rw [Linear.comp_smul, act_retraction h₁ h₂ h₃ ha ha' hv hi hiv hq, inv_smul_smul₀ hc], by
    rw [Linear.smul_comp, section_act h₁ ha ha' hv hq hv1, inv_smul_smul₀ hc]⟩

omit [Group G] [DecidableEq G] [MonoidalLinear k D] in
/-- Taking the sum of the values after tensoring with the functions multiplies a morphism by the
order of the group. -/
theorem one_whiskerLeft_trace {n : ℕ} (ht : MonObj.one ≫ t = n • 𝟙 (𝟙_ D)) {X Y : D} (f : X ⟶ Y) :
    (λ_ X).inv ≫ MonObj.one ▷ X ≫ A ◁ f ≫ t ▷ Y ≫ (λ_ Y).hom = n • f := by
  have h : (n • 𝟙 (𝟙_ D)) ▷ Y = n • 𝟙 _ :=
    ((tensorRight Y).map_nsmul (f := 𝟙 _) (n := n)).trans (by simp)
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ht, h]
  simp

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The free module on `X` is generated by `X`. -/
theorem whiskerLeft_one_mul (X : D) :
    A ◁ ((λ_ X).inv ≫ MonObj.one ▷ X) ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X = 𝟙 (A ⊗ X) := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, MonObj.mul_one]
  simp

omit [Preadditive D] [MonoidalPreadditive D] in
/-- A linear morphism out of the free module on `X` is determined on `X`. -/
theorem whiskerLeft_one_act {φ : A ⊗ X ⟶ M}
    (h : ((α_ A A X).inv ≫ MonObj.mul ▷ X) ≫ φ = A ◁ φ ≫ a) :
    A ◁ ((λ_ X).inv ≫ MonObj.one ▷ X ≫ φ) ≫ a = φ := by
  rw [← Category.assoc _ _ φ, whiskerLeft_comp_assoc, ← h, ← Category.assoc, whiskerLeft_one_mul,
    Category.id_comp]

omit [Group G] [DecidableEq G] [MonoidalLinear k D] in
include h₂ in
/-- A linear morphism of free modules that commutes with the translations comes from a morphism of
`D`. -/
theorem exists_whiskerLeft_eq (hn : (Fintype.card G : k) ≠ 0) {Y : D} {φ : A ⊗ X ⟶ A ⊗ Y}
    (h : ((α_ A A X).inv ≫ MonObj.mul ▷ X) ≫ φ = A ◁ φ ≫ (α_ A A Y).inv ≫ MonObj.mul ▷ Y)
    (hφ : ∀ g, φ ≫ r g ▷ Y = r g ▷ X ≫ φ) (hr : ∀ g, MonObj.one ≫ r g = MonObj.one) :
    ∃ f : X ⟶ Y, A ◁ f = φ := by
  have h1 : MonObj.one ▷ X ≫ φ ≫ (t ≫ MonObj.one) ▷ Y =
      (Fintype.card G : k) • (MonObj.one ▷ X ≫ φ) := by
    rw [← h₂, sum_whiskerRight]
    simp only [Preadditive.comp_sum, hφ, ← comp_whiskerRight_assoc, hr]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  refine ⟨(Fintype.card G : k)⁻¹ • ((λ_ X).inv ≫ MonObj.one ▷ X ≫ φ ≫ t ▷ Y ≫ (λ_ Y).hom), ?_⟩
  have h2 : ((Fintype.card G : k)⁻¹ • ((λ_ X).inv ≫ MonObj.one ▷ X ≫ φ ≫ t ▷ Y ≫ (λ_ Y).hom)) ≫ 
      (λ_ Y).inv ≫ MonObj.one ▷ Y = (λ_ X).inv ≫ MonObj.one ▷ X ≫ φ := by
    rw [Linear.smul_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h1, Linear.comp_smul]
    rw [inv_smul_smul₀ hn]
  rw [← Category.comp_id (_ ◁ _), ← whiskerLeft_one_mul Y, ← whiskerLeft_comp_assoc, h2,
    whiskerLeft_one_act h]

end Descent

section Regular

open Separable

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- Morphisms out of the representation on the functions are determined on the characteristic
functions of the points. -/
theorem regular_hom_ext [DecidableEq G] [Finite G] {X : Rep.FinDim k G}
    {a b : (Rep.FinDim.regularAlgebraMon k G).X ⟶ X}
    (h : ∀ g : G, a.hom.hom (Pi.single g (1 : k) : G → k) =
      b.hom.hom (Pi.single g (1 : k) : G → k)) : a = b :=
  (Rep.finiteDimensional k G).fullyFaithfulι.map_injective (Rep.hom_ext
    (Representation.IntertwiningMap.ext (LinearMap.pi_ext' fun g => LinearMap.ext_ring (h g))))

/-- The dimension of `A ⊗ X`, for the functions `A` on `G`, is the order of the group times the
dimension of `X`. -/
theorem finrank_regular_tensorObj [Finite G] (X : Rep.FinDim k G) :
    Module.finrank k ((Rep.FinDim.regularAlgebraMon k G).X ⊗ X).obj.V =
      Nat.card G * Module.finrank k X.obj.V := by
  have := Fintype.ofFinite G
  exact (Rep.FinDim.finrank_tensorObj _ X).trans (congrArg (· * _)
    ((Rep.FinDim.finrank_regularAlgebra k G).trans Nat.card_eq_fintype_card.symm))

variable [Fintype G]

/-- The sum of the values of a function, as a morphism of representations. -/
def regularSum : (Rep.FinDim.regularAlgebraMon k G).X ⟶ 𝟙_ (Rep.FinDim k G) :=
  (Rep.finiteDimensional k G).fullyFaithfulι.preimage
    (Rep.ofHom ⟨(∑ g : G, LinearMap.proj g : (G → k) →ₗ[k] k), fun h => LinearMap.ext fun f => by
      change (∑ g : G, LinearMap.proj g : (G → k) →ₗ[k] k) (fun x => f (h⁻¹ * x)) =
        (∑ g : G, LinearMap.proj g : (G → k) →ₗ[k] k) f
      simpa using Equiv.sum_comp (Equiv.mulLeft h⁻¹) f⟩)

/-- The value on a function. -/
theorem regularSum_apply (f : G → k) : (regularSum k G).hom.hom f = ∑ g, f g :=
  (LinearMap.sum_apply _ _ _).trans rfl

/-- The sum of the values of the constant function `1` is the order of the group. -/
theorem one_regularSum : MonObj.one (X := (Rep.FinDim.regularAlgebraMon k G).X) ≫ regularSum k G =
    Fintype.card G • 𝟙 _ := by
  refine (Rep.finiteDimensional k G).fullyFaithfulι.map_injective (Rep.hom_ext
    (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)))
  refine Eq.trans (b := Fintype.card G • (1 : k)) ?_ (map_nsmul (AddMonoidHom.mk'
    (fun a : 𝟙_ (Rep.FinDim k G) ⟶ 𝟙_ (Rep.FinDim k G) => a.hom.hom (1 : k)) fun _ _ => rfl)
    (Fintype.card G) (𝟙 _)).symm
  change (regularSum k G).hom.hom (fun _ => (1 : k)) = _
  rw [regularSum_apply]
  simp

variable [DecidableEq G]

/-- The sum of the right translations sends a function to the constant function at the sum of its
values. -/
theorem sum_regularAlgebraTranslation :
    ∑ g, (Rep.FinDim.regularAlgebraTranslation k G g).hom = regularSum k G ≫ MonObj.one := by
  refine regular_hom_ext k G fun a => ?_
  refine (map_sum (AddMonoidHom.mk' (fun b : (Rep.FinDim.regularAlgebraMon k G).X ⟶
    (Rep.FinDim.regularAlgebraMon k G).X => b.hom.hom (Pi.single a (1 : k) : G → k))
      fun _ _ => rfl) _ _).trans ?_
  change ∑ g, (fun x => (Pi.single a (1 : k) : G → k) (x * g)) =
    fun _ => (regularSum k G).hom.hom (Pi.single a (1 : k) : G → k)
  rw [regularSum_apply]
  funext x
  rw [Finset.sum_apply]
  exact Equiv.sum_comp (Equiv.mulLeft x) (Pi.single a (1 : k) : G → k)

/-- The morphism `δ_g ↦ δ_g ⊗ δ_g` of representations. -/
def regularSep : (Rep.FinDim.regularAlgebraMon k G).X ⟶
    (Rep.FinDim.regularAlgebraMon k G).X ⊗ (Rep.FinDim.regularAlgebraMon k G).X :=
  (Rep.finiteDimensional k G).fullyFaithfulι.preimage (sepRep k G)

/-- The morphism splits the product and is a morphism of bimodules. -/
theorem isSeparability_regularSep :
    IsSeparability (Rep.FinDim.regularAlgebraMon k G).X (regularSep k G) :=
  isSeparability_preimage (Rep.finiteDimensional k G).fullyFaithfulι
    (Rep.FinDim.regularAlgebraMon k G).X (hX := (Rep.regularAlgebra k G).mon)
    (sepRep_isSeparability k G)

/-- The product of the characteristic function of a point with its translate by `g` is zero unless
`g = 1`. -/
theorem regularSep_translation (g : G) : regularSep k G ≫ (Rep.FinDim.regularAlgebraMon k G).X ◁
    (Rep.FinDim.regularAlgebraTranslation k G g).hom ≫ MonObj.mul = if g = 1 then 𝟙 _ else 0 := by
  refine regular_hom_ext k G fun a => ?_
  have h : (regularSep k G).hom.hom (Pi.single a (1 : k) : G → k) =
      (Pi.single a (1 : k) : G → k) ⊗ₜ[k] (Pi.single a (1 : k) : G → k) :=
    (sepLinear_single k G a 1).trans (one_smul _ _)
  refine Eq.trans (b := (Pi.single a (1 : k) : G → k) * fun x => (Pi.single a (1 : k) : G → k)
    (x * g)) (congrArg ((Rep.FinDim.regularAlgebraMon k G).X ◁
      (Rep.FinDim.regularAlgebraTranslation k G g).hom ≫ MonObj.mul).hom.hom h) ?_
  split_ifs with hg
  · change _ = (Pi.single a (1 : k) : G → k)
    funext x
    by_cases hx : x = a <;> simp [hx, hg]
  · change _ = (0 : G → k)
    funext x
    by_cases hx : x = a <;> simp [hx, hg]

end Regular

end Published5

end
