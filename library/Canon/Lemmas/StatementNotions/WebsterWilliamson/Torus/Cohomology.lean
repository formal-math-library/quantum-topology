import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.GysinTheory

/-!
# The `ℓ`-adic cohomology of the classifying stack of a torus

Chern classes of characters determine the `ℓ`-adic cohomology of the classifying stack of a torus.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.exists_values`: the cohomology in even degrees
  consists of homogeneous polynomials, and the Chern class of a character is a linear polynomial.
* `WebsterWilliamson.QuotientStack.ChernClasses.eq_zero_of_odd`: the cohomology in odd degrees.
* `WebsterWilliamson.QuotientStack.ChernClasses.valueEnd_comp`: the Frobenius automorphism.
-/

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

section InverseImage

variable {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U} (hθ : θ.IsSmooth)

variable (F ℓ) in
/-- The inverse image for the composite of two smooth maps. -/
def inverseImageComp : inverseImage (F := F) hθ ℤ_[ℓ] ⋙ inverseImage hφ ℤ_[ℓ] ⟶
    inverseImage (hθ.comp hφ) ℤ_[ℓ] where
  app X := ObjectProperty.homMk (𝟙 _)

theorem map_regularIso :
    (inverseImage hφ ℤ_[ℓ]).map (regularIso F hθ ℓ).hom ≫ (regularIso F hφ ℓ).hom =
      (inverseImageComp F ℓ hφ hθ).app (regularSheaf U F ℓ) ≫ (regularIso F (hθ.comp hφ) ℓ).hom :=
  rfl

theorem map_constantIso [NeZero (ℓ : k)] (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).map (constantIso F hθ ℓ b).hom ≫ (constantIso F hφ ℓ b).hom =
      (inverseImageComp F ℓ hφ hθ).app (constantSheaf F ℓ ∅ b) ≫
        (constantIso F (hθ.comp hφ) ℓ b).hom :=
  rfl

end InverseImage

namespace ChernClasses

variable [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

include c

theorem exists_gysinTheory : ∃ (G : GysinTheory.{w} k ℤ_[ℓ]) (e : ∀ S b a, G.E S b a ≃ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) a), (∀ b, G.eigenvalue b = twistUnit k ℓ b) ∧
    (∀ {S} (χ : Character S) {b b'} (h : b + 1 = b') {a} (x : G.E S b a),
      e S b' (a + 2) (G.mul χ h a x) = (e S b a x).comp (c.chern χ h) rfl) ∧
    (∀ S b a (x : G.E S b a), e S b a (G.frobenius S b a x) =
      (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (X := regularSheaf S F ℓ)
        (Y := regularSheaf S F ℓ) (valueEnd F (regularAut ℓ) ∅)).comp (e S b a x) (zero_add a)) ∧
    ∀ S b, e S b 0 (G.unit S b) =
      Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (unitSection ℓ S F b) :=
  ⟨{E S b a := Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) a
    addCommGroup S b a :=
      Ext.instAddCommGroup (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    module S b a := Ext.instModule (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    unit S b :=
      Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (unitSection ℓ S F b)
    pull hφ b := extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b)
    mul {_} χ {_ _} h a := (c.chern χ h).postcompOfLinear ℤ_[ℓ] _ rfl
    frobenius S b a := (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (X := regularSheaf S F ℓ) (Y := regularSheaf S F ℓ)
        (valueEnd F (regularAut ℓ) ∅)).precompOfLinear ℤ_[ℓ] _ (zero_add a)
    eigenvalue b := (twistUnit k ℓ b).1
    pull_unit hφ b := extMap_mk₀ ℤ_[ℓ] _ rfl
    frobenius_unit S b := (Ext.mk₀_comp_mk₀ _ _).trans <|
      (congrArg (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])))
        (valueEnd_comp_unitSection ℓ F b)).trans (Ext.mk₀_smul _ _)
    pull_frobenius {_ _ _} hφ {b a} x := by
      refine (extMap_comp ℤ_[ℓ] _ (regularIso F hφ ℓ) (constantIso F hφ ℓ b) _ x
        (zero_add a)).trans ?_
      congr 1
      exact extMap_mk₀ ℤ_[ℓ] _ rfl
    mul_frobenius {_} _ {_ _} _ {a} _ :=
      Ext.comp_assoc _ _ _ (zero_add a) rfl (by rw [zero_add])
    pull_pull {_ _ _ _ _} hφ hθ {b _} := extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ hθ hφ)
      (map_regularIso hθ hφ) (map_constantIso hθ hφ b)
    pull_mul {_ _ _} hφ {_ _ _} hχ {_ b'} h {_} x :=
      extMap_comp_eq_zsmul ℤ_[ℓ] _ (constantIso F hφ ℓ b') x (c.map_chern hφ hχ h) rfl
    injective_pull {_} χ b {a} ha := by
      refine (injective_extMap_iff ℤ_[ℓ] _).2 ?_
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · rw [Ext.mapExactFunctor₀]
        exact Ext.homEquiv₀.symm.injective.comp
          ((c.bijective_map χ b _).1.comp Ext.homEquiv₀.injective)
      · exact c.injective_map_one χ b _
    exists_mul_eq {_} χ {_ _} h {_ x} hx :=
      (c.map_eq_zero_iff χ h x).1 ((extMap_eq_zero_iff ℤ_[ℓ] _ x).1 hx)
    injective_mul {_} χ {_ _} h {a} h' := (injective_iff_map_eq_zero _).2 <|
      (c.surjective_map_iff χ h _ a).1 ((surjective_extMap_iff ℤ_[ℓ] _).1 h')
    bijective_smul_unit {_} hS b := by
      convert (Ext.mk₀_bijective (C := Sheaf (etaleTopology _ F) (ModuleCat.{0} ℤ_[ℓ])) _ _).comp
        (hS.bijective_smul_unitSection (F := F) (ℓ := ℓ) b) using 2
      exact (Ext.mk₀_smul (C := Sheaf (etaleTopology _ F) (ModuleCat.{0} ℤ_[ℓ])) _ _).symm
    subsingleton {_} hS b {a} ha := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      exact subsingleton_of_forall_eq 0
        (hS.ext_eq_zero (hS.surjective_transition_constantSheaf b) a) },
    fun _ _ _ ↦ .refl _ _, fun _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

variable {κ : Type} [Fintype κ] {χ : κ → Character S} (h : IsFrame χ ∅) (x₀ : S.Points k) {b : ℤ}

include h x₀

/-- The classes of even degree are given by their values at the cocharacters, which are those of the
homogeneous polynomials. The product with the Chern class of a character multiplies the values by
those of the character. -/
theorem exists_values (b : ℤ) : ∃ v : ∀ n : ℕ, (κ → ℤ) →
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ (b + n)) (2 * n) →ₗ[ℤ_[ℓ]] ℤ_[ℓ],
    (∀ n, HasValues (v n) 1 (MvPolynomial.homogeneousSubmodule κ ℤ_[ℓ] n)) ∧
    ∀ (ξ : Character S) (e : κ → ℤ) (_ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      ξ.value A g = ∏ s, (χ s).value A g ^ e s) (n : ℕ) (h : b + n + 1 = b + (n + 1 : ℕ)) ψ y,
      v (n + 1) ψ (y.comp (c.chern ξ h) rfl) = (∑ s, e s * ψ s : ℤ) * v n ψ y := by
  obtain ⟨G, e, -, he, -⟩ := c.exists_gysinTheory
  refine ⟨fun n ψ ↦ G.value (b := b) h x₀ n ψ ∘ₗ (e S (b + n) (2 * n)).symm.toLinearMap,
    fun n ↦ (G.hasValues x₀ h n).comp_equiv _, fun ξ m hξ n h' ψ y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (e S _ _).surjective y
  have h₁ : (e S _ _).symm ((e S _ _ y).comp (c.chern ξ h') rfl) = G.mul ξ h' _ y :=
    (LinearEquiv.symm_apply_eq _).2 (he ξ h' y).symm
  refine (congrArg (G.value (b := b) h x₀ (n + 1) ψ) h₁).trans ?_
  refine (G.value_evenMul_of_eq_prod x₀ h hξ ψ y).trans ?_
  exact congrArg (_ * G.value (b := b) h x₀ n ψ ·) ((e S _ _).symm_apply_apply y).symm

/-- The cohomology vanishes in odd degrees. -/
theorem eq_zero_of_odd {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) (2 * n + 1)) : x = 0 := by
  obtain ⟨G, e, -⟩ := c.exists_gysinTheory
  have := G.subsingleton_odd h x₀ b n
  exact (e S b _).symm.injective.subsingleton.elim _ _

/-- The Frobenius automorphism on the cohomology in even degrees. -/
theorem valueEnd_comp {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ (b + n)) (2 * n)) :
    (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (X := regularSheaf S F ℓ)
      (Y := regularSheaf S F ℓ) (valueEnd F (regularAut ℓ) ∅)).comp x (zero_add _) =
        (twistUnit k ℓ b).1 • x := by
  obtain ⟨G, e, h₁, -, h₂, -⟩ := c.exists_gysinTheory
  obtain ⟨x, rfl⟩ := (e S _ _).surjective x
  rw [← h₂, ← map_smul, ← h₁]
  exact congrArg (e S _ _) (G.evenFrobenius_eq_smul (b := b) h x₀ x)

end ChernClasses

end WebsterWilliamson.QuotientStack
