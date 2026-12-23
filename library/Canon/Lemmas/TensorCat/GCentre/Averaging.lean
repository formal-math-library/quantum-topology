import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Pivotal.HaarDecomposition
import Canon.Lemmas.TensorCat.GCentre.Extend
import Canon.Lemmas.TensorCat.GCentre.Grading
import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding
import Canon.Lemmas.TensorCat.GradingDual

/-!
# Averaging morphisms into the `G`-centre

For objects `A`, `B` of the `G`-centre and a morphism `f` of their underlying objects, `average`
is the sum over a family `s` of objects of degree `1` of the partial traces of the conjugates of
`f` by the half-braidings, weighted by the dimensions.

* `Grading.GCentre.average_comm`: the average is a morphism of the centre when `s` represents the
  simple objects of degree `1`.
* `Grading.GCentre.exists_comp_comp_eq`: the centre inherits von Neumann regularity when the sum
  of the products of the left and right dimensions of the family is not zero.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

section Conj

variable (A B : γ.GCentre)

/-- The conjugate of a morphism of underlying objects by the half-braidings at an object of degree
`1`. -/
def conj (f : A.1 ⟶ B.1) (W : C) (hW : γ.component 1 W) : A.1 ⊗ W ⟶ B.1 ⊗ W :=
  (A.2.β W hW).hom ≫ W ◁ f ≫ (B.2.β W hW).inv

/-- The conjugates are natural in the object of degree `1`. -/
theorem conj_natural (f : A.1 ⟶ B.1) {W W' : C} (hW : γ.component 1 W) (hW' : γ.component 1 W')
    (g : W ⟶ W') :
    A.1 ◁ g ≫ conj A B f W' hW' = conj A B f W hW ≫ B.1 ◁ g := by
  dsimp only [conj]
  rw [reassoc_of% A.2.naturality hW hW' g, ← whisker_exchange_assoc, Category.assoc,
    Category.assoc, B.2.inv_naturality hW hW' g]

/-- The conjugate of a morphism of the centre is that morphism, whiskered. -/
theorem conj_map (φ : A ⟶ B) (W : C) (hW : γ.component 1 W) :
    conj A B φ.f W hW = φ.f ▷ W := by
  dsimp only [conj]
  rw [← reassoc_of% φ.comm W hW, Iso.hom_inv_id, Category.comp_id]

/-- The conjugate at a tensor product of objects of degree `1`. -/
theorem conj_tensor (f : A.1 ⟶ B.1) (U W : C) (hU : γ.component 1 U) (hW : γ.component 1 W)
    (hUW : γ.component 1 (U ⊗ W)) :
    (α_ A.1 U W).hom ≫ conj A B f (U ⊗ W) hUW ≫ (α_ B.1 U W).inv =
      (A.2.β U hU).hom ▷ W ≫ (α_ U A.1 W).hom ≫ U ◁ conj A B f W hW ≫
        (α_ U B.1 W).inv ≫ (B.2.β U hU).inv ▷ W := by
  dsimp only [conj]
  rw [A.2.monoidal U W hU hW hUW, B.2.inv_tensor U W hU hW hUW]
  simp

variable {A B}

/-- Conjugation commutes with composition with morphisms of the centre. -/
theorem conj_comp {A' B' : γ.GCentre} (a : A' ⟶ A) (f : A.1 ⟶ B.1) (c : B ⟶ B') (W : C)
    (hW : γ.component 1 W) :
    conj A' B' (a.f ≫ f ≫ c.f) W hW = a.f ▷ W ≫ conj A B f W hW ≫ c.f ▷ W := by
  dsimp only [conj]
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, RelativeCenter.inv_comm c W hW, ← reassoc_of% a.comm W hW]
  simp only [Category.assoc]

end Conj

section Average

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {n : ℕ} (s s' : Fin n → C) (hs : ∀ i, γ.component 1 (s i))
  [∀ i, ExactPairing (s i) (s' i)] [∀ i, ExactPairing (s' i) (s i)] (d : Fin n → k)

/-- The average of a morphism of underlying objects over a family of objects of degree `1`. -/
def average (A B : γ.GCentre) (f : A.1 ⟶ B.1) : A.1 ⟶ B.1 :=
  ∑ i, d i • Pivotal.rightPartialTrace (s i) (s' i) (conj A B f (s i) (hs i))

/-- The average of a morphism of the centre is a multiple of it. -/
theorem average_map (d' : Fin n → k)
    (hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) = d' i • 𝟙 _) {A B : γ.GCentre}
    (φ : A ⟶ B) : average s s' hs d A B φ.f = (∑ i, d i * d' i) • φ.f := by
  dsimp only [average]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conj_map, ← Category.comp_id (φ.f ▷ s i), Pivotal.rightPartialTrace_comp_left,
    Pivotal.rightPartialTrace_id, hd' i, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average commutes with composition with morphisms of the centre. -/
theorem average_comp {A B A' B' : γ.GCentre} (a : A' ⟶ A) (f : A.1 ⟶ B.1) (c : B ⟶ B') :
    average s s' hs d A' B' (a.f ≫ f ≫ c.f) = a.f ≫ average s s' hs d A B f ≫ c.f := by
  dsimp only [average]
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conj_comp, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
    Linear.smul_comp, Linear.comp_smul]

/-- The average over a family representing the simple objects of degree `1`, weighted by the
left dimensions, commutes with the half-braidings. -/
theorem average_comm (h : γ.IsRepresentativeSimples k 1 s)
    (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C))
    (A B : γ.GCentre) (f : A.1 ⟶ B.1) (U : C) (hU : γ.component 1 U) :
    average s s' h.mem d A B f ▷ U ≫ (B.2.β U hU).hom =
      (A.2.β U hU).hom ≫ U ◁ average s s' h.mem d A B f := by
  have hdual : ∀ i, γ.component 1 (s' i) := fun i => by
    simpa using γ.of_exactPairing_right (s i) (s' i) (h.mem i)
  have hten : ∀ {X Y : C}, γ.component 1 X → γ.component 1 Y → γ.component 1 (X ⊗ Y) :=
    fun hX hY => by simpa using γ.tensor_mem hX hY
  have hend : ∀ i (g : s i ⟶ s i), ∃ c : k, g = c • 𝟙 _ := fun i g => by
    obtain ⟨c, hc⟩ := (h.end_scalar i).2 g
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have h0 : ∀ i, 𝟙 (s i) ≠ 0 := fun i he => one_ne_zero (α := k) ((h.end_scalar i).1 (by
    rw [map_one, map_zero]; exact he))
  obtain ⟨β, hβ, hβ'⟩ := γ.exists_natural_extension (conj A B f)
    (fun hW hW' g => conj_natural A B f hW hW' g)
  have key := Pivotal.sum_rightPartialTrace_natural_of_decomposition s s' d hd h.homOrthogonal
    hend h0 hu (fun i => h.nonempty_decomposition (hdual i))
    (fun i => h.nonempty_decomposition (hten (hdual i) (h.mem i))) U
    (fun i => h.nonempty_decomposition (hten hU (h.mem i)))
    (fun i => h.nonempty_decomposition (hten (hdual i) hU)) A.1 β hβ
  have h2 : ∀ j, Pivotal.rightPartialTrace (s j) (s' j)
      ((α_ A.1 U (s j)).hom ≫ β (U ⊗ s j) ≫ (α_ B.1 U (s j)).inv) =
      (A.2.β U hU).hom ≫ U ◁ Pivotal.rightPartialTrace (s j) (s' j)
        (conj A B f (s j) (h.mem j)) ≫ (B.2.β U hU).inv := by
    intro j
    have e : (α_ U A.1 (s j)).hom ≫ U ◁ conj A B f (s j) (h.mem j) ≫
        (α_ U B.1 (s j)).inv ≫ (B.2.β U hU).inv ▷ s j =
        ((α_ U A.1 (s j)).hom ≫ U ◁ conj A B f (s j) (h.mem j) ≫
          (α_ U B.1 (s j)).inv) ≫ (B.2.β U hU).inv ▷ s j := by
      simp only [Category.assoc]
    rw [hβ' _ (hten hU (h.mem j)), conj_tensor A B f U (s j) hU (h.mem j),
      Pivotal.rightPartialTrace_comp_left, e, Pivotal.rightPartialTrace_comp_right,
      Pivotal.rightPartialTrace_whiskerLeft]
  have h3 : (A.2.β U hU).hom ≫ U ◁ average s s' h.mem d A B f ≫ (B.2.β U hU).inv =
      average s s' h.mem d A B f ▷ U := by
    simp only [hβ' _ (h.mem _)] at key
    dsimp only [average]
    rw [← key]
    simp only [h2, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp,
      Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul]
  rw [← h3]
  simp

/-- Von Neumann regularity passes to the `G`-centre when the sum of the products of the left and
right dimensions of a representative family of degree `1` is not zero. -/
theorem exists_comp_comp_eq (h : γ.IsRepresentativeSimples k 1 s)
    (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (d' : Fin n → k)
    (hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) = d' i • 𝟙 _)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C)) (hdim : ∑ i, d i * d' i ≠ 0)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {A B : γ.GCentre} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨g, hg⟩ := hreg φ.f
  let ψ : B ⟶ A := ⟨average s s' h.mem d B A g, average_comm s s' d h hd hu B A g⟩
  refine ⟨(∑ i, d i * d' i)⁻¹ • ψ, hom_ext ?_⟩
  change φ.f ≫ ((∑ i, d i * d' i)⁻¹ • average s s' h.mem d B A g) ≫ φ.f = φ.f
  rw [Linear.smul_comp, Linear.comp_smul]
  rw [← average_comp, hg, average_map s s' h.mem d d' hd', smul_smul, inv_mul_cancel₀ hdim,
    one_smul]

end Average

end TensorCat.Grading.GCentre
