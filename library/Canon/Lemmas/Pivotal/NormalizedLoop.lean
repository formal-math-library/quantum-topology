/-
Loops coloured by objects with scalar endomorphisms, without a pivotal structure.
-/
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.Semisimple.Completeness

/-!
# Normalised loops without a pivotal structure

In a braided `k`-linear monoidal category let `X` be an object with scalar endomorphisms and a
two-sided dual `X'`, and let `V` be a strand on which the loop coloured `X` acts by a scalar:
`Pivotal.encircle X X' V = m • 𝟙 V`. Write `d` for the right dimension of `X`,
`Pivotal.rightTrace X X' (𝟙 X) = d • 𝟙`. The quotient `m / d` is the entry `s̃_{V X}` of the
normalised S-matrix of EGNO Definition 8.19.1 (for simple `V` the trace over `V` in EGNO (8.69)
cancels). No pivotal or spherical structure is assumed: the two-sided duals are arbitrary.
This file proves, without dividing:

* `Pivotal.exists_smul_rightPartialTrace_of_iso`, `Pivotal.exists_smul_encircle_of_iso`,
  `Pivotal.encircle_mul_rightDim_eq_of_iso`: the pair `(m, d)` depends on the two-sided dual
  of `X`, and on `X` up to isomorphism, only through a common factor, so that `m / d` does not
  depend on them (EGNO p. 237, the matrix `S̃` does not depend on the choice of `ψ`);
* `Pivotal.encircle_eq_smul_of_iso`: `m` depends on the strand only up to isomorphism;
* `Pivotal.encircle_mul_encircle_eq_sum_of_decomposition`: the non-spherical Verlinde identity
  EGNO Lemma 8.19.5, with the coefficients read off a direct sum decomposition of `Y ⊗ Z`;
* `Pivotal.sum_normalized_encircle_mul_eq_zero`: its consequence for a family of loop colours
  whose weighted loops vanish on every summand of `Y ⊗ Z`;
* `Pivotal.encircle_tensor_tensor_eq_smul`, `Pivotal.rightTrace_id_tensor_eq_smul`: the pair
  `(m, d)` is multiplicative for products of mutually centralizing objects;
* `Pivotal.rightTrace_exactPairingCongrRight`, `Pivotal.leftTrace_exactPairingCongrRight`,
  `Pivotal.rightPartialTrace_exactPairingCongrRight`: the traces for the two-sided dual `Xᘁ` of
  `X` defined by an isomorphism `ψ : X ≅ Xᘁᘁ` are the traces `Tr₊`, `Tr₋` of EGNO (8.67);
* `Pivotal.exists_leftTrace_encircle_eq`: the numerator and the two dimensions in EGNO (8.69),
  computed from the pair `(m, d)` of any two-sided dual of an isomorphic colour;
* `Pivotal.encircle_eq_smul_of_monodromy_eq_id_of_rightTrace`,
  `Pivotal.encircle_eq_smul_of_monodromy_eq_smul`: on a strand whose double braiding with the
  colour is the scalar `c`, `m = c * d`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

section monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `e : X ⊗ X' ⟶ 𝟙` is the evaluation of a pairing of `X'` with `X`, preceded by
the endomorphism of `X` obtained from `e` and the coevaluation. -/
theorem whiskerRight_comp_evaluation_eq (X X' : C) [ExactPairing X' X] (e : X ⊗ X' ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ η_ X' X ≫ (α_ X X' X).inv ≫ e ▷ X ≫ (λ_ X).hom) ▷ X' ≫ ε_ X' X = e := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ X' X ▷ X' ⊗≫ (e ▷ (X ⊗ X') ≫ 𝟙_ C ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ⊗≫ e := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

section doubleDual

variable [RightRigidCategory C]

/-- An isomorphism `ψ : X ≅ Xᘁᘁ` makes the right dual `Xᘁ` a two-sided dual of `X`: the second
pairing is the pairing of `Xᘁ` with `Xᘁᘁ` transported along `ψ`. For this two-sided dual the
right trace of `f` closes `f ≫ ψ` with the coevaluation of `X` and the evaluation of `Xᘁ`. -/
theorem rightTrace_exactPairingCongrRight {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    @rightTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f =
      η_ X (Xᘁ : C) ≫ (f ≫ ψ.hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  have h : ε_ (Xᘁ : C) X = ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := rfl
  simp [rightTrace, h]

/-- For the two-sided dual `Xᘁ` of `X` defined by `ψ : X ≅ Xᘁᘁ`, the left trace of `f` closes
`ψ⁻¹ ≫ f` with the coevaluation of `Xᘁ` and the evaluation of `X`. -/
theorem leftTrace_exactPairingCongrRight {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    @leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (ψ.inv ≫ f) ≫ ε_ X (Xᘁ : C) := by
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  have h : η_ (Xᘁ : C) X = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv := rfl
  simp [leftTrace, h]

/-- For the two-sided dual `Yᘁ` of `Y` defined by `ψ : Y ≅ Yᘁᘁ`, the right partial trace of
`g : V ⊗ Y ⟶ W ⊗ Y` closes the factor `Y` of `g ≫ (W ◁ ψ)` with the coevaluation of `Y` and
the evaluation of `Yᘁ`. -/
theorem rightPartialTrace_exactPairingCongrRight {V W Y : C} (ψ : Y ≅ ((Yᘁ : C)ᘁ : C))
    (g : V ⊗ Y ⟶ W ⊗ Y) :
    @rightPartialTrace C _ _ Y (Yᘁ : C) _ (exactPairingCongrRight ψ) V W g =
      (ρ_ V).inv ≫ V ◁ η_ Y (Yᘁ : C) ≫ (α_ V Y (Yᘁ : C)).inv ≫ (g ≫ W ◁ ψ.hom) ▷ (Yᘁ : C) ≫
        (α_ W ((Yᘁ : C)ᘁ : C) (Yᘁ : C)).hom ≫ W ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (ρ_ W).hom := by
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight ψ
  have h : ε_ (Yᘁ : C) Y = ψ.hom ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := rfl
  simp [rightPartialTrace, h]

end doubleDual

end monoidal

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

section change

variable (X X' X₂ X₂' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing X₂ X₂']
  [ExactPairing X₂' X₂]

/-- Traces over isomorphic objects with scalar endomorphisms, taken with arbitrary two-sided
duals, are proportional: one scalar `c` relates all the partial traces and all the traces.
In particular the traces over `X` for two two-sided duals of `X` are proportional. -/
theorem exists_smul_rightPartialTrace_of_iso (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (e : X ≅ X₂) :
    ∃ c : k,
      (∀ {V W : C} (h : V ⊗ X₂ ⟶ W ⊗ X₂),
        rightPartialTrace X₂ X₂' h =
          c • rightPartialTrace X X' (V ◁ e.hom ≫ h ≫ W ◁ e.inv)) ∧
      ∀ f : X₂ ⟶ X₂, rightTrace X₂ X₂' f = c • rightTrace X X' (e.hom ≫ f ≫ e.inv) := by
  set φ : X' ⟶ X₂' := rightMate X₂ X₂' X X' e.inv
  have hη : η_ X₂ X₂' = η_ X X' ≫ X ◁ φ ≫ e.hom ▷ X₂' := by
    have h := coevaluation_rightMate X₂ X₂' X X' e.inv
    rw [← Category.assoc, h]
    simp [← comp_whiskerRight]
  obtain ⟨c, hc⟩ := hX ((ρ_ X).inv ≫ X ◁ η_ X' X ≫ (α_ X X' X).inv ≫
    (e.hom ▷ X' ≫ X₂ ◁ φ ≫ ε_ X₂' X₂) ▷ X ≫ (λ_ X).hom)
  have hE : e.hom ▷ X' ≫ X₂ ◁ φ ≫ ε_ X₂' X₂ = c • ε_ X' X := by
    have h := whiskerRight_comp_evaluation_eq X X' (e.hom ▷ X' ≫ X₂ ◁ φ ≫ ε_ X₂' X₂)
    rw [hc] at h
    rw [← h]
    simp
  have hε : X₂ ◁ φ ≫ ε_ X₂' X₂ = e.inv ▷ X' ≫ (c • ε_ X' X) := by
    rw [← hE, ← Category.assoc, ← comp_whiskerRight, e.inv_hom_id]
    simp
  refine ⟨c, ?_, ?_⟩
  · intro V W h
    dsimp only [rightPartialTrace]
    calc
      _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ⊗≫ ((V ⊗ X) ◁ φ ≫ (V ◁ e.hom ≫ h) ▷ X₂') ⊗≫
            W ◁ ε_ X₂' X₂ ⊗≫ 𝟙 _ := by
        rw [hη]; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ⊗≫ (V ◁ e.hom ≫ h) ▷ X' ⊗≫
            W ◁ (X₂ ◁ φ ≫ ε_ X₂' X₂) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ⊗≫ (V ◁ e.hom ≫ h ≫ W ◁ e.inv) ▷ X' ⊗≫
            W ◁ (c • ε_ X' X) ⊗≫ 𝟙 _ := by
        rw [hε]; monoidal
      _ = _ := by
        simp [monoidalComp]
  · intro f
    dsimp only [rightTrace]
    calc
      _ = η_ X X' ≫ (X ◁ φ ≫ (e.hom ≫ f) ▷ X₂') ≫ ε_ X₂' X₂ := by
        rw [hη]; simp
      _ = η_ X X' ≫ (e.hom ≫ f) ▷ X' ≫ X₂ ◁ φ ≫ ε_ X₂' X₂ := by
        rw [whisker_exchange]; simp
      _ = _ := by
        rw [hε]; simp

variable [BraidedCategory C]

/-- The loops coloured by isomorphic objects with scalar endomorphisms, closed with arbitrary
two-sided duals, are proportional, with the same factor as the right dimensions. -/
theorem exists_smul_encircle_of_iso (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (e : X ≅ X₂) :
    ∃ c : k, (∀ V : C, encircle X₂ X₂' V = c • encircle X X' V) ∧
      rightTrace X₂ X₂' (𝟙 X₂) = c • rightTrace X X' (𝟙 X) := by
  obtain ⟨c, h1, h2⟩ := exists_smul_rightPartialTrace_of_iso X X' X₂ X₂' hX e
  refine ⟨c, fun V => ?_, ?_⟩
  · dsimp only [encircle]
    rw [h1, ← Category.assoc, monodromy_naturality_right, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  · rw [h2]
    simp

/-- The scalar `m` of the loop and the right dimension `d` of its colour change by a common
factor when the colour is replaced by an isomorphic object, or its two-sided dual by another
one: `m₂ * d = m * d₂`. Hence `m / d` depends only on the isomorphism class of the colour. -/
theorem encircle_mul_rightDim_eq_of_iso (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (e : X ≅ X₂) (hunit : 𝟙 (𝟙_ C) ≠ 0) {V : C} (hV : 𝟙 V ≠ 0) {m m₂ d d₂ : k}
    (hm : encircle X X' V = m • 𝟙 V) (hm₂ : encircle X₂ X₂' V = m₂ • 𝟙 V)
    (hd : rightTrace X X' (𝟙 X) = d • 𝟙 (𝟙_ C))
    (hd₂ : rightTrace X₂ X₂' (𝟙 X₂) = d₂ • 𝟙 (𝟙_ C)) :
    m₂ * d = m * d₂ := by
  obtain ⟨c, h1, h2⟩ := exists_smul_encircle_of_iso X X' X₂ X₂' hX e
  have e1 : m₂ = c * m := by
    have h := h1 V
    rw [hm, hm₂, smul_smul] at h
    have h' : (m₂ - c * m) • 𝟙 V = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hV
  have e2 : d₂ = c * d := by
    rw [hd, hd₂, smul_smul] at h2
    have h' : (d₂ - c * d) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hunit
  rw [e1, e2]
  ring

end change

variable [BraidedCategory C]

variable (X X' Y Y' Z Z' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y] [ExactPairing Z Z'] [ExactPairing Z' Z]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar by which a loop acts on a strand only depends on the strand up to
isomorphism. -/
theorem encircle_eq_smul_of_iso {V V₂ : C} (e : V ≅ V₂) {m : k}
    (hm : encircle X X' V = m • 𝟙 V) : encircle X X' V₂ = m • 𝟙 V₂ := by
  have h := encircle_naturality X X' e.hom
  rw [hm] at h
  calc
    encircle X X' V₂ = e.inv ≫ e.hom ≫ encircle X X' V₂ := by simp
    _ = _ := by rw [h]; simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A loop around a finite direct sum is the sum of the loops around the summands: if the
loop coloured `X` acts on the `j`-th summand of `V` by the scalar `m j`, it acts on `V` by
`∑ j, m j • (π j ≫ ι j)`. -/
theorem encircle_eq_sum_smul_of_decomposition {I : Type*} {S : I → C} {V : C}
    (D : Decomposition S V) (m : Fin D.n → k)
    (hm : ∀ j, encircle X X' (S (D.idx j)) = m j • 𝟙 (S (D.idx j))) :
    encircle X X' V = ∑ j, m j • (D.π j ≫ D.ι j) := by
  calc
    encircle X X' V = ∑ j, D.π j ≫ D.ι j ≫ encircle X X' V := (D.total_comp _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [encircle_naturality, hm j]
      simp

/-- **The non-spherical Verlinde identity** (EGNO Lemma 8.19.5, without division). Let `X`
have scalar endomorphisms, and let the loop coloured `X` act by the scalars `mY`, `mZ` on `Y`
and `Z` and by `m j` on the `j`-th summand of a decomposition of `Y ⊗ Z`. Then
`(mY * dY) * (mZ * dZ) = dX * ∑ j, m j * τ j`, where `dY`, `dZ` are the left dimensions of `Y`
and `Z`, `dX` is the right dimension of `X`, and `τ j` is the left trace (for the tensor
pairings) of the `j`-th idempotent `π j ≫ ι j` of `Y ⊗ Z`. -/
theorem encircle_mul_encircle_eq_sum_of_decomposition (hunit : 𝟙 (𝟙_ C) ≠ 0)
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {dX dY dZ mY mZ : k}
    (hdX : rightTrace X X' (𝟙 X) = dX • 𝟙 (𝟙_ C))
    (hdY : leftTrace Y Y' (𝟙 Y) = dY • 𝟙 (𝟙_ C))
    (hdZ : leftTrace Z Z' (𝟙 Z) = dZ • 𝟙 (𝟙_ C))
    (hmY : encircle X X' Y = mY • 𝟙 Y) (hmZ : encircle X X' Z = mZ • 𝟙 Z)
    {I : Type*} {S : I → C} (D : Decomposition S (Y ⊗ Z)) (m τ : Fin D.n → k)
    (hm : ∀ j, encircle X X' (S (D.idx j)) = m j • 𝟙 (S (D.idx j)))
    (hτ : ∀ j, leftTrace (Y ⊗ Z) (Z' ⊗ Y') (D.π j ≫ D.ι j) = τ j • 𝟙 (𝟙_ C)) :
    (mY * dY) * (mZ * dZ) = dX * ∑ j, m j * τ j := by
  have cancel : ∀ a b : k, a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) → a = b := by
    intro a b h
    have h' : (a - b) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hunit
  obtain ⟨νY, hνY⟩ := hX (encircleLeft Y Y' X)
  obtain ⟨νZ, hνZ⟩ := hX (encircleLeft Z Z' X)
  have eY : mY * dY = νY * dX := by
    apply cancel
    have h := leftTrace_encircle X X' Y Y'
    rw [hmY, hνY, leftTrace_smul, rightTrace_smul, hdY, hdX] at h
    simpa [smul_smul] using h
  have eZ : mZ * dZ = νZ * dX := by
    apply cancel
    have h := leftTrace_encircle X X' Z Z'
    rw [hmZ, hνZ, leftTrace_smul, rightTrace_smul, hdZ, hdX] at h
    simpa [smul_smul] using h
  have eYZ : ∑ j, m j * τ j = νY * νZ * dX := by
    apply cancel
    have h := leftTrace_encircle_tensor X X' Y Y' Z Z'
    rw [encircle_eq_sum_smul_of_decomposition X X' D m hm, leftTrace_sum, hνY, hνZ] at h
    simp only [leftTrace_smul, hτ, Linear.comp_smul, Category.comp_id, rightTrace_smul, hdX,
      smul_smul] at h
    rw [← Finset.sum_smul] at h
    rw [h]
    congr 1
    ring
  rw [eY, eZ, eYZ]
  ring

/-- Let `s` be a finite family of objects with scalar endomorphisms, two-sided duals `s'` and
non-zero right dimensions `dR i`, and let `w i` be scalar weights. Let the loop coloured `s i`
act by `mY i` on `Y`, by `mZ i` on `Z` and by `m i j` on the `j`-th summand of a decomposition
of `Y ⊗ Z`, where `Y` and `Z` have non-zero left dimensions. If for every summand the weighted
sum `∑ i, w i * m i j` of the loops vanishes, then `∑ i, mY i / dR i * (w i * mZ i) = 0`.

With `s̃_{V i} = m / dR i` the normalised S-matrix and `w i` the left dimension of `s i`, this
reads `∑ i, s̃_{Y i} * (|i|² * s̃_{Z i}) = 0`, where `|i|²` is the product of the left and the
right dimension: the vector `|i|² s̃_{Z i}` is orthogonal to the row of `Y`. -/
theorem sum_normalized_encircle_mul_eq_zero {ι : Type*} [Fintype ι] (s s' : ι → C)
    [∀ i, ExactPairing (s i) (s' i)] [∀ i, ExactPairing (s' i) (s i)]
    (hunit : 𝟙 (𝟙_ C) ≠ 0) (hunit' : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C))
    (hs : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i)) (w : ι → k) {dR : ι → k}
    (hdR : ∀ i, rightTrace (s i) (s' i) (𝟙 (s i)) = dR i • 𝟙 (𝟙_ C)) (hdR0 : ∀ i, dR i ≠ 0)
    {dY dZ : k} (hdY : leftTrace Y Y' (𝟙 Y) = dY • 𝟙 (𝟙_ C)) (hdY0 : dY ≠ 0)
    (hdZ : leftTrace Z Z' (𝟙 Z) = dZ • 𝟙 (𝟙_ C)) (hdZ0 : dZ ≠ 0) {mY mZ : ι → k}
    (hmY : ∀ i, encircle (s i) (s' i) Y = mY i • 𝟙 Y)
    (hmZ : ∀ i, encircle (s i) (s' i) Z = mZ i • 𝟙 Z)
    {I : Type*} {S : I → C} (D : Decomposition S (Y ⊗ Z)) (m : ι → Fin D.n → k)
    (hm : ∀ i j, encircle (s i) (s' i) (S (D.idx j)) = m i j • 𝟙 (S (D.idx j)))
    (hvanish : ∀ j, ∑ i, w i * m i j = 0) :
    ∑ i, mY i / dR i * (w i * mZ i) = 0 := by
  choose τ hτ using fun j => hunit' (leftTrace (Y ⊗ Z) (Z' ⊗ Y') (D.π j ≫ D.ι j))
  have key : ∀ i, mY i / dR i * (w i * mZ i) * (dY * dZ) = ∑ j, τ j * (w i * m i j) := by
    intro i
    have h := encircle_mul_encircle_eq_sum_of_decomposition (s i) (s' i) Y Y' Z Z' hunit (hs i)
      (hdR i) hdY hdZ (hmY i) (hmZ i) D (m i) τ (hm i) hτ
    calc
      mY i / dR i * (w i * mZ i) * (dY * dZ) =
          w i / dR i * (mY i * dY * (mZ i * dZ)) := by ring
      _ = w i * ∑ j, m i j * τ j := by
        rw [h, ← mul_assoc, div_mul_cancel₀ _ (hdR0 i)]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  have h0 : (∑ i, mY i / dR i * (w i * mZ i)) * (dY * dZ) = 0 := by
    calc
      (∑ i, mY i / dR i * (w i * mZ i)) * (dY * dZ) =
          ∑ i, ∑ j, τ j * (w i * m i j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => key i
      _ = ∑ j, τ j * ∑ i, w i * m i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hvanish j, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hdY0 hdZ0)

/-- For mutually centralizing factors (`V` has trivial double braiding with `Z` and `W` with
`Y`), the loop coloured `Y ⊗ Z` acts on `V ⊗ W` by the product of the scalars of the loop
coloured `Y` on `V` and the loop coloured `Z` on `W`. -/
theorem encircle_tensor_tensor_eq_smul {V W : C} (hVZ : monodromy V Z = 𝟙 (V ⊗ Z))
    (hWY : monodromy W Y = 𝟙 (W ⊗ Y)) {a b : k} (ha : encircle Y Y' V = a • 𝟙 V)
    (hb : encircle Z Z' W = b • 𝟙 W) :
    encircle (Y ⊗ Z) (Z' ⊗ Y') (V ⊗ W) = (a * b) • 𝟙 (V ⊗ W) := by
  rw [encircle_tensor_tensor Y Y' Z Z' hVZ hWY, ha, hb]
  simp [tensorHom_def, smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The right dimension of a tensor product, for the tensor pairings, is the product of the
right dimensions. -/
theorem rightTrace_id_tensor_eq_smul {a b : k} (ha : rightTrace Y Y' (𝟙 Y) = a • 𝟙 (𝟙_ C))
    (hb : rightTrace Z Z' (𝟙 Z) = b • 𝟙 (𝟙_ C)) :
    rightTrace (Y ⊗ Z) (Z' ⊗ Y') (𝟙 (Y ⊗ Z)) = (a * b) • 𝟙 (𝟙_ C) := by
  have h := rightTrace_tensorHom Y Y' Z Z' (𝟙 Y) (𝟙 Z)
  rw [ha, hb] at h
  simpa [smul_smul, mul_comm] using h

/-- **The three traces of the normalised loop.** Let `X` and `Y` have two-sided duals `X'` and
`Y'`, let `Y` have scalar endomorphisms, and let `Y₂'` be a two-sided dual of an object `Y₂`
isomorphic to `Y`, for which the loop coloured `Y₂` acts on `X` by the scalar `m` and the right
dimension of `Y₂` is `d ≠ 0`. Then, for a non-zero scalar `c` and the left dimension `t` of
`X`, the left trace over `X` of the loop coloured `Y` is `c * m * t` and the right dimension of
`Y` is `c * d`. Hence the quotient of the first by the product of the two dimensions is
`m / d` as soon as `t ≠ 0`, whatever two-sided duals are used. -/
theorem exists_leftTrace_encircle_eq (X X' Y Y' Y₂ Y₂' : C) [ExactPairing X X']
    [ExactPairing X' X] [ExactPairing Y Y'] [ExactPairing Y' Y] [ExactPairing Y₂ Y₂']
    [ExactPairing Y₂' Y₂] (hunit : 𝟙 (𝟙_ C) ≠ 0)
    (hunit' : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C))
    (hY : ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y) (e : Y ≅ Y₂) {m d : k}
    (hm : encircle Y₂ Y₂' X = m • 𝟙 X) (hd : rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C))
    (hd0 : d ≠ 0) :
    ∃ c t : k, c ≠ 0 ∧ leftTrace X X' (𝟙 X) = t • 𝟙 (𝟙_ C) ∧
      leftTrace X X' (encircle Y Y' X) = (c * m * t) • 𝟙 (𝟙_ C) ∧
      rightTrace Y Y' (𝟙 Y) = (c * d) • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc1, hc2⟩ := exists_smul_encircle_of_iso (k := k) Y Y' Y₂ Y₂' hY e
  obtain ⟨t, ht⟩ := hunit' (leftTrace X X' (𝟙 X))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hd, zero_smul] at hc2
    rcases smul_eq_zero.mp hc2 with h | h
    · exact hd0 h
    · exact hunit h
  have hmY : encircle Y Y' X = (c⁻¹ * m) • 𝟙 X := by
    have h := hc1 X
    rw [hm] at h
    rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c⁻¹, t, inv_ne_zero hc0, ht, ?_, ?_⟩
  · rw [hmY, leftTrace_smul, ht, smul_smul]
  · rw [hd] at hc2
    rw [mul_smul, hc2, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- A loop around a strand that has trivial double braiding with its colour `X` acts by the
right dimension of `X`: in the notation of the normalised loop, `m = d`. -/
theorem encircle_eq_smul_of_monodromy_eq_id_of_rightTrace {V : C}
    (h : monodromy V X = 𝟙 (V ⊗ X)) {d : k} (hd : rightTrace X X' (𝟙 X) = d • 𝟙 (𝟙_ C)) :
    encircle X X' V = d • 𝟙 V := by
  rw [encircle_of_monodromy_eq_id X X' h, hd]
  simp

/-- A loop around a strand whose double braiding with its colour `X` is the scalar `c` acts
by `c` times the right dimension of `X`. -/
theorem encircle_eq_smul_of_monodromy_eq_smul {V : C} {c : k}
    (h : monodromy V X = c • 𝟙 (V ⊗ X)) {d : k} (hd : rightTrace X X' (𝟙 X) = d • 𝟙 (𝟙_ C)) :
    encircle X X' V = (c * d) • 𝟙 V := by
  have h' := rightPartialTrace_tensorHom X X' (𝟙 V) (𝟙 X)
  rw [Category.id_comp, hd] at h'
  unfold encircle
  rw [h, rightPartialTrace_smul, ← id_tensorHom_id, h', mul_smul]
  simp

end Pivotal
