import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ReducesUpTo

/-!
# The defect of a cell at a normal form

Where a cell carries the reductions from a normal form to normal forms related to one with at most
one circle, it differs from a compatible cell by one automorphism of that normal form. This defect
is multiplicative, is kept behind a layer and is trivial exactly for compatible cells.

## Main definitions

* `PairNormal.DefectAt`: the defect of a cell at a normal form.

## Main results

* `PairNormal.DefectAt.unique`: a cell has one defect.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

variable (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' L'' : List O}

/-- A cell carries reductions to reductions up to one automorphism of a normal form. -/
def DefectAt (T : PairNormal a b L') (χ : T.eval obj e c ≅ T.eval obj e c) (N : PairNormal a b L)
    {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) : Prop :=
  ∀ ⦃N' M' : PairNormal a b L'⦄
    ⦃θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c⦄
    ⦃θ' : N.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ M'.eval obj e c⦄,
    Reduces φ N p N' θ → Reduces φ N q M' θ' →
    ∃ σ σ', Related obj e c N' T σ ∧ Related obj e c T M' σ' ∧
      θ.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ' = σ ≪≫ χ ≪≫ σ'

variable {φ} {T : PairNormal a b L'} {χ χ' : T.eval obj e c ≅ T.eval obj e c}
  {N : PairNormal a b L} {p q r : Layers (ElbowLayer a b) L L'}
  {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
  {κ' : q.eval obj (ElbowLayer.eval obj e c) ≅ r.eval obj (ElbowLayer.eval obj e c)}

/-- Any two reductions from a related normal form determine the defect. -/
theorem defectAt_of_exists (H : GaugeCoherent obj c) (hφ : CancelNatural φ) {K : PairNormal a b L}
    {ρ : N.eval obj e c ≅ K.eval obj e c} {K₁ K₂ : PairNormal a b L'}
    {θ₁ : K.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K₁.eval obj e c}
    {θ₂ : K.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ K₂.eval obj e c}
    {σ : K₁.eval obj e c ≅ T.eval obj e c} {σ' : T.eval obj e c ≅ K₂.eval obj e c}
    (hρ : Related obj e c N K ρ) (h₁ : Reduces φ K p K₁ θ₁) (h₂ : Reduces φ K q K₂ θ₂)
    (hσ : Related obj e c K₁ T σ) (hσ' : Related obj e c T K₂ σ')
    (h : θ₁.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ₂ = σ ≪≫ χ ≪≫ σ') :
    DefectAt φ T χ N κ := by
  intro N' M' θ θ' hp hq
  refine ⟨_, _, (Reduces.related H hφ hρ hp h₁).trans hσ,
    hσ'.trans ((Reduces.related H hφ hρ hq h₂).symm H), ?_⟩
  rw [conj_exchange ρ κ θ θ' θ₁ θ₂, h]
  ext
  simp

/-- Reductions up to relatedness ending in one normal form determine the defect there. -/
theorem defectAt_of_upTo (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {θ₁ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ T.eval obj e c}
    {θ₂ : N.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ T.eval obj e c}
    (h₁ : ReducesUpTo φ N p T θ₁) (h₂ : ReducesUpTo φ N q T θ₂) :
    DefectAt φ T (θ₁.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ₂) N κ := by
  obtain ⟨K₁, θ₁', hp, r₁⟩ := h₁
  obtain ⟨K₂, θ₂', hq, r₂⟩ := h₂
  refine defectAt_of_exists H hφ (Related.refl N) hp hq r₁ (r₂.symm H) ?_
  ext
  simp

/-- The defect only depends on the normal form up to relatedness. -/
theorem DefectAt.of_related (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {K : PairNormal a b L} {ρ : N.eval obj e c ≅ K.eval obj e c} (hρ : Related obj e c N K ρ)
    (h : DefectAt φ T χ K κ) : DefectAt φ T χ N κ := by
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h h₁ h₂
  exact defectAt_of_exists H hφ hρ h₁ h₂ hσ hσ' he

/-- The defect is kept behind a layer. -/
theorem DefectAt.prepend (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {T : PairNormal a b L''} {χ : T.eval obj e c ≅ T.eval obj e c}
    {f : Layer (ElbowLayer a b) L L'} {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {K : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : StepsUpTo φ N f K η) (h : DefectAt φ T χ K κ) :
    DefectAt φ T χ N (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ) := by
  obtain ⟨K', η', hf', hr⟩ := hf
  have h' := DefectAt.of_related H hφ hab hr h
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K' p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K' q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h' h₁ h₂
  refine defectAt_of_exists H hφ (Related.refl N) (.cons hf' h₁) (.cons hf' h₂) hσ hσ' ?_
  rw [← he]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- A compatible cell after a cell keeps its defect. -/
theorem DefectAt.trans_compatible (hab : a ≠ b) (h : DefectAt φ T χ N κ)
    (h' : CompatibleAt φ N κ') : DefectAt φ T χ N (κ ≪≫ κ') := by
  intro N' M' θ θ' hp hr
  obtain ⟨K, η, hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h hp hq
  refine ⟨σ, _, hσ, hσ'.trans (h' hq hr), ?_⟩
  rw [← Iso.trans_assoc χ, ← Iso.trans_assoc σ, ← he]
  ext
  simp

/-- A compatible cell before a cell keeps its defect. -/
theorem CompatibleAt.trans_defectAt (hab : a ≠ b) (h : CompatibleAt φ N κ)
    (h' : DefectAt φ T χ N κ') : DefectAt φ T χ N (κ ≪≫ κ') := by
  intro N' M' θ θ' hp hr
  obtain ⟨K, η, hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h' hq hr
  refine ⟨_, σ', (h hp hq).trans hσ, hσ', ?_⟩
  rw [Iso.trans_assoc, ← he]
  ext
  simp

/-- With at most one circle defects multiply. -/
theorem DefectAt.trans (H : GaugeCoherent obj c) (hab : a ≠ b) (hT : T.loops ≤ 1)
    (h : DefectAt φ T χ N κ) (h' : DefectAt φ T χ' N κ') :
    DefectAt φ T (χ ≪≫ χ') N (κ ≪≫ κ') := by
  intro N' M' θ θ' hp hr
  obtain ⟨K, η, hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h hp hq
  obtain ⟨τ, τ', hτ, hτ', he'⟩ := h' hq hr
  refine ⟨σ, τ', hσ, hτ', ?_⟩
  have h₀ : σ' ≪≫ τ = Iso.refl _ :=
    Related.eq_of_loops_le H hT (hσ'.trans hτ) (Related.refl T)
  have h₁ : θ.symm ≪≫ whiskerLeftIso _ (κ ≪≫ κ') ≪≫ θ' =
      (θ.symm ≪≫ whiskerLeftIso _ κ ≪≫ η) ≪≫ η.symm ≪≫ whiskerLeftIso _ κ' ≪≫ θ' := by
    ext
    simp
  rw [h₁, he, he', show (σ ≪≫ χ ≪≫ σ') ≪≫ τ ≪≫ χ' ≪≫ τ' =
      σ ≪≫ χ ≪≫ (σ' ≪≫ τ) ≪≫ χ' ≪≫ τ' by simp only [Iso.trans_assoc], h₀]
  simp

/-- With at most one circle a cell has one defect. -/
theorem DefectAt.unique (H : GaugeCoherent obj c) (hab : a ≠ b) (hT : T.loops ≤ 1)
    (h : DefectAt φ T χ N κ) (h' : DefectAt φ T χ' N κ) : χ = χ' := by
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h h₁ h₂
  obtain ⟨τ, τ', hτ, hτ', he'⟩ := h' h₁ h₂
  rw [he, Related.eq_of_loops_le H (hσ.loops_eq.trans_le hT) hσ hτ,
    Related.eq_of_loops_le H hT hσ' hτ'] at he'
  ext
  simpa using congrArg Iso.hom he'

/-- A cell with trivial defect is compatible. -/
theorem DefectAt.compatibleAt (h : DefectAt φ T (Iso.refl _) N κ) : CompatibleAt φ N κ := by
  intro N' M' θ θ' hp hq
  obtain ⟨σ, σ', hσ, hσ', he⟩ := h hp hq
  rw [he, Iso.refl_trans]
  exact hσ.trans hσ'

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
