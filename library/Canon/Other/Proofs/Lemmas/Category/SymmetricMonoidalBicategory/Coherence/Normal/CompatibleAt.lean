import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Compatible

/-!
# Compatibility with reduction at one normal form

A 2-cell between paths may carry the reductions from some normal forms to related ones and not
those from others. This holds at a normal form reached by a step exactly if it holds before the
step for the cell behind that layer, and it only depends on a normal form up to relatedness. With
at most one circle two normal forms are related by one 2-cell at most.

## Main definitions

* `PairNormal.CompatibleAt`: compatibility with the reductions from one normal form.

## Main results

* `PairNormal.CompatibleAt.of_prepend`: compatibility behind a layer is compatibility after a step.
* `PairNormal.Related.eq_of_loops_le`: relatedness with at most one circle determines its 2-cell.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The only shuffle of at most one factor is the identity. -/
theorem isShuffle_eq_refl {f : (unit : M) ⟶ unit} {n : ℕ} {θ : endoPow f n ≅ endoPow f n}
    (h : IsShuffle f θ) (hn : n ≤ 1) : θ = Iso.refl _ := by
  induction h with
  | refl n => rfl
  | braid n => omega
  | symm _ ih => rw [ih hn]; rfl
  | trans _ _ ih ih' => rw [ih hn, ih' hn]; simp
  | succ _ ih => rw [ih (by omega)]; ext; simp; rfl

namespace PairNormal

variable (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' L'' : List O}

/-- A 2-cell between paths carries the reductions from one normal form to related ones. -/
def CompatibleAt (N : PairNormal a b L) {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) : Prop :=
  ∀ ⦃N' M' : PairNormal a b L'⦄
    ⦃θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c⦄
    ⦃θ' : N.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ M'.eval obj e c⦄,
    Reduces φ N p N' θ → Reduces φ N q M' θ' →
    Related obj e c N' M' (θ.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ')

variable {φ} {N K : PairNormal a b L} {p q r : Layers (ElbowLayer a b) L L'}
  {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
  {κ' : q.eval obj (ElbowLayer.eval obj e c) ≅ r.eval obj (ElbowLayer.eval obj e c)}

/-- Compatibility is compatibility at every normal form. -/
theorem compatible_iff : Compatible φ κ ↔ ∀ N, CompatibleAt φ N κ :=
  ⟨fun h _ _ _ _ _ => h, fun h N _ _ _ _ => @h N _ _ _ _⟩

/-- A compatible cell is compatible at each normal form. -/
theorem Compatible.compatibleAt (h : Compatible φ κ) (N : PairNormal a b L) :
    CompatibleAt φ N κ :=
  compatible_iff.1 h N

/-- The inverse of a cell compatible at a normal form is compatible there. -/
theorem CompatibleAt.symm (H : GaugeCoherent obj c) (h : CompatibleAt φ N κ) :
    CompatibleAt φ N κ.symm := by
  intro N' M' θ θ' hq hp
  convert (h hp hq).symm H using 1
  ext
  simp

/-- A composite of cells compatible at a normal form is compatible there. -/
theorem CompatibleAt.trans (hab : a ≠ b) (h : CompatibleAt φ N κ) (h' : CompatibleAt φ N κ') :
    CompatibleAt φ N (κ ≪≫ κ') := by
  intro N' M' θ θ' hp hr
  obtain ⟨K, η, hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  convert (h hp hq).trans (h' hq hr) using 1
  ext
  simp

/-- One pair of reductions from a related normal form is enough. -/
theorem compatibleAt_of_exists (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {ρ : N.eval obj e c ≅ K.eval obj e c} {K₁ K₂ : PairNormal a b L'}
    {θ₁ : K.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K₁.eval obj e c}
    {θ₂ : K.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ K₂.eval obj e c}
    (hρ : Related obj e c N K ρ) (h₁ : Reduces φ K p K₁ θ₁) (h₂ : Reduces φ K q K₂ θ₂)
    (h : Related obj e c K₁ K₂ (θ₁.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ₂)) :
    CompatibleAt φ N κ := by
  intro N' M' θ θ' hp hq
  convert ((Reduces.related H hφ hρ hp h₁).trans h).trans
    ((Reduces.related H hφ hρ hq h₂).symm H) using 1
  exact conj_exchange ρ κ θ θ' θ₁ θ₂

/-- Compatibility at a normal form only depends on it up to relatedness. -/
theorem CompatibleAt.of_related (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {ρ : N.eval obj e c ≅ K.eval obj e c} (hρ : Related obj e c N K ρ)
    (h : CompatibleAt φ K κ) : CompatibleAt φ N κ := by
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K q
  exact compatibleAt_of_exists H hφ hρ h₁ h₂ (h h₁ h₂)

/-- A cell compatible after a step is compatible before it behind the layer. -/
theorem CompatibleAt.prepend (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {f : Layer (ElbowLayer a b) L L'} {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {K : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : Steps φ N f K η) (h : CompatibleAt φ K κ) :
    CompatibleAt φ N (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ) := by
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K q
  refine compatibleAt_of_exists H hφ (Related.refl N) (.cons hf h₁) (.cons hf h₂) ?_
  convert h h₁ h₂ using 1
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- A cell compatible behind a layer is compatible after its step. -/
theorem CompatibleAt.of_prepend
    {f : Layer (ElbowLayer a b) L L'} {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {K : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : Steps φ N f K η)
    (h : CompatibleAt φ N (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ)) :
    CompatibleAt φ K κ := by
  intro N' M' θ θ' hp hq
  convert h (.cons hf hp) (.cons hf hq) using 1
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- With at most one circle two normal forms are related by one 2-cell at most. -/
theorem Related.eq_of_loops_le (H : GaugeCoherent obj c) {θ θ' : N.eval obj e c ≅ K.eval obj e c}
    (hn : N.loops ≤ 1) (h : Related obj e c N K θ) (h' : Related obj e c N K θ') : θ = θ' := by
  cases h with
  | @mk n P P' w w' σ hσ g m =>
    cases h' with
    | @mk _ _ _ _ _ σ' hσ' g' m' =>
      rw [isShuffle_eq_refl hσ hn, isShuffle_eq_refl hσ' hn]
      obtain ⟨k⟩ := SwapMove.nonempty_of_position_eq (p := g) (q := g') (by
        funext i
        have h₀ := congrFun m.position_eq (2 * i)
        have h₀' := congrFun m'.position_eq (2 * i)
        simp only [SwapWord.position, Function.comp_apply] at h₀ h₀'
        have := w'.position_bijective.1 (h₀.trans h₀'.symm)
        rw [(SwapWord.position_double g i).1, (SwapWord.position_double g' i).1] at this
        omega)
      rw [gaugeIso_eq H m m' k]

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
