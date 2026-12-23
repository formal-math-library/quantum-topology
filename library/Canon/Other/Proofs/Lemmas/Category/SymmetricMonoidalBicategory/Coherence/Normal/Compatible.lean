import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelRegauge

/-!
# Cells compatible with reduction

Reductions of a path from related normal forms end in related normal forms. An invertible 2-cell
between paths is compatible with reduction when it carries every reduction of one to a reduction of
the other up to relatedness; this is closed under composition, inverses and concatenation.

## Main definitions

* `PairNormal.Compatible`: compatibility of a 2-cell between paths with reduction.

## Main results

* `PairNormal.Reduces.related`: reductions do not depend on choices.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))

/-- Conjugation through two composites splits into two conjugations. -/
theorem conj_split {B : Type u} [Bicategory.{w, v} B] {x y z : B} {A A' : x ⟶ y} {f : y ⟶ z}
    {F F' : x ⟶ z} {g : y ⟶ z} (ρ : A ≅ A') (i : f ≅ g) (θ : A ≫ g ≅ F) (θ' : A' ≫ g ≅ F') :
    (whiskerLeftIso A i ≪≫ θ).symm ≪≫ whiskerRightIso ρ f ≪≫ (whiskerLeftIso A' i ≪≫ θ') =
      θ.symm ≪≫ whiskerRightIso ρ g ≪≫ θ' := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [Category.assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]

/-- Conjugation through a composite of two steps is conjugation by the second of the conjugation
by the first. -/
theorem conj_step {B : Type u} [Bicategory.{w, v} B] {x y z t : B} {A A' : x ⟶ y} {f : y ⟶ z}
    {g : z ⟶ t} {F F' : x ⟶ z} {K K' : x ⟶ t} (ρ : A ≅ A') (θ : A ≫ f ≅ F) (θ' : A' ≫ f ≅ F')
    (η : F ≫ g ≅ K) (η' : F' ≫ g ≅ K') :
    ((α_ A f g).symm ≪≫ whiskerRightIso θ g ≪≫ η).symm ≪≫ whiskerRightIso ρ (f ≫ g) ≪≫
        ((α_ A' f g).symm ≪≫ whiskerRightIso θ' g ≪≫ η') =
      η.symm ≪≫ whiskerRightIso (θ.symm ≪≫ whiskerRightIso ρ f ≪≫ θ') g ≪≫ η' := by
  ext
  dsimp [whiskerRightIso]
  simp

/-- A 2-cell on the second factor, conjugated twice, is the 2-cell itself. -/
theorem conj_exchange {B : Type u} [Bicategory.{w, v} B] {x y z : B} {A A' : x ⟶ y} {p q : y ⟶ z}
    {F F' G G' : x ⟶ z} (ρ : A ≅ A') (κ : p ≅ q) (θ : A ≫ p ≅ F) (θ' : A ≫ q ≅ F')
    (η : A' ≫ p ≅ G) (η' : A' ≫ q ≅ G') :
    θ.symm ≪≫ whiskerLeftIso A κ ≪≫ θ' =
      ((θ.symm ≪≫ whiskerRightIso ρ p ≪≫ η) ≪≫ η.symm ≪≫ whiskerLeftIso A' κ ≪≫ η') ≪≫
        (θ'.symm ≪≫ whiskerRightIso ρ q ≪≫ η').symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]

/-- Steps along a concatenation compose. -/
theorem conj_append {B : Type u} [Bicategory.{w, v} B] {x y y' z t : B} {A : x ⟶ y} {A' : x ⟶ y'}
    {f : y ⟶ y'} {p : y' ⟶ z} {q : z ⟶ t} {pq : y' ⟶ t} {F : x ⟶ z} {K : x ⟶ t}
    (i : pq ≅ p ≫ q) (θ : A ≫ f ≅ A') (θ' : A' ≫ p ≅ F) (η : F ≫ q ≅ K) :
    whiskerLeftIso A (whiskerLeftIso f i ≪≫ (α_ f p q).symm) ≪≫ (α_ A (f ≫ p) q).symm ≪≫
        whiskerRightIso ((α_ A f p).symm ≪≫ whiskerRightIso θ p ≪≫ θ') q ≪≫ η =
      (α_ A f pq).symm ≪≫ whiskerRightIso θ pq ≪≫ whiskerLeftIso A' i ≪≫ (α_ A' p q).symm ≪≫
        whiskerRightIso θ' q ≪≫ η := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [← whisker_exchange_assoc]
  simp

/-- A 2-cell carried through a concatenation, conjugated. -/
theorem conj_whisker {B : Type u} [Bicategory.{w, v} B] {x y z t : B} {A : x ⟶ y} {p q : y ⟶ z}
    {r : z ⟶ t} {pr qr : y ⟶ t} {F F' : x ⟶ z} {G G' : x ⟶ t} (i : pr ≅ p ≫ r) (j : qr ≅ q ≫ r)
    (κ : p ≅ q) (θ : A ≫ p ≅ F) (θ' : A ≫ q ≅ F') (η : F ≫ r ≅ G) (η' : F' ≫ r ≅ G') :
    (whiskerLeftIso A i ≪≫ (α_ A p r).symm ≪≫ whiskerRightIso θ r ≪≫ η).symm ≪≫
        whiskerLeftIso A (i ≪≫ whiskerRightIso κ r ≪≫ j.symm) ≪≫
        (whiskerLeftIso A j ≪≫ (α_ A q r).symm ≪≫ whiskerRightIso θ' r ≪≫ η') =
      η.symm ≪≫ whiskerRightIso (θ.symm ≪≫ whiskerLeftIso A κ ≪≫ θ') r ≪≫ η' := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp

namespace PairNormal

variable {φ} {L L' L'' : List O}

/-- Shifted layers from related normal forms reach related normal forms. -/
theorem Advances.related (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {s : ShiftedLayer a b L L'} {N M : PairNormal a b L} {N' M' : PairNormal a b L'}
    {θ : N.eval obj e c ≫ s.eval obj e c ≅ N'.eval obj e c}
    {θ' : M.eval obj e c ≫ s.eval obj e c ≅ M'.eval obj e c}
    {ρ : N.eval obj e c ≅ M.eval obj e c} (hρ : Related obj e c N M ρ)
    (hN : Advances φ N s N' θ) (hM : Advances φ M s M' θ') :
    Related obj e c N' M' (θ.symm ≪≫ whiskerRightIso ρ _ ≪≫ θ') := by
  cases hN with
  | word =>
    cases hM
    exact hρ.appendWord _
  | coev _ pre post =>
    cases hM
    rw [conj_step, conj_step]
    exact ((hρ.appendWord pre).addPair).appendWord post
  | @ev K _ _ pre post N₁ θ₁ h₁ =>
    cases hM with
    | @ev _ _ _ _ _ M₁ θ₁' h₁' =>
      rw [conj_step, conj_step]
      exact (Removes.related H hφ (hρ.appendWord pre) h₁ h₁').appendWord post

/-- Layers from related normal forms reach related normal forms. -/
theorem Steps.related (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {f : Layer (ElbowLayer a b) L L'} {N M : PairNormal a b L} {N' M' : PairNormal a b L'}
    {θ : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
    {θ' : M.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ M'.eval obj e c}
    {ρ : N.eval obj e c ≅ M.eval obj e c} (hρ : Related obj e c N M ρ)
    (hN : Steps φ N f N' θ) (hM : Steps φ M f M' θ') :
    Related obj e c N' M' (θ.symm ≪≫ whiskerRightIso ρ _ ≪≫ θ') := by
  cases hN with
  | mk hN =>
    cases hM with
    | mk hM =>
      rw [conj_split]
      exact Advances.related H hφ hρ hN hM

/-- Reductions of a path from related normal forms end in related normal forms. -/
theorem Reduces.related (H : GaugeCoherent obj c) (hφ : CancelNatural φ) :
    ∀ {L L' : List O} {p : Layers (ElbowLayer a b) L L'} {N M : PairNormal a b L}
      {N' M' : PairNormal a b L'}
      {θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
      {θ' : M.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ M'.eval obj e c}
      {ρ : N.eval obj e c ≅ M.eval obj e c}, Related obj e c N M ρ →
      Reduces φ N p N' θ → Reduces φ M p M' θ' →
      Related obj e c N' M' (θ.symm ≪≫ whiskerRightIso ρ _ ≪≫ θ') := by
  intro L L' p N M N' M' θ θ' ρ hρ hN
  induction hN with
  | nil N =>
    intro hM
    cases hM
    convert hρ using 1
    ext
    simp
  | cons h h' ih =>
    intro hM
    cases hM with
    | cons k k' =>
      rw [conj_step]
      exact ih (Steps.related H hφ hρ h k) k'

variable (φ) in
/-- A 2-cell between paths carries reductions to reductions, up to relatedness. -/
def Compatible {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) : Prop :=
  ∀ {N : PairNormal a b L} {N' M' : PairNormal a b L'}
    {θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
    {θ' : N.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ M'.eval obj e c},
    Reduces φ N p N' θ → Reduces φ N q M' θ' →
    Related obj e c N' M' (θ.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ')

/-- It is enough to carry one reduction from each normal form related to the given one. -/
theorem compatible_of_exists (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : ∀ N : PairNormal a b L, ∃ (K : PairNormal a b L) (ρ : N.eval obj e c ≅ K.eval obj e c)
      (K₁ K₂ : PairNormal a b L')
      (θ₁ : K.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K₁.eval obj e c)
      (θ₂ : K.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ K₂.eval obj e c),
      Related obj e c N K ρ ∧ Reduces φ K p K₁ θ₁ ∧ Reduces φ K q K₂ θ₂ ∧
      Related obj e c K₁ K₂ (θ₁.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ₂)) :
    Compatible φ κ := by
  intro N N' M' θ θ' hp hq
  obtain ⟨K, ρ, K₁, K₂, θ₁, θ₂, hρ, h₁, h₂, h₁₂⟩ := h N
  convert ((Reduces.related H hφ hρ hp h₁).trans h₁₂).trans
    ((Reduces.related H hφ hρ hq h₂).symm H) using 1
  exact conj_exchange ρ κ θ θ' θ₁ θ₂

/-- Identities are compatible. -/
theorem compatible_refl (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (p : Layers (ElbowLayer a b) L L') :
    Compatible φ (Iso.refl (p.eval obj (ElbowLayer.eval obj e c))) := by
  intro N N' M' θ θ' hp hq
  convert Reduces.related H hφ (Related.refl N) hp hq using 1
  ext
  simp

/-- The inverse of a compatible cell is compatible. -/
theorem Compatible.symm (H : GaugeCoherent obj c) {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : Compatible φ κ) : Compatible φ κ.symm := by
  intro N N' M' θ θ' hq hp
  convert (h hp hq).symm H using 1
  ext
  simp

/-- Composites of compatible cells are compatible, the letters being distinct. -/
theorem Compatible.trans (hab : a ≠ b) {p q r : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {κ' : q.eval obj (ElbowLayer.eval obj e c) ≅ r.eval obj (ElbowLayer.eval obj e c)}
    (h : Compatible φ κ) (h' : Compatible φ κ') : Compatible φ (κ ≪≫ κ') := by
  intro N N' M' θ θ' hp hr
  obtain ⟨K, η, hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  convert (h hp hq).trans (h' hq hr) using 1
  ext
  simp

/-- A compatible cell stays compatible behind a layer. -/
theorem Compatible.prepend (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (f : Layer (ElbowLayer a b) L L') {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : Compatible φ κ) :
    Compatible φ (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ) := by
  refine compatible_of_exists H hφ fun N => ?_
  obtain ⟨K, η, hf⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab N f
  obtain ⟨K₁, θ₁, h₁⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K p
  obtain ⟨K₂, θ₂, h₂⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K q
  refine ⟨N, _, K₁, K₂, _, _, Related.refl N, .cons hf h₁, .cons hf h₂, ?_⟩
  convert h h₁ h₂ using 1
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- A reduction of a path followed by one of a second path reduces their concatenation. -/
theorem Reduces.append : ∀ {L L' L'' : List O} {p : Layers (ElbowLayer a b) L L'}
    {q : Layers (ElbowLayer a b) L' L''} {N : PairNormal a b L} {K : PairNormal a b L'}
    {N' : PairNormal a b L''}
    {θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    {η : K.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c},
    Reduces φ N p K θ → Reduces φ K q N' η →
    Reduces φ N (p.append q) N'
      (whiskerLeftIso _ (p.evalAppend obj (ElbowLayer.eval obj e c) q) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso θ _ ≪≫ η) := by
  intro L L' L'' p q N K N' θ η hp hq
  induction hp with
  | nil N =>
    convert hq using 1
    ext
    simp [Layers.evalAppend]
  | cons h h' ih =>
    convert Reduces.cons h (ih hq) using 1
    exact conj_append _ _ _ _

/-- A compatible cell stays compatible in front of a path. -/
theorem Compatible.append (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : Compatible φ κ) (r : Layers (ElbowLayer a b) L' L'') :
    Compatible φ (p := p.append r) (q := q.append r)
      (p.evalAppend obj (ElbowLayer.eval obj e c) r ≪≫ whiskerRightIso κ _ ≪≫
        (q.evalAppend obj (ElbowLayer.eval obj e c) r).symm) := by
  refine compatible_of_exists H hφ fun N => ?_
  obtain ⟨K, θ, hp⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N p
  obtain ⟨K', θ', hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨K₁, η, hr⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K r
  obtain ⟨K₂, η', hr'⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K' r
  refine ⟨N, _, K₁, K₂, _, _, Related.refl N, Reduces.append hp hr, Reduces.append hq hr', ?_⟩
  convert Reduces.related H hφ (h hp hq) hr hr' using 1
  exact conj_whisker _ _ κ θ θ' η η'

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
