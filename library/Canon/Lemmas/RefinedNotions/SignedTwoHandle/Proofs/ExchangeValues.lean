/-
The values of the morphisms of a class of exchanges at families outside the class.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ExchangeHoms

/-!
# Values of the morphism of a class of exchanges

A class of exchanges of circles has one morphism between the objects of the two pairs.  It is the
morphism of the exchange at every triple of families of a wider class in which three more families
can be added, also when the triple is not in the class itself.

## Main result

* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass.exchangeHom_eq_turnHom_of_comp`: the
  values at families outside the class.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass

variable {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k}
  {f : Flavour} {K : CircleTheory f m C} {S S' : TupleSystem E}
  {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ b₀' : CircleFamily E} {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
  (hX : K.IsExchangeClass S S' Q Q' a₀ b₀ b₀' R) {a b b' x y : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
  {hx : IsDiagramFamily E x} {hy : IsDiagramFamily E y} {hab : CurveFamily.Crosses a b}
  {hab' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}

/-- **The value of the morphism of exchanges** after changes of both upper families. -/
theorem exchangeHom_eq_turnHom_of_upper {hax : CurveFamily.Crosses a x}
    {hay : CurveFamily.Crosses a y} (s : Q f ![a, b, x] {0} {1, 2})
    (s' : Q' f ![a, b', y] {0} {1, 2}) (h : K.Exchanged S S' ![a, b, y, x] ![0, 1, 2, 1])
    (h' : K.Exchanged S S' ![a, b, b', y] ![0, 1, 2, 2])
    (h₁ : K.Exchanged S S' ![a, b, b'] ![0, 1, 2]) (h₂ : K.Exchanged S S' ![a, b, y] ![0, 1, 2])
    (h₃ : K.Exchanged S S' ![a, x, y] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (r' : CirclePath S ha hx hax Z) (q : CirclePath S' ha hb' hab' Z)
    (q' : CirclePath S' ha hy hay Z) {e₁ e₂ e₃ g₂ g₃ e₂' e₃' g₂' g₃'}
    (e : hX.exchangeHom ⟨a, x, ha, hx, hax, e₁, g₂, g₃, Z, r'⟩
      ⟨a, y, ha, hy, hay, e₁, g₂', g₃', Z, q'⟩ = K.turnHom h₃ r' q') :
    hX.exchangeHom ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩ = K.turnHom h₁ r q := by
  let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
  let v' : CircleVertex m f S Q a₀ b₀ := ⟨a, x, ha, hx, hax, e₁, g₂, g₃, Z, r'⟩
  let w : CircleVertex m f S' Q' a₀ b₀' := ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩
  let w' : CircleVertex m f S' Q' a₀ b₀' := ⟨a, y, ha, hy, hay, e₁, g₂', g₃', Z, q'⟩
  have c : (K.vertexIso hX.isSided_fst hX.references_fst v v').hom =
      K.upperHom (hX.isSided_fst.isSided s) r r' :=
    (K.isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper v r' _ s
  have c' : (K.vertexIso hX.isSided_snd hX.references_snd w w').hom =
      K.upperHom (hX.isSided_snd.isSided s') q q' :=
    (K.isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).upper w q' _ s'
  refine (cancel_mono (K.vertexIso hX.isSided_snd hX.references_snd w w').hom).1 ?_
  refine (hX.exchangeHom_comp_vertexIso v w w').trans
    ((hX.vertexIso_comp_exchangeHom v v' w').symm.trans ?_)
  refine (whisker_eq _ e).trans ((eq_whisker c _).trans ?_)
  exact (K.upperHom_comp_turnHom h _ h₃ h₂ r r' q').trans
    ((K.turnHom_comp_upperHom h' h₁ _ h₂ r q q').symm.trans (whisker_eq _ c'.symm))

/-- **The value of the morphism of exchanges** after a change of the lower family. -/
theorem exchangeHom_eq_turnHom_of_lower {hxb : CurveFamily.Crosses x b}
    {hxb' : CurveFamily.Crosses x b'} (s : Q f ![x, a, b] {0, 1} {2})
    (s' : Q' f ![x, a, b'] {0, 1} {2}) (h : K.Exchanged S S' ![a, b, b', x] ![0, 1, 2, 0])
    (h₁ : K.Exchanged S S' ![a, b, b'] ![0, 1, 2]) (h₂ : K.Exchanged S S' ![x, b, b'] ![0, 1, 2])
    (r : CirclePath S ha hb hab Z) (r' : CirclePath S hx hb hxb Z)
    (q : CirclePath S' ha hb' hab' Z) (q' : CirclePath S' hx hb' hxb' Z)
    {e₁ e₂ e₃ g₁ g₃ e₂' e₃' g₃'}
    (e : hX.exchangeHom ⟨x, b, hx, hb, hxb, g₁, e₂, g₃, Z, r'⟩
      ⟨x, b', hx, hb', hxb', g₁, e₂', g₃', Z, q'⟩ = K.turnHom h₂ r' q') :
    hX.exchangeHom ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩ = K.turnHom h₁ r q := by
  let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
  let v' : CircleVertex m f S Q a₀ b₀ := ⟨x, b, hx, hb, hxb, g₁, e₂, g₃, Z, r'⟩
  let w : CircleVertex m f S' Q' a₀ b₀' := ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩
  let w' : CircleVertex m f S' Q' a₀ b₀' := ⟨x, b', hx, hb', hxb', g₁, e₂', g₃', Z, q'⟩
  have c : (K.vertexIso hX.isSided_fst hX.references_fst v v').hom =
      K.lowerHom (hX.isSided_fst.isSided s) r r' :=
    (K.isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).lower v r' _ s
  have c' : (K.vertexIso hX.isSided_snd hX.references_snd w w').hom =
      K.lowerHom (hX.isSided_snd.isSided s') q q' :=
    (K.isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).lower w q' _ s'
  refine (cancel_mono (K.vertexIso hX.isSided_snd hX.references_snd w w').hom).1 ?_
  refine (hX.exchangeHom_comp_vertexIso v w w').trans
    ((hX.vertexIso_comp_exchangeHom v v' w').symm.trans ?_)
  refine (whisker_eq _ e).trans ((eq_whisker c _).trans ?_)
  exact (K.lowerHom_comp_turnHom h _ h₂ h₁ _ r r' q q').trans (whisker_eq _ c'.symm)

/-- **The value of the morphism of exchanges** at three families of a wider class `R'` of families
with exchanges, when three more of them are in the class. -/
theorem exchangeHom_eq_turnHom_of_comp {z : CircleFamily E}
    {R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (comp : ∀ {N n : ℕ} {c : Fin N → CircleFamily E} {σ} {e : Fin n → Fin N}, R' c σ →
      e.Injective → 2 ≤ n → R' (c ∘ e) (σ ∘ e))
    (hR : ∀ {N : ℕ} {c : Fin N → CircleFamily E} {σ}, R' c σ → K.Exchanged S S' c σ ∧
      Q f c (σ ⁻¹' {0}) (σ ⁻¹' {1}) ∧ Q' f c (σ ⁻¹' {0}) (σ ⁻¹' {2}))
    (h : R' ![a, b, b', x, y, z] ![0, 1, 2, 1, 2, 0]) (hs : R ![z, x, y] ![0, 1, 2])
    (h₁ : K.Exchanged S S' ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hb' hab' Z) {e₁ e₂ e₃ e₁' e₂' e₃'} :
    hX.exchangeHom ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁', e₂', e₃', Z, q⟩ = K.turnHom h₁ r q := by
  have hF := (hX.isSided_fst.isSided (hR h).2.1).choose
  have hD := hF.isDiagramFamily
  have hC := hF.crosses
  have hr := hX.related hs
  -- some of the families
  have some : ∀ {n : ℕ} {c : Fin n → CircleFamily E} {σ : Fin n → Fin 3} (e : Fin n → Fin 6),
      e.Injective → 2 ≤ n → (∀ i, (![a, b, b', x, y, z] : Fin 6 → CircleFamily E) (e i) = c i) →
      (∀ i, (![0, 1, 2, 1, 2, 0] : Fin 6 → Fin 3) (e i) = σ i) → R' c σ := fun e he hn h₁ h₂ =>
    funext h₁ ▸ funext h₂ ▸ comp h he hn
  have s : ∀ {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} {T T' : Set (Fin 3)}, R' c σ →
      (∀ a ∈ T, σ a = 0) → (∀ a ∈ T', σ a = 1) → Q f c T T' := fun hc hT hT' =>
    hX.isSided_fst.comp (hR hc).2.1 Function.injective_id (by norm_num) hT hT'
  have s' : ∀ {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} {T T' : Set (Fin 3)}, R' c σ →
      (∀ a ∈ T, σ a = 0) → (∀ a ∈ T', σ a = 2) → Q' f c T T' := fun hc hT hT' =>
    hX.isSided_snd.comp (hR hc).2.2 Function.injective_id (by norm_num) hT hT'
  obtain ⟨r₁⟩ : Nonempty (CirclePath S ha (hD 3) (hC 0 3 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨r₂⟩ : Nonempty (CirclePath S (hD 5) (hD 3) (hC 5 3 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q₁⟩ : Nonempty (CirclePath S' ha (hD 4) (hC 0 4 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨q₂⟩ : Nonempty (CirclePath S' (hD 5) (hD 4) (hC 5 4 (by decide)) Z) :=
    nonempty_pathDatum _ _
  have s₁ : Q f ![a, b, x] {0} {1, 2} := s (some (σ := ![0, 1, 1]) ![0, 1, 3] (by decide)
    (by norm_num) (fun i => by fin_cases i <;> rfl) (by decide)) (by simp) (by simp)
  have s₂ : Q' f ![a, b', y] {0} {1, 2} := s' (some (σ := ![0, 2, 2]) ![0, 2, 4] (by decide)
    (by norm_num) (fun i => by fin_cases i <;> rfl) (by decide)) (by simp) (by simp)
  have s₃ : Q f ![z, a, x] {0, 1} {2} := s (some (σ := ![0, 0, 1]) ![5, 0, 3] (by decide)
    (by norm_num) (fun i => by fin_cases i <;> rfl) (by decide)) (by simp) (by simp)
  have s₄ : Q' f ![z, a, y] {0, 1} {2} := s' (some (σ := ![0, 0, 2]) ![5, 0, 4] (by decide)
    (by norm_num) (fun i => by fin_cases i <;> rfl) (by decide)) (by simp) (by simp)
  refine hX.exchangeHom_eq_turnHom_of_upper s₁ s₂
    (hR (some ![0, 1, 4, 3] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1
    (hR (some ![0, 1, 2, 4] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1 _
    (hR (some ![0, 1, 4] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1
    (hR (some ![0, 3, 4] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1 r r₁ q q₁ (g₂ := hr 1) (g₂' := hr 2)
    (g₃ := hX.isSided_fst.pair s₁ (i := 0) (j := 2) (by decide) (by simp) (by simp))
    (g₃' := hX.isSided_snd.pair s₂ (i := 0) (j := 2) (by decide) (by simp) (by simp)) ?_
  refine hX.exchangeHom_eq_turnHom_of_lower s₃ s₄
    (hR (some ![0, 3, 4, 5] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1 _ (hX.exchanged hs) r₁ r₂ q₁ q₂ (g₁ := hr 0)
    (g₃ := hX.isSided_fst.pair s₃ (i := 0) (j := 2) (by decide) (by simp) (by simp))
    (g₃' := hX.isSided_snd.pair s₄ (i := 0) (j := 2) (by decide) (by simp) (by simp)) ?_
  exact hX.exchangeHom_eq_turnHom hs r₂ q₂

end RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass
