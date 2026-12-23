/-
The values of the triangle maps in the hat flavour at admissible triples.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatPairs

/-!
# Values of the morphism of an exchange

The triangle maps in the hat flavour between two pairs of handlebodies are one morphism. It is the
class of the triangle maps of every admissible triple of families of circles, also when the circles
of the single pairs have no guarded periodic domains.

## Main results

* `RefinedNotions.exchangeHom_eq_turnHom_of_comp`: the values of a morphism of exchanges at families
  outside its class.
* `RefinedNotions.hatHom_eq_turnHom`: the values of the morphism in the hat flavour.
-/

open CategoryTheory Set Function Filter Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy
open scoped ENNReal

noncomputable section

namespace RefinedNotions

section Steps

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S S' : TupleSystem E}
  {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ b₀' : CircleFamily E} {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
  (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R) {a b b' x y : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
  {hx : IsDiagramFamily E x} {hy : IsDiagramFamily E y} {hab : CurveFamily.Crosses a b}
  {hab' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}

/-- **The value of the morphism of exchanges** after changes of both upper families. -/
theorem exchangeHom_eq_turnHom_of_upper {hax : CurveFamily.Crosses a x}
    {hay : CurveFamily.Crosses a y} (s : Q f ![a, b, x] {0} {1, 2})
    (s' : Q' f ![a, b', y] {0} {1, 2}) (h : IsExchanged m f S S' ![a, b, y, x] ![0, 1, 2, 1])
    (h' : IsExchanged m f S S' ![a, b, b', y] ![0, 1, 2, 2])
    (h₁ : IsExchanged m f S S' ![a, b, b'] ![0, 1, 2])
    (h₂ : IsExchanged m f S S' ![a, b, y] ![0, 1, 2])
    (h₃ : IsExchanged m f S S' ![a, x, y] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (r' : CirclePath S ha hx hax Z) (q : CirclePath S' ha hb' hab' Z)
    (q' : CirclePath S' ha hy hay Z) {e₁ e₂ e₃ g₂ g₃ e₂' e₃' g₂' g₃'}
    (e : exchangeHom hX ⟨a, x, ha, hx, hax, e₁, g₂, g₃, Z, r'⟩
      ⟨a, y, ha, hy, hay, e₁, g₂', g₃', Z, q'⟩ = turnHom h₃ r' q') :
    exchangeHom hX ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩ = turnHom h₁ r q := by
  let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
  let v' : CircleVertex m f S Q a₀ b₀ := ⟨a, x, ha, hx, hax, e₁, g₂, g₃, Z, r'⟩
  let w : CircleVertex m f S' Q' a₀ b₀' := ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩
  let w' : CircleVertex m f S' Q' a₀ b₀' := ⟨a, y, ha, hy, hay, e₁, g₂', g₃', Z, q'⟩
  have c : (vertexIso hX.isSided_fst hX.references_fst v v').hom =
      upperHom (hX.isSided_fst.isSided s) r r' :=
    (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper v r' _ s
  have c' : (vertexIso hX.isSided_snd hX.references_snd w w').hom =
      upperHom (hX.isSided_snd.isSided s') q q' :=
    (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).upper w q' _ s'
  refine (cancel_mono (vertexIso hX.isSided_snd hX.references_snd w w').hom).1 ?_
  refine (exchangeHom_comp_vertexIso hX v w w').trans
    ((vertexIso_comp_exchangeHom hX v v' w').symm.trans ?_)
  refine (congrArg (_ ≫ ·) e).trans ((congrArg (· ≫ _) c).trans ?_)
  exact (upperHom_comp_turnHom h _ h₃ h₂ r r' q').trans
    ((turnHom_comp_upperHom h' h₁ _ h₂ r q q').symm.trans (congrArg (_ ≫ ·) c'.symm))

/-- **The value of the morphism of exchanges** after a change of the lower family. -/
theorem exchangeHom_eq_turnHom_of_lower {hxb : CurveFamily.Crosses x b}
    {hxb' : CurveFamily.Crosses x b'} (s : Q f ![x, a, b] {0, 1} {2})
    (s' : Q' f ![x, a, b'] {0, 1} {2}) (h : IsExchanged m f S S' ![a, b, b', x] ![0, 1, 2, 0])
    (h₁ : IsExchanged m f S S' ![a, b, b'] ![0, 1, 2])
    (h₂ : IsExchanged m f S S' ![x, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (r' : CirclePath S hx hb hxb Z) (q : CirclePath S' ha hb' hab' Z)
    (q' : CirclePath S' hx hb' hxb' Z) {e₁ e₂ e₃ g₁ g₃ e₂' e₃' g₃'}
    (e : exchangeHom hX ⟨x, b, hx, hb, hxb, g₁, e₂, g₃, Z, r'⟩
      ⟨x, b', hx, hb', hxb', g₁, e₂', g₃', Z, q'⟩ = turnHom h₂ r' q') :
    exchangeHom hX ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩ = turnHom h₁ r q := by
  let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
  let v' : CircleVertex m f S Q a₀ b₀ := ⟨x, b, hx, hb, hxb, g₁, e₂, g₃, Z, r'⟩
  let w : CircleVertex m f S' Q' a₀ b₀' := ⟨a, b', ha, hb', hab', e₁, e₂', e₃', Z, q⟩
  let w' : CircleVertex m f S' Q' a₀ b₀' := ⟨x, b', hx, hb', hxb', g₁, e₂', g₃', Z, q'⟩
  have c : (vertexIso hX.isSided_fst hX.references_fst v v').hom =
      lowerHom (hX.isSided_fst.isSided s) r r' :=
    (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).lower v r' _ s
  have c' : (vertexIso hX.isSided_snd hX.references_snd w w').hom =
      lowerHom (hX.isSided_snd.isSided s') q q' :=
    (isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).lower w q' _ s'
  refine (cancel_mono (vertexIso hX.isSided_snd hX.references_snd w w').hom).1 ?_
  refine (exchangeHom_comp_vertexIso hX v w w').trans
    ((vertexIso_comp_exchangeHom hX v v' w').symm.trans ?_)
  refine (congrArg (_ ≫ ·) e).trans ((congrArg (· ≫ _) c).trans ?_)
  exact (lowerHom_comp_turnHom h _ h₂ h₁ _ r r' q q').trans (congrArg (_ ≫ ·) c'.symm)

/-- **The value of the morphism of exchanges** at three families of a wider class `R'` of families
with exchanges, when three more of them are in the class. -/
theorem exchangeHom_eq_turnHom_of_comp {z : CircleFamily E}
    {R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (comp : ∀ {N n : ℕ} {c : Fin N → CircleFamily E} {σ} {e : Fin n → Fin N}, R' c σ →
      e.Injective → 2 ≤ n → R' (c ∘ e) (σ ∘ e))
    (hR : ∀ {N : ℕ} {c : Fin N → CircleFamily E} {σ}, R' c σ → IsExchanged m f S S' c σ ∧
      Q f c (σ ⁻¹' {0}) (σ ⁻¹' {1}) ∧ Q' f c (σ ⁻¹' {0}) (σ ⁻¹' {2}))
    (h : R' ![a, b, b', x, y, z] ![0, 1, 2, 1, 2, 0]) (hs : R ![z, x, y] ![0, 1, 2])
    (h₁ : IsExchanged m f S S' ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hb' hab' Z) {e₁ e₂ e₃ e₁' e₂' e₃'} :
    exchangeHom hX ⟨a, b, ha, hb, hab, e₁, e₂, e₃, Z, r⟩
      ⟨a, b', ha, hb', hab', e₁', e₂', e₃', Z, q⟩ = turnHom h₁ r q := by
  have hD := (hR h).1.choose.isDiagramFamily
  have hC := (hR h).1.choose.crosses
  have hr := hX.related hs
  -- some of the families
  have some : ∀ {n : ℕ} {c : Fin n → CircleFamily E} {σ : Fin n → Fin 3} (e : Fin n → Fin 6),
      e.Injective → 2 ≤ n → (∀ i, (![a, b, b', x, y, z] : Fin 6 → CircleFamily E) (e i) = c i) →
      (∀ i, (![0, 1, 2, 1, 2, 0] : Fin 6 → Fin 3) (e i) = σ i) → R' c σ := fun e he hn h₁ h₂ =>
    funext h₁ ▸ funext h₂ ▸ comp h he hn
  have s : ∀ {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} {T T' : Set (Fin 3)}, R' c σ →
      (∀ a ∈ T, σ a = 0) → (∀ a ∈ T', σ a = 1) → Q f c T T' := fun hc hT hT' =>
    hX.isSided_fst.comp (hR hc).2.1 injective_id (by norm_num) hT hT'
  have s' : ∀ {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3} {T T' : Set (Fin 3)}, R' c σ →
      (∀ a ∈ T, σ a = 0) → (∀ a ∈ T', σ a = 2) → Q' f c T T' := fun hc hT hT' =>
    hX.isSided_snd.comp (hR hc).2.2 injective_id (by norm_num) hT hT'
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
  refine exchangeHom_eq_turnHom_of_upper hX s₁ s₂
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
  refine exchangeHom_eq_turnHom_of_lower hX s₃ s₄
    (hR (some ![0, 3, 4, 5] (by decide) (by norm_num) (fun i => by fin_cases i <;> rfl)
      (by decide))).1 _ (hX.isExchanged hs) r₁ r₂ q₁ q₂ (g₁ := hr 0)
    (g₃ := hX.isSided_fst.pair s₃ (i := 0) (j := 2) (by decide) (by simp) (by simp))
    (g₃' := hX.isSided_snd.pair s₄ (i := 0) (j := 2) (by decide) (by simp) (by simp)) ?_
  exact exchangeHom_eq_turnHom hX hs r₂ q₂

end Steps

section Pairs

open scoped Manifold ContDiff

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (h : IsUpperExchange P Q)
include hk hd h

/-- Admissible circles of the three handlebodies, with more circles of each. -/
theorem exists_isHatFamily_of_isAdmissibleFamily {a b b' : CircleFamily E}
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) ![a, b, b'] ![0, 1, 2]) :
    ∃ z x y, IsAdmissibleFamily m (exchangeSides d m P Q) ![a, b, b', x, y, z]
      ![0, 1, 2, 1, 2, 0] ∧ IsHatFamily d m P Q ![z, x, y] ![0, 1, 2] := by
  have hβ := isSystem_exchangeSides P Q hk hd
  obtain ⟨x, hx, -⟩ := hc.exists_common hc hk (hβ 1)
  obtain ⟨y, hy, -⟩ := hx.exists_common hx hk (hβ 2)
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles (hβ 0).isSmoothEmbedding (hβ 0).disjoint
  have := neBot_woundFamilies (hβ 0) hF₀
  have hy' := hy.comp hk (e := ![0, 3, 4]) (by decide) (by norm_num)
  have e : (Fin.snoc (Fin.snoc ![0, 1, 2] 1 : Fin 4 → Fin 3) 2 : Fin 5 → Fin 3) ∘ ![0, 3, 4] =
      ![0, 1, 2] := funext fun i => by fin_cases i <;> rfl
  rw [e] at hy'
  obtain ⟨z, hz, hz'⟩ := ((((isAdmissibleFamily_iff hk 0).1 hy).eventually_snoc hk (by simp) (hβ 0)
    F₀).and (eventually_isHatFamily hk hd h hy' F₀)).exists
  refine ⟨z, x, y, ?_, ?_⟩
  · convert (isAdmissibleFamily_iff hk 0).2 hz using 1 <;> funext i <;> fin_cases i <;> rfl
  · exact hz'

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The morphism of an exchange** at an admissible triple of families of circles. -/
theorem hatHom_eq_turnHom {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) ![a, b, b'] ![0, 1, 2])
    (r : CirclePath (pairTuples d m P) ha hb hx Z) (q : CirclePath (pairTuples d m Q) ha hb' hx' Z)
    {h₁ h₂ h₃ h₁' h₂' h₃'} :
    hatHom hk hd h ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩
        ⟨a, b', ha, hb', hx', h₁', h₂', h₃', Z, q⟩ =
      turnHom (isExchanged_of_isAdmissibleFamily hk hd h hc) r q := by
  obtain ⟨z, x, y, h6, hs⟩ := exists_isHatFamily_of_isAdmissibleFamily hk hd h hc
  exact exchangeHom_eq_turnHom_of_comp (isExchangeClass_isHatFamily hk hd h)
    (R' := IsAdmissibleFamily m (exchangeSides d m P Q)) (fun hc he hn => hc.comp hk he hn)
    (fun hc => ⟨isExchanged_of_isAdmissibleFamily hk hd h hc,
      isPairSetting_hat hk hc (i := 0) (j := 1) (by decide) rfl rfl, isPairSetting_hat hk hc
        (i := 0) (j := 2) (by decide) (congrArg (bodyCircles d m) h.lower_eq) rfl⟩) h6 hs _ r q

end Pairs

end RefinedNotions

end
