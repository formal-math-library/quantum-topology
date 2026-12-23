/-
The values of the morphisms of free exchanges, with signs, at guarded triples.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.GuardedExchanges
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ExchangeValues
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureMorphisms

/-!
# Values of the morphism of a free exchange

In a theory of surfaces the morphism of an exchange of linearly independent circles is that of every
triple of families of circles in which the periodic domains are guarded for the `Spin^c` structures
of the two pairs, also when the triple is not admissible for the other structures.

## Main results

* `RefinedNotions.IsHatGuarded.exists_isHatFamily`: more circles of the three handlebodies.
* `RefinedNotions.pureTurn_eq_turnHom_of_isHatGuarded`: the values of the morphism.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality RefinedNotions.SignedNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions

section GuardedFamilies

open Canon BasedSurface MOV FloerAnalysis.Isotopy FurtherTheory FurtherProofs

variable {E : PointedDiagram} {m : Fin E.k} {F : BasedSurface}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- **Wound families join** guarded ones, on any side. -/
theorem IsHatGuarded.eventually_isHatGuarded_snoc {N : ℕ} {c : Fin N → CircleFamily E}
    {σ : Fin N → Fin 3} (hc : IsHatGuarded d m P Q χ c σ) (hk : E.k = 1)
    (hd : F.IsReadOn (E.w m) d) (hχ : ∀ g, χ (realClass g) = 0) (i : Fin 3)
    (F₀ : CutFamily E.Surface (Fin E.d)) :
    ∀ᶠ b in woundFamilies F₀ (E.w m) (exchangeSides d m P Q i), IsHatGuarded d m P Q χ
      (Fin.snoc c b : Fin (N + 1) → CircleFamily E) (Fin.snoc σ i : Fin (N + 1) → Fin 3) := by
  filter_upwards [hc.isGuarded.eventually_snoc hk hχ hc.areFamilies
    (isSystem_exchangeSides P Q hk hd i) F₀
    (IsGuardedFamily.disjoint (o := 0) (σ := (Fin.snoc σ i : Fin (N + 1) → Fin 3))) (by simp)
    (by simp)] with b ⟨hb, hβb, hg⟩
  refine ⟨hb, fun a => ?_, hg⟩
  cases a using Fin.lastCases with
  | last => simpa using hβb
  | cast a => simpa using hc.joined a

/-- Guarded circles of the three handlebodies, with more circles of each. -/
theorem IsHatGuarded.exists_isHatFamily (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (h : IsUpperExchange P Q) {a b b' : CircleFamily E} (hχ : ∀ g, χ (realClass g) = 0)
    (hc : IsHatGuarded d m P Q χ ![a, b, b'] ![0, 1, 2]) :
    ∃ z x y, IsHatGuarded d m P Q χ ![a, b, b', x, y, z] ![0, 1, 2, 1, 2, 0] ∧
      IsHatFamily d m P Q ![z, x, y] ![0, 1, 2] := by
  have hβ := isSystem_exchangeSides P Q hk hd
  obtain ⟨c, hc₀⟩ := exists_isAdmissibleFamily hk hβ
  have hF := fun i => exists_cutFamily_of_circles (hβ i).isSmoothEmbedding (hβ i).disjoint
  choose F₀ hF₀ using hF
  have := fun i => neBot_woundFamilies (hβ i) (hF₀ i)
  obtain ⟨x, hx, hx'⟩ := ((hc.eventually_isHatGuarded_snoc hk hd hχ 1 (F₀ 1)).and
    (((isAdmissibleFamily_iff hk 0).1 hc₀).eventually_snoc hk (by simp) (hβ 1) (F₀ 1))).exists
  obtain ⟨y, hy, hy'⟩ := ((hx.eventually_isHatGuarded_snoc hk hd hχ 2 (F₀ 2)).and
    (hx'.eventually_snoc hk (by simp) (hβ 2) (F₀ 2))).exists
  have hy' := ((isAdmissibleFamily_iff hk 0).2 hy').comp hk (e := ![0, 3, 4]) (by decide)
    (by norm_num)
  have e : (Fin.snoc (Fin.snoc ![0, 1, 2] 1 : Fin 4 → Fin 3) 2 : Fin 5 → Fin 3) ∘ ![0, 3, 4] =
      ![0, 1, 2] := funext fun i => by fin_cases i <;> rfl
  rw [e] at hy'
  obtain ⟨z, hz, hz'⟩ := ((hy.eventually_isHatGuarded_snoc hk hd hχ 0 (F₀ 0)).and
    (eventually_isHatFamily hk hd h hy' (F₀ 0))).exists
  have e₁ : ∀ {c c' : Fin 6 → CircleFamily E} {σ σ' : Fin 6 → Fin 3},
      IsHatGuarded d m P Q χ c σ → (∀ i, c i = c' i) → (∀ i, σ i = σ' i) →
        IsHatGuarded d m P Q χ c' σ' := by
    intro c c' σ σ' H hcc hσ
    obtain rfl : c = c' := funext hcc
    obtain rfl : σ = σ' := funext hσ
    exact H
  have e₂ : ∀ {c c' : Fin 3 → CircleFamily E}, IsHatFamily d m P Q c ![0, 1, 2] →
      (∀ i, c i = c' i) → IsHatFamily d m P Q c' ![0, 1, 2] := by
    intro c c' H hcc
    obtain rfl : c = c' := funext hcc
    exact H
  exact ⟨z, x, y, e₁ hz (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl),
    e₂ hz' (fun i => by fin_cases i <;> rfl)⟩

end GuardedFamilies

variable {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k}
  {F : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {κ : H1 E.Surface} (hk : E.k = 1)
  (hd : F.IsReadOn (E.w m) d) {T : SurfaceTheory .hat C} (hT : T.HasPureExchanges)
  (h : IsFreeExchange P Q) (hP : χ ∈ pairPairings d P) (hQ : χ ∈ pairPairings d Q)

include hP hQ in
/-- **The morphism of a free exchange** at a guarded triple of families of circles, in a theory in
which guarded families have morphisms. -/
theorem pureTurn_eq_turnHom_of_isHatGuarded
    (hG : ∀ {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}, IsHatGuarded d m P Q χ c σ →
      (T.on E m κ).Exchanged (pairTuples d m P) (pairTuples d m Q) c σ)
    {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {Z : MarkedSurface E.Surface} (hc : IsHatGuarded d m P Q χ ![a, b, b'] ![0, 1, 2])
    (r : CirclePath (pairTuples d m P) ha hb hx Z) (q : CirclePath (pairTuples d m Q) ha hb' hx' Z)
    {h₁ h₂ h₃ h₁' h₂' h₃'} :
    pureTurn hk hd hT h.isPureExchange κ ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩
        ⟨a, b', ha, hb', hx', h₁', h₂', h₃', Z, q⟩ = (T.on E m κ).turnHom (hG hc) r q := by
  obtain ⟨z, x, y, h6, hs⟩ := hc.exists_isHatFamily hk hd h.toIsUpperExchange
    hP.choose_spec.2.apply_realClass
  exact (isExchangeClass_pure hk hd hT h.isPureExchange κ).exchangeHom_eq_turnHom_of_comp
    (R' := IsHatGuarded d m P Q χ) (fun hc he hn => hc.comp he hn)
    (fun hc => ⟨hG hc, hc.isPairSetting h.toIsUpperExchange hP hQ⟩) h6 hs _ r q

end RefinedNotions
