/-
Families of circles with exchanges of the upper ones, over all marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FaceHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RestrictedHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ChangedHoms

/-!
# Families with exchanges of the upper circles

Some families of circles are lower ones, and others are upper circles of two handlebodies.  They are
*turned* when over every marked surface they are a signed exchange in which hat tops make unique
morphisms.  It is enough to find these morphisms for three families of different handlebodies.

## Main definitions

* `RefinedNotions.SignedNaturality.AreTurned`: turned families.

## Main results

* `RefinedNotions.SignedNaturality.HasChangedHoms.of_face`: the morphisms of some of the families.
* `RefinedNotions.SignedNaturality.AreTurned.of_triples`: three families.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A signed exchange depends on the sets of generators of a lower and an upper family only. -/
theorem IsSignedExchange.congr {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T T' T'' : Set (Fin N)}
    {S S' : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSignedExchange D m T T' T'' S)
    (h : ∀ a ∈ T, ∀ b ∈ T' ∪ T'', S a b = S' a b) : IsSignedExchange D m T T' T'' S' where
  fst := H.fst.congr fun a ha b hb => h a ha b (.inl hb)
  snd := H.snd.congr fun a ha b hb => h a ha b (.inr hb)
  turn := H.turn
  hasOneTorsionClass := H.hasOneTorsionClass
  corner i hi j hj l hl := h i hi j (.inl hj) ▸ h i hi l (.inr hl) ▸ H.corner i hi j hj l hl
  first i hi j hj j' hj' l hl hjj' := h i hi j (.inl hj) ▸ h i hi j' (.inl hj') ▸
    h i hi l (.inr hl) ▸ H.first i hi j hj j' hj' l hl hjj'
  second i hi j hj l hl l' hl' hll' := h i hi j (.inl hj) ▸ h i hi l (.inr hl) ▸
    h i hi l' (.inr hl') ▸ H.second i hi j hj l hl l' hl' hll'
  lower i hi i' hi' j hj l hl hii' := h i hi j (.inl hj) ▸ h i' hi' j (.inl hj) ▸
    h i hi l (.inr hl) ▸ h i' hi' l (.inr hl) ▸ H.lower i hi i' hi' j hj l hl hii'

/-- Where there is a hat top there are torsion generators. -/
theorem SignRule.HasHatTop.nonempty {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d}
    {m : Fin D.k} {i j : Fin N} {P : D.PathOn} (h : σ.HasHatTop m i j P) :
    (torsionGenerators D m i j).Nonempty := by
  obtain ⟨θ, -, _, _, -, ht⟩ := h
  by_contra h0
  have : IsEmpty (torsionGenerators D m i j) := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 h0)
  exact one_ne_zero (ht.isFreeTop.eq_zero_of_smul_mem_range 1
    (Subsingleton.elim 0 ((1 : ℤ) • θ) ▸ zero_mem _))

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Some of the families** decide about the morphisms of hat tops. -/
theorem HasChangedHoms.of_face {n N : ℕ} {D : MultiDiagram N} {χ : ClassCharacter D.Surface D.d}
    {m : Fin D.k} {e : Fin n → Fin N} {he : Function.Injective e} {hn : 2 ≤ n} {a b c : Fin n}
    {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c} {S₁ : Set (D.Generator (e a) (e b))}
    {S₃ : Set (D.Generator (e a) (e c))}
    (H : HasChangedHoms (D := D.face e he hn) χ m hab hbc hac S₁ S₃)
    (hc : IsUpperCorner D m S₁ S₃) :
    HasChangedHoms χ m (he.ne hab) (he.ne hbc) (he.ne hac) S₁ S₃ where
  corner := hc
  hasHatTop Δ _ hQ := (H.hasHatTop (Δ.face e he hn) ((isRegularPath_face he hn hbc).2 hQ)).imp
    fun _ => (SignRule.isHatTop_face_iff he hn).1
  eq Δ _ _ hP hR φ φ' hφ hφ' := H.eq (Δ.face e he hn) ((isRegularPath_face he hn hab).2 hP)
    ((isRegularPath_face he hn hac).2 hR) φ φ'
      ((SignRule.isUpperHom_face_iff he hn (hab := hab)).2 hφ)
      ((SignRule.isUpperHom_face_iff he hn (hab := hab)).2 hφ')
  change_comp {Δ} _ _ _ hP hP' hR _ _ _ hψ hφ hφ' := H.change_comp (Δ := Δ.face e he hn)
    ((isRegularPath_face he hn hab).2 hP) ((isRegularPath_face he hn hab).2 hP')
      ((isRegularPath_face he hn hac).2 hR) (hψ.face he hn)
      ((SignRule.isUpperHom_face_iff he hn (hab := hab)).2 hφ)
      ((SignRule.isUpperHom_face_iff he hn (hab := hab)).2 hφ')

variable {E : PointedDiagram}

/-- The families `c` with `σ a = 0` are lower circles, those with `σ a = 1` and with `σ a = 2` are
upper circles of two handlebodies, and `S` and `S'` are their generators.  Over every marked surface
they are a signed exchange, in which hat tops make unique morphisms. -/
structure AreTurned (W : C(E.Surface, Circle)) (m : Fin E.k) (S S' : TupleSystem E) {N : ℕ}
    (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop where
  /-- The families are in general position. -/
  areFamilies : AreFamilies E c
  /-- The signed exchange. -/
  isSignedExchange (X : MarkedSurface E.Surface) : IsSignedExchange
    (markedMulti areFamilies.multi X) m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) fun a b =>
      markedPoint areFamilies.multi X a b '' areFamilies.gens (![S, S, S'] (σ b)) a b
  /-- The morphisms of hat tops. -/
  hasChangedHoms {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} : σ i = 0 → σ j = 1 →
    σ l = 2 → ∀ X : MarkedSurface E.Surface, HasChangedHoms (D := markedMulti areFamilies.multi X)
      (sideTwist (M := areFamilies.multi) W {i} X) m hij hjl hil
      (markedPoint areFamilies.multi X i j '' areFamilies.gens S i j)
      (markedPoint areFamilies.multi X i l '' areFamilies.gens S' i l)

variable {W : C(E.Surface, Circle)} {m : Fin E.k} {S S' : TupleSystem E} {N : ℕ}
  {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}

/-- The corners of turned families. -/
theorem AreTurned.isUpperCorner (h : AreTurned W m S S' c σ) {i j l : Fin N} (hi : σ i = 0)
    (hj : σ j = 1) (hl : σ l = 2) :
    IsUpperCorner h.areFamilies.multi m (h.areFamilies.gens S i j) (h.areFamilies.gens S' i l) := by
  have e (a b : Fin N) (V : Set (h.areFamilies.multi.Generator a b)) :
      markedPoint h.areFamilies.multi (.refl _) a b '' V = V :=
    (image_congr fun x _ => Subtype.ext (SymmetricProductSpace.map_id' _)).trans (image_id V)
  have hc := (h.isSignedExchange (.refl _)).corner i hi j hj l hl
  rw [hj, hl, e i j, e i l] at hc
  exact hc

/-- **Signed exchanges are turned** when three families of different handlebodies have unique
morphisms. -/
theorem AreTurned.of_triples {hf : AreFamilies E c} (H : ∀ X : MarkedSurface E.Surface,
      IsSignedExchange (markedMulti hf.multi X) m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) fun a b =>
        markedPoint hf.multi X a b '' hf.gens (![S, S, S'] (σ b)) a b)
    (h : ∀ (e : Fin 3 → Fin N) (he : AreFamilies E (c ∘ e)), Function.Injective e → σ ∘ e = id →
      ∀ X : MarkedSurface E.Surface, HasChangedHoms (D := markedMulti he.multi X)
        (sideTwist (M := he.multi) W {0} X) m (i := 0) (j := 1) (l := 2) (by decide) (by decide)
          (by decide) (markedPoint he.multi X 0 1 '' he.gens S 0 1)
          (markedPoint he.multi X 0 2 '' he.gens S' 0 2)) : AreTurned W m S S' c σ := by
  refine ⟨hf, H, fun {i j l hij hjl hil} hi hj hl X => ?_⟩
  have he := injective_vec₃ hij hjl hil
  have hc := (H X).corner i hi j hj l hl
  rw [hj, hl] at hc
  have h' := h _ (hf.comp he (by norm_num)) he (funext fun a => by fin_cases a <;> assumption) X
  rw [sideTwist, image_singleton] at h' ⊢
  exact HasChangedHoms.of_face (D := markedMulti hf.multi X) (he := he) (hn := by norm_num)
    (a := 0) (b := 1) (c := 2) (hab := by decide) (hbc := by decide) (hac := by decide) h' hc

end RefinedNotions.SignedNaturality
