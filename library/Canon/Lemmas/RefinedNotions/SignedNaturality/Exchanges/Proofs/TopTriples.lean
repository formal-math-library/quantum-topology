/-
Three families of circles with a product of two integral tops that is a top.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ChangedHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.HandleProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TopCycles
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ComposedExchanges

/-!
# Triples of integral tops

For the exchange of some circles in one more handle, before or after that of the dual circle, there
are three families of circles for which the product of the integral tops is a top, over some marked
surface.  Then over this surface products of hat tops are hat tops for all regular paths, up to
boundaries.

## Main definitions

* `RefinedNotions.SignedNaturality.IsIntegralTriple`: the families.

## Main results

* `RefinedNotions.SignedNaturality.exists_isIntegralTriple_of_hasTriple`: there are such families.
* `RefinedNotions.SignedNaturality.SignRule.HasTopProduct.hasTopCycles`,
  `RefinedNotions.SignedNaturality.IsIntegralTriple.hasTopCycles`: all products.
-/

open Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Face

variable {n N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n) {a b c : Fin n}

/-- Products of hat tops of some of the families. -/
theorem SignRule.HasTopProduct.face (h : σ.HasTopProduct m (e a) (e b) (e c)) :
    SignRule.HasTopProduct (D := D.face e he hn) σ m a b c := by
  obtain ⟨hab, hbc, hac, Δ, J, K, hP, hQ, hR, hK, s, t, hs, ht, hst⟩ := h
  exact ⟨ne_of_apply_ne e hab, ne_of_apply_ne e hbc, ne_of_apply_ne e hac, Δ.face e he hn,
    fun x y => J (e x) (e y), K, (isRegularPath_face he hn _).2 hP,
    (isRegularPath_face he hn _).2 hQ, (isRegularPath_face he hn _).2 hR, hK, s, t,
    (SignRule.isHatTop_face_iff he hn).2 hs, (SignRule.isHatTop_face_iff he hn).2 ht,
    (SignRule.isHatTop_face_iff he hn).2 hst⟩

/-- **Some of the families** decide about products of hat tops up to boundaries. -/
theorem SignRule.HasTopCycles.of_face {Δ : MultiAnalyticData D}
    (h : SignRule.HasTopCycles (D := D.face e he hn) σ (Δ.face e he hn) m a b c) :
    σ.HasTopCycles Δ m (e a) (e b) (e c) := by
  intro J K hab hbc hac hP hQ hR hK t u ht hu
  obtain ⟨h₀, θ, hθ, h⟩ := h (J := fun x y => J (e x) (e y)) (hij := ne_of_apply_ne e hab)
    (hjl := ne_of_apply_ne e hbc) (hil := ne_of_apply_ne e hac)
    ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hQ)
    ((isRegularPath_face he hn _).2 hR) hK ((SignRule.isHatTop_face_iff he hn).2 ht)
    ((SignRule.isHatTop_face_iff he hn).2 hu)
  exact ⟨h₀, θ, (SignRule.isHatTop_face_iff he hn).1 hθ, h⟩

end Face

/-- **All products**: on an admissible diagram of three families of circles, when the product of two
hat tops is a hat top, then all such products are, up to boundaries. -/
theorem SignRule.HasTopProduct.hasTopCycles {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1)
    (hD : D.IsAdmissible) (span : familySpan D 1 ≤ familySpan D 0 ⊔ familySpan D 2)
    (pure : IsPureIn (familySpan D 1 ⊔ familySpan D 2))
    (h : (absoluteRule _ _).HasTopProduct m 0 1 2) (Δ : MultiAnalyticData D) :
    (absoluteRule _ _).HasTopCycles Δ m 0 1 2 := by
  have hS := fun {i j : Fin 3} (hij : i ≠ j) =>
    isDiscSetting_hat hD (isClassClosed_torsionGenerators (D := D) m hij)
  obtain ⟨h01, h12, h02, Δ₀, J, K, hP, hQ, hR, hK, s, t, hs, ht, hst⟩ := h
  have H : IsPureSetting D m id := by
    refine ⟨hk, hD, ?_, ?_, ?_⟩
    · rintro _ _ rfl
      exact .refl
    · rintro _ _ _ rfl rfl rfl L _ _ _
      exact span L.2
    · rintro _ _ rfl rfl
      exact pure
  have e : (absoluteRule D.Surface D.d).twist (classTwist 1 ∅) = absoluteRule _ _ :=
    SignRule.twist_classTwist_empty _ _
  have key := hasChangedHoms_of_hasTranslate (W := 1) (A := ∅) (fun _ _ h => h)
    ((H.isSignedExchange (S := torsionGenerators D m) (fun _ _ _ _ => labelGenerators_zero.symm)
      fun _ _ _ _ => labelGenerators_zero.symm).corner 0 rfl 1 rfl 2 rfl)
    (fun Δ => by simpa only [labelGenerators_zero] using H.hasTranslate 0 0 Δ) (h01 := h01)
    (h12 := h12) (h02 := h02) fun _ _ hQ' => .of_isRegularPath hk (hS h12) hQ hQ' (by
      rw [e]
      exact ⟨t, ht⟩)
  have h := key.hasTopCycles (Δ' := Δ) hk (hS h01) (hS h02) hP hQ hR hK (t := s) (u := t)
  rw [e] at h
  exact @h hs ht hst.isTopCycle

variable {E : PointedDiagram} {m : Fin E.k}

/-- The three families of circles are admissible, and over the marked surface `Z` the product of two
of their integral tops is the third one. -/
def IsIntegralTriple (m : Fin E.k) (c : Fin 3 → CircleFamily E) (Z : MarkedSurface E.Surface) :
    Prop :=
  ∃ h : AreFamilies E c, h.multi.IsAdmissible ∧
    (absoluteRule _ _).HasTopProduct (D := markedMulti h.multi Z) m 0 1 2

/-- **Triples of handlebodies** with products of hat tops, in the order of the handlebodies. -/
theorem exists_isIntegralTriple_of_hasTriple {F : BasedSurface}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {X Y Z : Body F}
    (h : HasTriple (fun D m i j l => (absoluteRule D.Surface D.d).HasTopProduct m i j l) E m d X Y
      Z) : ∃ (c : Fin 3 → CircleFamily E) (h : AreFamilies E c), h.multi.IsAdmissible ∧
        X.IsReadBy d (c 0) ∧ Y.IsReadBy d (c 1) ∧ Z.IsReadBy d (c 2) ∧
          ∃ S, IsIntegralTriple m c S := by
  obtain ⟨c, h, i, j, l, hij, hjl, hil, hA, hX, hY, hZ, S, ht⟩ := h
  have he := injective_vec₃ hij hjl hil
  have hn : 2 ≤ 3 := by norm_num
  have hA' := isAdmissible_face hA he hn
  exact ⟨c ∘ ![i, j, l], h.comp he hn, hA', hX, hY, hZ, S, h.comp he hn, hA',
    SignRule.HasTopProduct.face (D := markedMulti h.multi S) he hn (a := 0) (b := 1) (c := 2) ht⟩

/-- **All products** for three of some families. -/
theorem IsIntegralTriple.hasTopCycles {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    (hk : E.k = 1) {j l o : Fin N} (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o)
    {Z : MarkedSurface E.Surface} (h : IsIntegralTriple m ![c j, c l, c o] Z)
    (span : familySpan hc.multi l ≤ familySpan hc.multi j ⊔ familySpan hc.multi o)
    (pure : IsPureIn (familySpan hc.multi l ⊔ familySpan hc.multi o))
    (Δ : MultiAnalyticData (markedMulti hc.multi Z)) :
    SignRule.HasTopCycles (D := markedMulti hc.multi Z) (absoluteRule _ _) Δ m j l o := by
  have he := injective_vec₃ hjl hlo hjo
  have hn : 2 ≤ 3 := by norm_num
  have e : ![c j, c l, c o] = c ∘ ![j, l, o] := funext fun a => by fin_cases a <;> rfl
  rw [e] at h
  obtain ⟨h, hadm, ht⟩ := h
  have span' : familySpan (markedMulti h.multi Z) 1 ≤
      familySpan (markedMulti h.multi Z) 0 ⊔ familySpan (markedMulti h.multi Z) 2 := by
    rw [familySpan_marked, familySpan_marked, familySpan_marked, ← Submodule.map_sup]
    exact Submodule.map_mono span
  have pure' : IsPureIn
      (familySpan (markedMulti h.multi Z) 1 ⊔ familySpan (markedMulti h.multi Z) 2) := by
    rw [familySpan_marked, familySpan_marked, ← Submodule.map_sup]
    exact pure.map _
  intro J K _ _ _ hP hQ hR hK t u ht' hu
  exact SignRule.HasTopCycles.of_face (D := markedMulti hc.multi Z) he hn (a := 0) (b := 1) (c := 2)
    (ht.hasTopCycles hk (isAdmissible_marked hadm Z) span' pure' (Δ.face _ he hn)) hP hQ hR hK
      ht' hu

end RefinedNotions.SignedNaturality
