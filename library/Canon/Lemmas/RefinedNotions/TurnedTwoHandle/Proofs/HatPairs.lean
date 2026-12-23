/-
The triangle maps in the hat flavour between pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatExchanges
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatPersistence
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.UpperExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs

/-!
# Exchanges of the second handlebody in the hat flavour

Two pairs of handlebodies have the same first handlebody, and some circles of the second one are
exchanged for dual ones.  On the surface of a diagram the families of circles of the three
handlebodies whose multi-diagram is admissible, and in which the circles of each pair have guarded
periodic domains, make a class of exchanges in the hat flavour.  So their triangle maps are one
morphism between the complexes of the two pairs, and it commutes with diffeomorphisms of the based
surface.

## Main definitions

* `RefinedNotions.IsHatFamily`: circles of the three handlebodies.
* `RefinedNotions.hatHom`: the morphism.

## Main results

* `RefinedNotions.isExchangeClass_isHatFamily`: the circles are a class of exchanges.
* `RefinedNotions.vertexIso_comp_hatHom`, `RefinedNotions.hatHom_comp_vertexIso`: it is a map of
  transitive systems.
* `RefinedNotions.hatHom_comp_pairMap`: the morphisms are natural.
-/

open CategoryTheory Set Function Filter Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} {N n : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}

/-- **Admissible families** are guarded for every pairing, in flavours without negative levels. -/
theorem areGuarded_of_isAdmissible {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {f : Flavour}
    (hf : (-1 : ℤ) ∉ f.levels) (hk : E.k = 1) (hc : AreFamilies E c) (hadm : hc.multi.IsAdmissible)
    (T T' : Set (Fin N)) : AreGuarded χ m f c T T' := by
  obtain ⟨F, hF, hg⟩ := hc.areGuarded_zero (m := m) (f := f) hk hadm T T'
  refine ⟨F, hF, fun q hq hU k _ hP hle => hg q hq hU k ?_ hP hle⟩
  simp [sidePairing, hP.resolve_left hf]

variable (d m P Q) in
/-- The families `c` are those of an admissible multi-diagram.  Those with `σ a = 0` are circles of
the common first handlebody of two pairs, the others circles of the second ones, and the circles of
each pair have guarded periodic domains. -/
structure IsHatFamily (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop where
  /-- The multi-diagram is admissible. -/
  admissible : IsAdmissibleFamily m (exchangeSides d m P Q) c σ
  /-- The circles of the first pair. -/
  fst : IsPairSetting d m P .minus c (σ ⁻¹' {0}) (σ ⁻¹' {1})
  /-- The circles of the second pair. -/
  snd : IsPairSetting d m Q .minus c (σ ⁻¹' {0}) (σ ⁻¹' {2})

section Class

variable (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- Some of the families. -/
theorem IsHatFamily.comp (h : IsHatFamily d m P Q c σ) {e : Fin n → Fin N} (he : e.Injective)
    (hn : 2 ≤ n) : IsHatFamily d m P Q (c ∘ e) (σ ∘ e) where
  admissible := h.admissible.comp hk he hn
  fst := (isSidedClass_isPairSetting hk hd).comp h.fst he hn (fun _ ha => ha) fun _ ha => ha
  snd := (isSidedClass_isPairSetting hk hd).comp h.snd he hn (fun _ ha => ha) fun _ ha => ha

omit hd in
/-- Circles of two handlebodies in an admissible family are a setting of their pair. -/
theorem isPairSetting_hat {ι : Type*} {β : ι → CircleFamily E} {σ : Fin N → ι}
    (hc : IsAdmissibleFamily m β c σ) {i j : ι} (hij : i ≠ j) (hi : bodyCircles d m P.lower = β i)
    (hj : bodyCircles d m P.upper = β j) : IsPairSetting d m P .hat c (σ ⁻¹' {i}) (σ ⁻¹' {j}) :=
  let ⟨χ, hχ⟩ := nonempty_pairPairings (d := d) P hk
  have hr : ∀ {i a}, a ∈ σ ⁻¹' {i} → AreEquivalentFamilies (E.w m) (β i) (c a) := fun {_ a} ha =>
    mem_singleton_iff.1 (mem_preimage.1 ha) ▸ hc.choose_spec.2 a
  ⟨χ, hχ, hc.choose, (disjoint_singleton.2 hij).preimage σ, fun _ ha => hi ▸ hr ha,
    fun _ ha => hj ▸ hr ha, areGuarded_of_isAdmissible (by simp [Flavour.hat]) hk hc.choose
      hc.choose_spec.1 _ _⟩

variable (h : IsUpperExchange P Q)
include h

/-- **Wound families join** such families, on any side. -/
theorem IsHatFamily.eventually_snoc (hc : IsHatFamily d m P Q c σ) (i : Fin 3)
    (F₀ : CutFamily E.Surface (Fin E.d)) :
    ∀ᶠ b in woundFamilies F₀ (E.w m) (exchangeSides d m P Q i), IsHatFamily d m P Q
      (Fin.snoc c b : Fin (N + 1) → CircleFamily E) (Fin.snoc σ i : Fin (N + 1) → Fin 3) := by
  have hβ := isSystem_exchangeSides P Q hk hd i
  obtain ⟨χ, hχ, h₁⟩ := hc.fst
  obtain ⟨χ', hχ', h₂⟩ := hc.snd
  let τ : Fin (N + 1) → Fin 3 := Fin.snoc σ i
  have hτ : ∀ j : Fin 3, j ≠ 0 → Disjoint (τ ⁻¹' {0}) (τ ⁻¹' {j}) := fun j hj =>
    (disjoint_singleton.2 hj.symm).preimage τ
  have hl : ∀ {j}, Fin.last N ∈ τ ⁻¹' {j} → i = j := fun hj => by simpa [τ] using hj
  filter_upwards [((isAdmissibleFamily_iff hk i).1 hc.admissible).eventually_snoc hk (by simp) hβ
      F₀,
    h₁.eventually_snoc hk hχ.choose_spec.2.apply_realClass hβ F₀ (hτ 1 (by decide)) (by simp [τ])
      (by simp [τ]) (fun hi => hl hi ▸ rfl) fun hi => hl hi ▸ rfl,
    h₂.eventually_snoc hk hχ'.choose_spec.2.apply_realClass hβ F₀ (hτ 2 (by decide)) (by simp [τ])
      (by simp [τ]) (fun hi => hl hi ▸ congrArg (bodyCircles d m) h.lower_eq.symm)
      fun hi => hl hi ▸ rfl] with b h₀ h₁ h₂
  exact ⟨(isAdmissibleFamily_iff hk i).2 h₀, ⟨χ, hχ, h₁⟩, ⟨χ', hχ', h₂⟩⟩

/-- **Wound circles of the first handlebody** make such a family with admissible upper ones. -/
theorem eventually_isHatFamily {c : Fin 3 → CircleFamily E}
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) c ![0, 1, 2])
    (F₀ : CutFamily E.Surface (Fin E.d)) :
    ∀ᶠ b in woundFamilies F₀ (E.w m) (exchangeSides d m P Q 0),
      IsHatFamily d m P Q ![b, c 1, c 2] ![0, 1, 2] := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings (d := d) P hk
  obtain ⟨χ', hχ'⟩ := nonempty_pairPairings (d := d) Q hk
  have hβ := isSystem_exchangeSides P Q hk hd 0
  have key : ∀ (χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ) (i : Fin 3), i ≠ 0 →
      (∀ g, χ (realClass g) = 0) → ∀ᶠ b in woundFamilies F₀ (E.w m) (exchangeSides d m P Q 0),
        IsGuardedSetting χ m (exchangeSides d m P Q 0) (exchangeSides d m P Q i) .minus
          (Fin.snoc c b : Fin 4 → CircleFamily E) {3} {i.castSucc} := fun χ i hi hχ =>
    IsGuardedSetting.eventually_snoc (T := ∅) (T' := {i}) hk hχ
      ⟨hc.choose, disjoint_bot_left, fun _ h => h.elim, by
        rintro a rfl
        have := hc.choose_spec.2 a
        fin_cases a <;> exact this, hc.choose.areGuarded hk hc.choose_spec.1 _⟩ hβ F₀
      (disjoint_singleton.2 i.castSucc_lt_last.ne') (fun a => iff_of_false a.castSucc_lt_last.ne id)
      (by simp) (fun _ => rfl) fun h => absurd h i.castSucc_lt_last.ne'
  filter_upwards [((isAdmissibleFamily_iff hk 0).1 hc).eventually_snoc hk (by simp) hβ F₀,
    key χ 1 (by decide) hχ.choose_spec.2.apply_realClass,
    key χ' 2 (by decide) hχ'.choose_spec.2.apply_realClass] with b h₀ h₁ h₂
  have he : (![3, 1, 2] : Fin 3 → Fin 4).Injective := by decide
  have hn : 2 ≤ 3 := by norm_num
  have hσ : (Fin.snoc ![0, 1, 2] 0 : Fin 4 → Fin 3) ∘ ![3, 1, 2] = ![0, 1, 2] :=
    funext fun a => by fin_cases a <;> rfl
  have hb : (Fin.snoc c b : Fin 4 → CircleFamily E) ∘ ![3, 1, 2] = ![b, c 1, c 2] :=
    funext fun a => by fin_cases a <;> rfl
  refine hb ▸ ⟨hσ ▸ ((isAdmissibleFamily_iff hk 0).2 h₀).comp hk he hn,
    ⟨χ, hχ, h₁.comp he hn ?_ ?_⟩, ⟨χ', hχ', h.lower_eq ▸ h₂.comp he hn ?_ ?_⟩⟩
  all_goals
    intro a ha
    fin_cases a
    all_goals first | rfl | simp at ha

/-- **There are such families.** -/
theorem exists_isHatFamily : ∃ c : Fin 3 → CircleFamily E, IsHatFamily d m P Q c ![0, 1, 2] := by
  obtain ⟨c, hc⟩ := exists_isAdmissibleFamily hk (isSystem_exchangeSides P Q hk hd)
  have hβ := isSystem_exchangeSides P Q hk hd 0
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  have := neBot_woundFamilies hβ hF₀
  exact (eventually_isHatFamily hk hd h hc F₀).exists.imp' _ fun _ => id

/-- Admissible circles of the three handlebodies have exchanges. -/
theorem isHatExchange_of_isAdmissibleFamily
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) c σ) :
    IsHatExchange hc.choose.multi m .hat (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2})
      fun a b => {x | x.1 ∈ exchangeTuples d m P Q (σ b) (c a) (c b)} where
  levels := by simp [Flavour.hat]
  admissible := hc.choose_spec.1
  fst := ((isSidedClass_isPairSetting hk hd).isSided (isPairSetting_hat hk hc (i := 0) (j := 1)
    (by decide) rfl rfl)).choose_spec.congr fun a ha b hb => by
      rw [mem_preimage, mem_singleton_iff] at hb
      simp only [hb]
      rfl
  snd := ((isSidedClass_isPairSetting hk hd).isSided (isPairSetting_hat hk hc (i := 0) (j := 2)
    (by decide) (congrArg (bodyCircles d m) h.lower_eq) rfl)).choose_spec.congr fun a ha b hb => by
      rw [mem_preimage, mem_singleton_iff] at hb
      simp only [hb]
      rfl
  ne := by
    rintro b hb _ hb' rfl
    exact absurd (hb.symm.trans hb') (by decide)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Admissible circles of the three handlebodies** have exchanges. -/
theorem isExchanged_of_isAdmissibleFamily (hc : IsAdmissibleFamily m (exchangeSides d m P Q) c σ) :
    IsExchanged m .hat (pairTuples d m P) (pairTuples d m Q) c σ := by
  have H := isHatExchange_of_isAdmissibleFamily hk hd h hc
  have hj : ∀ {i a}, a ∈ σ ⁻¹' {i} → AreEquivalentFamilies (E.w m) (exchangeSides d m P Q i)
      (c a) := fun {_ a} ha => mem_singleton_iff.1 (mem_preimage.1 ha) ▸ hc.choose_spec.2 a
  have hc' := hc.choose.isDiagramFamily
  obtain ⟨_, _, _, hb⟩ := h.exists_system
  exact ⟨hc.choose, _, fun a b _ hb => by simp only [hb]; rfl, fun a b _ hb => by
    simp only [hb]; rfl, H.isExchangeRule (hb.haveTops hk H.admissible hd (fun a ha =>
      Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc' a) (hj ha)) fun a ha =>
        Body.isReadBy_of_bodyCircles hk hd Q.exists_upper (hc' a) (hj ha))⟩

/-- **The circles of the three handlebodies** are a class of exchanges. -/
theorem isExchangeClass_isHatFamily : IsExchangeClass m .hat (pairTuples d m P) (pairTuples d m Q)
    (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
    (bodyCircles d m Q.upper) (IsHatFamily d m P Q) where
  nonempty := exists_isHatFamily hk hd h
  isSided_fst := isSidedClass_isPairSetting hk hd
  isSided_snd := isSidedClass_isPairSetting hk hd
  references_fst := hasReferences_isPairSetting hk hd
  references_snd := h.lower_eq ▸ hasReferences_isPairSetting hk hd
  isExchanged hc := isExchanged_of_isAdmissibleFamily hk hd h hc.admissible
  transport_comp := fun hc _ _ _ _ _ _ _ _ _ _ _ _ r r' q q' => by
    have hX := isExchanged_of_isAdmissibleFamily hk hd h hc.admissible
    obtain ⟨hm, G, h₁, h₂, H⟩ := id hX
    have hc₀ := H.corner 0 rfl 1 rfl 2 rfl (by decide)
    have key : ∀ {S₁ S₃}, S₁ = G 0 1 → S₃ = G 0 2 → IsCornerRule (M := hm.multi) (by decide)
        (by decide) m (IsTurnRule (by decide) m .hat S₁ S₃) := by
      rintro _ _ rfl rfl
      exact isCornerRule_hat hc₀ hc.admissible.choose_spec.1 (by decide) (by decide)
    exact (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) hX).transport_comp
      (key (h₁ 0 1 rfl rfl) (h₂ 0 2 rfl rfl)) hc₀.hasMaps r r' q q'
  fst := fun hc => hc.fst
  snd := fun hc => hc.snd
  related := fun hc => hc.admissible.choose_spec.2
  comp := fun hc he hn => hc.comp hk hd he hn
  exists_common := fun hc hc' i => by
    have hβ := isSystem_exchangeSides P Q hk hd i
    obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
    have := neBot_woundFamilies hβ hF₀
    exact ((hc.eventually_snoc hk hd h i F₀).and (hc'.eventually_snoc hk hd h i F₀)).exists

/-- **The morphism of an exchange** of the second handlebody, in the hat flavour. -/
def hatHom (v : PairVertex d m .hat P) (w : PairVertex d m .hat Q) : v.complex ⟶ w.complex :=
  exchangeHom (isExchangeClass_isHatFamily hk hd h) v
    (w.rename (congrArg (bodyCircles d m) h.lower_eq))

/-- The morphism of an exchange commutes with the identifications of the complexes of the first
pair. -/
theorem vertexIso_comp_hatHom (v v' : PairVertex d m .hat P) (w : PairVertex d m .hat Q) :
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v').hom ≫
      hatHom hk hd h v' w = hatHom hk hd h v w :=
  vertexIso_comp_exchangeHom _ v v' _

/-- The morphism of an exchange commutes with the identifications of the complexes of the second
pair. -/
theorem hatHom_comp_vertexIso (v : PairVertex d m .hat P) (w w' : PairVertex d m .hat Q) :
    hatHom hk hd h v w ≫ (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) w w').hom = hatHom hk hd h v w' :=
  exchangeHom_rename_comp_vertexIso hk hd _ h.lower_eq v w w'

/-- **The morphisms of exchanges are natural.** -/
theorem hatHom_comp_pairMap {g : Diffeo F F} {P' Q' : BodyPair F} (h' : IsUpperExchange P' Q')
    (hP : BodyPair.move g P = P') (hQ : BodyPair.move g Q = Q') (v : PairVertex d m .hat P)
    (w : PairVertex d m .hat Q) (v' : PairVertex d m .hat P') (w' : PairVertex d m .hat Q') :
    hatHom hk hd h v w ≫ (pairMap hk hd hQ w w').hom =
      (pairMap hk hd hP v v').hom ≫ hatHom hk hd h' v' w' := by
  have hX := apply_readMotion hk hd g
  have c₁ := carries_pair hk hd hX hP
  have c₂ := carries_pair hk hd hX hQ
  refine exchangeHom_rename_comp_pairMap hk hd _ h.lower_eq (isExchangeClass_isHatFamily hk hd h')
    h'.lower_eq hP hQ (fun hg => ⟨(isAdmissibleFamily_iff hk 0).2
      (((isAdmissibleFamily_iff hk 0).1 hg.admissible).map _ fun i => ?_), c₁.setting hg.fst,
        c₂.setting hg.snd⟩) v w v' w'
  fin_cases i
  exacts [c₁.lower .refl, c₁.upper .refl, c₂.upper .refl]

end Class

end RefinedNotions

end
