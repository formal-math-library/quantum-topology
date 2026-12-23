/-
The state sum of the arrow bracket on signed Gauss codes, and the local change of its states.
-/
import Canon.Lemmas.Virtual.Arrow.Glue
import Canon.Lemmas.Virtual.Arrow.StraightNodes

/-!
# The state sum of the arrow bracket on signed Gauss codes

A state of a signed Gauss code gives each crossing `1`, the smoothing along the directions, or
`-1`, the smoothing against them, which carries two cusps.  The loops run along the arcs between
consecutive passages and along the splices of the state.  The state sum substitutes a unit `u` for
`A` and values `f` for the loops by the absolute sum of their cusps, `f 0` for the components
without crossings.  It is split here over the states of a few crossings and those of the others.

## Main results

* `Virtual.Arrow.codeSum`: the state sum.
* `Virtual.Arrow.codeSum_eq_of_embeds`: a renaming of the crossings keeps it.
* `Virtual.Arrow.codeSum_eq_sum_glue`: the sum split along a decomposition of the crossings.
* `Virtual.Arrow.localSum_contract`: the states of a few crossings summed after the contraction of
  the arcs between their passages.
-/

open Equiv Finset Reidemeister

namespace Virtual.Arrow

/-- The side of a passage for the side of an arrow end: a tail is an upper passage. -/
def codeSides {A C : Type*} (j : A ↪ C) : (A × Bool) × Bool ↪ (C × Bool) × Bool :=
  (j.prodMap ⟨Bool.not, fun a b h => by simpa using h⟩).prodMap (Function.Embedding.refl Bool)

/-- The side of an arrow end goes to that of the opposite passage. -/
theorem codeSides_apply {A C : Type*} (j : A ↪ C) (z : (A × Bool) × Bool) :
    codeSides j z = ((j z.1.1, !z.1.2), z.2) := rfl

/-- A side outside the image is at a crossing outside the image. -/
theorem notMem_range_codeSides {A C : Type*} {j : A ↪ C} {z : (C × Bool) × Bool}
    (hz : z ∉ Set.range (codeSides j)) : z.1.1 ∉ Set.range j := by
  rintro ⟨a, ha⟩
  exact hz ⟨((a, !z.1.2), z.2), by rw [codeSides_apply, ha, Bool.not_not]⟩

variable {C : Type*}

/-- The sign of a crossing of a code as a unit. -/
def codeSign (G : GaussCode C) (c : C) : ℤˣ := if G.sgn c then 1 else -1

/-- The splices of a state: to the other passage of the crossing, on the other side of it exactly
where the state respects the directions. -/
def codeSplice (t : C → ℤˣ) : Perm ((C × Bool) × Bool) where
  toFun z := ((z.1.1, !z.1.2), if t z.1.1 = 1 then !z.2 else z.2)
  invFun z := ((z.1.1, !z.1.2), if t z.1.1 = 1 then !z.2 else z.2)
  left_inv z := by
    obtain ⟨⟨c, b⟩, b'⟩ := z
    by_cases h : t c = 1 <;> simp [h]
  right_inv z := by
    obtain ⟨⟨c, b⟩, b'⟩ := z
    by_cases h : t c = 1 <;> simp [h]

/-- A splice leads to the other passage, on the side given by the state. -/
theorem codeSplice_apply (t : C → ℤˣ) (z : (C × Bool) × Bool) :
    codeSplice t z = ((z.1.1, !z.1.2), if t z.1.1 = 1 then !z.2 else z.2) := rfl

/-- Splicing is an involution. -/
theorem codeSplice_involutive (t : C → ℤˣ) : Function.Involutive (codeSplice t) :=
  (codeSplice t).left_inv

/-- A splice moves every side. -/
theorem codeSplice_ne (t : C → ℤˣ) (z : (C × Bool) × Bool) : codeSplice t z ≠ z := fun h => by
  have := congrArg (fun x => x.1.2) h
  simp [codeSplice_apply] at this

/-- The signed cusp met on leaving a splice from a side: none where the state respects the
directions, otherwise the sign of the crossing, negated once at a lower passage and once after a
passage. -/
def codeWeight (G : GaussCode C) (t : C → ℤˣ) (z : (C × Bool) × Bool) : ℤ :=
  if t z.1.1 = 1 then 0 else
    (codeSign G z.1.1 : ℤ) * (if z.1.2 then 1 else -1) * (if z.2 then -1 else 1)

/-- The cusps met from the two ends of a splice are opposite. -/
theorem codeWeight_codeSplice (G : GaussCode C) (t : C → ℤˣ) (z : (C × Bool) × Bool) :
    codeWeight G t (codeSplice t z) = -codeWeight G t z := by
  obtain ⟨⟨c, b⟩, b'⟩ := z
  by_cases h : t c = 1 <;> cases b <;> cases b' <;> simp [codeWeight, codeSplice_apply, h]

variable [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]

/-- The exponent of `A` of a state. -/
def codeExponent (G : GaussCode C) (t : C → ℤˣ) : ℤ := ∑ c, (t c : ℤ) * (codeSign G c : ℤ)

/-- The writhe of a code: the sum of its signs. -/
def codeWrithe (G : GaussCode C) : ℤ := ∑ c, (codeSign G c : ℤ)

/-- The product of `f` over the loops of a state, `f 0` for each component without crossings. -/
def codeValue (f : ℕ → R) (G : GaussCode C) (t : C → ℤˣ) : R :=
  f 0 ^ G.loops * loopProduct f (loopSums (passageArcs G.nxt) (codeSplice t) (codeWeight G t))

/-- The state sum with `u` substituted for `A` and `f` for the values of the loops. -/
def codeSum (u : Rˣ) (f : ℕ → R) (G : GaussCode C) : R :=
  ∑ t : C → ℤˣ, ((u ^ codeExponent G t : Rˣ) : R) * codeValue f G t

/-- A renaming of the crossings keeps the state sum and the writhe. -/
theorem codeSum_eq_of_embeds {C₀ : Type*} [Fintype C₀] [DecidableEq C₀] (u : Rˣ) (f : ℕ → R)
    {G₀ : GaussCode C₀} {G : GaussCode C} {φ : C₀ → C} (h : G₀.Embeds G φ)
    (hφ : Function.Surjective φ) :
    codeWrithe G = codeWrithe G₀ ∧ codeSum u f G = codeSum u f G₀ := by
  let σ : C₀ ≃ C := Equiv.ofBijective φ ⟨h.1, hφ⟩
  have hσ : ∀ c, σ c = φ c := fun _ => rfl
  have hs : ∀ c, codeSign G (σ c) = codeSign G₀ c := fun c => by
    rw [codeSign, codeSign, hσ, h.2.2.1]
  refine ⟨(Fintype.sum_equiv σ _ _ fun c => by rw [hs]).symm, ?_⟩
  refine (Fintype.sum_equiv (σ.arrowCongr (Equiv.refl ℤˣ)) _ _ fun t => ?_).symm
  have hexp : codeExponent G (σ.arrowCongr (Equiv.refl ℤˣ) t) = codeExponent G₀ t :=
    (Fintype.sum_equiv σ _ _ fun c => by simp [hs]).symm
  rw [hexp, codeValue, codeValue, ← h.2.2.2,
    loopSums_of_equiv (Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool))
      (α' := passageArcs G₀.nxt) (δ' := codeSplice t) ?_ ?_]
  · congr 4
    funext z
    simp [codeWeight, hs]
  · rintro ⟨p, b⟩
    cases b
    · exact Prod.ext (h.nxt_symm p) rfl
    · exact Prod.ext (h.2.1 p) rfl
  · rintro ⟨⟨c, b⟩, b'⟩
    simp [codeSplice_apply]

/-! ### States split along a decomposition of the crossings -/

section Split

variable {A B : Type*} (G : GaussCode C) (E : A ⊕ B ≃ C)

/-- The state with the values `t` on one part of the crossings and `r` on the other. -/
def glueState (t : A → ℤˣ) (r : B → ℤˣ) : C → ℤˣ := Sum.elim t r ∘ E.symm

omit [Fintype C] [DecidableEq C] in
/-- A glued state has the first values on the first part. -/
theorem glueState_inl (t : A → ℤˣ) (r : B → ℤˣ) (a : A) :
    glueState E t r (E (Sum.inl a)) = t a := by simp [glueState]

omit [Fintype C] [DecidableEq C] in
/-- A glued state has the second values on the second part. -/
theorem glueState_inr (t : A → ℤˣ) (r : B → ℤˣ) (b : B) :
    glueState E t r (E (Sum.inr b)) = r b := by simp [glueState]

/-- The crossings of the first part. -/
def partEmbedding : A ↪ C := Function.Embedding.inl.trans E.toEmbedding

omit [Fintype C] [DecidableEq C] in
/-- A crossing outside the first part is in the second. -/
theorem exists_eq_inr_of_notMem {c : C} (hc : c ∉ Set.range (partEmbedding E)) :
    ∃ b, c = E (Sum.inr b) := by
  obtain ⟨x, rfl⟩ := E.surjective c
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ hc
  | inr b => exact ⟨b, rfl⟩

omit [Fintype C] [DecidableEq C] in
/-- The splices and the cusps of a glued state lift those of its first part. -/
theorem lifts_glueState {k : ℕ} (E : Fin k ⊕ B ≃ C) (t t₀ : Fin k → ℤˣ) (r : B → ℤˣ) :
    Lifts (codeSides (partEmbedding E)) (codeSplice (glueState E t₀ r))
      (codeWeight G (glueState E t₀ r))
      (localData (fun a => codeSign G (E (Sum.inl a))) t).1
      (localData (fun a => codeSign G (E (Sum.inl a))) t).2
      (codeSplice (glueState E t r)) (codeWeight G (glueState E t r)) where
  apply_local l := by
    simp [codeSides_apply, codeSplice_apply, localData, localSplice, partEmbedding, glueState_inl]
  weight_local l := by
    obtain ⟨⟨a, b⟩, b'⟩ := l
    cases b <;>
      simp [codeSides_apply, codeWeight, localData, localCusp, partEmbedding, glueState_inl]
  apply_outside z hz := by
    obtain ⟨b, hb⟩ := exists_eq_inr_of_notMem E (notMem_range_codeSides hz)
    simp [codeSplice_apply, hb, glueState_inr]
  weight_outside z hz := by
    obtain ⟨b, hb⟩ := exists_eq_inr_of_notMem E (notMem_range_codeSides hz)
    simp [codeWeight, hb, glueState_inr]

variable [Fintype A] [Fintype B]

omit [DecidableEq C] in
/-- The exponent of a glued state is the sum over the two parts. -/
theorem codeExponent_glueState (t : A → ℤˣ) (r : B → ℤˣ) :
    codeExponent G (glueState E t r) =
      (∑ a, (t a : ℤ) * (codeSign G (E (Sum.inl a)) : ℤ)) +
        ∑ b, (r b : ℤ) * (codeSign G (E (Sum.inr b)) : ℤ) := by
  rw [codeExponent, ← E.sum_comp, Fintype.sum_sum_type]
  simp only [glueState_inl, glueState_inr]

omit [DecidableEq C] in
/-- A sum over all states as a sum over the states of the two parts. -/
theorem sum_glueState [DecidableEq A] [DecidableEq B] [DecidableEq C] {M : Type*} [AddCommMonoid M]
    (F : (C → ℤˣ) → M) : ∑ s, F s = ∑ r, ∑ t, F (glueState E t r) :=
  ((Fintype.sum_equiv
    ((Equiv.sumArrowEquivProdArrow _ _ ℤˣ).symm.trans (E.arrowCongr (Equiv.refl ℤˣ)))
    (fun p => F (glueState E p.1 p.2)) F fun _ => rfl).symm.trans
    (Fintype.sum_prod_type _)).trans Finset.sum_comm

/-- The state sum split along a decomposition of the crossings. -/
theorem codeSum_eq_sum_glue [DecidableEq A] [DecidableEq B] (u : Rˣ) (f : ℕ → R) :
    codeSum u f G = ∑ r : B → ℤˣ,
      ((u ^ ∑ b, (r b : ℤ) * (codeSign G (E (Sum.inr b)) : ℤ) : Rˣ) : R) *
      (f 0 ^ G.loops * ∑ t : A → ℤˣ,
        ((u ^ ∑ a, (t a : ℤ) * (codeSign G (E (Sum.inl a)) : ℤ) : Rˣ) : R) *
          loopProduct f (loopSums (passageArcs G.nxt) (codeSplice (glueState E t r))
            (codeWeight G (glueState E t r)))) := by
  rw [codeSum, sum_glueState E]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [codeExponent_glueState, zpow_add, Units.val_mul, codeValue]
  ring

end Split

/-- The value of lifted data, a function of the local data only. -/
noncomputable def liftValue {L H : Type*} [Fintype H] [DecidableEq H] (f : ℕ → R) (α : Perm H)
    (e : L ↪ H) (δ₀ : H → H) (w₀ : H → ℤ) (K : (L → L) × (L → ℤ)) : R :=
  open Classical in
  if h : ∃ p : Perm H × (H → ℤ), Lifts e δ₀ w₀ K.1 K.2 p.1 p.2 then
    loopProduct f (loopSums α h.choose.1 h.choose.2) else 0

/-- The value of lifted data is that of any lift. -/
theorem liftValue_eq {L H : Type*} [Fintype H] [DecidableEq H] (f : ℕ → R) {α : Perm H}
    {e : L ↪ H} {δ₀ : H → H} {w₀ : H → ℤ} {K : (L → L) × (L → ℤ)} {δ : Perm H} {w : H → ℤ}
    (h : Lifts e δ₀ w₀ K.1 K.2 δ w) :
    liftValue f α e δ₀ w₀ K = loopProduct f (loopSums α δ w) := by
  have hex : ∃ p : Perm H × (H → ℤ), Lifts e δ₀ w₀ K.1 K.2 p.1 p.2 := ⟨(δ, w), h⟩
  obtain ⟨h1, h2⟩ := hex.choose_spec.unique h
  rw [liftValue, dif_pos hex, h1, h2]

/-- One lifted state, after the contraction of arcs between local sides. -/
theorem loopProduct_contractAll {L H : Type*} [DecidableEq L] [Fintype H] [DecidableEq H]
    (f : ℕ → R) {α : Perm H} (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z) {e : L ↪ H}
    {δ₀ : H → H} {w₀ : H → ℤ} {K : (L → L) × (L → ℤ)} {δ : Perm H} {w : H → ℤ}
    (h : Lifts e δ₀ w₀ K.1 K.2 δ w) (hδ : Function.Involutive δ) (hδ' : ∀ z, δ z ≠ z)
    (hw : ∀ z, w (δ z) = -w z) (ps : List (L × L)) (hps : ∀ p ∈ ps, α (e p.1) = e p.2)
    (hflat : ClosedFlat K ps) :
    f 0 ^ ps.length * loopProduct f (loopSums α δ w) =
      f 0 ^ closedCount K ps * liftValue f α e δ₀ w₀ (contractAll K ps) := by
  obtain ⟨δ', w', hL, heq⟩ :=
    Lifts.loopProduct_contractions f hα hα' ps hps K δ w h hδ hδ' hw hflat
  rw [heq, liftValue_eq f hL]

/-- The states of finitely many arrows summed after the contraction of the arcs between their
ends. -/
theorem localSum_contract {L H T : Type*} [DecidableEq L] [Fintype H] [DecidableEq H] [Fintype T]
    (u : Rˣ) (f : ℕ → R) (hf : f 0 = loopValue u) {α : Perm H} (hα : Function.Involutive α)
    (hα' : ∀ z, α z ≠ z) {e : L ↪ H} {δ₀ : H → H} {w₀ : H → ℤ} (p : T → ℤ)
    (K : T → (L → L) × (L → ℤ)) (δ : T → Perm H) (w : T → H → ℤ)
    (h : ∀ t, Lifts e δ₀ w₀ (K t).1 (K t).2 (δ t) (w t)) (hδ : ∀ t, Function.Involutive (δ t))
    (hδ' : ∀ t z, δ t z ≠ z) (hw : ∀ t z, w t (δ t z) = -w t z) (ps : List (L × L))
    (hps : ∀ q ∈ ps, α (e q.1) = e q.2) (hflat : ∀ t, ClosedFlat (K t) ps) :
    f 0 ^ ps.length * ∑ t, ((u ^ p t : Rˣ) : R) * loopProduct f (loopSums α (δ t) (w t)) =
      ∑ t, ((u ^ p t : Rˣ) : R) * loopValue u ^ closedCount (K t) ps *
        liftValue f α e δ₀ w₀ (contractAll (K t) ps) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hf, mul_left_comm, loopProduct_contractAll f hα hα' (h t) (hδ t) (hδ' t) (hw t) ps hps
    (hflat t), mul_assoc]

omit [Fintype C] [DecidableEq C] in
/-- The arc between consecutive passages, seen from the local sides of a move. -/
theorem passageArcs_codeSides {k : ℕ} {σ : Perm (C × Bool)} (j : Fin k ↪ C) {o : ℤˣ}
    {x y : Fin k × Bool}
    (h : if o = 1 then σ (j x.1, !x.2) = (j y.1, !y.2) else σ (j y.1, !y.2) = (j x.1, !x.2)) :
    passageArcs σ (codeSides j (if o = 1 then ((x, true), (y, false)) else
        ((y, true), (x, false))).1) =
      codeSides j (if o = 1 then ((x, true), (y, false)) else ((y, true), (x, false))).2 := by
  by_cases ho : o = 1
  · rw [if_pos ho] at h ⊢
    exact Prod.ext h rfl
  · rw [if_neg ho] at h ⊢
    exact Prod.ext h rfl

end Virtual.Arrow
