import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.PartialProducts
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.DoubledClosure

/-!
# A band between a strand and the copy of a doubled one

A series glued into circles has, between two factors, a local one on a strand `i` and a strand `c`
of another circle, written with a zigzag on `i` and cut on its middle piece. Doubling the circle
of `c` and splicing the copy at the cut turns the local factor into one on the strands `i`, `X`
and `D`, the two halves of the zigzag now crossing over to `X`, and `ι_n` does not see it.

## Main definitions

* `Canon.FiniteType.Gluing.zigzagPieces`: a zigzag on one strand.
* `Canon.FiniteType.Gluing.bandPieces`: the upper half of a zigzag crossing over to another strand.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_band`.
-/

noncomputable section

namespace Canon.FiniteType

attribute [-simp] Fin.natAdd_eq_addNat

variable {m m' k l : ℕ}

/-- A map of strands, two further strands mapped to two further ones. -/
def addTwo (f : Fin m' → Fin m) : Fin (m' + 2) → Fin (m + 2) :=
  Fin.addCases (fun s => Fin.castAdd 2 (f s)) (Fin.natAdd m)

@[simp] theorem addTwo_castAdd (f : Fin m' → Fin m) (s : Fin m') :
    addTwo f (Fin.castAdd 2 s) = Fin.castAdd 2 (f s) := by
  simp [addTwo]

@[simp] theorem addTwo_natAdd (f : Fin m' → Fin m) (j : Fin 2) :
    addTwo f (Fin.natAdd m' j) = Fin.natAdd m j := by
  simp [addTwo]

theorem castAdd_ne_natAdd (s : Fin m) (j : Fin l) : Fin.castAdd l s ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

theorem natAdd_ne_castAdd (s : Fin m) (j : Fin l) : Fin.natAdd m j ≠ Fin.castAdd l s :=
  (castAdd_ne_natAdd s j).symm

/-- An injection of strands, two further strands going to two further ones. -/
def addTwoEmb (ι : Fin l ↪ Fin m) : Fin (l + 2) ↪ Fin (m + 2) where
  toFun := addTwo ι
  inj' a b h := by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp_all [addTwo, castAdd_ne_natAdd, natAdd_ne_castAdd]

@[simp] theorem addTwoEmb_apply (ι : Fin l ↪ Fin m) (s : Fin (l + 2)) :
    addTwoEmb ι s = addTwo ι s :=
  rfl

namespace Gluing

/-- The strand `i` consists of a piece going up, a piece going down and one going up again. -/
def zigzagPieces (i s : Fin m) : List (Fin (m + 2) × Bool) :=
  if s = i then [(Fin.castAdd 2 i, true), (Fin.natAdd m 0, false), (Fin.natAdd m 1, true)]
  else [(Fin.castAdd 2 s, true)]

/-- The upper half of a zigzag on `i` ends in the piece of the strand `x`, and `x` in the last
piece of the zigzag. -/
def bandPieces (i x s : Fin m) : List (Fin (m + 2) × Bool) :=
  (zigzagPieces i s).map (Prod.map (Equiv.swap (Fin.castAdd 2 x) (Fin.natAdd m 1)) id)

/-- A zigzag runs through every piece once. -/
theorem isGluing_zigzagPieces (i : Fin m) : IsGluing (zigzagPieces i) := fun t => by
  induction t using Fin.addCases with
  | left a =>
    rw [Finset.sum_eq_single a]
    · unfold zigzagPieces
      split_ifs with h <;>
        simp [h, natAdd_ne_castAdd]
    · intro s _ hs
      refine List.count_eq_zero.2 fun h => hs ?_
      unfold zigzagPieces at h
      split_ifs at h with h' <;> simp_all [natAdd_ne_castAdd, castAdd_ne_natAdd]
    · simp
  | right j =>
    rw [Finset.sum_eq_single i]
    · fin_cases j <;> simp [zigzagPieces, castAdd_ne_natAdd]
    · intro s _ hs
      refine List.count_eq_zero.2 ?_
      simp [zigzagPieces, hs, natAdd_ne_castAdd]
    · simp

/-- A band runs through every piece once. -/
theorem isGluing_bandPieces (i x : Fin m) : IsGluing (bandPieces i x) := fun t => by
  set e := Equiv.swap (Fin.castAdd 2 x) (Fin.natAdd m (1 : Fin 2))
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (isGluing_zigzagPieces i (e.symm t))
  rw [← List.count_map_of_injective ((zigzagPieces i s).map Prod.fst) e e.injective,
    Equiv.apply_symm_apply]
  simp [bandPieces, e, Function.comp_def]

/-- A zigzag among moved strands is a moved zigzag. -/
theorem comp_zigzagPieces_singlePieces (ι : Fin l ↪ Fin m) (j : Fin l) :
    comp (zigzagPieces (ι j)) (singlePieces (addTwoEmb ι)) =
      comp (singlePieces ι) (zigzagPieces j) := by
  have hl : ∀ t, singlePieces (addTwoEmb ι) (Fin.castAdd 2 (ι t)) = [(Fin.castAdd 2 t, true)] :=
    fun t => by simpa using singlePieces_apply (addTwoEmb ι) (Fin.castAdd 2 t)
  have hn : ∀ t, singlePieces (addTwoEmb ι) (Fin.natAdd m t) = [(Fin.natAdd l t, true)] :=
    fun t => by simpa using singlePieces_apply (addTwoEmb ι) (Fin.natAdd l t)
  funext c
  by_cases hc : ∃ t, ι t = c
  · obtain ⟨t, rfl⟩ := hc
    by_cases h : t = j
    · subst h
      simp [comp, zigzagPieces, singlePieces_apply, substPieces, hl, hn]
    · simp [comp, zigzagPieces, singlePieces_apply, substPieces, hl, h]
  · push Not at hc
    have : singlePieces (addTwoEmb ι) (Fin.castAdd 2 c) = [] := singlePieces_eq_nil _ fun t e => by
      induction t using Fin.addCases <;> simp_all [natAdd_ne_castAdd]
    simp [comp, zigzagPieces, singlePieces_eq_nil ι hc, (hc j).symm, substPieces, this]

/-- A band among moved strands is a moved band. -/
theorem comp_bandPieces_singlePieces (ι : Fin l ↪ Fin m) (i x : Fin l) :
    comp (bandPieces (ι i) (ι x)) (singlePieces (addTwoEmb ι)) =
      comp (singlePieces ι) (bandPieces i x) := by
  have hs : ∀ u, Equiv.swap (Fin.castAdd 2 (ι x)) (Fin.natAdd m 1) (addTwoEmb ι u) =
      addTwoEmb ι (Equiv.swap (Fin.castAdd 2 x) (Fin.natAdd l 1) u) := fun u => by
    rw [show Fin.castAdd 2 (ι x) = addTwoEmb ι (Fin.castAdd 2 x) by simp,
      show Fin.natAdd m (1 : Fin 2) = addTwoEmb ι (Fin.natAdd l 1) by simp]
    exact (addTwoEmb ι).injective.swap_apply _ _ u
  have h : ∀ t,
      bandPieces (ι i) (ι x) (ι t) = (bandPieces i x t).map
          (Prod.map (addTwoEmb ι) id) := fun t => by
    have : zigzagPieces (ι i) (ι t) = (zigzagPieces i t).map (Prod.map (addTwoEmb ι) id) := by
      by_cases h : t = i <;> simp [zigzagPieces, h]
    simp only [bandPieces, this, List.map_map]
    exact List.map_congr_left fun y _ => Prod.ext (hs y.1) rfl
  have hpure : ∀ L : List (Fin (l + 2) × Bool),
      (L.map (Prod.map (addTwoEmb ι) id)).flatMap
          (substPieces (singlePieces (addTwoEmb ι))) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons y L ih =>
      obtain ⟨t, _ | _⟩ := y <;>
        simp [substPieces, show singlePieces (addTwoEmb ι) (addTwo ι t) = [(t, true)] from
          singlePieces_apply (addTwoEmb ι) t, ih]
  funext c
  by_cases hc : ∃ t, ι t = c
  · obtain ⟨t, rfl⟩ := hc
    simp only [comp, h, hpure, singlePieces_apply, List.flatMap_cons, List.flatMap_nil,
      substPieces, if_pos, List.append_nil]
  · push Not at hc
    have hz : zigzagPieces (ι i) c = [(Fin.castAdd 2 c, true)] := by
      simp [zigzagPieces, (hc i).symm]
    have he : singlePieces (addTwoEmb ι) (Fin.castAdd 2 c) = [] :=
      singlePieces_eq_nil _ fun t e => by
        induction t using Fin.addCases <;> simp_all [natAdd_ne_castAdd]
    have hne : Equiv.swap (Fin.castAdd 2 (ι x)) (Fin.natAdd m 1) (Fin.castAdd 2 c) =
        Fin.castAdd 2 c :=
      Equiv.swap_apply_of_ne_of_ne (fun e => hc x (Fin.castAdd_injective _ _ e).symm)
        (castAdd_ne_natAdd _ _)
    simp [comp, bandPieces, hz, hne, singlePieces_eq_nil ι hc, substPieces, he]

end Gluing

namespace ChordSeries

open Gluing

variable {R : Type*} [CommRing R]

/-- Pulling back along maps that agree on the moved strands moves the pull-back. -/
theorem pullStrands_extendStrands_of_fibres (g : Fin m' → Fin m) {j j' : ℕ} (ι : Fin j ↪ Fin m)
    (κ : Fin j' ↪ Fin m') (f : Fin j' → Fin j) (h : ∀ a, g (κ a) = ι (f a))
    (hrange : ∀ c s, g c = ι s → ∃ a, κ a = c) (x : ChordSeries R j) :
    pullStrands g (extendStrands ι x) = extendStrands κ (pullStrands f x) := by
  refine pullStrands_extendStrands g ι κ f (fun c => ?_) x
  by_cases hc : ∃ a, κ a = c
  · obtain ⟨a, rfl⟩ := hc
    rw [filter_finRange_eq_singleton fun s => by rw [h, ι.injective.eq_iff],
      filter_finRange_eq_singleton fun b => κ.injective.eq_iff, List.map_singleton]
  · rw [List.filter_eq_nil_iff.2 fun s _ => by
        simpa using fun e => hc (hrange c s e.symm),
      List.filter_eq_nil_iff.2 fun b _ => by simpa using fun e => hc ⟨b, e⟩, List.map_nil]

/-- A pull-back of a product on separate strands, one map on each side. -/
theorem pullStrands_castAdd_mul_natAdd (f : Fin m' → Fin m) (x y : ChordSeries R m) :
    pullStrands (Fin.addCases (fun s => Fin.castAdd m (f s)) fun s => Fin.natAdd m (f s))
        (extendStrands (Fin.castAddEmb m) x * extendStrands (Fin.natAddEmb m) y) =
      extendStrands (Fin.castAddEmb m') (pullStrands f x) *
        extendStrands (Fin.natAddEmb m') (pullStrands f y) := by
  rw [map_mul, pullStrands_extendStrands_of_fibres _ _ (Fin.castAddEmb m') f (fun a => by simp)
      fun c s e => ?_,
    pullStrands_extendStrands_of_fibres _ _ (Fin.natAddEmb m') f (fun a => by simp) fun c s e => ?_]
  · induction c using Fin.addCases with
    | left a => simp [castAdd_ne_natAdd] at e
    | right a => exact ⟨a, rfl⟩
  · induction c using Fin.addCases with
    | left a => exact ⟨a, rfl⟩
    | right a => simp [natAdd_ne_castAdd] at e

end ChordSeries

namespace LMO

open Gluing ChordSeries

variable {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ} {p : Fin (k + 2) → List (Fin m × Bool)}
  {p' : Fin (k + 2) → List (Fin m' × Bool)}

omit [Algebra ℚ R] in
/-- The two factors of a product on joined pieces, glued, are glued along the lists
in which every strand is cut. -/
theorem glue_join_mul (hp : IsGluing p) {j : ℕ} {q : Fin m → List (Fin j × Bool)} (hq : IsGluing q)
    (x y : ChordSeries R j) (e : ℕ) :
    FramedChordSpace.glue hp (component R m e (join hq (x * y))) =
      FramedChordSpace.glue (hp.comp (hq.comp
          ((isGluing_singlePieces (Function.Embedding.refl (Fin j))).stackPieces
            (isGluing_singlePieces (Function.Embedding.refl (Fin j))))))
        (component R (j + j) e
          (extendStrands (Fin.castAddEmb j) x * extendStrands (Fin.natAddEmb j) y)) := by
  rw [mul_eq_join_stackPieces x y, ChordSeries.join_join, component_join,
      FramedChordSpace.glue_join]

/-- A local factor on `i` and `c`, with a zigzag on `i` cut at its middle, seen after doubling the
circle of `c` and splicing one copy at the cut: the zigzag halves go over to that copy. -/
theorem iotaSeries_glue_band (hp : IsGluing p) (hp' : IsGluing p') {f : Fin m' → Fin m}
    {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)]) (ι₂ : Fin 2 ↪ Fin m) (hι₂ : ι₂ 0 = i ∧ ι₂ 1 = c)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    (T Z : ChordSeries R m) (U L : ChordSeries R (2 + 2)) :
    iotaSeries n (fun e => FramedChordSpace.glue hp (component R m e
        (T * extendStrands ι₂ (join (isGluing_zigzagPieces 0) (U * L)) * Z))) =
      iotaSeries n fun e => FramedChordSpace.glue hp' (component R m' e
        (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (join (isGluing_bandPieces 0 1) (pullStrands (addTwo ![0, 1, 1]) U) *
            join (isGluing_zigzagPieces 1) (pullStrands (addTwo ![0, 1, 1]) L)) *
          pullStrands f Z)) := by
  -- where the strands of the doubling lie
  have hc0 : (c, true) ∈ p 0 := by simp [hc]
  have hi1 : (i, true) ∈ p 1 := by simp [hi]
  have hin : i ∉ (p 0).map Prod.fst := fun h => by
    obtain ⟨⟨_, b⟩, hz, rfl⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz hi1) (by simp)
  have hic : i ≠ c := fun h => hin (List.mem_map.2 ⟨_, hc0, h.symm⟩)
  have fκ : ∀ s, f (κ s) = s := fun s => by
    by_cases h : s ∈ (p 0).map Prod.fst
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact ((hdouble z hz).2 _).2 (.inl rfl)
    · exact (hsingle s h _).2 rfl
  have fμ : ∀ z ∈ p 0, f (μ z.1) = z.1 := fun z hz => ((hdouble z hz).2 _).2 (.inr rfl)
  have hκμ : κ i ≠ μ c := fun h => hic (by rw [← fκ i, h, fμ _ hc0])
  -- the factors
  let ιT : Fin m ↪ Fin (m + 2) := (Fin.castAddEmb 2).trans
    (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd m 1)).toEmbedding
  let ιT' : Fin m' ↪ Fin (m' + 2) := (Fin.castAddEmb 2).trans
    (Equiv.swap (Fin.castAdd 2 (κ i)) (Fin.natAdd m' 1)).toEmbedding
  set X := extendStrands ιT T * extendStrands (addTwoEmb ι₂) U with hX
  set Y := extendStrands (addTwoEmb ι₂) L * extendStrands (Fin.castAddEmb 2) Z with hY
  have hT : ∀ s, ∃ L', zigzagPieces i s = L' ++ [(ιT s, true)] := fun s => by
    by_cases h : s = i
    · subst h
      exact ⟨[(Fin.castAdd 2 s, true), (Fin.natAdd m 0, false)], by simp [zigzagPieces, ιT]⟩
    · refine ⟨[], ?_⟩
      simp [zigzagPieces, h, ιT,
        Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.castAdd_injective _ _ e))
          (castAdd_ne_natAdd s _)]
  have hZ : ∀ {j : ℕ} (x s : Fin j), ∃ L', zigzagPieces x s = (Fin.castAdd 2 s, true) :: L' :=
    fun x s => by by_cases h : s = x <;> simp [zigzagPieces, h]
  have hA : join (isGluing_zigzagPieces i) (X * Y) =
      T * extendStrands ι₂ (join (isGluing_zigzagPieces 0) (U * L)) * Z := by
    rw [hX, hY, mul_assoc, ← mul_assoc (extendStrands (addTwoEmb ι₂) U), ← map_mul,
      ← mul_assoc, join_mul_extendStrands _ _ (Function.Embedding.refl _) (hZ i),
      join_extendStrands_mul _ _ (Function.Embedding.refl _) hT, extendStrands_refl,
      extendStrands_refl, join_extendStrands_eq _ (isGluing_zigzagPieces 0) (addTwoEmb ι₂) ι₂
        (by rw [← hι₂.1]; exact comp_zigzagPieces_singlePieces ι₂ 0)]
  -- the pulled back factors
  have hU' : ∀ u : ChordSeries R (2 + 2), pullStrands (addTwo f) (extendStrands (addTwoEmb ι₂) u) =
      extendStrands (addTwoEmb ι₃) (pullStrands (addTwo ![0, 1, 1]) u) := by
    refine pullStrands_extendStrands_of_fibres _ _ _ _ (fun a => ?_) fun e s he => ?_
    · induction a using Fin.addCases with
      | left a =>
        rw [addTwoEmb_apply, addTwoEmb_apply, addTwo_castAdd, addTwo_castAdd, addTwo_castAdd,
          addTwo_castAdd]
        fin_cases a <;>
          simp [hι₂.1, hι₂.2, hι₃.1, hι₃.2.1, hι₃.2.2, fκ, fμ _ hc0]
      | right a => simp
    · induction e using Fin.addCases with
      | left e =>
        induction s using Fin.addCases with
        | left s =>
          simp at he
          fin_cases s
          · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hι₂.1] at he
            exact ⟨Fin.castAdd 2 0, by rw [addTwoEmb_apply, addTwo_castAdd, hι₃.1, (hsingle i hin e).1 he]⟩
          · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hι₂.2] at he
            rcases ((hdouble _ hc0).2 e).1 he with rfl | rfl
            · exact ⟨Fin.castAdd 2 2, by rw [addTwoEmb_apply, addTwo_castAdd, hι₃.2.2]⟩
            · exact ⟨Fin.castAdd 2 1, by rw [addTwoEmb_apply, addTwo_castAdd, hι₃.2.1]⟩
        | right s => simp [castAdd_ne_natAdd] at he
      | right e => exact ⟨Fin.natAdd 3 e, by simp⟩
  have hT' : pullStrands (addTwo f) (extendStrands ιT T) = extendStrands ιT' (pullStrands f T) := by
    refine pullStrands_extendStrands_of_fibres _ _ _ _ (fun a => ?_) (fun e s he => ?_) _
    · by_cases h : a = κ i
      · subst h; simp [ιT, ιT', fκ]
      · have : f a ≠ i := fun e => h ((hsingle i hin a).1 e)
        simp [ιT, ιT', Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.castAdd_injective _ _ e))
          (castAdd_ne_natAdd a _), Equiv.swap_apply_of_ne_of_ne
          (fun e => this (Fin.castAdd_injective _ _ e)) (castAdd_ne_natAdd (f a) _)]
    · induction e using Fin.addCases with
      | left e =>
        have hne : e ≠ κ i := by
          rintro rfl
          by_cases hs : s = i
          · simp [ιT, fκ, hs, castAdd_ne_natAdd] at he
          · simp [ιT, fκ, Equiv.swap_apply_of_ne_of_ne
              (fun e => hs (Fin.castAdd_injective _ _ e)) (castAdd_ne_natAdd s _),
              Ne.symm hs] at he
        exact ⟨e, by simp [ιT', Equiv.swap_apply_of_ne_of_ne
          (fun h => hne (Fin.castAdd_injective _ _ h)) (castAdd_ne_natAdd e _)]⟩
      | right e =>
        refine ⟨κ i, ?_⟩
        by_cases hs : s = i
        · subst hs
          simp [ιT] at he
          simp [ιT', he]
        · simp [ιT, Equiv.swap_apply_of_ne_of_ne (fun e => hs (Fin.castAdd_injective _ _ e))
            (castAdd_ne_natAdd s _), natAdd_ne_castAdd] at he
  have hZ' : pullStrands (addTwo f) (extendStrands (Fin.castAddEmb 2) Z) =
      extendStrands (Fin.castAddEmb 2) (pullStrands f Z) := by
    refine pullStrands_extendStrands_of_fibres _ _ _ _ (fun a => by simp) (fun e s he => ?_) _
    induction e using Fin.addCases with
    | left e => exact ⟨e, rfl⟩
    | right e => simp [natAdd_ne_castAdd] at he
  -- the joined halves
  have hB₁ : join (isGluing_bandPieces (κ i) (μ c)) (pullStrands (addTwo f) X) =
      extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        extendStrands ι₃ (join (isGluing_bandPieces 0 1) (pullStrands (addTwo ![0, 1, 1]) U)) := by
    rw [hX, map_mul, hT', hU', join_extendStrands_mul _ _
        (Equiv.swap (κ i) (μ c)).toEmbedding fun s => ?_,
      join_extendStrands_eq _ (isGluing_bandPieces 0 1) (addTwoEmb ι₃) ι₃
        (by rw [← hι₃.1, ← hι₃.2.1]; exact comp_bandPieces_singlePieces ι₃ 0 1)]
    have e : ∀ u, u ≠ μ c → Equiv.swap (Fin.castAdd 2 (μ c)) (Fin.natAdd m' 1)
        (Fin.castAdd 2 u) = Fin.castAdd 2 u := fun u hu =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu (Fin.castAdd_injective _ _ h))
        (castAdd_ne_natAdd u _)
    by_cases h : s = κ i
    · subst h
      refine ⟨[], ?_⟩
      simp [bandPieces, zigzagPieces, ιT', hκμ.symm]
    · by_cases h' : s = μ c
      · subst h'
        refine ⟨[(Fin.castAdd 2 (κ i), true), (Fin.natAdd m' 0, false)], ?_⟩
        simp [bandPieces, zigzagPieces, ιT', e _ hκμ, Equiv.swap_apply_of_ne_of_ne
            (fun e => h (Fin.castAdd_injective _ _ e)) (castAdd_ne_natAdd (μ c) _),
          Equiv.swap_apply_of_ne_of_ne (natAdd_ne_castAdd (μ c) (0 : Fin 2))
            (show Fin.natAdd m' (0 : Fin 2) ≠ Fin.natAdd m' 1 by simp)]
      · refine ⟨[], ?_⟩
        simp [bandPieces, zigzagPieces, ιT', h, e _ h', Equiv.swap_apply_of_ne_of_ne h h',
          Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.castAdd_injective _ _ e))
            (castAdd_ne_natAdd s _)]
  have hB₂ : join (isGluing_zigzagPieces (μ c)) (pullStrands (addTwo f) Y) =
      extendStrands ι₃ (join (isGluing_zigzagPieces 1) (pullStrands (addTwo ![0, 1, 1]) L)) *
        pullStrands f Z := by
    rw [hY, map_mul, hU', hZ', join_mul_extendStrands _ _ (Function.Embedding.refl _) (hZ _),
      extendStrands_refl,
      join_extendStrands_eq _ (isGluing_zigzagPieces 1) (addTwoEmb ι₃) ι₃
        (by rw [← hι₃.2.1]; exact comp_zigzagPieces_singlePieces ι₃ 1)]
  -- cut every strand between the two halves
  let r := stackPieces (singlePieces (Function.Embedding.refl (Fin (m + 2))))
    (singlePieces (Function.Embedding.refl (Fin (m + 2))))
  have hr : ∀ t, r t = [(Fin.natAdd _ t, true), (Fin.castAdd _ t, true)] := fun t => by
    simp [r, stackPieces, show singlePieces (Function.Embedding.refl (Fin (m + 2))) t = [(t, true)]
      from singlePieces_apply (Function.Embedding.refl _) t]
  have hqc := (isGluing_zigzagPieces i).comp
    ((isGluing_singlePieces (Function.Embedding.refl (Fin (m + 2)))).stackPieces
      (isGluing_singlePieces (Function.Embedding.refl (Fin (m + 2)))))
  set qA := Gluing.comp (zigzagPieces i) r
  let qB := stackPieces (bandPieces (κ i) (μ c)) (zigzagPieces (μ c))
  have hqB := (isGluing_bandPieces (κ i) (μ c)).stackPieces (isGluing_zigzagPieces (μ c))
  set D := P₀.flatMap (substPieces qA)
  set S := P₁.flatMap (substPieces qA)
  let lo : Fin m → Fin (m + 2 + (m + 2)) := fun s => Fin.natAdd (m + 2) (Fin.castAdd 2 s)
  let up : Fin m → Fin (m + 2 + (m + 2)) := fun s => Fin.castAdd (m + 2) (Fin.castAdd 2 s)
  let lo' : Fin m' → Fin (m' + 2 + (m' + 2)) := fun s => Fin.natAdd (m' + 2) (Fin.castAdd 2 s)
  let up' : Fin m' → Fin (m' + 2 + (m' + 2)) := fun s => Fin.castAdd (m' + 2) (Fin.castAdd 2 s)
  let lx : Fin 2 → Fin (m + 2 + (m + 2)) := fun j => Fin.natAdd (m + 2) (Fin.natAdd m j)
  let ux : Fin 2 → Fin (m + 2 + (m + 2)) := fun j => Fin.castAdd (m + 2) (Fin.natAdd m j)
  have hqA : ∀ s, qA s = if s = i then
      [(lo i, true), (up i, true), (ux 0, false), (lx 0, false), (lx 1, true), (ux 1, true)]
      else [(lo s, true), (up s, true)] := fun s => by
    by_cases h : s = i <;> simp [qA, Gluing.comp, zigzagPieces, substPieces, h, hr, lo, up, lx, ux]
  have ofEq : ∀ {α : Type} {a b : List α}, a = b → a ~r b := fun h => h ▸ List.IsRotated.refl _
  let p₄ : Fin (k + 2) → List (Fin (m + 2 + (m + 2)) × Bool) :=
    Fin.cases ((up c, true) :: D ++ [(lo c, true)]) (Fin.cases
      ([(lx 0, false), (lx 1, true), (ux 1, true)] ++ S ++
        [(lo i, true), (up i, true), (ux 0, false)])
      fun e => Gluing.comp p qA e.succ.succ)
  have hrot : ∀ e, Gluing.comp p qA e ~r p₄ e := by
    refine Fin.cases ?_ (Fin.cases ?_ fun e => List.IsRotated.refl _)
    · have : Gluing.comp p qA 0 = (D ++ [(lo c, true)]) ++ [(up c, true)] := by
        simp [Gluing.comp, hc, List.flatMap_append, substPieces, hqA, Ne.symm hic, D]
      rw [this]
      exact List.isRotated_append
    · have : Gluing.comp p qA (Fin.succ 0) = (S ++ [(lo i, true), (up i, true), (ux 0, false)]) ++
          [(lx 0, false), (lx 1, true), (ux 1, true)] := by
        simp [Gluing.comp, hi, List.flatMap_append, substPieces, hqA, S]
      rw [this]
      exact (List.isRotated_append).trans
        (ofEq (by simp only [p₄, Fin.cases_succ, Fin.cases_zero]; simp))
  have hp₄ : IsGluing p₄ := fun s => by
    rw [← hp.comp hqc s]
    exact Finset.sum_congr rfl fun e _ => ((hrot e).perm.map _).symm.count_eq s
  let f₂ : Fin (m' + 2 + (m' + 2)) → Fin (m + 2 + (m + 2)) :=
    Fin.addCases (fun s => Fin.castAdd _ (addTwo f s)) fun s => Fin.natAdd _ (addTwo f s)
  let κ₂ : Fin (m + 2 + (m + 2)) → Fin (m' + 2 + (m' + 2)) :=
    Fin.addCases (fun s => Fin.castAdd _ (addTwo κ s)) fun s => Fin.natAdd _ (addTwo κ s)
  let μ₂ : Fin (m + 2 + (m + 2)) → Fin (m' + 2 + (m' + 2)) :=
    Fin.addCases (fun s => Fin.castAdd _ (addTwo μ s)) fun s => Fin.natAdd _ (addTwo μ s)
  -- the pieces of the doubled circle
  have hmem₀ : ∀ z ∈ P₀, z.1 ≠ c ∧ z.1 ≠ i := fun z hz => by
    have hnd := hp.nodup 0
    rw [hc, List.map_append, List.nodup_append] at hnd
    have hz0 : z ∈ p 0 := by rw [hc]; exact List.mem_append_left _ hz
    exact ⟨hnd.2.2 _ (List.mem_map_of_mem hz) c (by simp), fun e =>
      hin (List.mem_map.2 ⟨z, hz0, e⟩)⟩
  have hmem : ∀ t, t ∈ (p₄ 0).map Prod.fst ↔ ∃ s ∈ (p 0).map Prod.fst, t = lo s ∨ t = up s := by
    intro t
    have hP : ∀ z ∈ P₀, (substPieces qA z).map Prod.fst =
        if z.2 then [lo z.1, up z.1] else [up z.1, lo z.1] := fun z hz => by
      obtain ⟨s, _ | _⟩ := z <;> simp [substPieces, hqA, (hmem₀ _ hz).2]
    simp only [p₄, Fin.cases_zero, List.map_append, List.map_cons, List.map_nil, D,
      List.map_flatMap, List.mem_cons, List.mem_append, List.mem_flatMap, hc, List.not_mem_nil,
      or_false]
    constructor
    · rintro ((rfl | ⟨z, hz, ht⟩) | rfl)
      · exact ⟨c, .inr rfl, .inr rfl⟩
      · refine ⟨z.1, .inl (List.mem_map_of_mem hz), ?_⟩
        rw [hP z hz] at ht
        split_ifs at ht <;> simp at ht <;> tauto
      · exact ⟨c, .inr rfl, .inl rfl⟩
    · rintro ⟨s, hs | rfl, ht⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
        refine .inl (.inr ⟨z, hz, ?_⟩)
        rw [hP z hz]
        split_ifs <;> simp <;> tauto
      · tauto
  have hdouble₂ : ∀ z ∈ p₄ 0, κ₂ z.1 ≠ μ₂ z.1 ∧
      ∀ x, f₂ x = z.1 ↔ x = κ₂ z.1 ∨ x = μ₂ z.1 := fun z hz => by
    obtain ⟨s, hs, ht⟩ := (hmem z.1).1 (List.mem_map_of_mem hz)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hne, hfib⟩ := hdouble y hy
    rcases ht with ht | ht <;> rw [ht] <;>
      refine ⟨by simp [κ₂, μ₂, lo, up, hne], fun x => ?_⟩ <;>
      induction x using Fin.addCases with
      | left x => induction x using Fin.addCases <;>
          simp [f₂, κ₂, μ₂, lo, up, hfib, castAdd_ne_natAdd, natAdd_ne_castAdd]
      | right x => induction x using Fin.addCases <;>
          simp [f₂, κ₂, μ₂, lo, up, hfib, natAdd_ne_castAdd]
  have hsingle₂ : ∀ t, t ∉ (p₄ 0).map Prod.fst → ∀ x, f₂ x = t ↔ x = κ₂ t := by
    intro t ht x
    rw [hmem] at ht
    push Not at ht
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left s =>
        have hs := hsingle s fun h => (ht s h).2 rfl
        induction x using Fin.addCases with
        | left x => induction x using Fin.addCases <;>
            simp [f₂, κ₂, hs, natAdd_ne_castAdd]
        | right x => simp [f₂, κ₂, natAdd_ne_castAdd]
      | right s =>
        induction x using Fin.addCases with
        | left x => induction x using Fin.addCases <;>
            simp [f₂, κ₂, castAdd_ne_natAdd]
        | right x => simp [f₂, κ₂, natAdd_ne_castAdd]
    | right t =>
      induction t using Fin.addCases with
      | left s =>
        have hs := hsingle s fun h => (ht s h).1 rfl
        induction x using Fin.addCases with
        | left x => simp [f₂, κ₂, castAdd_ne_natAdd]
        | right x => induction x using Fin.addCases <;>
            simp [f₂, κ₂, hs, natAdd_ne_castAdd]
      | right s =>
        induction x using Fin.addCases with
        | left x => simp [f₂, κ₂, castAdd_ne_natAdd]
        | right x => induction x using Fin.addCases <;>
            simp [f₂, κ₂, castAdd_ne_natAdd]
  -- the spliced lists are those of the new gluing
  have hqB' : ∀ s, s ≠ κ i → s ≠ μ c → qB s = [(lo' s, true), (up' s, true)] := fun s h h' => by
    simp [qB, stackPieces, bandPieces, zigzagPieces, h, h', lo', up',
      Equiv.swap_apply_of_ne_of_ne (fun e => h' (Fin.castAdd_injective _ _ e))
        (castAdd_ne_natAdd s _)]
  have hBi : qB (κ i) = [(lo' (κ i), true), (up' (κ i), true),
      (Fin.castAdd _ (Fin.natAdd m' 0), false), (up' (μ c), true)] := by
    simp [qB, stackPieces, bandPieces, zigzagPieces, hκμ, lo', up',
      Equiv.swap_apply_of_ne_of_ne (fun e => hκμ (Fin.castAdd_injective _ _ e))
        (castAdd_ne_natAdd (κ i) _),
      Equiv.swap_apply_of_ne_of_ne (natAdd_ne_castAdd (μ c) (0 : Fin 2))
        (show Fin.natAdd m' (0 : Fin 2) ≠ Fin.natAdd m' 1 by simp)]
  have hBx : qB (μ c) = [(lo' (μ c), true), (Fin.natAdd _ (Fin.natAdd m' 0), false),
      (Fin.natAdd _ (Fin.natAdd m' 1), true), (Fin.castAdd _ (Fin.natAdd m' 1), true)] := by
    simp [qB, stackPieces, bandPieces, zigzagPieces, Ne.symm hκμ, lo']
  have hsub : ∀ (ρ : Fin m → Fin m') (z : Fin m × Bool), z.1 ≠ i → ρ z.1 ≠ κ i → ρ z.1 ≠ μ c →
      (substPieces qA z).map (Prod.map (fun t => (Fin.addCases
        (fun s => Fin.castAdd _ (addTwo ρ s)) (fun s => Fin.natAdd _ (addTwo ρ s)) t :
          Fin (m' + 2 + (m' + 2)))) id) = substPieces qB (ρ z.1, z.2) := fun ρ z hz h h' => by
    obtain ⟨s, _ | _⟩ := z <;>
      simp [substPieces, hqA, hz, hqB' _ h h', lo, up, lo', up']
  have hne : ∀ z ∈ P₀, κ z.1 ≠ κ i ∧ κ z.1 ≠ μ c ∧ μ z.1 ≠ κ i ∧ μ z.1 ≠ μ c := fun z hz => by
    obtain ⟨hzc, hzi⟩ := hmem₀ z hz
    have hz0 : z ∈ p 0 := by rw [hc]; exact List.mem_append_left _ hz
    refine ⟨fun e => hzi ?_, fun e => hzc ?_, fun e => hzi ?_, fun e => hzc ?_⟩ <;>
      have := congrArg f e <;> simpa [fκ, fμ z hz0, fμ _ hc0] using this
  have hne₁ : ∀ e : Fin (k + 1), ∀ z ∈ p e.succ, z.1 ≠ i → κ z.1 ≠ κ i ∧ κ z.1 ≠ μ c :=
    fun e z hz hzi => by
      refine ⟨fun h => hzi (by simpa [fκ] using congrArg f h), fun h => ?_⟩
      have hzc : z.1 = c := by simpa [fκ, fμ _ hc0] using congrArg f h
      exact absurd (hp.eq_of_mem (b := z.2) (by simpa [← hzc] using hz) hc0) (Fin.succ_ne_zero e)
  have hS : ∀ z ∈ P₁, z.1 ≠ i := fun z hz => by
    have hnd := hp.nodup 1
    rw [hi, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hz) i (by simp)
  have hD₀ : D.map (Prod.map κ₂ id) =
      (P₀.map (Prod.map κ id)).flatMap (substPieces qB) := by
    simp only [D, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun z hz => hsub κ z (hmem₀ z hz).2 (hne z hz).1 (hne z hz).2.1
  have hD₁ : D.map (Prod.map μ₂ id) =
      (P₀.map (Prod.map μ id)).flatMap (substPieces qB) := by
    simp only [D, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun z hz => hsub μ z (hmem₀ z hz).2 (hne z hz).2.2.1 (hne z hz).2.2.2
  have hS₁ : S.map (Prod.map κ₂ id) =
      (P₁.map (Prod.map κ id)).flatMap (substPieces qB) := by
    simp only [S, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun z hz => ?_
    obtain ⟨h, h'⟩ := hne₁ 0 z (by rw [Fin.succ_zero_eq_one, hi]; simp [hz]) (hS z hz)
    exact hsub κ z (hS z hz) h h'
  let p₄' : Fin (k + 2) → List (Fin (m' + 2 + (m' + 2)) × Bool) :=
    Fin.cases ((p₄ 0).map (Prod.map κ₂ id)) (Fin.cases
      ((p₄ 0).map (Prod.map μ₂ id) ++ (p₄ 1).map (Prod.map κ₂ id))
      fun e => (p₄ e.succ.succ).map (Prod.map κ₂ id))
  have hrot' : ∀ e, Gluing.comp p' qB e ~r p₄' e := by
    refine Fin.cases ?_ (Fin.cases ?_ fun e => ofEq ?_)
    · have hκc : κ c ≠ κ i ∧ κ c ≠ μ c :=
        ⟨fun h => hic (by simpa [fκ] using (congrArg f h).symm), (hdouble _ hc0).1⟩
      have : Gluing.comp p' qB 0 =
          (D.map (Prod.map κ₂ id) ++ [(lo' (κ c), true)]) ++ [(up' (κ c), true)] := by
        simp [Gluing.comp, h0, hc, List.flatMap_append, substPieces, hqB' _ hκc.1 hκc.2, hD₀]
      rw [this]
      exact (List.isRotated_append).trans (ofEq (by simp [p₄', p₄, κ₂, lo, up, lo', up']))
    · have : Gluing.comp p' qB (Fin.succ 0) = (D.map (Prod.map μ₂ id) ++ [(lo' (μ c), true),
          (Fin.natAdd _ (Fin.natAdd m' 0), false), (Fin.natAdd _ (Fin.natAdd m' 1), true),
          (Fin.castAdd _ (Fin.natAdd m' 1), true)] ++ S.map (Prod.map κ₂ id) ++
          [(lo' (κ i), true), (up' (κ i), true), (Fin.castAdd _ (Fin.natAdd m' 0), false)]) ++
          [(up' (μ c), true)] := by
        simp [Gluing.comp, h1, hc, hi, List.flatMap_append, substPieces, hBi, hBx, hD₁, hS₁]
      rw [this]
      refine (List.isRotated_append).trans (ofEq ?_)
      simp only [p₄', p₄, ← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]
      simp [κ₂, μ₂, lo, up, lo', up', lx, ux]
    · simp only [p₄', p₄, Fin.cases_succ, Gluing.comp, h2, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun z hz => ?_
      have hzi : z.1 ≠ i := fun h => by
        have := congrArg Fin.val (hp.eq_of_mem (b := z.2) (by simpa [← h] using hz) hi1)
        simp at this
      obtain ⟨h, h'⟩ := hne₁ e.succ z hz hzi
      exact (hsub κ z hzi h h').symm
  have hp₄' : IsGluing p₄' := fun s => by
    rw [← hp'.comp hqB s]
    exact Finset.sum_congr rfl fun e _ => ((hrot' e).perm.map _).symm.count_eq s
  calc _ = iotaSeries n fun e => FramedChordSpace.glue hp₄ (component R _ e
        (extendStrands (Fin.castAddEmb _) X * extendStrands (Fin.natAddEmb _) Y)) := by
        refine congrArg _ (funext fun e => ?_)
        rw [← hA, glue_join_mul hp _ X Y]
        exact FramedChordSpace.glue_eq_of_forall_isRotated _ _ hrot _
    _ = iotaSeries n fun e => FramedChordSpace.glue hp₄' (component R _ e
        (pullStrands f₂
            (extendStrands (Fin.castAddEmb _) X * extendStrands (Fin.natAddEmb _) Y))) :=
      (iotaSeries_glue_pullStrands hp₄ hp₄' hdouble₂ hsingle₂ rfl rfl (fun _ => rfl) _).symm
    _ = _ := by
        refine congrArg _ (funext fun e => ?_)
        rw [pullStrands_castAdd_mul_natAdd (addTwo f) X Y,
          ← FramedChordSpace.glue_eq_of_forall_isRotated (hp'.comp hqB) hp₄' hrot',
          ← FramedChordSpace.glue_join hp' hqB, ← component_join,
          ← join_mul_join_stackPieces (isGluing_bandPieces (κ i) (μ c))
            (isGluing_zigzagPieces (μ c)), hB₁, hB₂,
          map_mul (extendStrands ι₃)]
        simp only [mul_assoc]

end LMO

end Canon.FiniteType

end
