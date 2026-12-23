/-
The face of a pair of vertices at one marked edge, summed over all connected graphs.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.PairFace
import Canon.Lemmas.Manifold3.KKT.Stokes.IHX
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopShape

/-!
# The face of a pair at a marked edge

On the face of a pair of vertices let one edge between them be marked: it carries the scalar
form, and every other edge, self-loops and further edges between the two vertices included, is a
form of the places.  Exchanging the partners of two other slots at the ends of the marked edge
reverses the face.  So summed over the colourings and over all connected graphs with this edge the
face vanishes by the Jacobi identity, whatever the tensor carried by the other edges of the pair.

## Main definitions

* `StatementNotions.AxelrodSinger.markedForms`: the forms with one edge marked.
* `StatementNotions.AxelrodSinger.markedSum`: their sum over the colourings.

## Main results

* `StatementNotions.AxelrodSinger.HasLoopShape.sum_onlySeen_eq`: one seen edge as the marked one.
* `StatementNotions.AxelrodSinger.HasLoopShape.sum_markedSum_eq_zero`: the cancellation.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT Gauge.AxelrodSinger
open scoped Classical

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} {ι : Type*} [DecidableEq ι]
  {cl : Option (Fin m) → ι}

/-- The forms of the slots of which only the edge of the slot `a` is seen: it carries the scalar
form, the other edges inside a block the tensor. -/
def markedForms (f : BlockMap cl)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ω : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (p : Fin m × Fin 3 → Fin m × Fin 3) (a : Fin m × Fin 3) (c : Fin m × Fin 3 → κ)
    (h : Fin m × Fin 3) :
    ℝ × (Fin m → R3) → (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  if h = a ∨ h = p a then ω h.1 (p h).1
  else if f.first (some (p h).1) = f.first (some h.1) then ρ (c h) (c (p h)) h.1
  else colouringForms p γ c h

/-- The integrand of the face with the edge of `a` marked, summed over the colourings with one
colour on this edge. -/
def markedSum (f : BlockMap cl) (σ : κ → κ → κ → ℝ) (W : (Fin m → R3) → ℝ)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ω : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ)
    (a : Fin m × Fin 3) (D : Diagram (Fin m) Empty) (q : Fin m → R3) : ℝ :=
  ∑ c, vertexWeight σ c * if c a = c (D.slotPair a)
    then f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (markedForms f γ ω ρ D.slotPair a c) t q else 0

namespace HasLoopShape

variable {f : BlockMap cl} {σ : κ → κ → κ → ℝ}
  {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hγ : HasLoopShape f γ ω ρ I U) {t : ℝ} (ht : t ∈ I)
  {q : Fin m → R3} (hq : q ∈ f.genericSet U)
include hγ ht hq

/-- The tensor is the same at all members of a block. -/
theorem rho_block (ξ ζ : κ) {a b : Fin m} (hb : f.first (some b) = f.first (some a)) :
    ρ ξ ζ b (t, q) = ρ ξ ζ a (t, q) := by
  by_cases hab : a = b
  · rw [hab]
  by_cases he : ξ = ζ
  · rw [he, hγ.colour.rho_self ht hq, hγ.colour.rho_self ht hq]
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have h := hγ.colour.symm t ht q hq ζ ξ a b hab x y
  rw [hγ.colour.block t ht q hq _ _ _ _ (Ne.symm hab) hb.symm, if_neg he,
    hγ.colour.block t ht q hq _ _ _ _ hab hb, if_neg (Ne.symm he)] at h
  have h' : ρ ξ ζ b (t, q) x y = ρ ζ ξ a (t, q) y x := by simpa using h
  rw [h', hγ.rho_swap ht hq]

/-- The two slots of an edge agree, the arguments exchanged. -/
theorem markedForms_symm {p : Fin m × Fin 3 → Fin m × Fin 3} (hp : Function.Involutive p)
    {a : Fin m × Fin 3} (ha : (p a).1 ≠ a.1) (c : Fin m × Fin 3 → κ) (h : Fin m × Fin 3)
    (x y : ℝ × (Fin m → R3)) :
    markedForms f γ ω ρ p a c (p h) (t, q) x y = markedForms f γ ω ρ p a c h (t, q) y x := by
  unfold markedForms
  have hiff : (p h = a ∨ p h = p a) ↔ (h = a ∨ h = p a) := by
    rw [hp.injective.eq_iff, hp.eq_iff, or_comm]
  by_cases hm : h = a ∨ h = p a
  · rw [if_pos (hiff.2 hm), if_pos hm, hp h]
    have hne : h.1 ≠ (p h).1 := by
      rcases hm with rfl | rfl
      · exact ha.symm
      · rw [hp a]; exact ha
    exact hγ.colour.scalar.symm t ht q hq _ _ hne x y
  · rw [if_neg (mt hiff.1 hm), if_neg hm, hp h]
    by_cases hb : f.first (some (p h).1) = f.first (some h.1)
    · rw [if_pos hb.symm, if_pos hb, hγ.rho_block ht hq _ _ hb]
      exact hγ.rho_swap ht hq _ _ _ _ _
    · rw [if_neg (Ne.symm hb), if_neg hb]
      simp only [colouringForms, hp h]
      exact hγ.colour.symm t ht q hq _ _ h.1 (p h).1 (fun e => hb (by rw [e])) x y

/-- **One seen edge.**  The colourings of which the slot `(v, i)` is the only seen one at `v` give
the sum with the edge of this slot marked. -/
theorem sum_onlySeen_eq {D : Diagram (Fin m) Empty} {v w : Fin m} (hf : f.IsPairFace v w)
    {i : Fin 3} (hi : (D.slotPair (v, i)).1 = w) (W : (Fin m → R3) → ℝ) :
    ∑ c, (if IsSeenEdge f D.slotPair c (v, i) ∧
        ∀ l, l ≠ i → ¬IsSeenEdge f D.slotPair c (v, l) then vertexWeight σ c else 0) *
      f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q = markedSum f σ W γ ω ρ t (v, i) D q := by
  have hp := slotPair_involutive D
  have hT := mem_tailSlots_iff D
  have hvf : f.first (some v) = some v := by rw [← hf.2.1, f.idem]
  have hb : f.first (some w) = f.first (some v) := hf.2.1.trans hvf.symm
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsi : IsSeenEdge f D.slotPair c (v, i) ↔ c (v, i) = c (D.slotPair (v, i)) :=
    ⟨fun h => h.2.2, fun h => ⟨by rw [hi]; exact hf.1.symm, by rw [hi]; exact hb, h⟩⟩
  by_cases he : c (v, i) = c (D.slotPair (v, i))
  swap
  · rw [if_neg fun h => he (hsi.1 h.1), if_neg he, zero_mul, mul_zero]
  rw [if_pos he]
  by_cases hall : ∀ l, l ≠ i → ¬IsSeenEdge f D.slotPair c (v, l)
  · rw [if_pos ⟨hsi.2 he, hall⟩]
    simp only [BlockMap.faceDensity, fluxDensity]
    refine congrArg (_ * ·) (congrArg (_ * ·) (DFunLike.congr_fun (fluxForm_congr hp hT
      (B' := formsAt (markedForms f γ ω ρ D.slotPair (v, i) c) (t, q)) _ (fun s _ => ?_) _) _))
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [formsAt_apply]
    unfold markedForms
    split_ifs with hm hs
    · have hseen : IsSeenEdge f D.slotPair c s := by
        rcases hm with rfl | rfl
        · exact hsi.2 he
        · exact (hγ.hasSlotShape ht c hp).seen_pair _ (hsi.2 he)
      rw [hγ.colouringForms_of_seen ht c hq hseen]
    · have huns : ¬IsSeenEdge f D.slotPair c s := by
        intro hseen
        push Not at hm
        have h1 := hseen.2.1
        rw [hf.first_eq f, hf.first_eq f s.1] at h1
        by_cases hsv : s.1 = v
        · exact hall s.2 (fun e => hm.1 (Prod.ext hsv e)) (by rwa [← hsv, Prod.mk.eta])
        · have hpv : (D.slotPair s).1 = v := by
            split_ifs at h1 with e1 e2 e2
            · exact absurd (e1.trans e2.symm) hseen.1
            · exact absurd (Option.some_inj.1 h1).symm hsv
            · exact Option.some_inj.1 h1
            · exact absurd (Option.some_inj.1 h1) hseen.1
          refine hall (D.slotPair s).2 (fun e => hm.2 ?_) ?_
          · rw [← show D.slotPair s = (v, i) from Prod.ext hpv e, hp s]
          · have := (hγ.hasSlotShape ht c hp).seen_pair _ hseen
            rwa [← hpv, Prod.mk.eta]
      rw [hγ.colouringForms_of_unseen ht c hq hs huns]
    · rfl
  · rw [if_neg fun h => hall h.2, zero_mul]
    push Not at hall
    obtain ⟨l, hli, hl⟩ := hall
    -- a second seen edge carries the tensor on one colour
    have hz : ∀ s, s = (v, l) ∨ s = D.slotPair (v, l) →
        markedForms f γ ω ρ D.slotPair (v, i) c s (t, q) = 0 := by
      intro s hs
      have hsn : ¬(s = (v, i) ∨ s = D.slotPair (v, i)) := by
        rcases hs with rfl | rfl
        · rintro (e | e)
          · exact hli (Prod.ext_iff.1 e).2
          · exact hf.1 ((congrArg Prod.fst e).trans hi)
        · rintro (e | e)
          · exact hl.1 (by rw [e])
          · exact hli (Prod.ext_iff.1 (hp.injective e)).2
      have hseen : IsSeenEdge f D.slotPair c s := by
        rcases hs with rfl | rfl
        · exact hl
        · exact (hγ.hasSlotShape ht c hp).seen_pair _ hl
      rw [markedForms, if_neg hsn, if_pos hseen.2.1, ← hseen.2.2, hγ.colour.rho_self ht hq]
    refine (mul_eq_zero_of_right _ ?_).symm
    simp only [BlockMap.faceDensity]
    refine mul_eq_zero_of_right _ ?_
    have h0 := sum_mul_fluxDensity_eq_zero hp hT (fun _ : Unit => (1 : ℝ))
      (fun _ => markedForms f γ ω ρ D.slotPair (v, i) c) (t, q) (fun X Y => ?_)
      (fderiv ℝ f.blockCutoff q)
    · simpa using h0
    · obtain ⟨s, hsT, hs⟩ : ∃ s ∈ D.tailSlots, s = (v, l) ∨ s = D.slotPair (v, l) := by
        by_cases h : (v, l) ∈ D.tailSlots
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, (hT _).2 (by rwa [hp]), Or.inr rfl⟩
      refine Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero hsT ?_)
      rw [hz s hs]
      rfl

/-- An exchange at the ends of the marked edge reverses the face. -/
theorem faceDensity_marked_exchange {D : Diagram (Fin m) Empty} {v w : Fin m}
    (hf : f.IsPairFace v w) {i j x y : Fin 3} (hD : D.slotPair (v, i) = (w, j)) (hx : x ≠ i)
    (hy : y ≠ j) (c : Fin m × Fin 3 → κ) (W : (Fin m → R3) → ℝ) :
    f.faceDensity (slotPair_involutive (exchange D (v, x) (w, y))) (mem_tailSlots_iff _) W
        (markedForms f γ ω ρ (exchange D (v, x) (w, y)).slotPair (v, i)
          (c ∘ Equiv.swap (v, x) (w, y))) t q =
      -f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (markedForms f γ ω ρ D.slotPair (v, i) c) t q := by
  have hvw := hf.1
  have hne : ∀ k l : Fin 3, ((v, k) : Fin m × Fin 3) ≠ (w, l) := fun k l e =>
    hvw (congrArg Prod.fst e)
  have hblock : ∀ s, f.first (some (Equiv.swap (v, x) (w, y) s).1) = f.first (some s.1) := by
    intro s
    rcases eq_or_ne s (v, x) with rfl | h1
    · rw [Equiv.swap_apply_left, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rcases eq_or_ne s (w, y) with rfl | h2
    · rw [Equiv.swap_apply_right, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  set τ := Equiv.swap ((v, x) : Fin m × Fin 3) (w, y) with hτ
  have hσ' : ∀ s, (exchange D (v, x) (w, y)).slotPair (τ s) = τ (D.slotPair s) :=
    slotPair_exchange D _ _
  have hτi : τ (v, i) = (v, i) := Equiv.swap_apply_of_ne_of_ne (by simp [hx.symm]) (hne _ _)
  have hτj : τ (w, j) = (w, j) := Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hy.symm])
  have hpi : (exchange D (v, x) (w, y)).slotPair (v, i) = (w, j) := by
    rw [← hτi, hσ', hD, hτj]
  simp only [BlockMap.faceDensity, fluxDensity]
  rw [fluxForm_perm (slotPair_involutive D) (mem_tailSlots_iff D)
      (slotPair_involutive (exchange D (v, x) (w, y))) (mem_tailSlots_iff _) τ hσ' _
      (fun s ξ η => hγ.markedForms_symm ht hq (slotPair_involutive _)
        (by rw [hpi]; exact hvw.symm) _ s ξ η),
    Equiv.Perm.sign_swap (fun e => hvw (congrArg Prod.fst e)),
    fluxForm_congr _ _
      (B' := formsAt (markedForms f γ ω ρ D.slotPair (v, i) c) (t, q)) _ fun s _ => ?_]
  · simp
  refine LinearMap.ext fun ξ => LinearMap.ext fun η => ?_
  simp only [formsAt_apply]
  unfold markedForms
  rw [hσ' s, hpi, hD]
  have hm : (τ s = (v, i) ∨ τ s = (w, j)) ↔ (s = (v, i) ∨ s = (w, j)) := by
    rw [show τ s = (v, i) ↔ s = (v, i) from by
        conv_lhs => rw [← hτi]
        exact τ.injective.eq_iff,
      show τ s = (w, j) ↔ s = (w, j) from by
        conv_lhs => rw [← hτj]
        exact τ.injective.eq_iff]
  by_cases hs : s = (v, i) ∨ s = (w, j)
  · rw [if_pos (hm.2 hs), if_pos hs]
    rcases hs with rfl | rfl
    · rw [hτi, hD, hτj]
    · rw [hτj, ← hD, slotPair_involutive D, hτi]
  rw [if_neg (mt hm.1 hs), if_neg hs, hblock, hblock]
  split_ifs with hin
  · simp only [Function.comp_apply, hτ, Equiv.swap_apply_self]
    rw [← hτ, hγ.rho_block ht hq _ _ (hblock s)]
  · simp only [colouringForms, Function.comp_apply, hσ' s]
    simp only [hτ, Equiv.swap_apply_self]
    exact hγ.colour.cross t ht _ _ s.1 (D.slotPair s).1 _ _ hin (hblock s)
      (hblock (D.slotPair s)) (ContinuousLinearMap.id ℝ _) (fun _ => ⟨rfl, rfl⟩) q hq
      (by simpa using hq) ξ η

/-- The sum at a marked edge and its two exchanges add up to zero. -/
theorem markedSum_add_exchange (hσ : IsBracketTensor σ) {D : Diagram (Fin m) Empty} {v w : Fin m}
    (hf : f.IsPairFace v w) {i j x y y' : Fin 3} (hD : D.slotPair (v, i) = (w, j)) (hx : x ≠ i)
    (hy : y ≠ j) (hy' : y' ≠ j) (hyy : y ≠ y') (W : (Fin m → R3) → ℝ) :
    markedSum f σ W γ ω ρ t (v, i) D q +
        markedSum f σ W γ ω ρ t (v, i) (exchange D (v, x) (w, y)) q +
      markedSum f σ W γ ω ρ t (v, i) (exchange D (v, x) (w, y')) q = 0 := by
  have hvw := hf.1
  have hne : ∀ k l : Fin 3, ((v, k) : Fin m × Fin 3) ≠ (w, l) := fun k l e =>
    hvw (congrArg Prod.fst e)
  set F : (Fin m × Fin 3 → κ) → ℝ := fun c => f.faceDensity (slotPair_involutive D)
    (mem_tailSlots_iff D) W (markedForms f γ ω ρ D.slotPair (v, i) c) t q with hF
  have hex : ∀ y, y ≠ j → markedSum f σ W γ ω ρ t (v, i) (exchange D (v, x) (w, y)) q =
      -∑ c, vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y)) *
        if c (v, i) = c (w, j) then F c else 0 := fun y hy => by
    set τ := Equiv.swap ((v, x) : Fin m × Fin 3) (w, y) with hτ
    have hτi : τ (v, i) = (v, i) := Equiv.swap_apply_of_ne_of_ne (by simp [hx.symm]) (hne _ _)
    have hτj : τ (w, j) = (w, j) :=
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hy.symm])
    have hpi : (exchange D (v, x) (w, y)).slotPair (v, i) = (w, j) := by
      have h := slotPair_exchange D (v, x) (w, y) (v, i)
      rw [← hτ, hτi, hD, hτj] at h
      exact h
    rw [markedSum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl κ)) _ _ fun c => ?_
    have hcc : (Equiv.arrowCongr τ (Equiv.refl κ) c) = c ∘ τ := funext fun s => by simp [hτ]
    have hc2 : (c ∘ τ) ∘ τ = c := funext fun s => by simp [hτ]
    have he := hγ.faceDensity_marked_exchange ht hq hf hD hx hy (c ∘ τ) W
    rw [← hτ, hc2] at he
    rw [hcc, hc2, hpi, Function.comp_apply, Function.comp_apply, hτi, hτj, he, hF]
    split_ifs <;> ring
  rw [hex y hy, hex y' hy']
  refine Eq.trans ?_ (sum_exchange_eq_zero hσ hvw hx hy hy' hyy F fun c c' hcc he he' => ?_)
  · rw [markedSum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD]
    ring
  · -- the rest does not see the colour of the marked edge
    simp only [hF, BlockMap.faceDensity, fluxDensity]
    refine congrArg (W _ * ·) (DFunLike.congr_fun (fluxForm_congr _ _ _ (fun s _ => ?_) _) _)
    refine LinearMap.ext fun ξ => LinearMap.ext fun η => ?_
    simp only [formsAt_apply]
    unfold markedForms
    by_cases hs : s = (v, i) ∨ s = D.slotPair (v, i)
    · rw [if_pos hs, if_pos hs]
    · have h1 := not_or.1 hs
      have h2 : c s = c' s ∧ c (D.slotPair s) = c' (D.slotPair s) :=
        ⟨hcc s h1.1 fun e => h1.2 (e.trans hD.symm),
          hcc _ (fun e => h1.2 (by rw [← e, slotPair_involutive D]))
            fun e => h1.1 (slotPair_involutive D |>.injective (e.trans hD.symm))⟩
      rw [if_neg hs, if_neg hs, colouringForms, colouringForms, h2.1, h2.2]

/-- **The cancellation at a marked edge**: summed over all connected graphs with an edge in the
two slots the face with this edge marked vanishes. -/
theorem sum_markedSum_eq_zero (hσ : IsBracketTensor σ) {v w : Fin m} (hf : f.IsPairFace v w)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.Connected) (i j : Fin 3)
    (W : (Fin m → R3) → ℝ) :
    ∑ D ∈ S with D.slotPair (v, i) = (w, j), markedSum f σ W γ ω ρ t (v, i) D q = 0 := by
  have hvw := hf.1
  set G : Diagram (Fin m) Empty → ℝ := fun D => markedSum f σ W γ ω ρ t (v, i) D q
  set 𝒟 := S.filter fun D => D.slotPair (v, i) = (w, j) with h𝒟
  obtain ⟨hxi, hy1, hy2, hyy⟩ := (by decide : ∀ i j : Fin 3, Equiv.swap 0 i 2 ≠ i ∧
    Equiv.swap 0 j 1 ≠ j ∧ Equiv.swap 0 j 2 ≠ j ∧ Equiv.swap 0 j 1 ≠ Equiv.swap 0 j 2) i j
  set x := Equiv.swap 0 i (2 : Fin 3)
  have hmem : ∀ y, y ≠ j → ∀ D ∈ 𝒟, exchange D (v, x) (w, y) ∈ 𝒟 := by
    intro y hy D hD
    simp only [h𝒟, Finset.mem_filter] at hD ⊢
    have hpi : (exchange D (v, x) (w, y)).slotPair (v, i) = (w, j) := by
      have e : Equiv.swap (v, x) (w, y) (v, i) = (v, i) :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hxi.symm]) (by simp [hvw])
      conv_lhs => rw [← e]
      rw [slotPair_exchange, hD.2,
        Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hy.symm])]
    have hc := (hS D).1 hD.1
    refine ⟨(hS _).2 ⟨hc.1, fun a b => Linked.conj_swap ?_ (hc.2 a b)⟩, hpi⟩
    have h := (exchange D (v, x) (w, y)).linked_pair (Sum.inl (v, i))
    rw [Vacuum.pair_inl, hpi] at h
    exact h
  have hterm : ∀ y, y ≠ j → ∑ D ∈ 𝒟, G (exchange D (v, x) (w, y)) = ∑ D ∈ 𝒟, G D :=
    fun y hy => Finset.sum_nbij' (fun D => exchange D (v, x) (w, y))
      (fun D => exchange D (v, x) (w, y)) (hmem y hy) (hmem y hy)
      (fun D _ => exchange_exchange D _ _) (fun D _ => exchange_exchange D _ _) fun D _ => rfl
  have h : ∑ D ∈ 𝒟, (G D + G (exchange D (v, x) (w, Equiv.swap 0 j 1)) +
      G (exchange D (v, x) (w, Equiv.swap 0 j 2))) = 0 :=
    Finset.sum_eq_zero fun D hD => hγ.markedSum_add_exchange ht hq hσ hf
      (Finset.mem_filter.1 hD).2 hxi hy1 hy2 hyy W
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hterm _ hy1, hterm _ hy2] at h
  linarith

/-- **The face of a pair.**  Summed over all connected graphs the colourings with exactly one seen
edge between the two vertices give zero. -/
theorem sum_oneSeen_eq_zero (hσ : IsBracketTensor σ) {v w : Fin m} (hf : f.IsPairFace v w)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.Connected)
    (W : (Fin m → R3) → ℝ) :
    ∑ D ∈ S, ∑ c, (if ∃! i, IsSeenEdge f D.slotPair c (v, i) then vertexWeight σ c else 0) *
      f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q = 0 := by
  have hone : ∀ D ∈ S, ∑ c, (if ∃! i, IsSeenEdge f D.slotPair c (v, i) then vertexWeight σ c
      else 0) * f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q =
      ∑ i : Fin 3, ∑ j : Fin 3, if D.slotPair (v, i) = (w, j)
        then markedSum f σ W γ ω ρ t (v, i) D q else 0 := by
    intro D _
    have hsplit : ∀ c : Fin m × Fin 3 → κ, (if ∃! i, IsSeenEdge f D.slotPair c (v, i)
        then vertexWeight σ c else 0) = ∑ i, if IsSeenEdge f D.slotPair c (v, i) ∧
        ∀ l, l ≠ i → ¬IsSeenEdge f D.slotPair c (v, l) then vertexWeight σ c else 0 := by
      intro c
      split_ifs with hc
      · obtain ⟨i, hsi, hu⟩ := hc
        rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun h => hl (hu l h.1)) (by simp),
          if_pos ⟨hsi, fun l hl hsl => hl (hu l hsl)⟩]
      · exact (Finset.sum_eq_zero fun i _ => if_neg fun h =>
          hc ⟨i, h.1, fun l hl => by_contra fun hne => h.2 l hne hl⟩).symm
    simp only [hsplit, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (D.slotPair (v, i)).1 = w
    · rw [hγ.sum_onlySeen_eq ht hq hf hi W, Finset.sum_eq_single (D.slotPair (v, i)).2
        (fun j _ hj => if_neg fun e => hj (by rw [e])) (by simp),
        if_pos (show D.slotPair (v, i) = (w, (D.slotPair (v, i)).2) from Prod.ext hi rfl)]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun e => hi (by rw [e])]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg, zero_mul]
      rintro ⟨h, -⟩
      have h1 := h.2.1
      rw [hf.first_eq f, hf.first_eq f v, if_neg hf.1, if_neg hi] at h1
      exact h.1 (Option.some_inj.1 h1)
  rw [Finset.sum_congr rfl hone, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_filter]
  exact hγ.sum_markedSum_eq_zero ht hq hσ hf hS i j W

end HasLoopShape

end StatementNotions.AxelrodSinger

end
