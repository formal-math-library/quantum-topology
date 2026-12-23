/-
Numbers on labelled tetrahedra pulled back to a gluing folded onto them.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Manifold3.SphereRecognition

/-!
# Numbers pulled back along a fold

A gluing folds onto labelled tetrahedra when glued faces go to faces with the same labels, as the
double of a complex does.  Numbers of discs that agree on common edges then give flat coordinates
on the gluing, and sides of the discs that agree at common points of the edges give a choice of
sides there.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.flatSet`, `IsEdgeSideChoice`.
* `NormalSurfaces.Retriangulate.IsLabelledNumbers.isFlatCoordinates_fold`.
* `NormalSurfaces.Haken.Hierarchy.IsEdgeSideChoice.exists_isSideChoice_fold`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface TetrahedralGluing
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

variable {τ : Type} {N : ℕ}

/-- The flat discs of numbers, as a set of the space of the list. -/
def flatSet {d : ℕ × List (List ℕ)} (V : τ → Fin 4 → Fin (d.1 + 1)) (x : τ × Fin 10 → ℕ) :
    Set (Manifold3.tetrahedraSpace d) :=
  {p | ∃ t, ∃ y : stdSimplex ℝ (Fin 4), y ∈ flatBand x t {0} ∧
    placeMap V t y = (p : Fin (d.1 + 1) → ℝ)}

/-- Sides of the flat discs that agree at every common point on an edge. -/
def IsEdgeSideChoice (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (ν : τ × Fin 7 × ℕ → Bool) :
    Prop :=
  ∀ t u (k k' : Fin 7) (j j' : ℕ) (y y' : stdSimplex ℝ (Fin 4)) (b b' : Fin 4),
    j < x (t, k.castLE (by norm_num)) → j' < x (u, k'.castLE (by norm_num)) →
    y ∈ flatPiece x t k j → y' ∈ flatPiece x u k' j' → placeMap V t y = placeMap V u y' →
    (Finset.univ.filter fun a => (y : Fin 4 → ℝ) a ≠ 0).card ≤ 2 → (y : Fin 4 → ℝ) b ≠ 0 →
    V t b = V u b' →
      xor (decide (b ∈ separatedCorners k)) (ν (t, k, j)) =
        xor (decide (b' ∈ separatedCorners k')) (ν (u, k', j'))

end NormalSurfaces.Haken.Hierarchy

namespace NormalSurfaces.Retriangulate

variable {σ τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}
  {g : TetrahedralGluing σ} {π : σ → τ}
  (hπ : ∀ f b, b ≠ f.2 → V (π (g.partner f).1) (g.vertexMap f b) = V (π f.1) b)

include hπ

/-- **Numbers on the labels are flat coordinates upstairs.** -/
theorem IsLabelledNumbers.isFlatCoordinates_fold (hx : IsLabelledNumbers V x) :
    IsFlatCoordinates g fun p => x (π p.1, p.2) where
  compatible s := hx.numbers.compatible (π s)
  octagon s := hx.numbers.octagon (π s)
  matching := by
    rintro ⟨s, a⟩ b
    show arcSum x (π s, a) b =
      arcSum x (π (g.partner (s, a)).1, (g.partner (s, a)).2) (g.vertexMap (s, a) b)
    rcases eq_or_ne b a with rfl | hb
    · have h0 : ∀ (k : Fin 10) (c : Fin 4), arcNumber k c c = 0 := by decide
      rw [g.vertexMap_self (s, b)]
      simp [arcSum, h0]
    obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ := (by decide : ∀ a b : Fin 4, b ≠ a →
      ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d) a b hb
    set ρ := g.vertexMap (s, a)
    have hρ : ρ a = (g.partner (s, a)).2 := g.vertexMap_self (s, a)
    have key : ∀ p q : Fin 4, p ≠ q → p ≠ a → q ≠ a →
        arcSum x (π s, a) p + arcSum x (π s, a) q =
          arcSum x (π (g.partner (s, a)).1, (g.partner (s, a)).2) (ρ p) +
            arcSum x (π (g.partner (s, a)).1, (g.partner (s, a)).2) (ρ q) := fun p q hpq hp hq => by
      have e := hx.edgeGaps_eq _ _ p q _ _ (hπ (s, a) p hp).symm (hπ (s, a) q hq).symm
      rw [edgeGaps_eq_arcSum hpq hp.symm hq.symm,
        edgeGaps_eq_arcSum (c := (g.partner (s, a)).2) (ρ.injective.ne hpq)
          (hρ ▸ ρ.injective.ne hp.symm) (hρ ▸ ρ.injective.ne hq.symm)] at e
      simp only [] at e ⊢
      omega
    have h1 := key b c hcb.symm hb hca
    have h2 := key b d hdb.symm hb hda
    have h3 := key c d hcd hca hda
    omega

end NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

variable {σ τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}
  {g : TetrahedralGluing σ} {π : σ → τ}
  (hπ : ∀ f b, b ≠ f.2 → V (π (g.partner f).1) (g.vertexMap f b) = V (π f.1) b)

include hπ

/-- Glued points have one image. -/
theorem placeMap_partner (s : σ) (a : Fin 4) {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) a = 0) :
    placeMap V (π (g.partner (s, a)).1) (permPoint (g.vertexMap (s, a)) y) =
      placeMap V (π s) y := by
  funext v
  simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (g.vertexMap (s, a))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [permPoint_apply]
  rcases eq_or_ne c a with rfl | hc
  · simp [hy]
  · rw [hπ (s, a) c hc]

/-- **Sides that agree on edges give sides upstairs.** -/
theorem IsEdgeSideChoice.exists_isSideChoice_fold (hx : IsLabelledNumbers V x)
    {ν : τ × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V x ν) :
    ∃ μ, IsSideChoice g (fun p => x (π p.1, p.2)) μ := by
  have hz := hx.isFlatCoordinates_fold hπ
  refine ⟨fun p => if h : p.2.1.val < 7 then
      (if ν (π p.1, ⟨p.2.1.val, h⟩, p.2.2) then 1 else 0) else 0, ?_⟩
  rintro ⟨s, k, j⟩ ⟨s', k', j'⟩ a b i hab hp (rfl : s' = _) hq
  have h7 : ∀ {s : σ} {k : Fin 10} {j : ℕ}, j < x (π s, k) → k.val < 7 := fun {s k j} hj => by
    by_contra h
    have := hx.numbers.octagon (π s) k (not_lt.1 h)
    omega
  obtain ⟨k, rfl⟩ : ∃ l : Fin 7, l.castLE (by norm_num) = k := ⟨⟨k.val, h7 hp.1⟩, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ l : Fin 7, l.castLE (by norm_num) = k' := ⟨⟨k'.val, h7 hq.1⟩, rfl⟩
  simp only [Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta]
  set ρ := g.vertexMap (s, a)
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  set G : ℝ := Nat.cast (edgeGaps (fun p : σ × Fin 10 => x (π p.1, p.2)) s b c) with hG
  have hlt : (i : ℝ) + 1 < G := by
    have h := hp.lt_arcSum
    rw [hG, edgeGaps_eq_arcSum hcb.symm hab hca.symm]
    exact_mod_cast (by simp only at h; omega)
  have hi0 : (0 : ℝ) < i + 1 := by positivity
  set r : ℝ := (i + 1) / G
  have hr : r < 1 := (div_lt_one (hi0.trans hlt)).2 hlt
  have hr0 : 0 < r := div_pos hi0 (hi0.trans hlt)
  let y : stdSimplex ℝ (Fin 4) := ⟨Pi.single b (1 - r) + Pi.single c r, fun d => by
    rcases eq_or_ne d b with rfl | hd
    · simp [hcb.symm, hr.le]
    · rcases eq_or_ne d c with rfl | hd'
      · simp [hd, hr0.le]
      · simp [hd, hd'],
    by simp [Finset.sum_add_distrib]⟩
  have hyv : ∀ d, (y : Fin 4 → ℝ) d = (if d = b then 1 - r else 0) + if d = c then r else 0 :=
    fun d => by
      show (Pi.single b (1 - r) + Pi.single c r : Fin 4 → ℝ) d = _
      simp [Pi.single_apply]
  have hya : (y : Fin 4 → ℝ) a = 0 := by rw [hyv, if_neg hab, if_neg hca.symm, add_zero]
  have hyb : (y : Fin 4 → ℝ) b ≠ 0 := by
    rw [hyv, if_pos rfl, if_neg hcb.symm]
    linarith
  have hlev : cornerLevel (fun p : σ × Fin 10 => x (π p.1, p.2)) s b y = i + 1 := by
    simp only [cornerLevel, hyv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, edgeGaps_self, Nat.cast_zero, mul_zero,
      zero_add]
    exact div_mul_cancel₀ _ (hi0.trans hlt).ne'
  have hy0 : discLevel (fun p : σ × Fin 10 => x (π p.1, p.2)) s k y - (j + 1) = 0 := by
    rw [hz.discLevel_face hp hya, hlev]
    simp [signedBy]
  have hy0' : discLevel (fun p : σ × Fin 10 => x (π p.1, p.2)) (g.partner (s, a)).1 k'
      (permPoint ρ y) - (j' + 1) = 0 := by
    rw [hz.discLevel_partner hab.symm hp hq hya, hy0]
    simp [signedBy]
  have key := hν (π s) (π (g.partner (s, a)).1) k k' j j' y (permPoint ρ y) b (ρ b) hp.1 hq.1
    ((mem_flatPiece_iff).2 (sub_eq_zero.1 hy0)) ((mem_flatPiece_iff).2 (sub_eq_zero.1 hy0'))
    (placeMap_partner hπ s a hya).symm
    (le_trans (Finset.card_le_card (t := {b, c}) fun d hd => by
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [hyv, h.1, h.2] at hd) Finset.card_le_two) hyb (hπ (s, a) b hab.symm).symm
  have hsep : ∀ {k : Fin 7} {a b : Fin 4}, arcNumber (k.castLE (by norm_num)) a b = 1 → b ≠ a →
      decide (b ∈ separatedCorners k) = decide (layerReversal (k.castLE (by norm_num)) b = 0) :=
    fun {k a b} h hb => decide_eq_decide.2
      (by simpa using separatedCorners_of_arcNumber k a b b h hb)
  rw [hsep hp.2.1 hab.symm, hsep hq.2.1 (g.vertexMap_self (s, a) ▸ ρ.injective.ne hab.symm)] at key
  exact (by decide : ∀ (P Q : Bool) (u v : ZMod 2),
    xor (decide (u = 0)) P = xor (decide (v = 0)) Q →
    (if P then (1 : ZMod 2) else 0) + u = (if Q then 1 else 0) + v) _ _ _ _ key

end NormalSurfaces.Haken.Hierarchy
