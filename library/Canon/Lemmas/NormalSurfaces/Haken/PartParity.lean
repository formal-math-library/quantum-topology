/-
The parities of a two-sided part are exact when the integral edge cocycles are.
-/
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# Parities of two-sided parts

Two sides of the pieces give every arc a sign at its corner.  On a closed set of pieces the sums of
these signs at the two ends of an edge differ by an integral edge cocycle, whose reduction modulo
two is the parity of the part.  So the parity of a part of two-sided coordinates is exact when
every integral edge cocycle is.

## Main results

* `NormalSurfaces.IsPieceSet.isExactCocycle_edgeParity`: parities of parts are exact.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}
  {R : Set (Fin n × Fin 10 × ℕ)}

/-- One on the one side, minus one on the other. -/
def sideValue (v : ZMod 2) : ℤ := if v = 0 then 1 else -1

open Classical in
/-- The sum of the signs of the arcs at a corner on pieces of the set. -/
noncomputable def signedArcs (x : Fin n × Fin 10 → ℕ) (R : Set (Fin n × Fin 10 × ℕ))
    (ν : Fin n × Fin 10 × ℕ → ZMod 2) (f : Fin n × Fin 4) (b : Fin 4) : ℤ :=
  ∑ k : Fin 10, ∑ j ∈ Finset.range (x (f.1, k)), if (f.1, k, j) ∈ R then
    (arcNumber k f.2 b : ℤ) * sideValue (ν (f.1, k, j) + layerReversal k b) else 0

variable {ν : Fin n × Fin 10 × ℕ → ZMod 2}

/-- Modulo two the signed arcs count the arcs of the part. -/
theorem signedArcs_cast (f : Fin n × Fin 4) (b : Fin 4) :
    (signedArcs x R ν f b : ZMod 2) = arcSum (piecePart x R) f b := by
  classical
  have hs : ∀ v, (sideValue v : ZMod 2) = 1 := by decide
  simp only [signedArcs, arcSum, piecePart, Nat.count_eq_card_filter_range, Int.cast_sum,
    Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp [hs]
  · simp

/-- The difference at the ends of an edge does not depend on the face at it. -/
theorem signedArcs_sub_eq (ho : ∀ t k, 7 ≤ k.val → x (t, k) = 0) (t : Fin n) {a a' i j : Fin 4}
    (hi : a ≠ i) (hj : a ≠ j) (hi' : a' ≠ i) (hj' : a' ≠ j) :
    signedArcs x R ν (t, a) i - signedArcs x R ν (t, a) j =
      signedArcs x R ν (t, a') i - signedArcs x R ν (t, a') j := by
  classical
  simp only [signedArcs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => ?_
  have hk : k.val < 7 := by
    by_contra h
    simp [ho t k (not_lt.1 h)] at hl
  split_ifs with h
  · exact (by decide +kernel : ∀ (k : Fin 10) (v : ZMod 2) (a a' i j : Fin 4), k.val < 7 →
      a ≠ i → a ≠ j → a' ≠ i → a' ≠ j →
      (arcNumber k a i : ℤ) * sideValue (v + layerReversal k i) -
          (arcNumber k a j : ℤ) * sideValue (v + layerReversal k j) =
        (arcNumber k a' i : ℤ) * sideValue (v + layerReversal k i) -
          (arcNumber k a' j : ℤ) * sideValue (v + layerReversal k j))
      k (ν (t, k, l)) a a' i j hk hi hj hi' hj'
  · rfl

/-- The pieces with an arc at a corner are numbered by their arcs. -/
theorem signedArcs_eq_sum (hc : IsCompatible x) {t : Fin n} {a b : Fin 4} (W : ℕ → ℤ)
    (hW : ∀ p i, p.1 = t → IsPieceArc x p a b i →
      (p ∈ R → W i = sideValue (ν p + layerReversal p.2.1 b)) ∧ (p ∉ R → W i = 0)) :
    signedArcs x R ν (t, a) b = ∑ i ∈ Finset.range (arcSum x (t, a) b), W i := by
  classical
  let S : Finset (Σ _ : Fin 10, ℕ) := (Finset.univ.sigma fun k => Finset.range (x (t, k))).filter
    fun s => arcNumber s.1 a b = 1
  have hmem : ∀ s ∈ S, IsPieceArc x (t, s.1, s.2) a b (pieceLayer x t s.1 s.2 b) := fun s hs => by
    simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_range] at hs
    exact ⟨hs.1, hs.2, rfl⟩
  have hsum : signedArcs x R ν (t, a) b =
      ∑ s ∈ S, if (t, s.1, s.2) ∈ R then sideValue (ν (t, s.1, s.2) + layerReversal s.1 b)
        else 0 := by
    rw [Finset.sum_filter, signedArcs, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases (by decide : ∀ (k : Fin 10) (a b : Fin 4), arcNumber k a b = 0 ∨ arcNumber k a b = 1)
      s.1 a b with h | h <;> simp [h]
  rw [hsum]
  refine Finset.sum_nbij (fun s => pieceLayer x t s.1 s.2 b) (fun s hs => ?_)
    (fun s hs r hr e => ?_) (fun i hi => ?_) fun s hs => ?_
  · exact Finset.mem_range.2 (hmem s hs).lt_arcSum
  · have h := hmem r hr
    rw [← show pieceLayer x t s.1 s.2 b = pieceLayer x t r.1 r.2 b from e] at h
    have := hc.isPieceArc_inj (hmem s hs) h rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact Sigma.ext this.1 (heq_of_eq this.2)
  · obtain ⟨⟨t', k, j⟩, rfl, hj, hk, hi'⟩ :=
      hc.exists_isPieceArc (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    exact ⟨⟨k, j⟩, Finset.mem_coe.2 (by simp [S, hk, hj]), hi'⟩
  · obtain ⟨h₁, h₂⟩ := hW _ _ rfl (hmem s hs)
    split_ifs with h
    · exact (h₁ h).symm
    · exact (h₂ h).symm

/-- **Glued faces have the same signed arcs.** -/
theorem signedArcs_glued (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R)
    (hν : ∀ p q a b i, a ≠ b → IsPieceArc x p a b i → q.1 = (g.partner (p.1, a)).1 →
      IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
        ν p + layerReversal p.2.1 b = ν q + layerReversal q.2.1 (g.vertexMap (p.1, a) b))
    {f : Fin n × Fin 4} {b : Fin 4} (hb : b ≠ f.2) :
    signedArcs x R ν f b = signedArcs x R ν (g.partner f) (g.vertexMap f b) := by
  classical
  obtain ⟨t, a⟩ := f
  let F : Fin n × Fin 10 × ℕ → ℤ := fun p =>
    if p ∈ R then sideValue (ν p + layerReversal p.2.1 b) else 0
  let W : ℕ → ℤ := fun i =>
    if h : i < arcSum x (t, a) b then F (hc.exists_isPieceArc h).choose else 0
  have hWF : ∀ p i, p.1 = t → IsPieceArc x p a b i → W i = F p := by
    intro p i ht hp
    have h : i < arcSum x (t, a) b := ht ▸ hp.lt_arcSum
    obtain ⟨e₁, e₂⟩ := (hc.exists_isPieceArc h).choose_spec
    simp only [W, dif_pos h]
    rw [hc.isPieceArc_inj e₂ hp (e₁.trans ht.symm)]
  rw [signedArcs_eq_sum hc W fun p i ht hp => ⟨fun h => by rw [hWF p i ht hp]; simp [F, h],
      fun h => by rw [hWF p i ht hp]; simp [F, h]⟩,
    signedArcs_eq_sum hc W fun q i hq hqa => ?_, hx (t, a) b]
  have hi : i < arcSum x (t, a) b := by
    rw [hx (t, a) b]
    have h := hqa.lt_arcSum
    rwa [hq] at h
  obtain ⟨p, rfl, hp⟩ := hc.exists_isPieceArc hi
  rw [hWF p i rfl hp]
  have hiff := hR p q ⟨a, b, i, Ne.symm hb, hp, hq, hqa⟩
  simp only [F, hiff, hν p q a b i (Ne.symm hb) hp hq hqa]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- **The parity of a part of two-sided coordinates is exact** when the integral edge cocycles
are. -/
theorem IsPieceSet.isExactCocycle_edgeParity (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) = 0) (hco : g.IsCoorientable x)
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (hR : IsPieceSet g x R) : IsExactCocycle g (edgeParity (piecePart x R)) := by
  obtain ⟨ν, hν⟩ := hco
  let c : Fin n → Fin 4 → Fin 4 → ℤ := fun t i j =>
    signedArcs x R ν (t, thirdCorner i j) i - signedArcs x R ν (t, thirdCorner i j) j
  have h3 : ∀ i j : Fin 4, thirdCorner i j ≠ i ∧ thirdCorner i j ≠ j := by decide
  have hface : ∀ t {a i j : Fin 4}, a ≠ i → a ≠ j →
      c t i j = signedArcs x R ν (t, a) i - signedArcs x R ν (t, a) j :=
    fun t a i j hi hj => signedArcs_sub_eq ho t (h3 i j).1 (h3 i j).2 hi hj
  obtain ⟨u, hu, hux⟩ := hex c
    { add := fun t i j k => by
        obtain ⟨a, hai, haj, hak⟩ :=
          (by decide : ∀ i j k : Fin 4, ∃ a, a ≠ i ∧ a ≠ j ∧ a ≠ k) i j k
        rw [hface t hai haj, hface t haj hak, hface t hai hak]
        ring
      glued := fun f i j hi hj => by
        have hne : ∀ b, b ≠ f.2 → (g.partner f).2 ≠ g.vertexMap f b := fun b hb =>
          g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hb.symm
        rw [hface f.1 hi.symm hj.symm, hface _ (hne i hi) (hne j hj),
          ← signedArcs_glued hc hx hR hν hi, ← signedArcs_glued hc hx hR hν hj] }
  refine ⟨fun t i => (u t i : ZMod 2), fun f i hi => by simp only [hu f i hi], fun t i j => ?_⟩
  rw [← Int.cast_sub, ← hux t i j, hface t (h3 i j).1 (h3 i j).2, Int.cast_sub, signedArcs_cast,
    signedArcs_cast, edgeParity_eq _ t (h3 i j).1 (h3 i j).2]
  by_cases h : i = j
  · rw [if_pos h, h, sub_self, Nat.cast_zero]
  · rw [if_neg h, Nat.cast_add, CharTwo.sub_eq_add]

end NormalSurfaces
