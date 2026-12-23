import Canon.Lemmas.Soergel.Singular.Hochschild.Strands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelFlags
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelSum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RaiseNaturality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Slots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebComplex

/-!
# Flags at the closing edge

If the strands of the closing edge are split into strands of colour one, then the homology of the
closed webs of a coloured braid word becomes a sum of copies, in shifted internal degrees.

## Main results

* `WebsterWilliamson.LevelWebs.finrank_homology_flagsAt_closingEdge`: its dimension.
* `WebsterWilliamson.LevelWebs.finrank_homology_closed_eq`: the dimension before the strands are
  split is determined by it.
-/

open Braid Soergel

noncomputable section

universe w

namespace WebsterWilliamson.LevelWebs

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The strands of the closing edge are the slots of the cable. -/
theorem blockExponents_closingEdge (h : Singular.endColours w μ = μ) (I : Levels μ w) :
    blockExponents (cableBlock μ rfl) =
      blockExponents (((closed : LevelWebs μ w).web I).edge (0 : Fin (2 * w.length + 1))) := by
  have h₀ (a : Fin (2 * w.length + 1)) (ha : a = 0 ∨ a + 1 = 0) :
      wordColours μ w (fun t ↦ I t) a = μ := by
    obtain rfl | ha := ha
    · exact wordColours_letterStart μ w _ 0
    · obtain rfl : a = letterStart w (Fin.last _) := by
        by_contra h
        have := congr(($ha : ℕ))
        rw [Fin.val_add_one, if_neg (mt (·.trans (Fin.ext rfl)) h)] at this
        exact Nat.succ_ne_zero _ this
      rw [wordColours_letterStart, Fin.val_last, List.take_length, h]
  have h₁ : {c | ∃ a : Fin (2 * w.length + 1), (a = 0 ∨ a + 1 = 0) ∧
      c ∈ colourStarts (wordColours μ w (fun t ↦ I t) a)} = colourStarts μ :=
    Set.ext fun c ↦ ⟨fun ⟨a, ha, hc⟩ ↦ h₀ a ha ▸ hc, fun hc ↦
      ⟨0, .inl rfl, (h₀ 0 (.inl rfl)).symm ▸ hc⟩⟩
  refine blockExponents_congr fun i j ↦ ?_
  rw [← intervals_colourStarts_eq_iff, ← h₁]
  rfl

variable {k K : Type} [Field k] [Field K] {T : FlagTheory.{w} k K} (D : T.PivotImage)
  (G : T.Grading)

/-- The homology of the closed webs after the strands of the closing edge are split. -/
theorem finrank_homology_flagsAt_closingEdge (h : Singular.endColours w μ = μ)
    [∀ (I : Levels μ w) p, Module.Finite K (G.piece ((closed.web I).stack k) p)] (p b : ℤ) :
    Module.finrank K (((closed : LevelWebs μ w).flagsAt closingEdge).homology D G p b) =
      ∑ e : blockExponents (cableBlock μ rfl), Module.finrank K
        ((closed : LevelWebs μ w).homology D G (p - 2 * ∑ i, (e.1 i : ℤ)) b) := by
  let Z : LevelWebs μ w := closed
  let φ (I : Levels μ w) : (blockExponents (cableBlock μ rfl) → T.H ((Z.web I).stack k)) ≃ₗ[K]
      T.H (((Z.flagsAt closingEdge).web I).stack k) :=
    .ofBijective (T.edgeMap (Z.web I) (0 : Fin (2 * w.length + 1)) _)
      (T.bijective_edgeMap (blockExponents_closingEdge h I))
  have h₁ {t} {I J : Levels μ w} (h : I.IsNext t J) (y) :
      ((Z.flagsAt closingEdge).move h).lower T (φ I y) =
        φ J fun e ↦ (Z.move h).lower T (y e) :=
    (Z.move h).lower_edgeMap rfl (closingEdge.left_notMem h) (closingEdge.right_notMem h) T _ y
  have h₂ {t} {I J : Levels μ w} (h : I.IsNext t J) (y) :
      ((Z.flagsAt closingEdge).move h).raise D (φ J y) =
        φ I fun e ↦ (Z.move h).raise D (y e) :=
    (Z.move h).raise_edgeMap D rfl (closingEdge.left_notMem h) (closingEdge.right_notMem h) _ y
  have h₃ (t I J) (y : blockExponents (cableBlock μ rfl) → T.H ((Z.web I).stack k)) :
      (Z.flagsAt closingEdge).letterMap D t I J (φ I y) =
        φ J fun e ↦ Z.letterMap D t I J (y e) :=
    letterMap_apply_eq (φ := fun I ↦ (φ I).toLinearMap) h₁ h₂ t I J y
  have h₄ (I p) (y : blockExponents (cableBlock μ rfl) → T.H ((Z.web I).stack k)) :
      φ I y ∈ G.piece (((Z.flagsAt closingEdge).web I).stack k) p ↔
        ∀ e, y e ∈ G.piece ((Z.web I).stack k) (p - 2 * ∑ i, (e.1 i : ℤ)) :=
    G.edgeMap_mem_iff (blockExponents_closingEdge h I)
  exact finrank_levelHomology_eq_sum φ h₃ h₄ p b

/-- The homology of the closed webs is determined by the one after the strands of the closing edge
are split. -/
theorem finrank_homology_closed_eq (h : Singular.endColours w μ = μ)
    [∀ (I : Levels μ w) p, Module.Finite K (G.piece ((closed.web I).stack k) p)] {b p₀ : ℤ}
    (hG : ∀ (I : Levels μ w), ∀ p < p₀, G.piece ((closed.web I).stack k) p = ⊥) {g : ℤ → ℕ}
    (hg : ∀ p < p₀, g p = 0)
    (hsum : ∀ p, Module.finrank K
      (((closed : LevelWebs μ w).flagsAt closingEdge).homology D G p b) =
        ∑ e : blockExponents (cableBlock μ rfl), g (p - 2 * ∑ i, (e.1 i : ℤ))) (p : ℤ) :
    Module.finrank K ((closed : LevelWebs μ w).homology D G p b) = g p := by
  obtain ⟨c, hc⟩ := (Set.finite_range (Levels.shift (μ := μ) (w := w))).bddBelow
  refine congrFun (eq_of_sum_sub_eq (deg := fun e : blockExponents (cableBlock μ rfl) ↦
    2 * ∑ i, (e.1 i : ℤ)) (e₀ := ⟨0, mem_blockExponents.2 fun _ ↦ Nat.zero_le _⟩)
    (f := fun p ↦ Module.finrank K ((closed : LevelWebs μ w).homology D G p b))
    (p₀ := min p₀ (p₀ + c)) (by simp) (fun e he ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ hg p (hp.trans_le (min_le_left _ _))) fun p ↦
      (finrank_homology_flagsAt_closingEdge D G h p b).symm.trans (hsum p)) p
  · by_contra! h'
    refine he (Subtype.ext (funext fun x ↦ ?_))
    have := Finset.single_le_sum (f := fun i ↦ (e.1 i : ℤ)) (fun i _ ↦ Int.natCast_nonneg _)
      (Finset.mem_univ x)
    change e.1 x = 0
    omega
  · have := subsingleton_levelHomology (f := (closed : LevelWebs μ w).letterMap D)
      (P := fun I ↦ G.piece (((closed : LevelWebs μ w).web I).stack k)) (p := p) (b := b) fun I ↦
        hG I _ (by
          have := hc ⟨I, rfl⟩
          have := hp.trans_le (min_le_right _ _)
          omega)
    exact Module.finrank_zero_of_subsingleton

end WebsterWilliamson.LevelWebs
