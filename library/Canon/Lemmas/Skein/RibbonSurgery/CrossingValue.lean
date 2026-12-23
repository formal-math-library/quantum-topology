/-
The value of a crossing is the sum of the values of its two smoothings.
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceValue
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# The relation of a crossing for the values of a transport

A crossing and its two smoothings are glued from the same old pieces and from three pairs of
ribbons in the ball.  Their values are contractions, so a linear relation between the tensors of
the three pairs of ribbons gives the relation between the values
(`Skein.RibbonSurgery.crossing_value_eq_add`).

## Main definitions and statements

* `Skein.RibbonSurgery.SmoothingPieces.oldMate`: the mating between old pieces.
* `Skein.RibbonSurgery.crossing_value_eq_add`: **the relation of a crossing**.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open SmoothingPieces

namespace SmoothingPieces

variable {n m : ℕ} {k : Fin 4 → Fin n ⊕ Fin m}

/-- The mating of the ends of old pieces with each other. -/
def oldMate (k : Fin 4 → Fin n ⊕ Fin m) (π : Fin 4 → Option (Fin 4)) :
    OldPiece k × Bool → Option (OldPiece k × Bool)
  | (Sum.inl x, β) => if x.1.isLeft then some (Sum.inl x, !β) else none
  | (Sum.inr _, false) => none
  | (Sum.inr d, true) => (π d).map fun d' => (Sum.inr d', true)

open Classical in
/-- The contraction of the pieces of a pairing, with the ribbons read at their ports. -/
theorem contraction_pieceMate {A : Type*} [CommRing A] [Fintype (OldPiece k)]
    (π : Fin 4 → Option (Fin 4)) (G : PortPairing)
    (K : OldPiece k ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) A) :
    contraction (pieceMate k π G) K = ∑ σ : OldPiece k × Bool → Fin 2,
      if ∀ e, e ∉ Set.range (fun d : Fin 4 => ((Sum.inr d, false) : OldPiece k × Bool)) →
          σ e = (oldMate k π e).elim 0 σ then
        (∏ p, K (Sum.inl p) (σ (p, false)) (σ (p, true))) *
          (K (Sum.inr 0) (σ (Sum.inr (G.port 0 false), false))
              (σ (Sum.inr (G.port 0 true), false)) *
            K (Sum.inr 1) (σ (Sum.inr (G.port 1 false), false))
              (σ (Sum.inr (G.port 1 true), false)))
      else 0 := by
  let b : Fin 2 × Bool ≃ Fin 4 :=
    ⟨fun x => G.port x.1 x.2, G.side, fun x => G.side_port x.1 x.2, G.port_side⟩
  refine (contraction_eq_sum (fun d : Fin 4 => ((Sum.inr d, false) : OldPiece k × Bool)) b
    (oldMate k π) (fun e => rfl) (fun e => ?_) (fun e he => ?_) K).trans ?_
  · simp [pieceMate, b, G.side_port]
  · obtain ⟨x | d, β⟩ := e
    · simp only [pieceMate, oldMate]
      split_ifs <;> rfl
    · cases β with
      | false => exact absurd ⟨d, rfl⟩ he
      | true => simp [pieceMate, oldMate, Option.map_map, Function.comp_def]
  · refine Finset.sum_congr (Finset.ext fun _ => by simp) fun σ _ => ?_
    split_ifs with h
    · rw [Fin.prod_univ_two]
      rfl
    · rfl

end SmoothingPieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : Set S} {T : Set (S × ℝ)} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {A : Type*} [CommRing A]
  {K : (ℝ × ℝ → S × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) A} {kv av : (ℝ × ℝ → S × ℝ) → A}
  {W : Set (S × ℝ) → A}

omit [T2Space S] in
/-- The value of the tangle glued from the pieces of a pairing. -/
theorem value_pieceMap (hK : IsStripTransport (I.prod 𝓘(ℝ, ℝ)) T K kv av)
    (hW : ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a → bandSystemSet c a ⊆ T →
      W (bandSystemSet c a) = (∏ i, kv (c i)) * ∏ j, av (a j))
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {e₀ : ℝ} {k : Fin 4 → Fin n ⊕ Fin m} [Fintype (OldPiece k)] {τ ε lam L : Fin 4 → ℝ}
    {π : Fin 4 → Option (Fin 4)} (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) {G : PortPairing}
    {θ : Fin 2 → ℝ → ℝ}
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (hcT : bandSystemSet c a ⊆ T) (hball : φ '' standardBall ⊆ T) :
    W (bandSystemSet c a \ φ '' standardBall ∪
        φ '' (G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) =
      contraction (pieceMate k π G)
        fun p => K (pieceMap c a φ e₀ k τ ε G θ p) (pieceLen k lam L π G p) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_margin hcut
  have hs := isSurgeryPieces_pieceMap hp hφ hcut hθ hρ0 hρ1 hρ
  have hsub : bandSystemSet c a \ φ '' standardBall ∪
      φ '' (G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ T := by
    refine union_subset (sdiff_subset.trans hcT) ((image_mono ?_).trans hball)
    intro P hP
    obtain ⟨r, ⟨u, σ⟩, hq, rfl⟩ := (mem_ribbon_union_iff G P).1 hP
    exact (G.mem_standardBall_iff r u σ hq.2).2 (abs_le.2 hq.1)
  obtain ⟨n', m', c', a', hbs, hset, hwin, hend, -, hval⟩ :=
    exists_isBandSystem_prod_eq_contraction hK hs.isPieceSystem (hs.iUnion_image.subset.trans hsub)
  obtain ⟨hpar, hT', -⟩ := isTangleParam_of_pieces hp hs.isPieceSystem hs.iUnion_image
    hs.old_or_mem hs.cover hs.free_end hbs hset hwin hend
  rw [← hval, ← hT']
  exact hW n' m' c' a' hpar (hT'.subset.trans hsub)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] in
/-- The ribbons of the crossing sweep out the standard crossing in the ball. -/
theorem straight_ribbon_union :
    PortPairing.straight.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      PortPairing.straight.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      ribbonCrossing ∩ standardBall := by
  have hflip : ∀ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (fun p : ℝ × ℝ => f (-p.1, p.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
        f '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro f
    ext P
    constructor <;> rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    · exact ⟨(-x, t), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ht⟩, rfl⟩
    · exact ⟨(-x, t), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ht⟩, by simp⟩
  rw [ribbonCrossing_inter_standardBall, ← hflip overRibbon, ← hflip underRibbon]
  rfl

/-- **The relation of a crossing.**  Let the functional `W` give every tangle in `T` the product
of the values of its bands, for a transport `K`.  Let three tangles be a crossing in the ball of
an immersed chart and its two smoothings.  If the matrices of the ribbons in the ball satisfy the
relation of the tensors, the functional satisfies the relation of the crossing. -/
theorem crossing_value_eq_add (hK : IsStripTransport (I.prod 𝓘(ℝ, ℝ)) T K kv av)
    (hW : ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a → bandSystemSet c a ⊆ T →
      W (bandSystemSet c a) = (∏ i, kv (c i)) * ∏ j, av (a j))
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ) (hball : φ '' standardBall ⊆ T)
    {Tp TA TB : Set (S × ℝ)} (hTp : Tp ⊆ T)
    (hpar : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ Tp = bandSystemSet c a ∧
      (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon))
    (hp : Tp ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hparA : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ TA = bandSystemSet c a)
    (hA : TA ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall))
    (houtA : Tp \ φ '' standardBall = TA \ φ '' standardBall)
    (hparB : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ TB = bandSystemSet c a)
    (hB : TB ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall))
    (houtB : Tp \ φ '' standardBall = TB \ φ '' standardBall)
    (hrel : ∀ (lam : Fin 4 → ℝ) (e : ℝ) (θP θA θB : Fin 2 → ℝ → ℝ), (∀ d, 0 < lam d) → |e| = 1 →
      (∀ r, IsSpeedChange (lam (PortPairing.straight.port r false))
        (lam (PortPairing.straight.port r true)) (θP r)) →
      (∀ r, IsSpeedChange (lam ((PortPairing.turn 2).port r false))
        (lam ((PortPairing.turn 2).port r true)) (θA r)) →
      (∀ r, IsSpeedChange (lam ((PortPairing.turn 3).port r false))
        (lam ((PortPairing.turn 3).port r true)) (θB r)) →
      ∀ i : Fin 4 → Fin 2,
      let M := fun (G : PortPairing) (θ : Fin 2 → ℝ → ℝ) (r : Fin 2) =>
        K (fun q => φ (G.ribbon r (θ r q.1, e * q.2)))
          (9 * (lam (G.port r false) + lam (G.port r true)) / 4)
      M PortPairing.straight θP 0 (i 0) (i 2) * M PortPairing.straight θP 1 (i 1) (i 3) =
        M (PortPairing.turn 2) θA 0 (i 2) (i 1) * M (PortPairing.turn 2) θA 1 (i 3) (i 0) +
        M (PortPairing.turn 3) θB 0 (i 3) (i 2) * M (PortPairing.turn 3) θB 1 (i 0) (i 1)) :
    W Tp = W TA + W TB := by
  classical
  obtain ⟨nA, mA, cA, aA, hpA, rfl⟩ := hparA
  obtain ⟨nB, mB, cB, aB, hpB, rfl⟩ := hparB
  obtain ⟨n, m, c, a, ko, ku, so, co, su, cu, e, hc, rfl, hco, hcu, he, hover, hunder⟩ :=
    exists_param_strips_same_sign hφ hpar hp hpA hA houtA hpB hB houtB
  obtain ⟨k, τ, ε, lam, L, π, hcut', -, -⟩ := exists_isRibbonCut hc hφ.injOn
    (hφ.disjoint_boundary.mono_left (image_subset_range _ _)) hco hcu he he hover hunder hp
  have hcut : IsRibbonCut c a φ (fun _ => e) k τ ε lam L π := by
    have hfun : (![e, e, e, e] : Fin 4 → ℝ) = fun _ => e := by
      funext d
      fin_cases d <;> rfl
    rwa [hfun] at hcut'
  let : Fintype (OldPiece k) := Fintype.ofFinite _
  obtain ⟨θP, hθP⟩ := exists_isSpeedChange hcut PortPairing.straight
  obtain ⟨θA, hθA⟩ := exists_isSpeedChange hcut (PortPairing.turn 2)
  obtain ⟨θB, hθB⟩ := exists_isSpeedChange hcut (PortPairing.turn 3)
  have hrel' := hrel lam e θP θA θB hcut.lam_pos he hθP hθA hθB
  have eP := value_pieceMap hK hW hc hφ hcut hθP hTp hball
  have eA := value_pieceMap hK hW hc hφ hcut hθA hTp hball
  have eB := value_pieceMap hK hW hc hφ hcut hθB hTp hball
  -- the three sets
  rw [straight_ribbon_union, ← hp, union_comm, inter_union_sdiff] at eP
  rw [show (PortPairing.turn 2).ribbon 0 = turnRibbon 2 1 from rfl,
    show (PortPairing.turn 2).ribbon 1 = turnRibbon 3 0 from rfl,
    ← ribbonASmoothing_inter_standardBall, ← hA, houtA, union_comm, inter_union_sdiff] at eA
  rw [show (PortPairing.turn 3).ribbon 0 = turnRibbon 3 2 from rfl,
    show (PortPairing.turn 3).ribbon 1 = turnRibbon 0 1 from rfl,
    ← ribbonBSmoothing_inter_standardBall, ← hB, houtB, union_comm, inter_union_sdiff] at eB
  rw [eP, eA, eB, contraction_pieceMate, contraction_pieceMate, contraction_pieceMate,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · refine Eq.trans ?_ (mul_add _ _ _)
    exact congrArg _ (hrel' fun d => σ (Sum.inr d, false))
  · rw [add_zero]

end RibbonSurgery

end Skein

end
