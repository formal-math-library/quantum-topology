/-
Least coordinates of a class without proper split.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedSummands
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.OppositeNaming
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SubNaming

/-!
# Least coordinates are indecomposable

Fix a kind of coordinates that meets every split and every division of its members, for example
all of them or those with an odd count on a fixed path.  A split of least defect among all proper
ones can be taken with a connected part of this kind, so connected least coordinates without such
a split are an indecomposable solution.

## Main results

* `LowDimensionalTopology.Tower.IsLeastAmong.isIndecomposableSolution_of_split`.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.IsLeastAmong

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ} {C : ∀ M : ℕ, State g M → Prop}

/-- **Least coordinates are indecomposable** when no least split has a connected part of a kind
that meets every split and every division of its members. -/
theorem isIndecomposableSolution_of_split (hx : IsLeastAmong g κ C x) (hκ : IsEdgePlaced g κ)
    (hrev : g.HasNoReversedEdge) (hstable : IsRegluingStable hκ C hx.matching)
    (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
    (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
        IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (P : (Fin n × Fin 10 → ℕ) → Prop)
    (hpick : ∀ y, y ≤ x → (∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) →
      P y ∨ P (x - y))
    (hpart : ∀ z, z ≤ x → ∀ R, IsPieceSet g z R → P z →
      P (NormalSurfaces.piecePart z R) ∨ P (NormalSurfaces.piecePart z Rᶜ))
    (hsplit : ∀ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ), N.IsSummand z →
      z ≤ x → z ≠ 0 → z ≠ x → g.IsConnectedCoordinates z → P z →
      (∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b)) →
      (∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
        0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
          N.defect ≤ M.defect) → False) :
    IsIndecomposableSolution g.matchingEquations x := by
  classical
  have hx0 : x ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := hcon.1
    simp [e] at hi
  refine ⟨hx0, (g.solvesAll_matchingEquations_iff x).2 hx.matching, fun y hy hyx => ?_⟩
  by_contra hne
  rw [not_or] at hne
  have hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk =>
    (hx.octagonFree t k hk).trans_le zero_le_one
  have hpos : ∀ {w}, w ≤ x → w ≠ 0 → 0 < Nat.card (CellFlag w) := fun hw hw0 =>
    Nat.card_pos_iff.2 ⟨nonempty_cellFlag (hx.compatible.mono hw) hw0, inferInstance⟩
  -- proper splits
  let D : ℕ → ℕ → Prop := fun d c => ∃ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ),
    z ≤ x ∧ P z ∧ N.IsSummand z ∧
      (∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b)) ∧
      0 < Nat.card (CellFlag z) ∧ Nat.card (CellFlag z) < Nat.card (CellFlag x) ∧
      N.defect = d ∧ Nat.card (CellFlag z) = c
  have hside : ∀ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ), z ≤ x → N.IsSummand z →
      (∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b)) →
      0 < Nat.card (CellFlag z) → Nat.card (CellFlag z) < Nat.card (CellFlag x) →
      ∃ c, D N.defect c := by
    intro N z hzx hz hgz h0 hlt
    rcases hpick z hzx hgz with hPz | hPr
    · exact ⟨_, N, z, hzx, hPz, hz, hgz, h0, hlt, rfl, rfl⟩
    have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
    have hsum := card_cellFlag_add z (x - z)
    rw [hrest] at hsum
    have hgr : ∀ f b, arcSum (x - z) f b = arcSum (x - z) (g.partner f) (g.vertexMap f b) :=
      fun f b => by
        have h := hx.matching f b
        rw [← hrest, arcSum_add, arcSum_add, hgz f b] at h
        omega
    exact ⟨_, oppositeNaming N, x - z, fun i => Nat.sub_le (x i) (z i), hPr,
      isSummand_oppositeNaming hz hzx, hgr, by omega, by omega, defect_oppositeNaming N, rfl⟩
  have hD : ∃ d, ∃ c, D d c := by
    have hgy := (g.solvesAll_matchingEquations_iff y).1 hy
    obtain ⟨N, z, hzx, hz, hgz, hcard, -⟩ :=
      exists_leastNaming hrev hx.compatible hoct hx.matching hgy hyx
    have hrest : y + (x - y) = x := funext fun i => Nat.add_sub_cancel' (hyx i)
    have hsum := card_cellFlag_add y (x - y)
    rw [hrest] at hsum
    have := hpos (w := x - y) (fun i => Nat.sub_le (x i) (y i))
      fun e => hne.2 (by rw [e, add_zero] at hrest; exact hrest)
    exact ⟨_, hside N z hzx hz hgz (hcard ▸ hpos hyx hne.1) (by omega)⟩
  -- of least defect, and then least
  obtain ⟨d, ⟨c, hdc⟩, hdmin⟩ : ∃ d, (∃ c, D d c) ∧ ∀ d', (∃ c, D d' c) → d ≤ d' :=
    ⟨_, Nat.find_spec hD, fun _ h => Nat.find_min' hD h⟩
  obtain ⟨c₀, hc₀, hcmin⟩ : ∃ c₀, D d c₀ ∧ ∀ c', D d c' → c₀ ≤ c' :=
    ⟨_, Nat.find_spec ⟨c, hdc⟩, fun _ h => Nat.find_min' _ h⟩
  clear hdc c
  obtain ⟨N, z, hzx, hPz, hz, hgz, hzpos, hzlt, hd, hc⟩ := hc₀
  have hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), w ≤ x → M.IsSummand w →
      (∀ f b, arcSum w f b = arcSum w (g.partner f) (g.vertexMap f b)) →
      0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
        N.defect ≤ M.defect ∧
          (M.defect ≤ N.defect → P w → Nat.card (CellFlag z) ≤ Nat.card (CellFlag w)) :=
    fun M w hw hM hgw h0 hlt => by
      have hle : d ≤ M.defect := hdmin _ (hside M w hw hM hgw h0 hlt)
      refine ⟨hd.trans_le hle, fun hle' hPw => hc.trans_le (hcmin _ ?_)⟩
      exact ⟨M, w, hw, hPw, hM, hgw, h0, hlt, le_antisymm (hle'.trans_eq hd) hle, rfl⟩
  have hzne : z ≠ x := fun e => hzlt.ne (e ▸ rfl)
  have hleast' : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
        N.defect ≤ M.defect := fun M w hM h0 hlt => by
    obtain ⟨w', hw'x, hw', hgw'⟩ := M.exists_isSummand hx.compatible hoct
    have e : Nat.card (CellFlag w') = Nat.card (CellFlag w) :=
      (hw'.card_names 0).symm.trans (hM.card_names 0)
    exact (hleast M w' hw'x hw' hgw' (e ▸ h0) (e ▸ hlt)).1
  obtain ⟨-, hinfz⟩ := hx.develops_summand hκ hstable hcon hG hexact hint hz hgz
    fun M w hw e => hleast' M w hw (e ▸ hzpos) (e ▸ hzlt)
  have hzc := hx.compatible.mono hzx
  have hzo : ∀ t k, 7 ≤ k.val → z (t, k) ≤ 1 := fun t k hk => (hzx _).trans (hoct t k hk)
  -- connected
  have hzcon : g.IsConnectedCoordinates z := by
    by_contra hn
    obtain ⟨ψ⟩ := (Nat.card_pos_iff.1 hzpos).1
    obtain ⟨R, hR, hlt, hns⟩ := exists_isPieceSet_not_isSpherical hzc hzo hgz
      (fun hs => hinfz hzx hzne (liftFlag ψ 1)
        (finite_class_of_isSpherical hκ.mul_partner hκ hgz hs _)) hn
    have hw0 : NormalSurfaces.piecePart z R ≠ 0 := fun e => hns (by
      have : IsEmpty (CellFlag (NormalSurfaces.piecePart z R)) := ⟨fun φ => by
        have h := (φ.pieceOf_spec (hzc.mono piecePart_le)).2.1
        simp [e] at h⟩
      simp [FlagMove.IsSpherical, FlagMove.defect, FlagSurface.eulerChar,
        StateCircles.numCircles])
    have hsum := card_cellFlag_add (NormalSurfaces.piecePart z R) (NormalSurfaces.piecePart z Rᶜ)
    rw [piecePart_add_compl] at hsum
    have hw1 := hpos (piecePart_le.trans hzx) hw0
    have hw2 : 0 < Nat.card (CellFlag (NormalSurfaces.piecePart z Rᶜ)) :=
      hpos (piecePart_le.trans hzx) fun e => hlt.ne (by
        conv_rhs => rw [← piecePart_add_compl (x := z) (R := R), e, add_zero])
    obtain ⟨S, hS, hPS, hS0, hSlt⟩ : ∃ S, IsPieceSet g z S ∧
        P (NormalSurfaces.piecePart z S) ∧ 0 < Nat.card (CellFlag (NormalSurfaces.piecePart z S)) ∧
        Nat.card (CellFlag (NormalSurfaces.piecePart z S)) < Nat.card (CellFlag z) := by
      rcases hpart z hzx R hR hPz with hP | hP
      exacts [⟨R, hR, hP, hw1, by omega⟩, ⟨Rᶜ, hR.compl, hP, hw2, by omega⟩]
    obtain ⟨M, hM, hMd⟩ := exists_subNaming hz hgz hzc hzo hS
    have := (hleast M _ (piecePart_le.trans hzx) hM
      (arcSum_piecePart_eq hzc hgz hS) hS0 (by omega)).2 hMd hPS
    omega
  exact hsplit N z hz hzx (fun e => by
    obtain ⟨i, hi⟩ := hzcon.1
    simp [e] at hi) hzne hzcon hPz hgz hleast'

end LowDimensionalTopology.Tower.IsLeastAmong
