/-
Coordinates of least size in a class of developing states.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingBound
import Canon.Lemmas.NormalSurfaces.Haken.LeastConnected

/-!
# Least coordinates in a class of states

Fix a class of states, for example those whose lift has a component kept by a given subgroup.
Coordinates are least among the class when they develop, are no union of spheres and have at most
as many flags as any developing state of the class that is no union of spheres has crossings,
fewer when that state is not closed and open.  They exist as soon as the class is kept by the
steps of normalisation.  When the class also holds the states of tight regluings with a kept
region, no such regluing of connected least coordinates is lighter.

## Main definitions

* `LowDimensionalTopology.Tower.IsLeastAmong`: least coordinates among a class.
* `LowDimensionalTopology.Tower.IsRegluingStable`: the class holds the states of tight regluings.

## Main results

* `LowDimensionalTopology.Tower.exists_isLeastAmong`: they exist, with a state of the class on their arcs.
* `LowDimensionalTopology.Tower.IsLeastAmong.piecePart`: a part that is no union of spheres is least too.
* `LowDimensionalTopology.Tower.IsLeastAmong.infinite_class_lift`: the lifted classes are infinite.
* `LowDimensionalTopology.Tower.IsLeastAmong.card_le_node`: regluings are not lighter.
-/

open Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken FlagSurface

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- Coordinates of a developing surface, no union of spheres, with coloured corners, that have at
most as many flags as every state of this kind in the class `C` has crossings, fewer when that is
not closed and open.  With every state in the class this is
`NormalSurfaces.Haken.IsLeastDeveloping`. -/
structure IsLeastAmong (g : TetrahedralGluing (Fin n)) (κ : Fin n × Fin 4 → G)
    (C : ∀ M : ℕ, State g M → Prop) (x : Fin n × Fin 10 → ℕ) : Prop where
  /-- They solve the matching equations. -/
  matching : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)
  /-- They are compatible. -/
  compatible : IsCompatible x
  /-- They have no octagon. -/
  octagonFree : ∀ t k, 7 ≤ k.val → x (t, k) = 0
  /-- Their parities are differences of colours of the vertices. -/
  exact_edgeParity : IsExactCocycle g (edgeParity x)
  /-- They develop. -/
  develops : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm matching)
    fun φ => κ (φ.tetrahedron, φ.face)
  /-- They are no union of spheres. -/
  not_spherical : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm matching)
  /-- No state of this kind in the class has fewer crossings. -/
  le_weight : ∀ {M : ℕ} (R : State g M), R.Develops κ → ¬ R.IsSpherical → C M R →
    Nat.card (CellFlag x) ≤ R.weight
  /-- Such a state with as many crossings is closed and open. -/
  lt_weight : ∀ {M : ℕ} (R : State g M), R.Develops κ → ¬ R.IsSpherical → C M R →
    ¬(R.IsClosed ∧ R.IsOpen) → Nat.card (CellFlag x) < R.weight

/-- The class holds every developing state on the points of a tight regluing of `x` with a kept
region. -/
def IsRegluingStable (hκ : IsEdgePlaced g κ) (C : ∀ M : ℕ, State g M → Prop)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) : Prop :=
  ∀ (N : Naming g hx) (u : Fin n → Fin 4 → ZMod 2), IsVertexColour g x u →
    ∀ (R : N.Regluing u) (e : Perm R.Node), R.IsPairing e → (R.lift hκ.mul_partner).IsTight →
      (∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true) →
        ∀ (M : ℕ) (Q : State g M) (E : R.Node ≃ Q.Crossing),
          (∀ m, (E m).tetrahedron = m.1.2.tetrahedron ∧ (E m).face = m.1.2.face) →
          (∀ m, Q.sidePerm (E m) = E (R.sidePerm m)) →
          (∀ m, Q.sheetPerm (E m) = E (R.sheetPerm m)) →
          (∀ m, Q.endPerm (E m) = E (e m)) → Q.Develops κ → C M Q

variable {C : ∀ M : ℕ, State g M → Prop}

/-- **Least coordinates among a class exist** as soon as a developing state of the class is no
union of spheres and the steps keep the class; some state of the class has their arcs. -/
theorem exists_isLeastAmong {N : ℕ} (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ)
    (hstep : ∀ {M : ℕ} {P P' : State g M}, P.Step P' → P.Develops κ → ¬ P.IsSpherical → C M P →
      C M P')
    (Q : State g N) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) (hC : C N Q) :
    ∃ x, IsLeastAmong g κ C x ∧
      ∃ (M : ℕ) (R : State g M), R.IsClosed ∧ R.IsOpen ∧ C M R ∧ R.HasArcs x := by
  classical
  -- normalisation stays in the class
  have hnormal : ∀ {M : ℕ} (P : State g M), P.Develops κ → ¬ P.IsSpherical → C M P →
      ∃ R : State g M, R.IsClosed ∧ R.IsOpen ∧ R.Develops κ ∧ ¬ R.IsSpherical ∧ C M R ∧
        R.weight ≤ P.weight ∧ (¬ (P.IsClosed ∧ P.IsOpen) → R.weight < P.weight) := by
    intro M P hP hPns hPC
    induction hw : P.weight using Nat.strong_induction_on generalizing P with
    | _ k ih =>
      by_cases hc : P.IsClosed ∧ P.IsOpen
      · exact ⟨P, hc.1, hc.2, hP, hPns, hPC, hw.le, fun e => absurd hc e⟩
      obtain ⟨P', hs⟩ : ∃ P', P.Step P' := by
        by_contra e
        exact hc (State.forall_not_step_iff.1 fun R hR => e ⟨R, hR⟩)
      have hlt : P'.weight < k := (State.weight_lt_of_step hs).trans_eq hw
      obtain ⟨hP', hPns'⟩ := State.develops_of_step hrev hκ hs hP hPns
      obtain ⟨R, h1, h2, h3, h4, h5, h6, -⟩ :=
        ih _ hlt P' hP' hPns' (hstep hs hP hPns hPC) rfl
      exact ⟨R, h1, h2, h3, h4, h5, by omega, fun _ => by omega⟩
  let S : Set ℕ := {m | ∃ (M : ℕ) (R : State g M),
    R.IsClosed ∧ R.IsOpen ∧ R.Develops κ ∧ ¬ R.IsSpherical ∧ C M R ∧ R.weight = m}
  obtain ⟨R₁, h1, h2, h3, h4, h5, -⟩ := hnormal Q hD hns hC
  have hne : ∃ m, m ∈ S := ⟨_, _, R₁, h1, h2, h3, h4, h5, rfl⟩
  obtain ⟨M, R, hc, ho, hRD, hRns, hRC, hw⟩ := Nat.find_spec hne
  have hmin : ∀ {M' : ℕ} (T : State g M'), T.Develops κ → ¬ T.IsSpherical → C M' T →
      R.weight ≤ T.weight ∧ (¬(T.IsClosed ∧ T.IsOpen) → R.weight < T.weight) := by
    intro M' T hTD hTns hTC
    obtain ⟨T', k1, k2, k3, k4, k5, hle, hlt⟩ := hnormal T hTD hTns hTC
    have hT' : R.weight ≤ T'.weight :=
      hw ▸ Nat.find_min' hne ⟨_, T', k1, k2, k3, k4, k5, rfl⟩
    exact ⟨hT'.trans hle, fun e => hT'.trans_lt (hlt e)⟩
  obtain ⟨x, hx, hxc, hx0⟩ := State.exists_hasArcs hc ho
  have hn := State.hasNoReturn_of_isClosed_of_isOpen hc ho
  have hcard : Nat.card (CellFlag x) = R.weight :=
    (Nat.card_congr (State.HasArcs.flagEquiv hx hn)).symm
  refine ⟨x, ⟨hx.matching, hxc, hx0, hx.isExactCocycle_edgeParity hn, ?_, fun e => hRns ?_,
    fun T h h' h'' => hcard ▸ (hmin T h h' h'').1,
    fun T h h' h'' e => hcard ▸ (hmin T h h' h'').2 e⟩, M, R, hc, ho, hRC, hx⟩
  · exact FlagMove.Develops.congr (State.HasArcs.flagEquiv hx hn)
      (State.HasArcs.flagEquiv_endPerm hx hn) (State.HasArcs.flagEquiv_sidePerm hx hn)
      (State.HasArcs.flagEquiv_sheetPerm hx hn) (fun _ => rfl) hRD
  · unfold State.IsSpherical
    rw [State.HasArcs.chi_eq hx hn, State.HasArcs.numComponents_eq hx hn]
    exact (sub_eq_zero.1 e).symm

namespace IsLeastAmong

/-- **A part that is no union of spheres is least too.** -/
theorem piecePart {R : Set (Fin n × Fin 10 × ℕ)}
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (h : IsLeastAmong g κ C x) (hR : IsPieceSet g x R)
    (hns : ¬ FlagMove.IsSpherical (endPerm (NormalSurfaces.piecePart x R))
      (sidePerm (NormalSurfaces.piecePart x R))
      (g.sheetPerm (arcSum_piecePart_eq h.compatible h.matching hR))) :
    IsLeastAmong g κ C (NormalSurfaces.piecePart x R) := by
  have ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk => by simp [h.octagonFree t k hk]
  have hcount : octagonCount x = 0 := Finset.sum_eq_zero fun t _ => by simp [h.octagonFree t]
  have hle : Nat.card (CellFlag (NormalSurfaces.piecePart x R)) ≤ Nat.card (CellFlag x) := by
    rw [← Nat.card_congr (IsPieceSet.flagEquiv h.compatible R)]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  exact
    { matching := arcSum_piecePart_eq h.compatible h.matching hR
      compatible := h.compatible.mono piecePart_le
      octagonFree := fun t k hk =>
        Nat.le_zero.1 ((piecePart_le (t, k)).trans (h.octagonFree t k hk).le)
      exact_edgeParity := hR.isExactCocycle_edgeParity h.compatible h.matching h.octagonFree
        (isCoorientable_of_exact h.compatible hcount h.exact_edgeParity) hint
      develops := hR.develops h.compatible ho h.matching h.develops
      not_spherical := hns
      le_weight := fun S hS hSns hSC => hle.trans (h.le_weight S hS hSns hSC)
      lt_weight := fun S hS hSns hSC e => hle.trans_lt (h.lt_weight S hS hSns hSC e) }

/-- Least coordinates have colours of the vertices. -/
theorem exists_isVertexColour (hx : IsLeastAmong g κ C x) : ∃ u, IsVertexColour g x u := by
  obtain ⟨u, hglue, hdiff⟩ := hx.exact_edgeParity
  refine ⟨u, hglue, fun ⟨(t, i, j), hij⟩ => ?_⟩
  have h := hdiff t i j
  rw [edgeParity, dif_neg hij, CharTwo.sub_eq_add, add_comm] at h
  exact h.symm

/-- **The lifted classes of connected least coordinates are infinite.** -/
theorem infinite_class_lift (hx : IsLeastAmong g κ C x) (hκ : IsEdgePlaced g κ)
    (hG : ∀ a : G, a * a = 1 → a = 1) (hcon : g.IsConnectedCoordinates x)
    (ψ : CellFlag (liftCoordinates G x)) :
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hx.matching))
        ψ ψ'}.Infinite := by
  intro hfin
  obtain ⟨U, hUs, hU⟩ := hκ
  let π : CellFlag (liftCoordinates G x) ≃ CellFlag x × G :=
    Equiv.ofBijective flagAndCopy ⟨flagAndCopy_injective,
      fun q => ⟨liftFlag q.1 q.2, flagAndCopy_liftFlag q.1 q.2⟩⟩
  have hπ : ∀ χ, π χ = flagAndCopy χ := fun _ => rfl
  have hside : ∀ φ, U (sidePerm x φ).tetrahedron (sidePerm x φ).corner (sidePerm x φ).far =
      U φ.tetrahedron φ.corner φ.far := fun φ => by
    rw [sidePerm_apply]
    unfold CellFlag.sideFlip flagAt
    split_ifs
    exacts [rfl, hUs _ _ _]
  refine hx.not_spherical (FlagMove.isSpherical_of_finite_liftClass (g.isFlagSurface hx.matching)
    (hcon.isConnected hx.compatible
      (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching)
    (shift := fun φ => κ (φ.tetrahedron, φ.face))
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    hside (fun φ => rfl) hG π (fun χ => ?_) (fun χ => ?_) (fun χ => ?_)
    (isExactSurface_lift _ hx.matching hx.develops) hfin)
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [endPerm_liftFlag, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [sidePerm_liftFlag, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [sheetPerm_liftFlag _ hx.matching, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]

/-- **Regluings of connected least coordinates are not lighter**, and heavier when a chord has
both ends on one edge. -/
theorem card_le_node (hx : IsLeastAmong g κ C x) (hκ : IsEdgePlaced g κ)
    (hstable : IsRegluingStable hκ C hx.matching)
    (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {N : Naming g hx.matching} {u : Fin n → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (R : N.Regluing u) {e : Perm R.Node} (he : R.IsPairing e)
    (hT : (R.lift hκ.mul_partner).IsTight)
    (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true) :
    Nat.card (CellFlag x) ≤ Nat.card R.Node ∧
      ((∃ m, R.InColumn (flagColumn m.1.2) (e m)) → Nat.card (CellFlag x) < Nat.card R.Node) := by
  obtain ⟨m, σ, hm, hrev, hmap, hσ, hparity⟩ := R.exists_nodeColour hu hint he
  obtain ⟨M, Q, E, hplace, hside, hsheet', hend, hnot⟩ :=
    R.exists_state hu he hm hrev hparity hmap hσ fun k l ht hf hne hne' _ hβ =>
      Naming.Regluing.IsPairing.endsBelow_add_eq R hu he hβ ht hf hne hne'
  obtain ⟨e', he', hover, -⟩ := he.exists_lift hκ.mul_partner
  have hsurf := isExactSurface_lift hκ.mul_partner hx.matching hx.develops
  have hD : Q.Develops κ := R.develops_state hκ.mul_partner E hplace hside hsheet' hend
    (fun k => (Naming.Regluing.IsPairing.face_eq (R.lift hκ.mul_partner) he' k).1) hover
    ((R.lift hκ.mul_partner).isExactSurface hT he' hsurf)
  have hns : ¬ Q.IsSpherical := fun hs => by
    obtain ⟨V, h₀, h₁, h₂⟩ := Q.exists_sheet_of_isSpherical hκ hs
    refine R.not_exists_sheet hκ.mul_partner hsurf (hx.infinite_class_lift hκ hG hcon)
      (isFlipSimplyConnected_lift hκ hx.develops) he hT hkept
      ⟨fun k => V (E k), fun k => ?_, fun k => ?_, fun k => ?_⟩
    · show V (E (e k)) = V (E k)
      rw [← hend, h₀]
    · show V (E (R.sidePerm k)) = V (E k)
      rw [← hside, h₁]
    · show V (E (R.sheetPerm k)) = V (E k) * κ (k.1.2.tetrahedron, k.1.2.face)
      rw [← hsheet', h₂, (hplace k).1, (hplace k).2]
  have hC := hstable N u hu R e he hT hkept M Q E hplace hside hsheet' hend hD
  rw [Nat.card_congr E]
  exact ⟨hx.le_weight Q hD hns hC, fun h => hx.lt_weight Q hD hns hC (hnot h)⟩

end IsLeastAmong

end LowDimensionalTopology.Tower
