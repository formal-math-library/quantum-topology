/-
Injective surfaces from developing coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Canonical
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.Injective
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteLift
import Canon.Lemmas.NormalSurfaces.Haken.Double
import Canon.Lemmas.NormalSurfaces.Haken.LeastConnected
import Canon.Lemmas.NormalSurfaces.Haken.SummandCandidate

/-!
# Injective surfaces from developing coordinates

Developing coordinates that are no union of spheres have a connected part of this kind.  It or its
double is connected and coorientable and develops, so its surfaces are π₁-injective; it is no
sphere, as without involutions in the group a part with a finite class in the lift is spherical.
It crosses only edges that the coordinates cross.

## Main results

* `NormalSurfaces.Haken.exists_connected_part`: a connected part.
* `NormalSurfaces.Haken.exists_injective_coordinates`: the two-sided injective coordinates.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {G : Type} [Group G] {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- **A connected part that develops and is no union of spheres.** -/
theorem exists_connected_part (hx : IsFlatCoordinates g x)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx.matching)
      fun φ => κ (φ.tetrahedron, φ.face))
    (hns : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx.matching)) :
    ∃ (p : Fin n × Fin 10 → ℕ) (hp : IsFlatCoordinates g p),
      p ≤ x ∧ g.IsConnectedCoordinates p ∧
        FlagMove.Develops (endPerm p) (sidePerm p) (g.sheetPerm hp.matching)
          (fun φ => κ (φ.tetrahedron, φ.face)) ∧
        ¬ FlagMove.IsSpherical (endPerm p) (sidePerm p) (g.sheetPerm hp.matching) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hcon : g.IsConnectedCoordinates x
    · exact ⟨x, hx, le_rfl, hcon, hD, hns⟩
    have ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk => by simp [hx.octagon t k hk]
    obtain ⟨R, hR, hlt, hnsR⟩ :=
      exists_isPieceSet_not_isSpherical hx.compatible ho hx.matching hns hcon
    obtain ⟨p, hp, hle, hrest⟩ := ih _ hlt
      ⟨arcSum_piecePart_eq hx.compatible hx.matching hR, hx.compatible.mono piecePart_le,
        fun t k hk => Nat.le_zero.1 ((piecePart_le (t, k)).trans (hx.octagon t k hk).le)⟩
      (hR.develops hx.compatible ho hx.matching hD) hnsR
    exact ⟨p, hp, hle.trans piecePart_le, hrest⟩

/-- **A sphere does not double connected developing coordinates that are none**, when no
translation is an involution. -/
theorem not_hasEulerCharacteristic_two_nsmul (hrev : g.HasNoReversedEdge)
    (hκ : IsEdgePlaced g κ) (hG : ∀ a : G, a * a = 1 → a = 1) (hx : IsFlatCoordinates g x)
    (hcon : g.IsConnectedCoordinates x)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx.matching)
      fun φ => κ (φ.tetrahedron, φ.face))
    (hns : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx.matching))
    (h₂ : IsFlatCoordinates g (2 • x)) (hcon₂ : g.IsConnectedCoordinates (2 • x)) :
    ¬ g.HasEulerCharacteristic (2 • x) 2 := fun e => by
  obtain ⟨p, hp⟩ := hcon.1
  obtain ⟨φ₀⟩ := nonempty_cellFlag hx.compatible fun e => by simp [e] at hp
  have hfin := finite_class_of_double hκ.mul_partner hx.matching h₂.matching
    (finite_class_of_isSpherical hκ.mul_partner hκ h₂.matching
      (isSpherical_of_connected hrev h₂ hcon₂ e) (liftFlag (doubleFlagEquiv x (φ₀, 0)) 1))
  have hex := isExactSurface_lift hκ.mul_partner hx.matching hD
  obtain ⟨U, hUs, hU⟩ := hκ
  refine hns (FlagMove.isSpherical_of_finite_liftClass (g.isFlagSurface hx.matching)
    (hcon.isConnected hx.compatible (fun t k hk => by simp [hx.octagon t k hk]) hx.matching)
    (shift := fun φ => κ (φ.tetrahedron, φ.face))
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    (fun φ => ?_) (fun φ => rfl) hG
    ⟨flagAndCopy, fun q => liftFlag q.1 q.2, fun ψ => ?_, fun q => flagAndCopy_liftFlag q.1 q.2⟩
    (fun ψ => ?_) (fun ψ => ?_) (fun ψ => ?_) hex hfin)
  · rw [sidePerm_apply]
    unfold CellFlag.sideFlip flagAt
    split_ifs
    exacts [rfl, hUs _ _ _]
  all_goals obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
  · rfl
  · simp only [Equiv.coe_fn_mk, endPerm_liftFlag, flagAndCopy_liftFlag]
  · simp only [Equiv.coe_fn_mk, sidePerm_liftFlag, flagAndCopy_liftFlag]
  · simp only [Equiv.coe_fn_mk, sheetPerm_liftFlag _ hx.matching, flagAndCopy_liftFlag]

/-- **Two-sided injective coordinates** below developing coordinates that are no union of spheres,
when the fundamental group has no involution. -/
theorem exists_injective_coordinates [PathConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (x₀ : g.space) (hG : ∀ a : FundamentalGroup g.space x₀, a * a = 1 → a = 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hc : IsCompatible x) (ho : ∀ t k, 7 ≤ k.val → x (t, k) = 0)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => faceTranslation x₀ (φ.tetrahedron, φ.face))
    (hns : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx)) :
    ∃ y, IsFlatCoordinates g y ∧ g.IsConnectedCoordinates y ∧ g.IsCoorientable y ∧
      ¬ g.HasEulerCharacteristic y 2 ∧ (∀ o, edgeCount x o = 0 → edgeCount y o = 0) ∧
        ∀ S, g.HasPieceCoordinates S y → Manifold3.IsPi1Injective S := by
  have hκ : IsEdgePlaced g (faceTranslation x₀) := isEdgePlaced_faceTranslation x₀
  obtain ⟨p, hp, hle, hpcon, hpD, hpns⟩ := exists_connected_part ⟨hx, hc, ho⟩ hD hns
  have hzero : ∀ o, edgeCount x o = 0 → edgeCount p o = 0 := fun o h =>
    Nat.le_zero.1 ((edgeCount_mono hle o).trans h.le)
  have hoct : ∀ {y : Fin n × Fin 10 → ℕ}, IsFlatCoordinates g y →
      ∀ t, ∑ o : Fin 3, y (t, o.natAdd 7) ≤ 1 := fun hy t => by
    rw [Finset.sum_eq_zero fun o _ => hy.octagon t _ (by simp)]
    exact zero_le_one
  obtain ⟨m, hm, hmcon, hmco⟩ := exists_twoSided_candidate g hpcon hp.octagon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · rw [one_smul] at hmcon hmco
    exact ⟨p, hp, hmcon, hmco, fun e => hpns (isSpherical_of_connected hrev hp hmcon e), hzero,
      fun S hS => isPi1Injective_of_develops x₀ hS hmcon (hoct hp) hp.matching hpD⟩
  · have h2m : ∀ f b, arcSum (2 • p) f b = arcSum (2 • p) (g.partner f) (g.vertexMap f b) :=
      fun f b => by rw [arcSum_two_nsmul, arcSum_two_nsmul, hp.matching f b]
    have h₂ : IsFlatCoordinates g (2 • p) :=
      ⟨h2m, fun t k l hk hl hkl => (hp.compatible t k l hk hl hkl).imp
        (fun e => by simp [e]) fun e => by simp [e], fun t k hk => by simp [hp.octagon t k hk]⟩
    exact ⟨2 • p, h₂, hmcon, hmco,
      not_hasEulerCharacteristic_two_nsmul hrev hκ hG hp hpcon hpD hpns h₂ hmcon,
      fun o h => by rw [edgeCount_two_nsmul, hzero o h],
      fun S hS => isPi1Injective_of_develops x₀ hS hmcon (hoct h₂) h2m
        (develops_two_nsmul hrev hκ hp.compatible hp.octagon hp.matching h2m hpD)⟩

end NormalSurfaces.Haken
