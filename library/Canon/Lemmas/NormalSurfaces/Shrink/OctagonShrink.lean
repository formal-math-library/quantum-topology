/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Shrink.Connected
import Canon.Lemmas.NormalSurfaces.Shrink.OctagonMove
import Canon.Lemmas.NormalSurfaces.Shrink.Separation

/-!
# An octagonal sphere shrinks both sides to corner zones

The coordinates of an octagonal sphere give a spherical state with connected sides.  From each
side short fills lead to its closure: after the first move the states are open, the closure is
link-like because the normal spheres are vertex links, and it is full as it has a central point.

## Main results

* `NormalSurfaces.State.isLinkLike_of_isClosed`: closed open spherical states are link-like.
* `NormalSurfaces.exists_fills_of_octagonal_sphere`: both sides shrink to corner zones by fills.
-/

open NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

namespace State

variable {N : ℕ} {Q : State g N}

/-- **Closed open spherical states are link-like** when the normal spheres are vertex links. -/
theorem isLinkLike_of_isClosed (hc : Q.IsClosed) (ho : Q.IsOpen) (hrev : g.HasNoReversedEdge)
    (hs : Q.IsSpherical)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) :
    Q.IsLinkLike :=
  isLinkLike_of_arcCount hc ho (T := fun t b => Q.arcCount t (b + 1) b) fun _ a b h =>
    arcCount_eq_of_isClosed hc ho hrev hs hN h ((by decide : ∀ b : Fin 4, b + 1 ≠ b) b)

/-- The chains of short fills of spherical states keep a state spherical. -/
theorem isSpherical_of_fills {R : State g N} (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical)
    (h : Relation.ReflTransGen (fun P P' : State g N => P.IsOpen ∧ P.ShortFill P') Q R) :
    R.IsSpherical := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih =>
    obtain ⟨-, t, p, r, hshort, rfl⟩ := hstep
    exact isSpherical_fillGap_of_isShort hrev ih hshort

/-- **An open state with a central point below the closure shrinks to corner zones.** -/
theorem exists_fills [ConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hs : Q.IsSpherical) (hconn : Q.IsConnected) {t : Fin n} {p r : Point N}
    (h : Q.IsShort t p r) (ho : (Q.fillGap t p r).IsOpen) {t₀ : Fin n} {w : Point N}
    (hw : Q.IsCentral t₀ w) :
    ∃ W, Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Q W ∧
      W.HasCornerZones := by
  set R := Q.fillGap t p r with hR
  have hclimb := ho.exists_climb
  have hRs : R.IsSpherical := isSpherical_fillGap_of_isShort hrev hs h
  have hW : R.cl = Q.cl :=
    le_antisymm (cl_le (isClosed_cl _) (fillGap_le_cl Q.le_cl h))
      (cl_le (isClosed_cl _) ((Q.le_fill _).trans R.le_cl))
  have hlink : Q.cl.IsLinkLike := hW ▸ isLinkLike_of_isClosed (isClosed_cl _) ho.cl hrev
    (isSpherical_of_fills hrev hRs hclimb) hN
  refine ⟨R.cl, Relation.ReflTransGen.head ⟨hs, t, p, r, h, rfl⟩ ?_,
    (hW ▸ Q.isFull_cl hconn hlink hw).hasCornerZones ho.cl⟩
  suffices H : ∀ {P : State g N},
      Relation.ReflTransGen (fun P P' : State g N => P.IsOpen ∧ P.ShortFill P') R P →
      Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') R P from
    H hclimb
  intro P hP
  induction hP with
  | refl => exact .refl
  | tail hab hstep ih => exact ih.tail ⟨isSpherical_of_fills hrev hRs hab, hstep.2⟩

end State

/-- The arcs of matched coordinates, with room for all crossings. -/
theorem isArcSystem_arcSum {x : Fin n × Fin 10 → ℕ}
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    IsArcSystem g (∑ f : Fin n × Fin 4, ∑ b, arcSum x f b) (arcSum x) := by
  refine ⟨fun f => arcSum_self _ _ _, fun t a c b d hbd hab had hcb hcd => ?_,
    fun f b => (hx f b).symm, fun t a b d hbd hab had => ?_⟩
  · rw [← edgeCount_eq x ⟨(t, b, d), hbd⟩ hab had, ← edgeCount_eq x ⟨(t, b, d), hbd⟩ hcb hcd]
  · have h₁ : arcSum x (t, a) b + arcSum x (t, a) d ≤ ∑ b', arcSum x (t, a) b' := by
      rw [← Finset.sum_pair (f := fun b' => arcSum x (t, a) b') hbd]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h₂ : ∑ b', arcSum x (t, a) b' ≤ ∑ f : Fin n × Fin 4, ∑ b, arcSum x f b :=
      Finset.single_le_sum (f := fun f => ∑ b', arcSum x f b') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (t, a))
    omega

/-- The arcs when one kind of square or octagon occurs. -/
theorem arcSum_eq_of_support {x : Fin n × Fin 10 → ℕ} {t : Fin n} {k₀ : Fin 10}
    (hk : 4 ≤ k₀.val) (h : ∀ k : Fin 10, 4 ≤ k.val → k ≠ k₀ → x (t, k) = 0) {a b : Fin 4}
    (hab : a ≠ b) :
    arcSum x (t, a) b = x (t, b.castLE (by norm_num)) + arcNumber k₀ a b * x (t, k₀) := by
  rw [arcSum, Finset.sum_eq_add (b.castLE (by norm_num)) k₀
    (fun e => by rw [← e] at hk; simp at hk; omega) ?_ (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  · have : arcNumber (b.castLE (by norm_num : 4 ≤ 10)) a b = 1 := by simp [arcNumber, hab]
    rw [this, one_mul]
  · rintro k - ⟨hkb, hk0⟩
    by_cases hk4 : 4 ≤ k.val
    · rw [h k hk4 hk0, Nat.mul_zero]
    · rw [show arcNumber k a b = 0 by
        unfold arcNumber
        split_ifs with h1 h2 h3 <;>
          first | rfl | exact absurd (Fin.ext (by simpa using h3.symm)) hkb | omega, Nat.zero_mul]

/-- The colours single out one of the doubled edges of an octagon. -/
theorem exists_isOctagonAt {x : Fin n × Fin 10 → ℕ} (hc : IsCompatible x)
    (hoct : octagonCount x = 1) {σ : Fin n → Fin 4 → ZMod 2}
    (hσ : IsSideColouring g (arcSum x) σ) :
    ∃ t₀ a b c d T, IsOctagonAt (arcSum x) σ t₀ a b c d T := by
  obtain ⟨t₀, o, ho⟩ : ∃ t₀, ∃ o : Fin 3, x (t₀, o.natAdd 7) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h' : ∀ t, x (t, 7) = 0 ∧ x (t, 8) = 0 ∧ x (t, 9) = 0 := fun t => ⟨h t 0, h t 1, h t 2⟩
    simp [octagonCount, h'] at hoct
  have hsum : x (t₀, 7) + x (t₀, 8) + x (t₀, 9) ≤ 1 :=
    (Finset.single_le_sum (f := fun t => x (t, 7) + x (t, 8) + x (t, 9))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)).trans hoct.le
  have hone : x (t₀, o.natAdd 7) = 1 := by
    have : x (t₀, o.natAdd 7) ≤ x (t₀, 7) + x (t₀, 8) + x (t₀, 9) := by
      fin_cases o <;> simp <;> omega
    omega
  have helse : ∀ t, t ≠ t₀ → ∀ k : Fin 10, 7 ≤ k.val → x (t, k) = 0 := by
    intro t ht k hk
    have hpair : (x (t, 7) + x (t, 8) + x (t, 9)) + (x (t₀, 7) + x (t₀, 8) + x (t₀, 9)) ≤ 1 := by
      rw [← Finset.sum_pair (f := fun t => x (t, 7) + x (t, 8) + x (t, 9)) ht]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hoct.le
    have hpos : 1 ≤ x (t₀, 7) + x (t₀, 8) + x (t₀, 9) := by
      refine le_trans hone.ge ?_
      fin_cases o <;> simp <;> omega
    rcases (by omega : k.val = 7 ∨ k.val = 8 ∨ k.val = 9) with e | e | e
    · rw [show k = 7 from Fin.ext e]; omega
    · rw [show k = 8 from Fin.ext e]; omega
    · rw [show k = 9 from Fin.ext e]; omega
  have hloc : ∀ {a b : Fin 4}, a ≠ b → arcSum x (t₀, a) b =
      x (t₀, b.castLE (by norm_num)) + arcNumber (o.natAdd 7) a b := fun {a b} hab => by
    rw [arcSum_eq_of_support (k₀ := o.natAdd 7) (by simp; omega) (fun k hk hne =>
      (hc t₀ k (o.natAdd 7) hk (show 4 ≤ _ by simp; omega) hne).resolve_right ho) hab,
      hone, Nat.mul_one]
  have hsq : ∀ t, t ≠ t₀ → ∃ (T : Fin 4 → ℕ) (k : Fin 10) (m : ℕ), 4 ≤ k.val ∧ k.val < 7 ∧
      ∀ a b, a ≠ b → arcSum x (t, a) b = T b + arcNumber k a b * m := by
    intro t ht
    obtain ⟨k, hk, hk', hk''⟩ : ∃ k : Fin 10, 4 ≤ k.val ∧ k.val < 7 ∧
        ∀ l : Fin 10, 4 ≤ l.val → l ≠ k → x (t, l) = 0 := by
      by_cases he : ∃ k : Fin 10, 4 ≤ k.val ∧ x (t, k) ≠ 0
      · obtain ⟨k, hk, hne⟩ := he
        refine ⟨k, hk, ?_, fun l hl hlk => (hc t l k hl hk hlk).resolve_right hne⟩
        by_contra h7
        exact hne (helse t ht k (by omega))
      · exact ⟨4, by simp, by decide, fun l hl _ => by_contra fun h => he ⟨l, hl, h⟩⟩
    exact ⟨fun b => x (t, b.castLE (by norm_num)), k, x (t, k), hk, hk',
      fun a b hab => arcSum_eq_of_support hk hk'' hab⟩
  -- the two doubled edges
  set π := octagonPerm o
  have hnum : ∀ (o : Fin 3) (a b : Fin 4), a ≠ b → arcNumber (o.natAdd 7) a b =
      if (a = octagonPerm o 0 ∨ a = octagonPerm o 1 ↔ b = octagonPerm o 0 ∨ b = octagonPerm o 1)
      then 0 else 1 := by decide
  have hcompl : ∀ (o : Fin 3) (a : Fin 4),
      (a = octagonPerm o 0 ∨ a = octagonPerm o 1) ↔
        ¬(a = octagonPerm o 2 ∨ a = octagonPerm o 3) := by
    decide
  have arcs : ∀ a b, a ≠ b → arcSum x (t₀, a) b = x (t₀, b.castLE (by norm_num)) +
      if (a = π 0 ∨ a = π 1 ↔ b = π 0 ∨ b = π 1) then 0 else 1 := fun a b hab => by
    rw [hloc hab, hnum o a b hab]
  have nd : ∀ i j : Fin 4, i ≠ j → π i ≠ π j := fun i j h => π.injective.ne h
  let T : Fin 4 → ℕ := fun b => x (t₀, b.castLE (by norm_num))
  by_cases hcol : σ t₀ (π 0) + (T (π 0) : ZMod 2) = 1
  · exact ⟨t₀, π 0, π 1, π 2, π 3, T, ⟨nd _ _ (by decide), nd _ _ (by decide),
      nd _ _ (by decide), nd _ _ (by decide), nd _ _ (by decide), nd _ _ (by decide)⟩,
      arcs, hsq, hcol⟩
  · refine ⟨t₀, π 2, π 3, π 0, π 1, T, ⟨nd _ _ (by decide), nd _ _ (by decide),
      nd _ _ (by decide), nd _ _ (by decide), nd _ _ (by decide), nd _ _ (by decide)⟩,
      fun a b hab => ?_, hsq, ?_⟩
    · rw [arcs a b hab]
      simp only [π, hcompl o, not_iff_not]
      rfl
    · have hpar := hσ.parity t₀ (π 1) (π 0) (π 2) (nd _ _ (by decide)) (nd _ _ (by decide))
        (nd _ _ (by decide))
      rw [arcs _ _ (nd _ _ (by decide)), arcs _ _ (nd _ _ (by decide))] at hpar
      simp [nd 2 0 (by decide), nd 2 1 (by decide)] at hpar
      revert hpar hcol
      simp only [T]
      generalize σ t₀ (π 0) = A
      generalize σ t₀ (π 2) = C
      generalize (x (t₀, (π 0).castLE _) : ZMod 2) = P
      generalize (x (t₀, (π 2).castLE _) : ZMod 2) = R
      revert A C P R
      decide

/-- The state of connected coordinates has one component. -/
theorem componentSetoid_coordinateState {x : Fin n × Fin 10 → ℕ} {m : ℕ}
    {σ : Fin n → Fin 4 → ZMod 2} (hA : IsArcSystem g m (arcSum x))
    (hσ : IsSideColouring g (arcSum x) σ) (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) (hcon : g.IsConnectedCoordinates x)
    (φ ψ : (coordinateState hA hσ).Crossing) :
    (coordinateState hA hσ).componentSetoid φ ψ := by
  have hn := hasNoReturn_coordinateState hA hσ
  have hx := hasArcs_coordinateState hA hσ
  let e := State.HasArcs.flagEquiv hx hn
  have hle : FlagSurface.flagSetoid (endPerm x) (sidePerm x)
      (g.sheetPerm (State.HasArcs.matching hx)) ≤
        Setoid.comap e.symm (coordinateState hA hσ).componentSetoid := by
    refine FlagSurface.flagSetoid_le (fun χ => ?_) (fun χ => ?_) fun χ => ?_ <;>
      obtain ⟨φ, rfl⟩ := e.surjective χ <;> rw [Setoid.comap_rel, e.symm_apply_apply]
    · rw [← State.HasArcs.flagEquiv_endPerm hx hn, e.symm_apply_apply]
      exact FlagSurface.flagSetoid_apply₀ _ _ _ _
    · rw [← State.HasArcs.flagEquiv_sidePerm hx hn, e.symm_apply_apply]
      exact FlagSurface.flagSetoid_apply₁ _ _ _ _
    · rw [← State.HasArcs.flagEquiv_sheetPerm hx hn, e.symm_apply_apply]
      exact FlagSurface.flagSetoid_apply₂ _ _ _ _
  have h := hle (IsConnectedCoordinates.isConnected hcon hc hoct
    (State.HasArcs.matching hx) (e φ) (e ψ))
  rwa [Setoid.comap_rel, e.symm_apply_apply, e.symm_apply_apply] at h

/-- **Both sides of an octagonal sphere shrink to corner zones by short fills.** -/
theorem exists_fills_of_octagonal_sphere [ConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {S : Set g.space} (hS : g.IsOctagonalAlmostNormalSurface S)
    (hsphere : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (N : ℕ) (Z W W' : State g N), Z.IsSpherical ∧ Z.IsConnected ∧ Z.dual.IsConnected ∧
      (∃ t p, p ∈ Z.pts t) ∧ (∃ t p, p ∉ Z.pts t) ∧
      Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Z W ∧
      W.HasCornerZones ∧
      Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Z.dual W' ∧
      W'.HasCornerZones := by
  obtain ⟨x, hxS, hsol, hc, hoct⟩ := hS.exists_coordinates
  have hne : x ≠ 0 := fun e => by simp [e, octagonCount] at hoct
  obtain ⟨hcon, hχ⟩ := ((g.isCellDictionary hrev).sphere_iff x S hoct.le hne hxS).1 hsphere
  have hx := (g.solvesAll_matchingEquations_iff x).1 hsol
  have hle : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk => by
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    exact (Finset.single_le_sum (f := fun o : Fin 3 => x (t, o.natAdd 7))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (octagons_le_one hoct.le t)
  obtain ⟨σ, hσ⟩ := exists_isSideColouring hrev hN hx hc hle hcon hχ
  have hA := isArcSystem_arcSum hx
  -- facts for either colouring
  have key : ∀ {σ : Fin n → Fin 4 → ZMod 2} (hσ : IsSideColouring g (arcSum x) σ),
      (coordinateState hA hσ).IsSpherical ∧ (coordinateState hA hσ).IsConnected ∧
        Nonempty (coordinateState hA hσ).Crossing ∧ ∃ W, Relation.ReflTransGen
            (fun P P' : State g _ => P.IsSpherical ∧ P.ShortFill P')
          (coordinateState hA hσ) W ∧ W.HasCornerZones := by
    intro σ hσ
    set Z := coordinateState hA hσ
    have hn := hasNoReturn_coordinateState hA hσ
    have hxZ := hasArcs_coordinateState hA hσ
    have hcomp := componentSetoid_coordinateState hA hσ hc hle hcon
    obtain ⟨t₀, a, b, c, d, T, H⟩ := exists_isOctagonAt hc hoct hσ
    obtain ⟨p, r, hshort, ho, w, hw⟩ := H.exists_firstMove hA hσ
    have : Nonempty Z.Crossing := by
      obtain ⟨⟨⟨t, k⟩, hk⟩, -⟩ := id hcon
      obtain ⟨seat, hseat⟩ := exists_isFlagSeat k
      obtain ⟨χ, -⟩ := CellFlag.exists_flag hc (p := (t, k, 0)) hk hseat
      exact ⟨(State.HasArcs.flagEquiv hxZ hn).symm χ⟩
    have hsph : Z.IsSpherical := by
      have hnum : Z.numComponents = 1 := Nat.card_eq_one_iff_exists.2
        ⟨Quotient.mk _ (Classical.arbitrary _), fun q =>
          Quotient.inductionOn q fun φ => Quotient.sound (hcomp φ _)⟩
      rw [State.IsSpherical, hnum, State.HasArcs.chi_eq hxZ hn,
        ← HasEulerCharacteristic.eq_eulerChar g (State.HasArcs.matching hxZ) hc hle hrev hχ]
      rfl
    have hcn : Z.IsConnected := Z.isConnected_of_componentSetoid hcomp
    exact ⟨hsph, hcn, ‹_›, State.exists_fills hrev hN hsph hcn hshort ho hw⟩
  obtain ⟨hs, hconn, ⟨φ⟩, W, hW, hWz⟩ := key hσ
  obtain ⟨-, hconn', -, W', hW', hWz'⟩ := key hσ.add_one
  refine ⟨_, coordinateState hA hσ, W, W', hs, hconn, ?_, ⟨_, _, φ.near_mem⟩,
    ⟨_, _, φ.far_notMem⟩, hW, hWz, ?_, hWz'⟩
  · rw [dual_coordinateState]; exact hconn'
  · rw [dual_coordinateState]; exact hW'

end NormalSurfaces
