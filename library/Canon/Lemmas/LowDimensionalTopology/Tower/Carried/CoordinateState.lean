/-
Coordinates with infinite lifted classes as states.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedRegluing
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastAmong

/-!
# The state of given coordinates

Under the naming of all cells of developing coordinates no trace runs, so the regluing that keeps
every region has the flags as points and the ends of the arcs as chords.  Its state develops, has
one crossing for each flag, is no union of spheres when the lifted classes are infinite, and is
carried by each group that carries the coordinates.

## Main results

* `LowDimensionalTopology.Tower.exists_state_of_coordinates`.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open LowDimensionalTopology.Tower.Carried

namespace LowDimensionalTopology.Tower

section Whole

variable {τ : Type} {g : TetrahedralGluing τ} {z : τ × Fin 10 → ℕ}
  (hz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))

/-- The naming of all cells. -/
def wholeNaming : Naming g hz where
  piece _ := true
  arc _ := true
  point _ := true
  piece_endFlip _ := rfl
  piece_sideFlip _ := rfl
  arc_endFlip _ := rfl
  arc_sheetFlip _ := rfl
  point_sideFlip _ := rfl
  point_sheetFlip _ := rfl
  balance_corner _ _ _ _ _ _ _ := rfl
  balance_edge _ _ _ _ := rfl

/-- The regluing that keeps every region. -/
def wholeRegluing (u : τ → Fin 4 → ZMod 2) : (wholeNaming hz).Regluing u where
  mem ℓ _ := !ℓ
  patch _ _ _ _ := rfl
  twin _ _ _ h := absurd rfl h
  absent _ _ h := absurd rfl h
  side₀ := 0
  middle _ _ _ h := absurd rfl h
  flip := false
  junction _ _ _ _ h := absurd rfl h

/-- The points of the regluing that keeps every region are the flags. -/
def wholeNode (u : τ → Fin 4 → ZMod 2) : (wholeRegluing hz u).Node ≃ CellFlag z where
  toFun n := n.1.2
  invFun φ := ⟨(false, φ), rfl⟩
  left_inv := fun ⟨⟨ℓ, φ⟩, h⟩ => by
    cases ℓ
    · rfl
    · simp [wholeRegluing] at h
  right_inv _ := rfl

/-- The pairing by the ends of the arcs. -/
def wholePairing (u : τ → Fin 4 → ZMod 2) : Perm (wholeRegluing hz u).Node :=
  (wholeNode hz u).trans ((endPerm z).trans (wholeNode hz u).symm)

/-- The ends of the arcs pair the points. -/
theorem isPairing_wholePairing (u : τ → Fin 4 → ZMod 2) :
    (wholeRegluing hz u).IsPairing (wholePairing hz u) := by
  have hfs := g.isFlagSurface hz
  have hheight : ∀ φ : CellFlag z, flagHeight (fun _ => true) φ.endFlip =
      flagHeight (fun _ => true) φ := fun φ => flagHeight_endFlip _ (fun _ => rfl) φ
  have hend : ∀ φ : CellFlag z, φ.endFlip.endFlip = φ := fun φ => by
    simpa only [endPerm_apply] using hfs.invol₀ φ
  have hlink : ∀ {a b}, (wholeRegluing hz u).chordSetoid a b → ∀ φ : CellFlag z,
      (a = (false, φ, flagHeight (fun _ => true) φ) ∨
          a = (false, φ.endFlip, flagHeight (fun _ => true) φ)) ↔
        (b = (false, φ, flagHeight (fun _ => true) φ) ∨
          b = (false, φ.endFlip, flagHeight (fun _ => true) φ)) := by
    intro a b h φ
    induction h with
    | rel a b h =>
      rcases h with ⟨-, hc, -⟩ | ⟨-, rfl, ha⟩ | ⟨p, hc, -⟩
      · exact absurd hc (by simp [CrossesSide, wholeNaming])
      · obtain ⟨ℓ, χ, h⟩ := a
        obtain rfl : ℓ = false := by simpa [wholeRegluing] using ha
        simp only [Prod.mk.injEq, true_and]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨hend φ, rfl⟩]
        · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩)
          · exact Or.inr ⟨by rw [← e, hend], rfl⟩
          · exact Or.inl ⟨by rw [← hend χ, e, hend], rfl⟩
      · exact absurd hc (by simp [CrossesSide, wholeNaming])
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hseg : ∀ n, (wholeRegluing hz u).nodeSeg n =
      (false, n.1.2, flagHeight (fun _ => true) n.1.2) := fun n => by
    conv_lhs => rw [← (wholeNode hz u).symm_apply_apply n]
    rfl
  refine ⟨fun n => ?_, fun n h => ?_, fun n => ?_, fun n m h => ?_, fun n => ?_⟩
  · simp [wholePairing, hend]
  · exact hfs.ne₀ n.1.2 (congrArg (fun m => m.1.2) h)
  · rw [hseg, hseg]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, by
      simp [wholePairing, wholeNode, hheight], rfl⟩))
  · rw [hseg, hseg] at h
    rcases (hlink h n.1.2).1 (Or.inl rfl) with e | e
    · exact Or.inl ((wholeNode hz u).injective (congrArg (fun a => a.2.1) e))
    · refine Or.inr ((wholeNode hz u).injective ?_)
      show m.1.2 = (wholePairing hz u n).1.2
      exact congrArg (fun a => a.2.1) e
  · refine (wholeNode hz u).injective ?_
    show endPerm z (g.sheetPerm hz n.1.2) = g.sheetPerm hz (endPerm z n.1.2)
    exact (hfs.comm n.1.2)

end Whole

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {z : Fin n × Fin 10 → ℕ}

/-- **Developing coordinates with infinite lifted classes are a state** of as many crossings,
developing and no union of spheres, and carried when they are carried. -/
theorem exists_state_of_coordinates (hκ : IsEdgePlaced g κ)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (hz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    {u : Fin n → Fin 4 → ZMod 2} (hu : IsVertexColour g z u)
    (hne : Nonempty (CellFlag z))
    (hD : FlagMove.Develops (endPerm z) (sidePerm z) (g.sheetPerm hz)
      fun φ => κ (φ.tetrahedron, φ.face))
    (hinf : ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G z))
      (sidePerm (liftCoordinates G z))
      ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hz))
        ψ ψ'}.Infinite) :
    ∃ (M : ℕ) (Q : State g M), Q.Develops κ ∧ ¬ Q.IsSpherical ∧
      Q.weight = Nat.card (CellFlag z) ∧
      ∀ (𝒦 : Set (Subgroup G)) (Λ : Subgroup G), Λ ∈ 𝒦 →
        Carried.IsCarried (endPerm z) (sidePerm z) (g.sheetPerm hz)
          (fun φ => κ (φ.tetrahedron, φ.face)) Λ → IsCarriedState κ 𝒦 M Q := by
  set R := wholeRegluing hz u with hR
  have he := isPairing_wholePairing hz u
  obtain ⟨m, σ, hm, hrev, hmap, hσ, hparity⟩ := R.exists_nodeColour hu hint he
  obtain ⟨M, Q, E, hplace, hside, hsheet, hend, -⟩ :=
    R.exists_state hu he hm hrev hparity hmap hσ fun k l ht hf hne hne' _ hβ =>
      Naming.Regluing.IsPairing.endsBelow_add_eq R hu he hβ ht hf hne hne'
  obtain ⟨e', he', hover, -⟩ := he.exists_lift hκ.mul_partner
  have hno : ∀ {ℓ p}, ¬ jumpsIn ((R.lift hκ.mul_partner).mem ℓ) p := fun {ℓ p} h => h rfl
  have hT : (R.lift hκ.mul_partner).IsTight :=
    { kept_twins := fun _ _ h => absurd h hno
      kept_boundary := fun _ _ _ _ h => absurd h hno
      copy_boundary := fun _ _ _ _ h => absurd h hno
      copy_finite := fun r _ h => by simp [Naming.Regluing.lift, hR, wholeRegluing] at h
      copy_twin := fun _ _ h => absurd h hno
      finite_class := fun _ _ _ h => absurd h hno }
  have hkept : ∃ r, (wholeNaming hz).IsRegion r.1 r.2 ∧ R.mem false r = true := by
    obtain ⟨φ⟩ := hne
    exact ⟨(φ, flagHeight (fun _ => true) φ),
      ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩, rfl⟩
  have hsurf := isExactSurface_lift hκ.mul_partner hz hD
  have hQ : Q.Develops κ := R.develops_state hκ.mul_partner E hplace hside hsheet hend
    (fun k => (Naming.Regluing.IsPairing.face_eq (R.lift hκ.mul_partner) he' k).1) hover
    ((R.lift hκ.mul_partner).isExactSurface hT he' hsurf)
  refine ⟨M, Q, hQ, fun hs => ?_, ?_, fun 𝒦 Λ hΛ hC =>
    isRegluingStable_isCarriedState hκ hΛ hC (wholeNaming hz) u hu R _ he hT hkept M Q E hplace
      hside hsheet hend hQ⟩
  · obtain ⟨V, h₀, h₁, h₂⟩ := Q.exists_sheet_of_isSpherical hκ hs
    refine R.not_exists_sheet hκ.mul_partner hsurf hinf
      (isFlipSimplyConnected_lift hκ hD) he hT hkept
      ⟨fun k => V (E k), fun k => ?_, fun k => ?_, fun k => ?_⟩
    · show V (E (wholePairing hz u k)) = V (E k)
      rw [← hend, h₀]
    · show V (E (R.sidePerm k)) = V (E k)
      rw [← hside, h₁]
    · show V (E (R.sheetPerm k)) = V (E k) * κ (k.1.2.tetrahedron, k.1.2.face)
      rw [← hsheet, h₂, (hplace k).1, (hplace k).2]
  · exact (Nat.card_congr E).symm.trans (Nat.card_congr (wholeNode hz u))

end LowDimensionalTopology.Tower
