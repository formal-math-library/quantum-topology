/-
Least coordinates among the states carried by one of given groups of translations.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedSteps
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastAmong

/-!
# Least carried coordinates

Given groups of translations, the states carried by one of them form a class that the steps of
normalisation keep.  So the class has least coordinates, and a part of these that is no union of
spheres is carried by the same group, so they can be taken connected.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.IsCarriedState`: the class.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_isLeastAmong_connected`: connected least carried coordinates.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {Λ : Subgroup G} {x : Fin n × Fin 10 → ℕ}

/-- The states carried by one of the given groups. -/
def IsCarriedState (κ : Fin n × Fin 4 → G) (𝒦 : Set (Subgroup G)) (M : ℕ) (Q : State g M) : Prop :=
  ∃ Λ ∈ 𝒦, IsCarried Q.endPerm Q.sidePerm Q.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ

/-- **A part of carried coordinates is carried.** -/
theorem IsCarried.piecePart {R : Set (Fin n × Fin 10 × ℕ)} (hc : IsCompatible x)
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R)
    (h : IsCarried (endPerm x) (sidePerm x) (g.sheetPerm hx)
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ) :
    IsCarried (endPerm (piecePart x R)) (sidePerm (piecePart x R))
      (g.sheetPerm (arcSum_piecePart_eq hc hx hR)) (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  have hsub : IsCarried ((endPerm x).subtypePerm (endPerm_mem_flagsIn (R := R) hc))
      ((sidePerm x).subtypePerm (sidePerm_mem_flagsIn hc ho))
      ((g.sheetPerm hx).subtypePerm (sheetPerm_mem_flagsIn hc hx hR))
      (fun φ => κ (φ.1.tetrahedron, φ.1.face)) Λ :=
    h.of_map Subtype.val 1
      (fun φ t => by
        rw [Pi.one_apply, Pi.one_apply, mul_one]
        exact liftSetoid_apply₀ (φ.1, t))
      (fun φ t => by
        rw [Pi.one_apply, Pi.one_apply, mul_one]
        exact liftSetoid_apply₁ (φ.1, t))
      fun φ t => by
        rw [Pi.one_apply, Pi.one_apply, mul_one, mul_one]
        exact liftSetoid_apply₂ (shift := fun φ : CellFlag x => κ (φ.tetrahedron, φ.face))
          (φ.1, t)
  refine hsub.congr (IsPieceSet.flagEquiv hc R) (IsPieceSet.flagEquiv_endPerm hc)
    (IsPieceSet.flagEquiv_sidePerm hc ho) (IsPieceSet.flagEquiv_sheetPerm hc hx hR) fun φ => ?_
  obtain ⟨h₁, h₂⟩ := partFlag_spec hc φ.1 φ.2
  have ht : (partFlag hc φ.1 φ.2).tetrahedron = φ.1.tetrahedron := by
    rw [← ((partFlag hc φ.1 φ.2).pieceOf_spec (hc.mono piecePart_le)).1, h₁,
      ← (φ.1.pieceOf_spec hc).1]; rfl
  rw [IsPieceSet.flagEquiv_apply]
  exact congrArg κ (Prod.ext ht (congrArg Prod.fst h₂))

/-- **Connected least carried coordinates exist** as soon as some developing carried state is no
union of spheres and the integral edge cocycles are exact. -/
theorem exists_isLeastAmong_connected (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ)
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {𝒦 : Set (Subgroup G)} {N : ℕ} (Q : State g N) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical)
    (hC : IsCarriedState κ 𝒦 N Q) :
    ∃ (x : Fin n × Fin 10 → ℕ) (h : IsLeastAmong g κ (IsCarriedState κ 𝒦) x),
      g.IsConnectedCoordinates x ∧ ∃ Λ ∈ 𝒦,
        IsCarried (endPerm x) (sidePerm x) (g.sheetPerm h.matching)
          (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  obtain ⟨x, hx, M, R, hc, ho, ⟨Λ, hΛ, hR⟩, harcs⟩ :=
    exists_isLeastAmong hrev hκ (C := IsCarriedState κ 𝒦)
      (fun hs _ _ ⟨Λ, hΛ, h⟩ => ⟨Λ, hΛ, isCarried_of_step hrev hκ hs h⟩) Q hD hns hC
  have hn := State.hasNoReturn_of_isClosed_of_isOpen hc ho
  have hxC : IsCarried (endPerm x) (sidePerm x) (g.sheetPerm hx.matching)
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
    have : Finite R.Crossing := Finite.of_equiv _ (State.HasArcs.flagEquiv harcs hn).symm
    exact hR.congr (State.HasArcs.flagEquiv harcs hn)
      (State.HasArcs.flagEquiv_endPerm harcs hn) (State.HasArcs.flagEquiv_sidePerm harcs hn)
      (State.HasArcs.flagEquiv_sheetPerm harcs hn) fun _ => rfl
  clear harcs hn hR hc ho R
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hcon : g.IsConnectedCoordinates x
    · exact ⟨x, hx, hcon, Λ, hΛ, hxC⟩
    have ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk => by simp [hx.octagonFree t k hk]
    obtain ⟨R, hR, hlt, hns'⟩ := exists_isPieceSet_not_isSpherical hx.compatible ho hx.matching
      hx.not_spherical hcon
    exact ih _ hlt (hx.piecePart hex hR hns') (hxC.piecePart hx.compatible ho hx.matching hR)

end LowDimensionalTopology.Tower.Carried
