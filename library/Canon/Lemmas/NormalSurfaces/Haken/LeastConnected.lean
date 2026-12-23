/-
Least developing coordinates can be taken connected.
-/
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates
import Canon.Lemmas.NormalSurfaces.Haken.PartFlags
import Canon.Lemmas.NormalSurfaces.Haken.PartParity
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# Connected least developing coordinates

Every closed set of flags of a developing surface develops.  When the integral edge cocycles are
exact, a part of least developing coordinates that is no union of spheres is again one of them, and
of two complementary parts one is no union of spheres.  So some least coordinates are connected.

## Main results

* `NormalSurfaces.FlagMove.Develops.subtypePerm`: closed sets develop.
* `NormalSurfaces.Haken.exists_isPieceSet_not_isSpherical`: a smaller part that is no union of
  spheres.
* `NormalSurfaces.Haken.exists_isLeastDeveloping_connected`: connected least coordinates.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces

namespace FlagMove

variable {Φ G : Type*} [Group G] {r₀ r₁ r₂ : Perm Φ} {shift : Φ → G} {K : Set Φ}

/-- **A closed set of flags of a developing surface develops.** -/
theorem Develops.subtypePerm (hD : Develops r₀ r₁ r₂ shift) (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K)
    (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K) (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    Develops (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) fun φ => shift φ.1 := by
  classical
  intro H _ F hF₁ hF₂
  let F' : Φ → G → H := fun φ k => if h : φ ∈ K then F ⟨φ, h⟩ k else 1
  have hin : ∀ (φ : K) k, F' φ.1 k = F φ k := fun φ k => dif_pos φ.2
  have hout : ∀ φ, φ ∉ K → ∀ k, F' φ k = 1 := fun φ h k => dif_neg h
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H F' (fun φ k => by
      by_cases h : φ ∈ K
      · rw [hin ⟨φ, h⟩, ← hF₁ ⟨φ, h⟩]
        exact hin (r₁.subtypePerm h₁ ⟨φ, h⟩) k
      · rw [hout φ h, hout _ fun e => h ((h₁ φ).1 e)]) (fun φ k => by
      by_cases h : φ ∈ K
      · have e := hF₂ ⟨φ, h⟩ k
        rw [← hin (r₂.subtypePerm h₂ ⟨φ, h⟩),
          ← hin (r₀.subtypePerm h₀ (r₂.subtypePerm h₂ ⟨φ, h⟩)), ← hin ⟨φ, h⟩,
          ← hin (r₀.subtypePerm h₀ ⟨φ, h⟩)] at e
        exact e
      · have h' : r₂ φ ∉ K := fun e => h ((h₂ φ).1 e)
        rw [hout φ h, hout _ h', hout _ fun e => h ((h₀ φ).1 e),
          hout _ fun e => h' ((h₀ _).1 e)])
  refine ⟨fun φ k => P φ.1 k, fun φ k => hP₁ φ.1 k, fun φ k => hP₂ φ.1 k, fun φ k => ?_⟩
  show (P φ.1 k)⁻¹ * P (r₀ φ.1) k = _
  rw [hP, hin φ, show F' (r₀ φ.1) k = F (r₀.subtypePerm h₀ φ) k from
    hin (r₀.subtypePerm h₀ φ) k]

end FlagMove

/-- **The part of developing coordinates develops.** -/
theorem IsPieceSet.develops {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    {R : Set (τ × Fin 10 × ℕ)} {G : Type} [Group G] {κ : τ × Fin 4 → G} (hc : IsCompatible x)
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face)) :
    FlagMove.Develops (endPerm (piecePart x R)) (sidePerm (piecePart x R))
      (g.sheetPerm (arcSum_piecePart_eq hc hx hR)) fun φ => κ (φ.tetrahedron, φ.face) := by
  refine FlagMove.Develops.congr (IsPieceSet.flagEquiv hc R)
    (IsPieceSet.flagEquiv_endPerm hc) (IsPieceSet.flagEquiv_sidePerm hc ho)
    (IsPieceSet.flagEquiv_sheetPerm hc hx hR) (fun φ => ?_)
    (hD.subtypePerm (endPerm_mem_flagsIn hc) (sidePerm_mem_flagsIn hc ho)
      (sheetPerm_mem_flagsIn hc hx hR))
  obtain ⟨h₁, h₂⟩ := partFlag_spec hc φ.1 φ.2
  have ht : (partFlag hc φ.1 φ.2).tetrahedron = φ.1.tetrahedron := by
    rw [← ((partFlag hc φ.1 φ.2).pieceOf_spec (hc.mono piecePart_le)).1, h₁,
      ← (φ.1.pieceOf_spec hc).1]; rfl
  rw [IsPieceSet.flagEquiv_apply]
  exact congrArg κ (Prod.ext ht (congrArg Prod.fst h₂))

/-- When two complementary parts are unions of spheres, so is the whole. -/
theorem IsPieceSet.isSpherical_of_parts {τ : Type} [Finite τ] {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} {R : Set (τ × Fin 10 × ℕ)} (hc : IsCompatible x)
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R)
    (h₁ : FlagMove.IsSpherical (endPerm (piecePart x R)) (sidePerm (piecePart x R))
      (g.sheetPerm (arcSum_piecePart_eq hc hx hR)))
    (h₂ : FlagMove.IsSpherical (endPerm (piecePart x Rᶜ)) (sidePerm (piecePart x Rᶜ))
      (g.sheetPerm (arcSum_piecePart_eq hc hx hR.compl))) :
    FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx) := by
  have key : ∀ (S : Set (τ × Fin 10 × ℕ)) (hS : IsPieceSet g x S),
      FlagMove.defect ((endPerm x).subtypePerm (endPerm_mem_flagsIn (R := S) hc))
          ((sidePerm x).subtypePerm (sidePerm_mem_flagsIn hc ho))
          ((g.sheetPerm hx).subtypePerm (sheetPerm_mem_flagsIn hc hx hS)) =
        FlagMove.defect (endPerm (piecePart x S)) (sidePerm (piecePart x S))
          (g.sheetPerm (arcSum_piecePart_eq hc hx hS)) := fun S hS =>
    FlagMove.defect_congr (IsPieceSet.flagEquiv hc S) (IsPieceSet.flagEquiv_endPerm hc)
      (IsPieceSet.flagEquiv_sidePerm hc ho) (IsPieceSet.flagEquiv_sheetPerm hc hx hS)
  have e₁ := (key R hR).trans h₁
  have e₂ := (key Rᶜ hR.compl).trans h₂
  show FlagMove.defect _ _ _ = 0
  rw [FlagMove.defect_eq_add (endPerm_mem_flagsIn (R := R) hc) (sidePerm_mem_flagsIn hc ho)
    (sheetPerm_mem_flagsIn hc hx hR), e₁, zero_add]
  exact e₂

namespace Haken

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- **A part that is no union of spheres is least developing too.** -/
theorem IsLeastDeveloping.piecePart {R : Set (Fin n × Fin 10 × ℕ)}
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (h : IsLeastDeveloping g κ x) (hR : IsPieceSet g x R)
    (hns : ¬ FlagMove.IsSpherical (endPerm (piecePart x R)) (sidePerm (piecePart x R))
      (g.sheetPerm (arcSum_piecePart_eq h.compatible h.matching hR))) :
    IsLeastDeveloping g κ (piecePart x R) := by
  have ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k hk => by simp [h.octagonFree t k hk]
  have hcount : octagonCount x = 0 := Finset.sum_eq_zero fun t _ => by
    simp [h.octagonFree t]
  have hle : Nat.card (CellFlag (NormalSurfaces.piecePart x R)) ≤ Nat.card (CellFlag x) := by
    rw [← Nat.card_congr (IsPieceSet.flagEquiv h.compatible R)]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  exact
    { matching := arcSum_piecePart_eq h.compatible h.matching hR
      compatible := h.compatible.mono piecePart_le
      octagonFree := fun t k hk =>
        Nat.le_zero.1 ((piecePart_le (t, k)).trans (h.octagonFree t k hk).le)
      exact_edgeParity := hR.isExactCocycle_edgeParity h.compatible h.matching h.octagonFree
        (isCoorientable_of_exact h.compatible hcount h.exact_edgeParity) hex
      develops := hR.develops h.compatible ho h.matching h.develops
      not_spherical := hns
      le_weight := fun S hD hs => hle.trans (h.le_weight S hD hs)
      lt_weight := fun S hD hs he => hle.trans_lt (h.lt_weight S hD hs he) }

/-- **Of two complementary parts one is no union of spheres**: coordinates that are neither
connected nor a union of spheres have a smaller part that is no union of spheres. -/
theorem exists_isPieceSet_not_isSpherical (hc : IsCompatible x)
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hns : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hcon : ¬ g.IsConnectedCoordinates x) :
    ∃ (R : Set (Fin n × Fin 10 × ℕ)) (hR : IsPieceSet g x R),
      NormalSurfaces.piecePart x R < x ∧
        ¬ FlagMove.IsSpherical (endPerm (NormalSurfaces.piecePart x R))
          (sidePerm (NormalSurfaces.piecePart x R))
          (g.sheetPerm (arcSum_piecePart_eq hc hx hR)) := by
  have hpos : ∃ p, 0 < x p := by
    by_contra! h
    have : IsEmpty (CellFlag x) := ⟨fun φ => by
      have := (φ.pieceOf_spec hc).2.1
      exact absurd this (not_lt.2 ((h _).trans (Nat.zero_le _)))⟩
    refine hns ?_
    simp [FlagMove.IsSpherical, FlagMove.defect, FlagSurface.eulerChar, StateCircles.numCircles]
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : Fin n × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) ∧
      q.2.2 < x (q.1, q.2.1) ∧ ¬ Relation.ReflTransGen (g.PiecesAdjacent x) p q := by
    by_contra! h
    exact hcon ⟨hpos, h⟩
  let R : Set (Fin n × Fin 10 × ℕ) := {r | Relation.ReflTransGen (g.PiecesAdjacent x) p r}
  have hR : IsPieceSet g x R := fun a b e =>
    ⟨fun h => h.tail e, fun h => h.tail (piecesAdjacent_symm g e)⟩
  have hlt : ∀ (S : Set (Fin n × Fin 10 × ℕ)) (r : Fin n × Fin 10 × ℕ),
      r.2.2 < x (r.1, r.2.1) → r ∈ Sᶜ → NormalSurfaces.piecePart x S < x := by
    intro S r hr hrS
    refine lt_of_le_of_ne piecePart_le fun e => ?_
    have h := congrFun (piecePart_add_compl (x := x) (R := S)) (r.1, r.2.1)
    have h₁ := partPiece_lt hrS hr
    rw [Pi.add_apply, e] at h
    omega
  by_cases h : FlagMove.IsSpherical (endPerm (NormalSurfaces.piecePart x R))
      (sidePerm (NormalSurfaces.piecePart x R)) (g.sheetPerm (arcSum_piecePart_eq hc hx hR))
  · exact ⟨Rᶜ, hR.compl, hlt Rᶜ p hp fun h => h Relation.ReflTransGen.refl,
      fun hs => hns (hR.isSpherical_of_parts hc ho hx h hs)⟩
  · exact ⟨R, hR, hlt R q hq hpq, h⟩

/-- **Least developing coordinates can be taken connected** when the integral edge cocycles are
exact. -/
theorem exists_isLeastDeveloping_connected
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (hx : IsLeastDeveloping g κ x) :
    ∃ p, IsLeastDeveloping g κ p ∧ g.IsConnectedCoordinates p := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hcon : g.IsConnectedCoordinates x
    · exact ⟨x, hx, hcon⟩
    obtain ⟨R, hR, hlt, hns⟩ := exists_isPieceSet_not_isSpherical hx.compatible
      (fun t k hk => by simp [hx.octagonFree t k hk]) hx.matching hx.not_spherical hcon
    exact ih _ hlt (hx.piecePart hex hR hns)

end Haken

end NormalSurfaces
