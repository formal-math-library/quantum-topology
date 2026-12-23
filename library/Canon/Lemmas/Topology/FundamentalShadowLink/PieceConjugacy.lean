/-
One element conjugating two representations from their values on the lifted pieces.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts

/-!
# Conjugacy from the pieces

Two representations of the deck group are conjugate when on every lifted piece exactly one element
conjugates the meridians and pieces that share a triangle have the same element: across hexagons
the meridians are words in each other, and the covering is connected.

## Main result

* `FundamentalShadowLink.PieceLift.exists_conj`.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink.PieceLift

variable {g : ℕ} {D : FundamentalShadowLink g} {E : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] {p : E → D.Complement} {G : Type*} [Group G]

/-- **Conjugacy from the pieces.** -/
theorem exists_conj (hp : IsCoveringMap p) (ρ₀ ρ : deckTransformations p →* G)
    (hex : ∀ L : D.PieceLift p, ∃ c : G, ∀ k l,
      SemiconjBy c (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l)))
    (huniq : ∀ (L : D.PieceLift p) (c c' : G),
      (∀ k l, SemiconjBy c (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) →
      (∀ k l, SemiconjBy c' (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) → c = c')
    (hfold : ∀ (L : D.PieceLift p) (i : Fin 4) (c c' : G),
      (∀ k l, SemiconjBy c (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) →
      (∀ k l, SemiconjBy c' (ρ₀ (meridian hp (cross hp L i) k l))
        (ρ (meridian hp (cross hp L i) k l))) → c = c') :
    ∃ c : G, (∀ (L : D.PieceLift p) k l,
      SemiconjBy c (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) ∧
        ∀ φ, SemiconjBy c (ρ₀ φ) (ρ φ) := by
  choose c hc using hex
  have hflip : ∀ L j, c (hexFlip hp L j) = c L := fun L j => (huniq _ _ _ (hc _) fun k l => by
    rw [meridian_hexFlip, map_mul, map_mul]
    exact (hc L j k).mul_right (hc L l j))
  have hcross : ∀ L i, c (cross hp L i) = c L := fun L i => (hfold L i _ _ (hc L) (hc _)).symm
  have hshare : ∀ (L L' : D.PieceLift p) q q', L.toMap q = L'.toMap q' → c L' = c L :=
    fun L L' q q' h => by
      rcases neighbours hp h with ⟨rfl, -⟩ | ⟨j, -, rfl, -⟩ | ⟨i, -, -, rfl | ⟨j, -, rfl⟩⟩
      · rfl
      · exact hflip L j
      · exact hcross L i
      · rw [hflip, hcross]
  choose Lof qof hof using fun e => exists_toMap_eq hp e
  have hwell : ∀ L q, c (Lof (L.toMap q)) = c L := fun L q => hshare L _ q _ (hof _).symm
  have hloc : IsLocallyConstant fun e => c (Lof e) := fun s => (isOpen_iff hp).2 fun L => by
    by_cases hs : c L ∈ s
    · convert isOpen_univ
      exact eq_univ_of_forall fun q => by simpa [hwell] using hs
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun q => by simpa [hwell] using hs
  have hconst : ∀ L L', c L = c L' := fun L L' => by
    rw [← hwell L (hexCentre 0), ← hwell L' (hexCentre 0)]
    exact hloc.apply_eq_of_preconnectedSpace _ _
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  refine ⟨c (Lof e₀), fun L k l => hconst L (Lof e₀) ▸ hc L k l, fun φ => ?_⟩
  set L := Lof e₀
  set u := ρ φ * c L * (ρ₀ φ)⁻¹ with hu
  have hu' : u = c L := by
    rw [hconst L (φ • L)]
    refine huniq (φ • L) _ _ (fun k l => ?_) (hc _)
    rw [meridian_smul_lift, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
    have h1 : c L * ρ₀ (meridian hp L k l) = ρ (meridian hp L k l) * c L := hc L k l
    show u * _ = _ * u
    rw [hu]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (c L), h1]
    simp only [mul_assoc]
  show c L * ρ₀ φ = ρ φ * c L
  conv_lhs => rw [← hu', hu]
  rw [inv_mul_cancel_right]

end FundamentalShadowLink.PieceLift
