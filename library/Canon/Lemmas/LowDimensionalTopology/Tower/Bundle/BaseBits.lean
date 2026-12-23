/-
The orientations of twisted products over the two trees.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseTrees
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Shift

/-!
# Orientations over trees of fans

Over a tree of fans a twisted product is trivial: carried down from the root, one bit for each
flag says which of its ends is the upper side, and flags with a common point in the tree differ by
their shift.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.exists_orientations`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

theorem cellOf_one_sv (φ : Φ) : B.cellOf 1 (B.sv φ) = B.cellOf 1 φ := B.cellOf_sv (by decide) φ

theorem cellOf_one_sf (φ : Φ) : B.cellOf 1 (B.sf φ) = B.cellOf 1 φ := B.cellOf_sf (by decide) φ

/-- The bit of a forest of fans on the flags at cells of one kind. -/
theorem exists_orientation {n : ℕ} (L : ProductLabels B n) (hc : B.HasUniqueCorners) {k : Fin 3}
    {D : FanForest B.Point Φ (B.Cell k)} (hD : D.IsValid) (hkey : D.key = B.cellOf k)
    (hedge : ∀ φ u, (u = (D.fan (D.key φ)).j φ ∨ (D.fan (D.key φ)).q φ = some u) →
      u.1.2.1 = some (B.cellOf 1 φ))
    (hhub : ∀ m φ u, D.key φ = m → (u = (D.fan m).apex ∨ u = (D.fan m).c φ) → ∀ ψ,
      (D.fan (D.key ψ)).Touches ψ u → D.key ψ = m)
    (hb : ∀ φ, B.cellOf 1 ((D.fan (D.key φ)).b φ) = B.cellOf 1 φ) :
    ∃ o : Φ → Bool, ∀ φ ψ u, (D.fan (D.key φ)).Touches φ u → (D.fan (D.key ψ)).Touches ψ u →
      xor (o φ) (o ψ) = L.shift φ ψ := by
  classical
  choose ref href using B.cellOf_surjective k
  let G : B.Cell k → B.Cell k → Bool := fun m p =>
    if h : ∃ χ χ' a e b, D.key χ = m ∧ D.key χ' = p ∧ D.link m = some (p, a, e, b) ∧
        D.CarriesSide χ a e b ∧ D.CarriesSide χ' a e b then
      xor (xor (L.shift (ref p) h.choose_spec.choose) (L.shift h.choose h.choose_spec.choose))
        (L.shift (ref m) h.choose)
    else false
  obtain ⟨β, hβ⟩ := D.exists_potential hD G
  refine ⟨fun φ => xor (β (B.cellOf k φ)) (L.shift (ref (B.cellOf k φ)) φ), fun φ ψ u hu hu' => ?_⟩
  have hroot : ∀ φ, B.cellOf k (ref (B.cellOf k φ)) = B.cellOf k φ := fun φ => href _
  by_cases hsame : B.cellOf k φ = B.cellOf k ψ
  · simp only [← hsame]
    rw [L.shift_trans hc (k := k) (hroot φ) hsame]
    cases β (B.cellOf k φ) <;> cases L.shift (ref (B.cellOf k φ)) φ <;> simp
  -- a common point of two nodes lies on the edge of both flags
  have hfar : ∀ {φ ψ : Φ}, B.cellOf k φ ≠ B.cellOf k ψ → (D.fan (D.key φ)).Touches φ u →
      (D.fan (D.key ψ)).Touches ψ u → u.1.2.1 = some (B.cellOf 1 φ) := by
    intro φ ψ hne hu hu'
    rcases hu with h | h | h | h
    · exact absurd (hhub _ φ u rfl (.inl h) ψ hu').symm (by simpa [hkey] using hne)
    · exact absurd (hhub _ φ u rfl (.inr h) ψ hu').symm (by simpa [hkey] using hne)
    · exact hedge φ u (.inl h)
    · exact hedge φ u (.inr h)
  -- flags of linked nodes at the edge between them
  have key : ∀ {φ ψ : Φ}, B.cellOf k φ ≠ B.cellOf k ψ →
      (D.fan (D.key φ)).Touches φ u → (D.fan (D.key ψ)).Touches ψ u →
      (∃ a e b, D.link (D.key φ) = some (D.key ψ, a, e, b) ∧ (u = a ∨ u = b ∨ some u = e)) →
      xor (xor (β (B.cellOf k φ)) (L.shift (ref (B.cellOf k φ)) φ))
        (xor (β (B.cellOf k ψ)) (L.shift (ref (B.cellOf k ψ)) ψ)) = L.shift φ ψ := by
    rintro φ ψ hne hu hu' ⟨a, e, b, hl, hmem⟩
    have e₁ := hfar hne hu hu'
    have e₂ := hfar (Ne.symm hne) hu' hu
    have hex : ∃ χ χ' a e b, D.key χ = D.key φ ∧ D.key χ' = D.key ψ ∧
        D.link (D.key φ) = some (D.key ψ, a, e, b) ∧
        D.CarriesSide χ a e b ∧ D.CarriesSide χ' a e b := by
      obtain ⟨χ, h1, h2⟩ := hD.linked _ _ a e b hl _ (.inl rfl)
      obtain ⟨χ', h3, h4⟩ := hD.linked _ _ a e b hl _ (.inr rfl)
      exact ⟨χ, χ', a, e, b, h1, h3, hl, h2, h4⟩
    obtain ⟨a', e', b', h1, h2, hl', hc1, hc2⟩ := hex.choose_spec.choose_spec
    set χ := hex.choose with hχ
    set χ' := hex.choose_spec.choose with hχ'
    obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ e = e' ∧ b = b' := by simpa using hl.symm.trans hl'
    -- the link lies on one edge
    have hcar : ∀ {χ : Φ}, D.CarriesSide χ a e b → u.1.2.1 = some (B.cellOf 1 χ) := by
      intro χ hχ
      rcases e with _ | m
      · obtain ⟨-, ha, hq⟩ := hχ
        rcases hmem with rfl | rfl | h
        exacts [hedge χ _ (.inl ha.symm), hedge χ _ (.inr hq), absurd h (by simp)]
      · obtain ⟨-, hq, hm, hqb⟩ := hχ
        rcases hmem with rfl | rfl | h
        · exact hedge χ _ (.inr hq)
        · have hk : D.key ((D.fan (D.key χ)).b χ) = D.key χ := by
            obtain ⟨fs, hfs, hO⟩ := hD.orbit (D.key χ)
            have h1 := (hO χ).1 rfl
            exact (hO _).2 ((hfs.mem_iff (hD.valid _).a_invol (hD.valid _).b_invol h1).2
              (.rel _ _ (.inr rfl)))
          rw [← hb χ]
          exact hedge ((D.fan (D.key χ)).b χ) _ (.inr (by rw [hk]; exact hqb))
        · exact hedge χ _ (.inl (by rw [Option.some_inj.1 h, hm]))
    have f1 : B.cellOf 1 χ = B.cellOf 1 φ := Option.some_inj.1 ((hcar hc1).symm.trans e₁)
    have f2 : B.cellOf 1 χ' = B.cellOf 1 ψ := Option.some_inj.1 ((hcar hc2).symm.trans e₂)
    have f3 : B.cellOf 1 φ = B.cellOf 1 ψ := Option.some_inj.1 (e₁.symm.trans e₂)
    rw [hkey] at h1 h2
    have hG : β (B.cellOf k φ) = xor (β (B.cellOf k ψ))
        (xor (xor (L.shift (ref (B.cellOf k ψ)) χ') (L.shift χ χ'))
          (L.shift (ref (B.cellOf k φ)) χ)) := by
      have h := hβ _ _ a e b hl
      simp only [G, dif_pos hex] at h
      rw [← hkey]
      exact h
    have s1 := L.shift_trans hc (k := k) (hroot φ) h1.symm (χ := χ)
    have s2 := L.shift_trans hc (k := k) (hroot ψ) h2.symm (χ := χ')
    have s3 := L.shift_trans hc (k := 1) f1.symm (f1.trans (f3.trans f2.symm)) (χ := χ')
    have s4 := L.shift_trans hc (k := 1) (f3.trans f2.symm) f2 (χ := ψ)
    have s5 : L.shift χ' ψ = L.shift ψ χ' := L.shift_comm hc (k := 1) f2.symm
    rw [hG, s1, s2, s4, s3, s5]
    cases β (B.cellOf k ψ) <;> cases L.shift (ref (B.cellOf k φ)) φ <;>
      cases L.shift (ref (B.cellOf k ψ)) ψ <;> cases L.shift φ χ <;> cases L.shift ψ χ' <;>
        cases L.shift χ χ' <;> rfl
  rcases hD.overlap φ ψ (by simpa [hkey] using hsame) u hu hu' with h | h
  · exact key hsame hu hu' h
  · rw [Bool.xor_comm]
    refine (key (Ne.symm hsame) hu' hu h).trans ?_
    exact L.shift_comm hc (k := 1)
      (Option.some_inj.1 ((hfar hsame hu hu').symm.trans (hfar (Ne.symm hsame) hu' hu)))

namespace SplitForests

variable (S : B.SplitForests)

/-- **The orientations of the two trees of each component.** -/
theorem exists_orientations [Finite Φ] {n : ℕ} (L : ProductLabels B n)
    (hc : B.HasUniqueCorners) : ∃ o₀ o₂ : Φ → Bool,
    (∀ φ ψ u, (B.vertexFan S.T S.F (B.cellOf 0 φ)).Touches φ u →
      (B.vertexFan S.T S.F (B.cellOf 0 ψ)).Touches ψ u → xor (o₀ φ) (o₀ ψ) = L.shift φ ψ) ∧
    (∀ φ ψ u, (B.faceFan S.T (B.cellOf 2 φ)).Touches φ u →
      (B.faceFan S.T (B.cellOf 2 ψ)).Touches ψ u → xor (o₂ φ) (o₂ ψ) = L.shift φ ψ) := by
  classical
  obtain ⟨o₀, h₀⟩ := exists_orientation L hc (S.isValid_vertexForest hc) rfl
    (fun φ u hu => by
      simp only [vertexForest, vertexFan] at hu
      rcases hu with rfl | hu
      · split_ifs <;> rfl
      · split_ifs at hu
        obtain rfl := Option.some_inj.1 hu
        rfl)
    (fun m φ u hm hu ψ hψ => by
      simp only [vertexForest, vertexFan, FanData.Touches] at hm hu hψ ⊢
      rcases hu with rfl | rfl <;> rcases hψ with h | h | h | h <;>
        (try split_ifs at h) <;> simp [cornerMid, vertexMid, edgePoint, edgeMid] at h <;>
          simp_all)
    (fun φ => cellOf_one_sf φ)
  obtain ⟨o₂, h₂⟩ := exists_orientation L hc (S.isValid_faceForest hc) rfl
    (fun φ u hu => by
      simp only [faceForest, faceFan] at hu
      rcases hu with rfl | hu
      · split_ifs <;> rfl
      · split_ifs at hu
        obtain rfl := Option.some_inj.1 hu
        rfl)
    (fun m φ u hm hu ψ hψ => by
      simp only [faceForest, faceFan, FanData.Touches] at hm hu hψ ⊢
      rcases hu with rfl | rfl <;> rcases hψ with h | h | h | h <;>
        (try split_ifs at h) <;> simp [cornerMid, vertexMid, edgePoint, edgeMid] at h <;>
          simp_all)
    (fun φ => cellOf_one_sv φ)
  exact ⟨o₀, o₂, h₀, h₂⟩

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
