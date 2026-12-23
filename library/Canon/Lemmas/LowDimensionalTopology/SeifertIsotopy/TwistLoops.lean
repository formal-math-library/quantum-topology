/-
The twist of a middle level on polygons of heights and on small circles at a spot.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TurnedWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistBlocks
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic

/-!
# The twist on loops of the level

Let the part `q` have multiplicity two and `α q + 2 d = 1`. The twist carries a polygon of heights
with the turns `d - 1`, `d` in `q` to the polygon of the exchanged heights, and a small circle at a
spot to the same circle run backwards, up to homotopy in the level.

## Main results

* `Manifold3.SeifertBlocks.homotopic_twist_loops`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Products of exchanged steps are conjugate, for the first part. -/
theorem isConj_twist_even {G H : Type*} [Group G] [Group H] (φ : G →* H) {u v x : G}
    {u' v' x' K : H} (hv : φ v = K * v' * K⁻¹) (hx : φ x = K * (x' * v') * K⁻¹)
    (hu : φ u = K * (x' * v' * x'⁻¹ * u'⁻¹ * v') * K⁻¹) {e b : ℕ → ℤ}
    (he : ∀ l, e l = 0 ∨ e l = 1) {n : ℕ} (hn : e n = e 0) :
    IsConj (φ ((List.range n).map fun l => u ^ (e l - 1) * x * v ^ b l).prod)
      ((List.range n).map
        fun l => u' ^ (1 - e l) * x' * v' ^ (b l + e l + e (l + 1) - 1)).prod := by
  have hψ : ∀ g, φ g = K * (((MulAut.conj K⁻¹).toMonoidHom.comp φ) g) * K⁻¹ := fun g => by
    simp [mul_assoc]
  have key := Quarters.prod_twist_even ((MulAut.conj K⁻¹).toMonoidHom.comp φ) (u := u) (v := v)
    (x := x) (u' := u') (v' := v') (x' := x') (by simp [hv, mul_assoc]) (by simp [hx, mul_assoc])
    (by simp [hu, mul_assoc]) (b := b) he n
  refine (isConj_iff.2 ⟨K * v' ^ (e 0 - 1), ?_⟩).symm
  rw [hψ, key, hn, mul_inv_rev, ← zpow_neg, neg_sub]
  simp only [mul_assoc]

/-- Products of exchanged steps are conjugate, for the second part. -/
theorem isConj_twist_odd {G H : Type*} [Group G] [Group H] (φ : G →* H) {u v x : G}
    {u' v' x' K : H} (hu : φ u = K * u' * K⁻¹) (hx : φ x = K * (u' * x') * K⁻¹)
    (hv : φ v = K * (u' * v'⁻¹ * x'⁻¹ * u' * x') * K⁻¹) {e b : ℕ → ℤ}
    (he : ∀ l, e l = 0 ∨ e l = 1) {n : ℕ} (hn : e n = e 0) :
    IsConj (φ ((List.range n).map fun l => u ^ b l * x * v ^ (e (l + 1) - 1)).prod)
      ((List.range n).map fun l =>
        u' ^ (b l + e (l + 1) + e l - 1) * x' * v' ^ (1 - e (l + 1))).prod := by
  have hψ : ∀ g, φ g = K * (((MulAut.conj K⁻¹).toMonoidHom.comp φ) g) * K⁻¹ := fun g => by
    simp [mul_assoc]
  have key := Quarters.prod_twist_odd ((MulAut.conj K⁻¹).toMonoidHom.comp φ) (u := u) (v := v)
    (x := x) (u' := u') (v' := v') (x' := x') (by simp [hu, mul_assoc]) (by simp [hx, mul_assoc])
    (by simp [hv, mul_assoc]) (b := b) he n
  refine (isConj_iff.2 ⟨K * u' ^ (1 - e 0), ?_⟩).symm
  rw [hψ, key, hn, mul_inv_rev, ← zpow_neg, neg_sub]
  simp only [mul_assoc]

/-- Conjugate elements have conjugate inverses. -/
theorem isConj_inv_inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, conj_inv.symm⟩

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.Quarters FundamentalGroup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)

/-- **The twist on loops.** Let `g` act on the letters of the blocks turned by `d` and `d - 1`
in `q` as the twist does. Then it carries each closed polygon of heights with the steps `d - 1`,
`d` in `q` to one of the exchanged heights, and a small circle at the spot `0` to that circle run
backwards. -/
theorem homotopic_twist_loops {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3} (hq : q ≠ 0) {d : ℤ}
    {αm am αn an : Fin 3 → ℤ} {Bm : SeifertBlocks o αm β am b} {Bn : SeifertBlocks o αn β an b}
    (hBm : ∀ ψ, ∀ z ∈ domain,
      Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z))
    (hBn : ∀ ψ, ∀ z ∈ domain,
      Bn.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q (d - 1)) z), z))
    (hm : Bm.height ε = B.height ε) (hn : Bn.height ε = B.height ε) {g : M → M}
    {f : C(↥(Bm.height ε ⁻¹' {midValue}), ↥(Bn.height ε ⁻¹' {midValue}))}
    (hf : ∀ x, (f x : M) = g x)
    {Qm : Quarters ↥(Bm.height ε ⁻¹' {midValue})} {Qn : Quarters ↥(Bn.height ε ⁻¹' {midValue})}
    (hQm : Bm.IsLevelQuarters hg Qm) (hQn : Bn.IsLevelQuarters hg Qn)
    {φ : FundamentalGroup _ (Qm.corner 0) →* FundamentalGroup _ (Qn.corner 0)}
    (hφ : IsInducedHom f φ) {K : FundamentalGroup _ (Qn.corner 0)}
    (hK₁ : q = 1 → φ Qm.letters.U = K * (Qn.letters.V * Qn.letters.U⁻¹ * Qn.letters.S *
        Qn.letters.V * Qn.letters.S⁻¹) * K⁻¹ ∧ φ Qm.letters.V = K * Qn.letters.V * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.S * Qn.letters.V⁻¹) * K⁻¹)
    (hK₂ : q = 2 → φ Qm.letters.U = K * Qn.letters.U * K⁻¹ ∧
      φ Qm.letters.V = K * (Qn.letters.S⁻¹ * Qn.letters.U * Qn.letters.S * Qn.letters.V⁻¹ *
        Qn.letters.U) * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.U⁻¹ * Qn.letters.S) * K⁻¹)
    {gL : C(↥(B.height ε ⁻¹' {midValue}), ↥(B.height ε ⁻¹' {midValue}))}
    (hgL : ∀ x, (gL x : M) = g x) :
    (∀ (P : ℕ) (Q : ℤ) (h h' : ℤ → ℝ)
      (c c' : C(Circle, ↥(B.height ε ⁻¹' {midValue}))),
      0 < P → (∀ n, h (n + 2 * (P : ℤ)) = h n + Q) →
      (∀ n, ∀ z : ℤ, h n ≠ z) → (∀ n, ∀ z : ℤ, h' n ≠ z) →
      (∀ n, stripPart n = q → ⌊h (n + 1)⌋ = ⌊h n⌋ + (d - 1) ∨ ⌊h (n + 1)⌋ = ⌊h n⌋ + d) →
      (∀ n, ⌊h' n⌋ = if stripPart n = q then ⌊h (n + 1)⌋ - (d - 1) else ⌊h (n - 1)⌋ + d) →
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h t)) →
      (∀ t : ℝ, (c' (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h' t)) →
      (gL.comp c).Homotopic c') ∧
    ∀ (r : ℝ) (c : C(Circle, ↥(B.height ε ⁻¹' {midValue}))), 0 < r → r < 1 / 2 →
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) =
        B.levelChart hg ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) →
      (gL.comp c).Homotopic (c.comp ⟨fun z => z⁻¹, continuous_inv⟩) := by
  obtain ⟨jm, hjm⟩ := B.exists_levelId Bm hm
  obtain ⟨jn, hjn⟩ := B.exists_levelId Bn hn
  obtain ⟨jn', hjn'⟩ := Bn.exists_levelId B hn.symm
  have hgL' : gL = jn'.comp (f.comp jm) := ContinuousMap.ext fun x => Subtype.ext <| by
    simp [hjn', hf, hjm, hgL]
  subst hgL'
  have hback : ∀ c : C(Circle, ↥(B.height ε ⁻¹' {midValue})), jn'.comp (jn.comp c) = c := fun c =>
    ContinuousMap.ext fun z => Subtype.ext (by simp [hjn', hjn])
  have main : ∀ {c c' : C(Circle, ↥(B.height ε ⁻¹' {midValue}))}
      {w : FundamentalGroup _ (Qm.corner 0)} {w' : FundamentalGroup _ (Qn.corner 0)},
      RepresentsLoop w (jm.comp c) → RepresentsLoop w' (jn.comp c') → IsConj (φ w) w' →
        ((jn'.comp (f.comp jm)).comp c).Homotopic c' := fun {c c' w w'} h h' hc => by
    have h1 : RepresentsLoop w' (f.comp (jm.comp c)) :=
      ((hφ.representsLoop h).iff_isConj).2 hc
    have h2 := (ContinuousMap.Homotopic.refl jn').comp (h1.homotopic_of_representsLoop h')
    rwa [hback] at h2
  refine ⟨?_, ?_⟩
  · intro P Q h h' c c' hP hh hh1 hh2 hlev hfl hc hc'
    have hcm := B.representsLoop_heightLine Bm hε hε' hg hBm hQm jm hjm hP hh1 (c := jm.comp c)
      fun t => by simp [hjm, hc]
    have hcn := B.representsLoop_heightLine Bn hε hε' hg hBn hQn jn hjn hP hh2 (c := jn.comp c')
      fun t => by simp [hjn, hc']
    refine main hcm hcn ?_
    rw [map_inv]
    apply isConj_inv_inv
    set δ := turnedStep (Pi.single q d) h with hδ
    set δ' := turnedStep (Pi.single q (d - 1)) h' with hδ'
    have hper : ∀ j, δ (j + 2 * (P : ℤ)) = δ j := fun j => turnedStep_add_period hh _ j
    rcases (show q = 1 ∨ q = 2 by fin_cases q <;> simp at hq ⊢) with rfl | rfl
    · obtain ⟨hU, hV, hS⟩ := hK₁ rfl
      have hev : ∀ l : ℤ, stripPart (2 * l) = 1 := fun l => by simp [stripPart]
      have hod : ∀ l : ℤ, stripPart (2 * l + 1) ≠ 1 := fun l => by
        simp [stripPart]
      have he : ∀ l : ℕ, δ (2 * (l : ℤ)) + 1 = 0 ∨ δ (2 * (l : ℤ)) + 1 = 1 := fun l => by
        rcases hlev _ (hev l) with e | e <;> simp [δ, turnedStep, hev, e]
      convert isConj_twist_even φ (u := Qm.letters.U⁻¹) (v := Qm.letters.V⁻¹) (x := Qm.letters.S)
        (u' := Qn.letters.U⁻¹) (v' := Qn.letters.V⁻¹) (x' := Qn.letters.S) (K := K)
        (by rw [map_inv, hV]; group) (by rw [hS]) (by rw [map_inv, hU]; group)
        (b := fun l => δ (2 * (l : ℤ) + 1)) he (n := P)
        (by simpa using hper 0) using 1
      · congr 2; refine List.map_congr_left fun l _ => ?_
        simp
      · congr 1; refine List.map_congr_left fun l _ => ?_
        have e1 : δ' (2 * (l : ℤ)) = 1 - (δ (2 * (l : ℤ)) + 1) := by
          simp only [δ, δ', turnedStep, hfl, hev, hod, if_true, if_false, Pi.single_eq_same,
            add_sub_cancel_right]
          ring
        have e2 : δ' (2 * (l : ℤ) + 1) = δ (2 * (l : ℤ) + 1) + (δ (2 * (l : ℤ)) + 1) +
            (δ (2 * ((l + 1 : ℕ) : ℤ)) + 1) - 1 := by
          push_cast
          simp only [δ, δ', turnedStep, hfl, show 2 * (l : ℤ) + 1 + 1 = 2 * (l + 1) by ring, hev,
            hod, if_true, if_false, Pi.single_eq_same, add_sub_cancel_right,
            Pi.single_eq_of_ne (hod _)]
          ring
        rw [e1, e2]
    · obtain ⟨hU, hV, hS⟩ := hK₂ rfl
      have hod : ∀ l : ℤ, stripPart (2 * l + 1) = 2 := fun l => by simp [stripPart]
      have hev : ∀ l : ℤ, stripPart (2 * l) ≠ 2 := fun l => by simp [stripPart]
      have he : ∀ l : ℕ, δ (2 * (l : ℤ) - 1) + 1 = 0 ∨ δ (2 * (l : ℤ) - 1) + 1 = 1 := fun l => by
        have hl : stripPart (2 * (l : ℤ) - 1) = 2 := by
          rw [show 2 * (l : ℤ) - 1 = 2 * (l - 1) + 1 by ring]; exact hod _
        rcases hlev _ hl with e | e
        all_goals rw [sub_add_cancel] at e; simp [δ, turnedStep, hl, e]
      convert isConj_twist_odd φ (u := Qm.letters.U⁻¹) (v := Qm.letters.V⁻¹) (x := Qm.letters.S)
        (u' := Qn.letters.U⁻¹) (v' := Qn.letters.V⁻¹) (x' := Qn.letters.S) (K := K)
        (by rw [map_inv, hU]; group) (by rw [hS]) (by rw [map_inv, hV]; group)
        (b := fun l => δ (2 * (l : ℤ))) he (n := P)
        (by simpa [show 2 * (P : ℤ) - 1 = -1 + 2 * P by ring] using hper (-1)) using 1
      · congr 2; refine List.map_congr_left fun l _ => ?_
        simp [show 2 * ((l : ℤ) + 1) - 1 = 2 * l + 1 by ring]
      · congr 1; refine List.map_congr_left fun l _ => ?_
        have hm1 : stripPart (2 * (l : ℤ) - 1) = 2 := by
          rw [show 2 * (l : ℤ) - 1 = 2 * (l - 1) + 1 by ring]; exact hod _
        have e1 : δ' (2 * (l : ℤ)) = δ (2 * (l : ℤ)) + (δ (2 * ((l + 1 : ℕ) : ℤ) - 1) + 1) +
            (δ (2 * (l : ℤ) - 1) + 1) - 1 := by
          push_cast
          simp only [δ, δ', turnedStep, hfl, show 2 * ((l : ℤ) + 1) - 1 = 2 * l + 1 by ring, hev,
            hod, hm1, if_true, if_false, Pi.single_eq_same, sub_add_cancel,
            Pi.single_eq_of_ne (hev _)]
          ring
        have e2 : δ' (2 * (l : ℤ) + 1) = 1 - (δ (2 * ((l + 1 : ℕ) : ℤ) - 1) + 1) := by
          push_cast
          simp only [δ, δ', turnedStep, hfl, show 2 * ((l : ℤ) + 1) - 1 = 2 * l + 1 by ring,
            show 2 * (l : ℤ) + 1 + 1 = 2 * (l + 1) by ring, hev, hod, if_true, if_false,
            Pi.single_eq_same]
          ring
        rw [e1, e2]
  · intro r c hr hr' hc
    have hcm := B.representsLoop_spotCircle Bm hε hε' hg hBm hQm jm hjm hr hr' (c := jm.comp c)
      fun t => by simp [hjm, hc]
    have hcn := B.representsLoop_spotCircle Bn hε hε' hg hBn hQn jn hjn hr hr' (c := jn.comp c)
      fun t => by simp [hjn, hc]
    refine main hcm ((hcn.inv (γ' := jn.comp (c.comp ⟨fun z => z⁻¹, continuous_inv⟩))
      fun z => rfl)) ?_
    rw [map_inv]
    apply isConj_inv_inv
    set U := Qn.letters.U
    set V := Qn.letters.V
    set S := Qn.letters.S
    set N := Qn.letters.N
    have hrel : S * V⁻¹ * S⁻¹ = N * V⁻¹ * U * N⁻¹ * U⁻¹ := by
      have hR : S * V * S⁻¹ * N * V⁻¹ * U * N⁻¹ * U⁻¹ = 1 := Qn.letters.rel
      calc S * V⁻¹ * S⁻¹ = S * V⁻¹ * S⁻¹ * (S * V * S⁻¹ * N * V⁻¹ * U * N⁻¹ * U⁻¹) := by
            rw [hR, mul_one]
        _ = _ := by group
    refine IsConj.symm ?_
    rcases (show q = 1 ∨ q = 2 by fin_cases q <;> simp at hq ⊢) with rfl | rfl
    · obtain ⟨hU, hV, -⟩ := hK₁ rfl
      refine isConj_iff.2 ⟨K * (V * N * V⁻¹), ?_⟩
      rw [map_mul, map_inv, hU, hV]
      calc _ = K * (V * (N * V⁻¹ * U * N⁻¹ * U⁻¹) * U * V⁻¹) * K⁻¹ := by group
        _ = _ := by rw [← hrel]; group
    · obtain ⟨hU, hV, -⟩ := hK₂ rfl
      refine isConj_iff.2 ⟨K * (S⁻¹ * U * N * V⁻¹), ?_⟩
      rw [map_mul, map_inv, hU, hV]
      calc _ = K * (S⁻¹ * U * (N * V⁻¹ * U * N⁻¹ * U⁻¹) * S) * K⁻¹ := by group
        _ = _ := by rw [← hrel]; group

end Manifold3.SeifertBlocks

end
