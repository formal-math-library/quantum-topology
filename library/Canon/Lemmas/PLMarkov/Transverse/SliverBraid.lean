/-
The exponent sum of the braid of a polygonal link after a stabilisation near a free vertex.
-/
import Canon.Lemmas.Braid.StabilisationSign
import Canon.Lemmas.PLMarkov.StabSlices

/-!
# The sign of a stabilisation near a vertex

A stabilisation of a positive polygonal link replaces the edge `A B` by `A C D B`; its strands are
those of the link, except that the strand of the edge becomes two strands, `X` on `A C` and on the
tooth and `Y` on the tooth and on the edge `B B'` after `B`.  If `C` comes before `B'` and the part
of the two strands between the half-planes of `B` and of `C` lies, together with the point where
the axis pierces the tooth, in a convex set that is free of the rest of the link, then the sign of
the stabilisation is read off the order of the slopes of `X` and `Y` seen from that point of the
axis.

* `Braid.toAdd_exponentSum_of_isRightStab`: the exponent sum grows by one when `X` is the lower
  one, and drops by one when it is the higher one.
-/

open PolyLink Real Set

namespace Braid

/-- A convex set contains the combinations of three of its points. -/
theorem combination_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {x y w : E} (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ K) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • x + b • y + c • w ∈ K := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    obtain rfl : c = 1 := by linarith
    simpa using hw
  · have h1 : (a / (a + b)) • x + (b / (a + b)) • y ∈ K :=
      hK hx hy (div_nonneg ha h0.le) (div_nonneg hb h0.le) (by field_simp)
    have h2 := hK h1 hw h0.le hc habc
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne',
      mul_div_cancel₀ _ h0.ne'] at h2

variable {n : ℕ} {P : PolyLink n} {i : Fin n} {A B C D B' : R3} {l : List R3}

/-- **The sign of a stabilisation near a vertex.**  Let a stabilisation replace the edge `A B` by
`A C D B`, let `B B'` be the edge after `B`, with `C` before `B'` in angle, let `q` be the height
at which the axis pierces the tooth, and let the convex set `K` contain that point of the axis and
the parts of `A C` and `B B'` between the half-planes of `B` and `C`, and meet the link only in
the edges `A B` and `B B'`.  If every point of `A C` is seen from the axis point below the point
of `B B'` in the same half-plane, the exponent sum of the braid grows by one; if it is seen
above, the exponent sum drops by one. -/
theorem toAdd_exponentSum_of_isRightStab
    (h : IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l)
    (hBB' : (B, B') ∈ P.edges) (hCB' : 0 < cross2 C B') {q β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ < 1) (hQ : axisPt q = C + β • (B - C) + γ • (D - C)) {K : Set R3}
    (hK : Convex ℝ K) (hqK : axisPt q ∈ K)
    (hAK : ∀ y ∈ segment ℝ A C, 0 ≤ cross2 B y → y ∈ K)
    (hBK : ∀ y ∈ segment ℝ B B', cross2 C y ≤ 0 → y ∈ K)
    (hfree : ∀ x ∈ P.carrier, x ∈ K → x ∈ segment ℝ A B ∨ x ∈ segment ℝ B B')
    {x y : Σ N, BraidGroup N} (hx : Braids P x)
    (hy : Braids (Function.update P i (A :: C :: D :: B :: l)) y) :
    ((∀ u ∈ segment ℝ A C, ∀ v ∈ segment ℝ B B', ∀ σ : ℝ, 0 < σ → 0 ≤ cross2 B u →
        cross2 C v ≤ 0 → v 0 = σ * u 0 → v 1 = σ * u 1 → (u 2 - q) * σ < v 2 - q) →
      Multiplicative.toAdd (BraidGroup.exponentSum y.1 y.2) =
        Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2) + 1) ∧
    ((∀ u ∈ segment ℝ A C, ∀ v ∈ segment ℝ B B', ∀ σ : ℝ, 0 < σ → 0 ≤ cross2 B u →
        cross2 C v ≤ 0 → v 0 = σ * u 0 → v 1 = σ * u 1 → v 2 - q < (u 2 - q) * σ) →
      Multiplicative.toAdd (BraidGroup.exponentSum y.1 y.2) =
        Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2) - 1) := by
  have hpi := pi_pos
  obtain ⟨m, r, z, g, hS, hg, rfl⟩ := hx
  obtain ⟨m₂, r₂, z₂, g₂, hS₂, hg₂, rfl⟩ := hy
  obtain rfl : m₂ = m + 1 := card_strands_of_tooth h.embedded h.isRotated h.embedded₂ h.pos_AB
    h.pos_AC h.neg_CB h.pos_CD h.pos_DB hS hS₂
  obtain ⟨ρA, θA, ρB, θB, ρC, θC, hρA, hρB, hρC, hA, hB, hC, hAB, hBC, hCA⟩ :=
    exists_cyl_of_cross2 h.pos_AB h.pos_AC h.neg_CB
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θA - π := ⟨_, rfl⟩
  have hφA : φ < θA := by linarith
  have hCφ : θC < φ + 2 * π := by linarith
  obtain ⟨k, X, Y, e, he, hek, heY, hoth, hbef, hkAB, haft, hXAC, hXtooth, hYtooth, hXYr,
      hXYz⟩ :=
    exists_strands_of_tooth' h.embedded h.isRotated h.pos_CD h.pos_DB h.embedded₂ hS hS₂ hρA hρB
      hρC hA hB hC hφA hAB hBC hCφ hCA
  have hXneY : X ≠ Y := hek ▸ heY k
  -- the angle of the end of the edge after `B`
  have hpB' : 0 < cross2 B B' := h.positive (B, B') hBB'
  obtain ⟨ρ', θ', hρ', hB', hθ'₁, hθ'₂⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρB, B 2)) hρB hB hpB'
  have hCθ' : θC < θ' := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [hC, hB', cross2_cyl] at hCB'
    have h1 : sin (θ' - θC) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    exact absurd hCB' (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (mul_pos hρC hρ').le h1))
  -- the signed distances of the vertices
  have tA : ∀ ψ, θA ≤ ψ → ψ ≤ θA + π → 0 ≤ turn A ψ := fun ψ h1 h2 => by
    rw [hA]
    exact turn_nonneg_of_mem hρA.le h1 h2
  have tB : ∀ ψ, θB ≤ ψ → ψ ≤ θB + π → 0 ≤ turn B ψ := fun ψ h1 h2 => by
    rw [hB]
    exact turn_nonneg_of_mem hρB.le h1 h2
  have tC : ∀ ψ, θC - π ≤ ψ → ψ ≤ θC → turn C ψ ≤ 0 := fun ψ h1 h2 => by
    rw [hC]
    exact turn_nonpos_of_mem hρC.le h1 h2
  have tB' : ∀ ψ, θ' - π ≤ ψ → ψ ≤ θ' → turn B' ψ ≤ 0 := fun ψ h1 h2 => by
    rw [hB']
    exact turn_nonpos_of_mem hρ'.le h1 h2
  have tB0 : turn B θB = 0 := by rw [hB, turn_cyl]; simp
  -- the strand `Y` runs along the edge after `B`
  obtain ⟨a, ha⟩ := hS.exists_edge hpB' (segment_subset_carrier (e := (B, B')) hBB') hBC.le
    (fun ψ hψ => ⟨tB ψ hψ.1 (by linarith [hψ.2]), tB' ψ (by linarith [hψ.1]) (by linarith [hψ.2])⟩)
  have hak : a = k := by
    apply hS.eq_of_cyl_eq (θ := θB)
    have h1 : turn A θB ≠ 0 := by
      rw [hA]
      exact (turn_pos_of_mem hρA hAB (by linarith)).ne'
    have h2 : turn B' θB ≠ 0 := by
      rw [hB']
      exact (turn_neg_of_mem hρ' (by linarith) (by linarith)).ne
    rw [(ha θB ⟨le_rfl, hBC.le⟩).1, (ha θB ⟨le_rfl, hBC.le⟩).2, (hkAB θB ⟨hAB.le, le_rfl⟩).1,
      (hkAB θB ⟨hAB.le, le_rfl⟩).2, cyl_edge_of_turn_left tB0 h2, cyl_edge_of_turn_right h1 tB0]
  rw [hak] at ha
  have hYmem : ∀ ψ ∈ Icc θB θC, ClosedBraid.cyl (r₂ Y ψ, z₂ Y ψ) ψ ∈ segment ℝ B B' := by
    intro ψ hψ
    obtain ⟨e1, e2⟩ := haft ψ ⟨hψ.1, by linarith [hψ.2]⟩
    rw [← e1, ← e2, (ha ψ hψ).1, (ha ψ hψ).2]
    exact cyl_edge_mem_segment hpB' (tB ψ hψ.1 (by linarith [hψ.2]))
      (tB' ψ (by linarith [hψ.1]) (by linarith [hψ.2]))
  have hXmem : ∀ ψ ∈ Icc θA θC, ClosedBraid.cyl (r₂ X ψ, z₂ X ψ) ψ ∈ segment ℝ A C := by
    intro ψ hψ
    rw [(hXAC ψ hψ).1, (hXAC ψ hψ).2]
    exact cyl_edge_mem_segment h.pos_AC (tA ψ hψ.1 (by linarith [hψ.2]))
      (tC ψ (by linarith [hψ.1]) hψ.2)
  have hkmem : ∀ ψ ∈ Icc θA θB, ClosedBraid.cyl (r k ψ, z k ψ) ψ ∈ segment ℝ A B := by
    intro ψ hψ
    rw [(hkAB ψ hψ).1, (hkAB ψ hψ).2]
    refine cyl_edge_mem_segment h.pos_AB (tA ψ hψ.1 (by linarith [hψ.2])) ?_
    rw [hB]
    exact turn_nonpos_of_mem hρB.le (by linarith [hψ.1]) hψ.2
  -- the cross products with the vertices in the window
  have hXcr : ∀ ψ ∈ Icc θB θC, 0 ≤ cross2 B (ClosedBraid.cyl (r₂ X ψ, z₂ X ψ) ψ) := fun ψ hψ => by
    rw [hB, cross2_cyl]
    exact mul_nonneg (mul_nonneg hρB.le (hS₂.radius_pos X ψ).le)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2]))
  have hYcr : ∀ ψ ∈ Icc θB θC, cross2 C (ClosedBraid.cyl (r₂ Y ψ, z₂ Y ψ) ψ) ≤ 0 := fun ψ hψ => by
    rw [hC, cross2_cyl]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρC.le (hS₂.radius_pos Y ψ).le)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hψ.2]) (by linarith [hψ.1]))
  -- the triangle of the axis point and the two strands is free in the window
  have hwin : ∀ ψ ∈ Icc θB θC, ∀ j, j ≠ k → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      r j ψ = a * r₂ X ψ + b * r₂ Y ψ → z j ψ = a * z₂ X ψ + b * z₂ Y ψ + c * q → False := by
    intro ψ hψ j hj a b c ha0 hb0 hc0 habc hr hz
    have hmemK : ClosedBraid.cyl (r j ψ, z j ψ) ψ ∈ K := by
      have h1 := combination_mem_of_convex hK
        (hAK _ (hXmem ψ ⟨by linarith [hψ.1], hψ.2⟩) (hXcr ψ hψ))
        (hBK _ (hYmem ψ hψ) (hYcr ψ hψ)) hqK ha0 hb0 hc0 habc
      convert h1 using 1
      refine ext3 ?_ ?_ ?_
      · simp [ClosedBraid.cyl, hr]; ring
      · simp [ClosedBraid.cyl, hr]; ring
      · simp [ClosedBraid.cyl, hz]
    rcases hfree _ ((hS.mem_iff ψ _ _ (hS.radius_pos j ψ)).2 ⟨j, rfl, rfl⟩) hmemK with hm | hm
    · obtain ⟨h1, h2, h3, h4⟩ := eq_edge_of_mem_segment h.pos_AB (hS.radius_pos j ψ) hm
      have hψ' : ψ ∈ Icc θA θB := mem_Icc_of_turn (pA := (ρA, A 2)) (pB := (ρB, B 2)) hρA hρB hAB
        (by linarith [hψ.1]) (by linarith [hψ.2]) (hA ▸ h1) (hB ▸ h2)
      exact hj (hS.injective ψ j k (h3.trans (hkAB ψ hψ').1.symm)
        (h4.trans (hkAB ψ hψ').2.symm))
    · obtain ⟨-, -, h3, h4⟩ := eq_edge_of_mem_segment hpB' (hS.radius_pos j ψ) hm
      exact hj (hS.injective ψ j k (h3.trans (ha ψ hψ).1.symm) (h4.trans (ha ψ hψ).2.symm))
  -- the two loops from the base angle
  set R : Fin (m + 1) → ℝ → ℝ := fun j θ => r j (θ + φ) with hRdef
  set Z : Fin (m + 1) → ℝ → ℝ := fun j θ => z j (θ + φ) with hZdef
  set R₂ : Fin (m + 2) → ℝ → ℝ := fun j θ => r₂ j (θ + φ) with hR₂def
  set Z₂ : Fin (m + 2) → ℝ → ℝ := fun j θ => z₂ j (θ + φ) with hZ₂def
  have hadd : Continuous fun θ : ℝ => θ + φ := continuous_id.add continuous_const
  have hRc : ∀ j, Continuous (R j) := fun j => (hS.continuous_radius j).comp hadd
  have hZc : ∀ j, Continuous (Z j) := fun j => (hS.continuous_height j).comp hadd
  have hR₂c : ∀ j, Continuous (R₂ j) := fun j => (hS₂.continuous_radius j).comp hadd
  have hZ₂c : ∀ j, Continuous (Z₂ j) := fun j => (hS₂.continuous_height j).comp hadd
  obtain ⟨γ₁, hγ₁⟩ := exists_holonomy (r := R) (z := Z) hRc hZc fun θ _ a b hab => by
    by_contra hcon
    push Not at hcon
    exact hab (hS.injective _ a b hcon.1 hcon.2)
  obtain ⟨γ₂, hγ₂⟩ := exists_holonomy (r := R₂) (z := Z₂) hR₂c hZ₂c fun θ _ a b hab => by
    by_contra hcon
    push Not at hcon
    exact hab (hS₂.injective _ a b hcon.1 hcon.2)
  have hes : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g) =
      Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) γ₁) :=
    (hS.lConjEquiv_of_shift hg hγ₁ (fun _ => ()) fun _ _ _ _ => rfl).exponentSum_eq
  have hes₂ : Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g₂) =
      Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) γ₂) :=
    (hS₂.lConjEquiv_of_shift hg₂ hγ₂ (fun _ => ()) fun _ _ _ _ => rfl).exponentSum_eq
  -- the merged loop: from `X` to `Y` in the window
  obtain ⟨t₁, ht₁def⟩ : ∃ t, t = θB - φ := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂def⟩ : ∃ t, t = θC - φ := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := by linarith
  have ht : t₁ < t₂ := by linarith
  have ht₂ : t₂ < 2 * π := by linarith
  obtain ⟨τ, hτ⟩ := hS.exists_perm_add_two_pi
  obtain ⟨τ₂, hτ₂⟩ := hS₂.exists_perm_add_two_pi
  have hloop : ∀ j, ∃ b, R j (2 * π) = R b 0 ∧ Z j (2 * π) = Z b 0 := fun j => ⟨τ j, by
    have h1 := hτ j φ
    simp only [hRdef, hZdef, zero_add]
    rw [add_comm (2 * π) φ]
    exact h1⟩
  have hloop₂ : ∀ j, ∃ b, R₂ j (2 * π) = R₂ b 0 ∧ Z₂ j (2 * π) = Z₂ b 0 := fun j => ⟨τ₂ j, by
    have h1 := hτ₂ j φ
    simp only [hR₂def, hZ₂def, zero_add]
    rw [add_comm (2 * π) φ]
    exact h1⟩
  set w : ℝ → ℝ := ramp t₁ t₂ with hwdef
  set Rm : Fin (m + 1) → ℝ → ℝ := fun j θ =>
    if j = k then (1 - w θ) * R₂ X θ + w θ * R₂ Y θ else R j θ with hRm
  set Zm : Fin (m + 1) → ℝ → ℝ := fun j θ =>
    if j = k then (1 - w θ) * Z₂ X θ + w θ * Z₂ Y θ else Z j θ with hZm
  have hRmk : ∀ θ, Rm k θ = (1 - w θ) * R₂ X θ + w θ * R₂ Y θ := fun θ => if_pos rfl
  have hZmk : ∀ θ, Zm k θ = (1 - w θ) * Z₂ X θ + w θ * Z₂ Y θ := fun θ => if_pos rfl
  have hRmo : ∀ j, j ≠ k → ∀ θ, Rm j θ = R j θ ∧ Zm j θ = Z j θ := fun j hj θ =>
    ⟨if_neg hj, if_neg hj⟩
  have hwc : Continuous w := continuous_ramp _ _
  have hRmc : ∀ j, Continuous (Rm j) := fun j => by
    by_cases hj : j = k
    · rw [hj, funext hRmk]
      exact ((continuous_const.sub hwc).mul (hR₂c X)).add (hwc.mul (hR₂c Y))
    · rw [funext fun θ => (hRmo j hj θ).1]
      exact hRc j
  have hZmc : ∀ j, Continuous (Zm j) := fun j => by
    by_cases hj : j = k
    · rw [hj, funext hZmk]
      exact ((continuous_const.sub hwc).mul (hZ₂c X)).add (hwc.mul (hZ₂c Y))
    · rw [funext fun θ => (hRmo j hj θ).2]
      exact hZc j
  have hmbef : ∀ θ ≤ t₁, Rm k θ = R₂ X θ ∧ Zm k θ = Z₂ X θ := fun θ hθ => by
    rw [hRmk, hZmk, hwdef, ramp_of_le ht.le hθ]
    constructor <;> ring
  have hmaft : ∀ θ, t₂ ≤ θ → Rm k θ = R₂ Y θ ∧ Zm k θ = Z₂ Y θ := fun θ hθ => by
    rw [hRmk, hZmk, hwdef, ramp_of_ge ht hθ]
    constructor <;> ring
  -- the link is moved into the merged loop
  obtain ⟨γm, hγm, hconjm⟩ := Holonomy.exists_slotConj_of_move (X := k) (r₁ := Rm) (z₁ := Zm)
    (fun j => (hRc j).continuousOn) (fun j => (hZc j).continuousOn)
    (fun j => (hRmc j).continuousOn) (fun j => (hZmc j).continuousOn) hloop
    (fun j hj θ _ => hRmo j hj θ)
    (by
      obtain ⟨e1, e2⟩ := hbef φ ⟨le_rfl, hφA.le⟩
      rw [(hmbef 0 ht₁.le).1, (hmbef 0 ht₁.le).2]
      simp only [hRdef, hZdef, hR₂def, hZ₂def, zero_add]
      exact ⟨e1.symm, e2.symm⟩)
    (by
      obtain ⟨e1, e2⟩ := haft (2 * π + φ) ⟨by linarith, by linarith⟩
      rw [(hmaft _ ht₂.le).1, (hmaft _ ht₂.le).2]
      exact ⟨e1.symm, e2.symm⟩)
    (fun θ hθ j hj u hu hcon => by
      obtain ⟨hr, hz⟩ := hcon
      rcases le_total θ t₁ with hle | hle
      · rw [(hmbef θ hle).1] at hr
        rw [(hmbef θ hle).2] at hz
        rcases le_total (θ + φ) θA with hθA | hθA
        · obtain ⟨e1, e2⟩ := hbef (θ + φ) ⟨by linarith [hθ.1], hθA⟩
          refine hj (hS.injective (θ + φ) j k ?_ ?_)
          · change R j θ = R k θ
            rw [hr]
            simp only [hRdef, hR₂def]
            rw [← e1]
            ring
          · change Z j θ = Z k θ
            rw [hz]
            simp only [hZdef, hZ₂def]
            rw [← e2]
            ring
        · have hψ : θ + φ ∈ Icc θA θB := ⟨hθA, by linarith⟩
          obtain ⟨o1, o2⟩ := hoth j hj (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hr' : r₂ (e j) (θ + φ) = (1 - (1 - u)) * r₂ X (θ + φ) + (1 - u) * r k (θ + φ) := by
            rw [← o1]
            simp only [hRdef, hR₂def] at hr
            rw [hr]
            ring
          have hz' : z₂ (e j) (θ + φ) = (1 - (1 - u)) * z₂ X (θ + φ) + (1 - u) * z k (θ + φ) := by
            rw [← o2]
            simp only [hZdef, hZ₂def] at hz
            rw [hz]
            ring
          rcases eq_or_eq_of_isStrands_tether_stab_right h.embedded h.isRotated h.ne_line h.free
            h.pos_AC h.neg_CB h.pos_CD h.pos_DB h.free' hS₂ (hXmem _ ⟨hψ.1, by linarith [hψ.2]⟩)
            (segment_subset_triangle A B C (hkmem _ hψ)) (hS₂.radius_pos X _) (e j)
            (by linarith [hu.2]) (by linarith [hu.1]) hr' hz' with h1 | h1
          · exact hj (he ((hS₂.injective _ (e j) X h1.1 h1.2).trans hek.symm))
          · rw [← o1, ← o2] at h1
            have hψB : θ + φ = θB := eq_of_cyl_eq_cyl (p := (r j (θ + φ), z j (θ + φ)))
              (p' := (ρB, B 2)) (hS.radius_pos j _) hρB (h1.trans hB)
              (by linarith [hψ.1]) (by linarith [hψ.2])
            apply hj
            rw [hψB] at h1
            apply hS.eq_of_cyl_eq (θ := θB)
            have h2 : turn A θB ≠ 0 := by
              rw [hA]
              exact (turn_pos_of_mem hρA hAB (by linarith)).ne'
            rw [h1, (hkAB θB ⟨hAB.le, le_rfl⟩).1, (hkAB θB ⟨hAB.le, le_rfl⟩).2,
              cyl_edge_of_turn_right h2 tB0]
      · obtain ⟨e1, e2⟩ := haft (θ + φ) ⟨by linarith, by linarith [hθ.2]⟩
        rcases le_total θ t₂ with hle₂ | hle₂
        · refine hwin (θ + φ) ⟨by linarith, by linarith⟩ j hj (u * (1 - w θ))
            (1 - u * (1 - w θ)) 0 (mul_nonneg hu.1 (sub_nonneg.2 (ramp_le_one _ _ θ))) ?_ le_rfl
            (by ring) ?_ ?_
          · nlinarith [hu.1, hu.2, ramp_nonneg t₁ t₂ θ]
          · rw [hRmk] at hr
            simp only [hRdef, hR₂def] at hr
            rw [e1] at hr
            rw [hr]
            ring
          · rw [hZmk] at hz
            simp only [hZdef, hZ₂def] at hz
            rw [e2] at hz
            rw [hz]
            ring
        · rw [(hmaft θ hle₂).1] at hr
          rw [(hmaft θ hle₂).2] at hz
          refine hj (hS.injective (θ + φ) j k ?_ ?_)
          · change R j θ = R k θ
            rw [hr]
            simp only [hRdef, hR₂def]
            rw [← e1]
            ring
          · change Z j θ = Z k θ
            rw [hz]
            simp only [hZdef, hZ₂def]
            rw [← e2]
            ring) hγ₁
  have hesm : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) γ₁) =
      Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) γm) :=
    (hconjm.lConjEquiv (fun _ => ())).exponentSum_eq
  have hloopm : ∀ j, ∃ b, Rm j (2 * π) = Rm b 0 ∧ Zm j (2 * π) = Zm b 0 := fun j => by
    obtain ⟨b, hb⟩ := hloop j
    have h0 : ∀ b, Rm b 0 = R b 0 ∧ Zm b 0 = Z b 0 := fun b => by
      by_cases hbk : b = k
      · obtain ⟨e1, e2⟩ := hbef φ ⟨le_rfl, hφA.le⟩
        rw [hbk, (hmbef 0 ht₁.le).1, (hmbef 0 ht₁.le).2]
        simp only [hRdef, hZdef, hR₂def, hZ₂def, zero_add]
        exact ⟨e1.symm, e2.symm⟩
      · exact hRmo b hbk 0
    refine ⟨b, ?_⟩
    rw [(h0 b).1, (h0 b).2]
    by_cases hjk : j = k
    · obtain ⟨e1, e2⟩ := haft (2 * π + φ) ⟨by linarith, by linarith⟩
      rw [hjk, (hmaft _ ht₂.le).1, (hmaft _ ht₂.le).2]
      rw [hjk] at hb
      exact ⟨e1.symm.trans hb.1, e2.symm.trans hb.2⟩
    · rw [(hRmo j hjk _).1, (hRmo j hjk _).2]
      exact hb
  -- every strand other than `Y` is a strand of the link
  obtain ⟨π₀, hπ₀, hπ₀Y⟩ := exists_perm_castSucc_last he heY
  have hsurj : ∀ b, b ≠ Y → ∃ j, e j = b := fun b hb => by
    obtain ⟨c, rfl⟩ := π₀.surjective b
    induction c using Fin.lastCases with
    | last => exact absurd hπ₀Y hb
    | cast j => exact ⟨j, (hπ₀ j).symm⟩
  have hinjR : ∀ θ a b, a ≠ b → R₂ a θ = R₂ b θ → Z₂ a θ = Z₂ b θ → False :=
    fun θ a b hab h1 h2 => hab (hS₂.injective _ a b h1 h2)
  -- the stabilisation, once the strands are not on one ray
  have main : (∀ θ ∈ Icc t₁ t₂, (Z₂ X θ - q) * R₂ Y θ ≠ (Z₂ Y θ - q) * R₂ X θ) → _ := fun hN =>
    (Holonomy.lStabEquiv_of_visible (r := R₂) (z := Z₂) (r' := Rm) (z' := Zm) (e := e) (A := X)
      (B := Y) (k₀ := k) (q := q) (t₁ := t₁) (t₂ := t₂) (fun a => (hR₂c a).continuousOn)
      (fun a => (hZ₂c a).continuousOn) (fun a => (hRmc a).continuousOn)
      (fun a => (hZmc a).continuousOn) (fun a θ _ => hS₂.radius_pos a _) hloop₂ hloopm
      (by
        simp only [hR₂def, hZ₂def, zero_add]
        rw [add_comm (2 * π) φ]
        exact ⟨hXYr, hXYz⟩)
      hXneY ht₁ ht ht₂
      (fun θ hθ b hb s hs hcon => by
        rcases hs.2.eq_or_lt with rfl | hs1
        · exact hinjR θ b Y hb (by rw [hcon.1, one_mul]) (by linarith [hcon.2])
        · exact false_of_isStrands_visible_stab_right h.embedded h.isRotated h.ne_line h.free
            h.neg_CB h.pos_CD h.pos_DB h.free' hS₂ hβ hγ hβγ hQ
            (Or.inl (hYtooth (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) b hs.1 hs1 hcon.1
            hcon.2)
      (fun θ hθ b hb s hs hcon => by
        rcases hs.2.eq_or_lt with rfl | hs1
        · exact hinjR θ b X hb (by rw [hcon.1, one_mul]) (by linarith [hcon.2])
        · exact false_of_isStrands_visible_stab_right h.embedded h.isRotated h.ne_line h.free
            h.neg_CB h.pos_CD h.pos_DB h.free' hS₂ hβ hγ hβγ hQ
            (Or.inl (hXtooth (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) b hs.1 hs1 hcon.1
            hcon.2)
      hN he heY hek
      (fun j hj θ hθ => by
        obtain ⟨o1, o2⟩ := hoth j hj (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [(hRmo j hj θ).1, (hRmo j hj θ).2]
        exact ⟨o1, o2⟩)
      (fun θ hθ => hmbef θ hθ.2) (fun θ hθ => hmaft θ hθ.1)
      (fun θ _ => ⟨1 - w θ, w θ, 0, sub_nonneg.2 (ramp_le_one _ _ θ), ramp_nonneg _ _ θ, le_rfl,
        by ring, hRmk θ, by rw [hZmk]; ring⟩)
      (fun θ hθ b hbX hbY a₁ b₁ c₁ ha₁ hb₁ hc₁ habc hcon => by
        obtain ⟨j, rfl⟩ := hsurj b hbY
        have hj : j ≠ k := fun hjk => hbX (hjk ▸ hek)
        obtain ⟨o1, o2⟩ := hoth j hj (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        exact hwin (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ j hj a₁ b₁ c₁ ha₁ hb₁ hc₁
          habc (o1.trans hcon.1) (o2.trans hcon.2))
      hγ₂ hγm (fun _ => ()) rfl).2
  -- the order of the slopes
  have horder : ∀ θ ∈ Icc t₁ t₂, ∃ u ∈ segment ℝ A C, ∃ v ∈ segment ℝ B B',
      0 ≤ cross2 B u ∧ cross2 C v ≤ 0 ∧ v 0 = R₂ Y θ / R₂ X θ * u 0 ∧
        v 1 = R₂ Y θ / R₂ X θ * u 1 ∧ u 2 = Z₂ X θ ∧ v 2 = Z₂ Y θ := by
    intro θ hθ
    have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hX0 : R₂ X θ ≠ 0 := (hS₂.radius_pos X _).ne'
    refine ⟨_, hXmem _ ⟨by linarith [hψ.1], hψ.2⟩, _, hYmem _ hψ, hXcr _ hψ, hYcr _ hψ, ?_, ?_,
      rfl, rfl⟩
    · simp only [ClosedBraid.cyl, hR₂def] at hX0 ⊢
      simp
      field_simp
    · simp only [ClosedBraid.cyl, hR₂def] at hX0 ⊢
      simp
      field_simp
  rw [hes, hes₂, hesm]
  constructor
  · intro hlow
    have hlow' : ∀ θ ∈ Icc t₁ t₂, (Z₂ X θ - q) * R₂ Y θ < (Z₂ Y θ - q) * R₂ X θ := fun θ hθ => by
      obtain ⟨u, hu, v, hv, h1, h2, h3, h4, h5, h6⟩ := horder θ hθ
      have hX : 0 < R₂ X θ := hS₂.radius_pos X _
      have h7 := hlow u hu v hv _ (div_pos (hS₂.radius_pos Y _) hX) h1 h2 h3 h4
      rw [h5, h6, ← mul_div_assoc, div_lt_iff₀ hX] at h7
      exact h7
    exact (main fun θ hθ => (hlow' θ hθ).ne).1 hlow'
  · intro hhigh
    have hhigh' : ∀ θ ∈ Icc t₁ t₂, (Z₂ Y θ - q) * R₂ X θ < (Z₂ X θ - q) * R₂ Y θ := fun θ hθ => by
      obtain ⟨u, hu, v, hv, h1, h2, h3, h4, h5, h6⟩ := horder θ hθ
      have hX : 0 < R₂ X θ := hS₂.radius_pos X _
      have h7 := hhigh u hu v hv _ (div_pos (hS₂.radius_pos Y _) hX) h1 h2 h3 h4
      rw [h5, h6, ← mul_div_assoc, lt_div_iff₀ hX] at h7
      exact h7
    exact (main fun θ hθ => (hhigh' θ hθ).ne').2 hhigh'

end Braid
