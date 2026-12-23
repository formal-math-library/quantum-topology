import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Prepared
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SqueezeField

/-!
# Moving the critical values of a prepared sheet next to the levels

A prepared sheet is moved, away from the edge, in three phases: the levels of the chain are made
regular on it, each slab is squeezed into a collar at one of its ends, and in the collars the
height on the sheet is made to have finitely many non-degenerate critical values.

## Main results

* `Canon.Sutured.Prepared.exists_regular`, `Canon.Sutured.Prepared.exists_squeezed`
* `Canon.Sutured.Prepared.exists_morse_collars`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ ψ : SphereThree → ℂ} {n : ℕ}
  {t σ : ℕ → ℝ}

/-- The regular start: the sheet is moved so that the levels are regular for the height on it. -/
theorem Prepared.exists_regular (h : Prepared W P Q φ ψ n t σ) :
    ∃ ψ', Kept K P Q φ ψ ψ' ∧ ∀ x ∈ Q.sheet ψ', ∀ k ≤ n + 2,
      levelHeight x = allLevels W n t k → IsHeightRegular ψ' x := by
  obtain ⟨Φ, S, hΦ, h0, hU, -, hST, -, hreg⟩ :=
    h.carries.isSheet.exists_morse contMDiff_levelHeight (a := W.low) (b := W.high)
      (fun x _ hz => levelHeight_regular (W.Icc_subset hz) rfl) (fun x hx hz => h.regular_rim hx hz)
      (O := univ) isOpen_univ (fun x _ hz => absurd (mem_univ _) hz.2)
      ((Finset.range (n + 3)).image (allLevels W n t))
  refine ⟨Φ 1, Kept.of_path h.carries hΦ h0 hU, fun x hx k hk hxk =>
    hreg x hx ⟨hxk ▸ h.chain.allLevels_mem hk, fun hS => ?_⟩⟩
  rw [hxk] at hS
  exact Finset.disjoint_left.1 hST (Finset.mem_coe.1 hS)
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))

private theorem eventuallyEq_comp_symm {f : SphereThree → ℂ} {U : Set SphereThree} (hU : IsOpen U)
    {Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hfix : ∀ x ∈ U, Θ x = x) {x : SphereThree}
    (hx : x ∈ U) : f ∘ Θ.symm =ᶠ[𝓝 x] f :=
  eventually_of_mem (hU.mem_nhds hx) fun y hy =>
    congrArg f ((congrArg Θ.symm (hfix y hy).symm).trans (Θ.symm_apply_apply y))

private theorem eq_comp_symm {f : SphereThree → ℂ} {U : Set SphereThree}
    {Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hfix : ∀ x ∈ U, Θ x = x) {x : SphereThree}
    (hx : x ∈ U) : (f ∘ Θ.symm) x = f x :=
  congrArg f ((congrArg Θ.symm (hfix x hx).symm).trans (Θ.symm_apply_apply x))

/-- The squeeze: outside the collars the height on the sheet is regular. -/
theorem Prepared.exists_squeezed (h : Prepared W P Q φ ψ n t σ) {η : ℝ} (hη : 0 < η)
    (hreg : ∀ x ∈ Q.sheet ψ, ∀ k ≤ n + 2,
      levelHeight x = allLevels W n t k → IsHeightRegular ψ x) :
    ∃ ψ', Kept K P Q φ ψ ψ' ∧ ∀ x ∈ Q.sheet ψ', levelHeight x ∈ Icc W.low W.high →
      (∀ k < n + 2, levelHeight x ∉ collar W n t σ η k) → IsHeightRegular ψ' x := by
  suffices H : ∀ m ≤ n + 2, ∃ ψ', Kept K P Q φ ψ ψ' ∧ (∀ x ∈ Q.sheet ψ', ∀ k ≤ n + 2,
      levelHeight x = allLevels W n t k → IsHeightRegular ψ' x) ∧
      ∀ k < m, ∀ x ∈ Q.sheet ψ', levelHeight x ∈ Icc (allLevels W n t k) (allLevels W n t (k + 1)) →
        levelHeight x ∉ collar W n t σ η k → IsHeightRegular ψ' x by
    obtain ⟨ψ', hk, -, hs⟩ := H (n + 2) le_rfl
    refine ⟨ψ', hk, fun x hx hz hc => ?_⟩
    obtain ⟨k, hk', hkz⟩ := exists_mem_slab (n := n) (t := t) hz
    exact hs k hk' x hx hkz (hc k hk')
  intro m
  induction m with
  | zero => exact fun _ => ⟨ψ, Kept.refl h.carries, hreg, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    intro hm
    obtain ⟨χ, hχ, hlev, hdone⟩ := ih (by omega)
    have hp := h.congr hχ
    have hφ' := hp.carries.isSheet
    set a := allLevels W n t m
    set b := allLevels W n t (m + 1)
    have hab : Icc a b ⊆ Icc W.low W.high :=
      Icc_subset_Icc (h.chain.allLevels_mem (by omega : m ≤ n + 2)).1
        (h.chain.allLevels_mem (by omega : m + 1 ≤ n + 2)).2
    have hzreg : ∀ x ∈ Q.side, levelHeight x ∈ Icc a b →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) levelHeight x ≠ 0 := fun x _ hz =>
      levelHeight_regular (W.Icc_subset (hab hz)) rfl
    -- a move supported in the slab keeps what was achieved
    have key : ∀ {Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {U : Set SphereThree}, IsOpen U →
        {x | Q.height x ≤ 0 ∨ levelHeight x ∉ Ioo a b} ⊆ U → (∀ x ∈ U, Θ x = x) →
        (∀ x ∈ Q.sheet (χ ∘ Θ.symm), levelHeight x ∈ Icc a b →
          levelHeight x ∉ collar W n t σ η m → IsHeightRegular (χ ∘ Θ.symm) x) →
        ∃ ψ', Kept K P Q φ ψ ψ' ∧ (∀ x ∈ Q.sheet ψ', ∀ k ≤ n + 2,
          levelHeight x = allLevels W n t k → IsHeightRegular ψ' x) ∧
          ∀ k < m + 1, ∀ x ∈ Q.sheet ψ',
            levelHeight x ∈ Icc (allLevels W n t k) (allLevels W n t (k + 1)) →
            levelHeight x ∉ collar W n t σ η k → IsHeightRegular ψ' x := by
      intro Θ U hU hsub hfix hnew
      have hold : ∀ x ∈ Q.sheet (χ ∘ Θ.symm), levelHeight x ∉ Ioo a b →
          x ∈ Q.sheet χ ∧ (χ ∘ Θ.symm) =ᶠ[𝓝 x] χ := fun x hx hz =>
        ⟨⟨hx.1, (eq_comp_symm hfix (hsub (.inr hz))).symm.trans hx.2⟩,
          eventuallyEq_comp_symm hU hfix (hsub (.inr hz))⟩
      refine ⟨χ ∘ Θ.symm, hχ.trans (Kept.step_move (Kept.refl hp.carries) hU
        (fun x hx => hsub (.inl hx)) hfix), fun x hx k hk hxk => ?_, fun k hk x hx hz hc => ?_⟩
      · have hout : levelHeight x ∉ Ioo a b := by
          rw [hxk]
          rintro ⟨h1, h2⟩
          rcases le_or_gt k m with hkm | hkm
          · exact absurd (h.chain.allLevels_mono hkm (by omega)) (not_le.2 h1)
          · exact absurd (h.chain.allLevels_mono (Nat.succ_le_of_lt hkm) hk) (not_le.2 h2)
        obtain ⟨hs, he⟩ := hold x hx hout
        exact (hlev x hs k hk hxk).of_eventuallyEq he
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkm | rfl
        · have hout : levelHeight x ∉ Ioo a b := fun h' =>
            absurd ((h.chain.allLevels_mono (Nat.succ_le_of_lt hkm) (by omega)).trans_lt h'.1)
              (not_lt.2 hz.2)
          obtain ⟨hs, he⟩ := hold x hx hout
          exact (hdone k hkm x hs hz hc).of_eventuallyEq he
        · exact hnew x hx hz hc
    have hw : ∀ c, c = allLevels W n t m ∨ c = allLevels W n t (m + 1) → ∀ x ∈ Q.sheet χ,
        levelHeight x ∈ Icc a b → Q.height x = 0 ∨ levelHeight x = c →
        ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x w = 1 ∧
          mvfderiv (𝓡 3) (fun p => (χ p).im) x w = 0 ∧
            (Q.height x = 0 → 0 < σ m * mvfderiv (𝓡 3) Q.height x w) := by
      intro c hc x hx hz h'
      by_cases h0 : Q.height x = 0
      · obtain ⟨w, h1, h2, h3⟩ := hp.witness m (by omega) x ⟨h0, hx.2⟩ hz
        exact ⟨w, h1, h2, fun _ => h3⟩
      · obtain ⟨w, h1, h2⟩ := exists_witness_of_regular hφ' <| by
          rcases hc with rfl | rfl
          · exact hlev x hx m (by omega) (h'.resolve_left h0)
          · exact hlev x hx (m + 1) (by omega) (h'.resolve_left h0)
        exact ⟨w, h1, h2, fun h => absurd h h0⟩
    rcases h.sigma_cases m with hσ | hσ
    · obtain ⟨Φ, T, U, -, -, -, hU, hsub, hfix, -, hsheet, hres⟩ := hφ'.exists_squeezed
        contMDiff_levelHeight (by rw [hσ]; norm_num) hzreg (h.slab m (by omega))
        (hw a (.inl rfl)) hη
      refine key hU hsub (hfix T) fun x hx hz hc => ?_
      rcases eq_or_lt_of_le hz.2 with hb | hb
      · have hU' : x ∈ U := hsub (.inr fun h' => h'.2.ne hb)
        exact (hlev x ⟨hx.1, (eq_comp_symm (hfix T) hU').symm.trans hx.2⟩ (m + 1) (by omega) hb)
          |>.of_eventuallyEq (eventuallyEq_comp_symm hU (hfix T) hU')
      · have hcl : levelHeight x ≤ b - η := by
          by_contra h'
          exact hc (by rw [collar, if_pos hσ]; exact ⟨not_le.1 h', hb⟩)
        obtain ⟨w, h1, h2, -⟩ := hres x hx ⟨hz.1, hcl⟩
        exact isHeightRegular_of_witness (hsheet T) hx h1 h2
    · obtain ⟨Φ, T, U, -, -, -, hU, hsub, hfix, -, hsheet, hres⟩ := hφ'.exists_squeezed_down
        contMDiff_levelHeight (by rw [hσ]; norm_num) hzreg (h.slab m (by omega))
        (hw b (.inr rfl)) hη
      refine key hU hsub (hfix T) fun x hx hz hc => ?_
      rcases eq_or_lt_of_le hz.1 with ha | ha
      · have hU' : x ∈ U := hsub (.inr fun h' => h'.1.ne ha)
        exact (hlev x ⟨hx.1, (eq_comp_symm (hfix T) hU').symm.trans hx.2⟩ m (by omega) ha.symm)
          |>.of_eventuallyEq (eventuallyEq_comp_symm hU (hfix T) hU')
      · have hcl : a + η ≤ levelHeight x := by
          by_contra h'
          exact hc (by rw [collar, if_neg (by rw [hσ]; norm_num)]; exact ⟨ha, not_le.1 h'⟩)
        obtain ⟨w, h1, h2, -⟩ := hres x hx ⟨hcl, hz.2⟩
        exact isHeightRegular_of_witness (hsheet T) hx h1 h2

/-- Morse in the collars. -/
theorem Prepared.exists_morse_collars (h : Prepared W P Q φ ψ n t σ) {η : ℝ}
    (hreg : ∀ x ∈ Q.sheet ψ, levelHeight x ∈ Icc W.low W.high →
      (∀ k < n + 2, levelHeight x ∉ collar W n t σ η k) → IsHeightRegular ψ x) :
    ∃ (ψ' : SphereThree → ℂ) (S : Finset ℝ), Kept K P Q φ ψ ψ' ∧
      (∀ c ∈ S, ∃ k < n + 2, c ∈ collar W n t σ η k) ∧
      (∀ c ∈ Icc W.low W.high, Q.IsMorseLevel ψ' levelHeight c) ∧
      ∀ x ∈ Q.sheet ψ', levelHeight x ∈ Icc W.low W.high → levelHeight x ∉ (S : Set ℝ) →
        IsHeightRegular ψ' x := by
  have hO : IsOpen (⋃ k ∈ Iio (n + 2), collar W n t σ η k) := isOpen_biUnion fun k _ => by
    unfold collar; split_ifs <;> exact isOpen_Ioo
  obtain ⟨Φ, S, hΦ, h0, hU, hS, -, hmorse, hres⟩ :=
    h.carries.isSheet.exists_morse contMDiff_levelHeight (a := W.low) (b := W.high)
      (fun x _ hz => levelHeight_regular (W.Icc_subset hz) rfl) (fun x hx hz => h.regular_rim hx hz)
      hO (fun x hx hz => hreg x hx hz.1 fun k hk hc => hz.2 (mem_biUnion (mem_Iio.2 hk) hc)) ∅
  exact ⟨Φ 1, S, Kept.of_path h.carries hΦ h0 hU, fun c hc => by
      simpa using (hS (Finset.mem_coe.2 hc)).1,
    hmorse, fun x hx hz hn => hres x hx ⟨hz, hn⟩⟩

end Canon.Sutured

end
