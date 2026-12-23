/-
The twist of the blocks with its action on all four letters of the level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistBlocks

/-!
# The four letters under the twist

The twist of the blocks is followed on the fourth letter of the quarters as well. That letter is
the passage between the two sides through a slit, so with it the images of all loops at the top
end of a slit are known.

## Main results

* `Manifold3.SeifertBlocks.exists_twist_letters`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Quarters.Letters

variable {G₀ G₁ G₂ G₃ G₄ G₅ : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G₃] [Group G₄]
  [Group G₅] (L₀ : Letters G₀) (L₁ : Letters G₁) (L₂ : Letters G₂) (L₃ : Letters G₃)
  (L₄ : Letters G₄) (L₅ : Letters G₅) {φ₁ : G₀ →* G₁} {φ₂ : G₁ →* G₂} {φ₃ : G₂ →* G₃}
  {φ₄ : G₃ →* G₄} {φ₅ : G₄ →* G₅}

/-- The twist of the first part on the four letters. -/
theorem mapsTo_twist_one_full
    (h₁ : L₀.MapsTo φ₁ (L₁.U * L₁.N⁻¹ * L₁.N⁻¹) L₁.V L₁.S L₁.N)
    (h₂ : L₁.MapsTo φ₂ (L₂.U⁻¹ * L₂.V) (L₂.N⁻¹ * L₂.S * L₂.V * L₂.S⁻¹ * L₂.N) (L₂.S⁻¹ * L₂.N)
      (L₂.V⁻¹ * L₂.S * L₂.V * L₂.S⁻¹ * L₂.N))
    (h₃ : L₂.MapsTo φ₃ L₃.U L₃.V (L₃.U⁻¹ * L₃.S * L₃.V) (L₃.U⁻¹ * L₃.N))
    (h₄ : L₃.MapsTo φ₄ (L₄.U⁻¹ * L₄.V) (L₄.N⁻¹ * L₄.S * L₄.V * L₄.S⁻¹ * L₄.N) (L₄.S⁻¹ * L₄.N)
      (L₄.V⁻¹ * L₄.S * L₄.V * L₄.S⁻¹ * L₄.N))
    (h₅ : L₄.MapsTo φ₅ (L₅.U * L₅.N⁻¹ * L₅.N⁻¹) L₅.V L₅.S L₅.N) :
    let φ := φ₅.comp (φ₄.comp (φ₃.comp (φ₂.comp φ₁)))
    let K := L₅.N⁻¹ * L₅.S * L₅.V⁻¹ * L₅.S⁻¹
    φ L₀.U = K * (L₅.V * L₅.U⁻¹ * L₅.S * L₅.V * L₅.S⁻¹) * K⁻¹ ∧ φ L₀.V = K * L₅.V * K⁻¹ ∧
      φ L₀.S = K * (L₅.S * L₅.V⁻¹) * K⁻¹ ∧
      φ L₀.N = K * (L₅.N * L₅.V⁻¹ * L₅.U * L₅.N⁻¹ * L₅.N⁻¹) * K⁻¹ := by
  obtain ⟨u, v, s⟩ := mapsTo_twist_one L₀ L₁ L₂ L₃ L₄ L₅ h₁ h₂ h₃ h₄ h₅
  refine ⟨u, v, s, ?_⟩
  obtain ⟨-, -, -, d₁⟩ := h₁
  obtain ⟨-, -, -, d₂⟩ := h₂
  obtain ⟨-, b₃, c₃, d₃⟩ := h₃
  obtain ⟨a₄, b₄, c₄, d₄⟩ := h₄
  obtain ⟨a₅, b₅, c₅, d₅⟩ := h₅
  simp only [MonoidHom.comp_apply, map_mul, map_inv, d₁, d₂, b₃, c₃, d₃, a₄, b₄, c₄, d₄, a₅, b₅,
    c₅, d₅]
  group

/-- The twist of the second part on the four letters. -/
theorem mapsTo_twist_two_full
    (h₁ : L₀.MapsTo φ₁ L₁.U (L₁.V * L₁.S⁻¹ * L₁.N * L₁.S⁻¹ * L₁.N) L₁.S L₁.N)
    (h₂ : L₁.MapsTo φ₂ L₂.U (L₂.S * L₂.V⁻¹ * L₂.S⁻¹ * L₂.U)
      (L₂.U⁻¹ * L₂.V * L₂.N⁻¹ * L₂.S * L₂.V⁻¹ * L₂.S⁻¹ * L₂.U) (L₂.U⁻¹ * L₂.S⁻¹ * L₂.U))
    (h₃ : L₂.MapsTo φ₃ L₃.U (L₃.U⁻¹ * L₃.V * L₃.U) (L₃.S * L₃.V⁻¹ * L₃.U) (L₃.N * L₃.U))
    (h₄ : L₃.MapsTo φ₄ L₄.U (L₄.S * L₄.V⁻¹ * L₄.S⁻¹ * L₄.U)
      (L₄.U⁻¹ * L₄.V * L₄.N⁻¹ * L₄.S * L₄.V⁻¹ * L₄.S⁻¹ * L₄.U) (L₄.U⁻¹ * L₄.S⁻¹ * L₄.U))
    (h₅ : L₄.MapsTo φ₅ L₅.U (L₅.V * L₅.S⁻¹ * L₅.N * L₅.S⁻¹ * L₅.N) L₅.S L₅.N) :
    let φ := φ₅.comp (φ₄.comp (φ₃.comp (φ₂.comp φ₁)))
    let K := L₅.U⁻¹
    φ L₀.U = K * L₅.U * K⁻¹ ∧ φ L₀.V = K * (L₅.S⁻¹ * L₅.U * L₅.S * L₅.V⁻¹ * L₅.U) * K⁻¹ ∧
      φ L₀.S = K * (L₅.U⁻¹ * L₅.S) * K⁻¹ ∧
      φ L₀.N = K * (L₅.U⁻¹ * L₅.S * L₅.N⁻¹ * L₅.S * L₅.V⁻¹ * L₅.U) * K⁻¹ := by
  obtain ⟨u, v, s⟩ := mapsTo_twist_two L₀ L₁ L₂ L₃ L₄ L₅ h₁ h₂ h₃ h₄ h₅
  refine ⟨u, v, s, ?_⟩
  obtain ⟨-, -, -, d₁⟩ := h₁
  obtain ⟨-, -, -, d₂⟩ := h₂
  obtain ⟨a₃, -, c₃, -⟩ := h₃
  obtain ⟨a₄, b₄, c₄, -⟩ := h₄
  obtain ⟨a₅, b₅, c₅, d₅⟩ := h₅
  simp only [MonoidHom.comp_apply, map_mul, map_inv, d₁, d₂, a₃, c₃, a₄, b₄, c₄, a₅, b₅, c₅,
    d₅]
  group

end Manifold3.SeifertIsotopy.Quarters.Letters

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.Quarters
open scoped Real ComplexConjugate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)

/-- **The twist of the blocks on the four letters**: the isotopy that keeps the middle level and
its sides, with the images of the four letters. -/
theorem exists_twist_letters {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3} (hq : q ≠ 0) (hβ : β q = 2) {d : ℤ}
    (hd : α q + 2 * d = 1) :
    ∃ (αm am αn an : Fin 3 → ℤ) (Bm : SeifertBlocks o αm β am b)
      (Bn : SeifertBlocks o αn β an b) (g : M ≃ₜ M)
      (f : C(↥(Bm.height ε ⁻¹' {midValue}), ↥(Bn.height ε ⁻¹' {midValue})))
      (Qm : Quarters ↥(Bm.height ε ⁻¹' {midValue}))
      (Qn : Quarters ↥(Bn.height ε ⁻¹' {midValue}))
      (φ : FundamentalGroup _ (Qm.corner 0) →* FundamentalGroup _ (Qn.corner 0)),
      (∀ ψ, ∀ z ∈ domain,
        Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z)) ∧
      (∀ ψ, ∀ z ∈ domain,
        Bn.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q (d - 1)) z), z)) ∧
      Bm.height ε = B.height ε ∧ Bn.height ε = B.height ε ∧
      Homeomorph.IsotopicThrough ⊤ g 1 ∧
      g '' (B.height ε ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue ∧
      g '' (B.height ε ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue ∧
      (∀ x, (f x : M) = g x) ∧ Bm.IsLevelQuarters hg Qm ∧ Bn.IsLevelQuarters hg Qn ∧
      IsInducedHom f φ ∧ ∃ K : FundamentalGroup _ (Qn.corner 0),
        (q = 1 → φ Qm.letters.U = K * (Qn.letters.V * Qn.letters.U⁻¹ * Qn.letters.S *
            Qn.letters.V * Qn.letters.S⁻¹) * K⁻¹ ∧ φ Qm.letters.V = K * Qn.letters.V * K⁻¹ ∧
          φ Qm.letters.S = K * (Qn.letters.S * Qn.letters.V⁻¹) * K⁻¹ ∧
          φ Qm.letters.N = K * (Qn.letters.N * Qn.letters.V⁻¹ * Qn.letters.U * Qn.letters.N⁻¹ *
            Qn.letters.N⁻¹) * K⁻¹) ∧
        (q = 2 → φ Qm.letters.U = K * Qn.letters.U * K⁻¹ ∧
          φ Qm.letters.V = K * (Qn.letters.S⁻¹ * Qn.letters.U * Qn.letters.S * Qn.letters.V⁻¹ *
            Qn.letters.U) * K⁻¹ ∧
          φ Qm.letters.S = K * (Qn.letters.U⁻¹ * Qn.letters.S) * K⁻¹ ∧
          φ Qm.letters.N = K * (Qn.letters.U⁻¹ * Qn.letters.S * Qn.letters.N⁻¹ * Qn.letters.S *
            Qn.letters.V⁻¹ * Qn.letters.U) * K⁻¹) := by
  obtain ⟨r, hr, hrq, hrS⟩ : ∃ r : Fin 3, r ≠ 0 ∧ r ≠ q ∧
      insert q {0} = ({r} : Set (Fin 3))ᶜ := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    · refine ⟨2, by decide, by decide, ?_⟩
      ext l; fin_cases l <;> simp
    · refine ⟨1, by decide, by decide, ?_⟩
      ext l; fin_cases l <;> simp
  set n : Fin 3 → ℤ := Pi.single q (d - 1) with hn
  set δ : Fin 3 → ℤ := Pi.single q 1 with hδ
  set μ : Fin 3 → ℤ := Pi.single q (-1) + Pi.single r 1 with hμ
  -- the blocks
  obtain ⟨Bn, hpn, htn, hhn⟩ := B.exists_resected n
  obtain ⟨Bm, hpm, htm, hhm⟩ := Bn.exists_resected δ
  obtain ⟨B', σ, u₀, s, -, hσ, hσb, hσc, hσr, hp', ht'⟩ := Bm.exists_permuted r 1
  obtain ⟨B'', hp'', ht'', hh''⟩ := B'.exists_resected μ
  set u := min u₀ (-4)
  have hu₀ : u ≤ u₀ := min_le_left _ _
  have hu4 : u ≤ -4 := min_le_right _ _
  have hu : u ≤ -2 := by linarith
  have hpm' : ∀ ψ, ∀ z ∈ domain,
      Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z) := by
    intro ψ z hz
    rw [pants_resected_resected B Bn Bm hpn hpm ψ hz, hn, hδ, ← Pi.single_add, sub_add_cancel]
  have hαn : α q - ![n 1 + n 2, -n 1, -n 2] q * β q = -1 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals simp [hn, hβ]; linarith
  have hαm : (α q - ![n 1 + n 2, -n 1, -n 2] q * β q) - ![δ 1 + δ 2, -δ 1, -δ 2] q * β q = 1 := by
    rw [hαn]
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals simp [hδ, hβ]
  have hzero : ∀ {w : ℝ}, ‖(0 : ℂ)‖ ≤ Real.exp w := fun {w} => by
    simpa using (Real.exp_pos w).le
  have hcore' : ∀ j, ∃ e : ℝ, ∀ t, B'.torus j (t, 0) = Bm.torus (Equiv.swap 0 r j) (t + e, 0) :=
    fun j => by
      obtain ⟨e, c, h⟩ := ht' j
      exact ⟨e, fun t => by simpa [turnShift] using h t 0 hzero⟩
  have hcore'' : ∀ j, ∃ e : ℝ, ∀ t,
      B''.torus j (t, 0) = Bn.torus (Equiv.swap 0 r j) (t + e, 0) := fun j => by
    obtain ⟨e₁, c₁, h₁⟩ := ht'' j
    obtain ⟨e₂, hcore⟩ := hcore' j
    obtain ⟨e₃, c₃, h₃⟩ := htm (Equiv.swap 0 r j)
    refine ⟨e₁ + e₂ + e₃, fun t => ?_⟩
    have h := h₁ t 0 hzero
    simp only [turnShift, zero_mul] at h
    rw [h, hcore]
    have h := h₃ (t + e₁ + e₂) 0 hzero
    simp only [turnShift, zero_mul] at h
    rw [h]
    simp only [add_assoc]
  have hp1 : ∀ ψ, ∀ z ∈ domain, B'.pants (ψ, z) = Bm.pants (ψ + π, σ z) := fun ψ z hz => by
    rw [hp' ψ z hz, Int.cast_one, one_mul]
  have hwind : ∀ j, j ≠ 0 → turnWinding μ j + turnWinding δ (Equiv.swap 0 r j) = 0 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals
      obtain rfl | rfl : r = 1 ∨ r = 2 := by fin_cases r <;> simp at hr ⊢
    all_goals
      intro j hj
      fin_cases j <;> simp [turnWinding, hμ, hδ, Equiv.swap_apply_def] at hj hrq ⊢
  have hμsum : μ 1 + μ 2 = 0 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals
      obtain rfl | rfl : r = 1 ∨ r = 2 := by fin_cases r <;> simp at hr ⊢
    all_goals simp [hμ] at hrq ⊢
  -- the stages
  obtain ⟨ka, fa, Qm, Tm, φa, hka, hka1, hka2, hfa, hlevm, hTm, hTmc, hφa, hA1, hA2⟩ :=
    Bm.exists_absorb_stage hε hε' hg hq hβ hαm hrS hu4
  obtain ⟨kb, fb, Tn, Qn, φb, hkb, hkb1, hkb2, hfb, hlevn, hTn, hTnc, hφb, hB1, hB2⟩ :=
    Bn.exists_emit_stage hε hε' hg hq hβ hαn hrS hu4
  obtain ⟨kt, ft, S', S'', φt, hkt, hkt1, hkt2, hft, hS', hS'c, hS'', hS''c, hφt, hT1, hT2⟩ :=
    B'.exists_turn_stage B'' hε hε' hg hμsum hp'' (hh'' ε) hu4
  obtain ⟨fs, hfs, hsideS, hqs, hcs⟩ := Bm.exists_swap_stage B' hr hσ hσb hσc hσr hu hu₀ hp1
    hcore' hTm hTmc hS' hS'c
  obtain ⟨kR, fR, hkR, hfR, hsideR, hqR, hcR⟩ := Bn.exists_relabel_stage B'' hr hσ hσb hσc hσr
    hwind (fun ψ z hz => by rw [hp'' ψ z hz, hp1 _ z hz, hpm _ _ (hσb.mapsTo hz)]) hcore'' hu hu₀
    hS'' hS''c hTn hTnc
  have h0s : fs (Tm.corner 0) ∈ S'.base := hcs 0 ▸ S'.corner_mem _ _ _
  have h0R : fR (S''.corner 0) ∈ Tn.base := hcR 0 ▸ Tn.corner_mem _ _ _
  -- the sides
  have hH : Bm.height ε = B.height ε := (hhm ε).trans (hhn ε)
  have e1 : Equiv.swap (0 : Fin 3) r '' {0}ᶜ = ({r} : Set (Fin 3))ᶜ := by
    rw [image_compl_eq (Equiv.swap (0 : Fin 3) r).bijective, image_singleton,
      Equiv.swap_apply_left]
  have e2 : Equiv.swap (0 : Fin 3) r '' {0} = ({r} : Set (Fin 3)) := by
    rw [image_singleton, Equiv.swap_apply_left]
  have hlow : Bm.stdSide u ({r} : Set (Fin 3))ᶜ 1 = B'.stdSide u {0}ᶜ (-1) := by
    rw [hsideS, e1, neg_neg]
  have hup : Bm.stdSide u ({r} : Set (Fin 3))ᶜᶜ (-1) = B'.stdSide u {0} 1 := by
    rw [hsideS, e2, compl_compl]
  refine ⟨_, _, _, _, Bm, Bn, kb * (kR * (kt * ka)), fb.comp (fR.comp (ft.comp (fs.comp fa))),
    Qm, Qn, φb.comp ((S''.mapHom Tn fR h0R).comp (φt.comp ((Tm.mapHom S' fs h0s).comp φa))),
    hpm', hpn, hH, hhn ε, hkb.mul_one (hkR.mul_one (hkt.mul_one hka)), ?_, ?_, fun x => ?_,
    hlevm, hlevn, hφb.comp ((S''.isInducedHom_mapHom Tn fR h0R).comp
      (hφt.comp ((Tm.isInducedHom_mapHom S' fs h0s).comp hφa))), ?_⟩
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [← hH, hka1, hlow, hkt2, hsideR, e1, neg_neg, hkb1, hhn, hH]
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [← hH, hka2, hup, hkt1, hsideR, e2, show ({r} : Set (Fin 3)) = ({r} : Set (Fin 3))ᶜᶜ from
      (compl_compl _).symm, hkb2, hhn, hH]
  · show (fb (fR (ft (fs (fa x)))) : M) = kb (kR (kt (ka x)))
    rw [hfb, hfR, hft, hfs, hfa]
  -- the letters
  obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
  · obtain rfl : r = 2 := by fin_cases r <;> simp at hr hrq ⊢
    exact ⟨_, fun _ => Letters.mapsTo_twist_one_full _ _ _ _ _ _ (hA1 rfl)
      (Tm.mapHom_swap_two S' fs h0s hqs hcs) (hT1 (by simp [hμ]))
      (S''.mapHom_swap_two Tn fR h0R hqR hcR) (hB1 rfl), fun h => absurd h (by decide)⟩
  · obtain rfl : r = 1 := by fin_cases r <;> simp at hr hrq ⊢
    exact ⟨_, fun h => absurd h (by decide), fun _ => Letters.mapsTo_twist_two_full _ _ _ _ _ _
      (hA2 rfl) (Tm.mapHom_swap_one S' fs h0s hqs hcs) (hT2 (by simp [hμ]))
      (S''.mapHom_swap_one Tn fR h0R hqR hcR) (hB2 rfl)⟩

end Manifold3.SeifertBlocks

end
