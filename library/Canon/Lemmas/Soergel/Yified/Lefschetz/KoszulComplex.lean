import Canon.Lemmas.Soergel.Yified.Lefschetz.Transfer

/-!
# The Koszul complex of two operators and its quotient

Let an operator `F` of a complex `(C, D)` be Lefschetz and let `δ`, `X` commute with `D` and with
one another, with `[F, X] = 0` and `[F, δ] = 2 X`. Their Koszul complex is an iterated cone on
`C`, its doublet and `C`, so Lefschetz. When `R` is the quotient by the range of an injective `δ`,
it is quasi-isomorphic to the cone of `X` on the quotient, and a homotopy `T` with `[T, δ] = -2`
makes the operators correspond.

## Main results

* `Soergel.isLefschetz_of_koszul`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [Field k] [CharZero k] {C W : Type} [AddCommGroup C] [Module k C]
  [AddCommGroup W] [Module k W] {P : ℤ → ℤ → ℤ → Submodule k C}
  {Q : ℤ → ℤ → ℤ → Submodule k W} {D F δ X T L : Module.End k C} {R : C →ₗ[k] W}
  {D' F' X' L' : Module.End k W} {E G : Module.End k (W × W)} {γ : ℤ}

/-- The cone of `X` on the quotient by `δ` is Lefschetz when the complex is. -/
theorem isLefschetz_of_koszul
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hQ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2)
    (hDP : ∀ a j b v, v ∈ P a j b → D v ∈ P a j (b + 1))
    (hFP : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2))
    (hXP : ∀ a j b v, v ∈ P a j b → X v ∈ P (a + 2) j b)
    (hδP : ∀ a j b v, v ∈ P a j b → δ v ∈ P (a - 2) j (b + 2))
    (hRP : ∀ a j b v, v ∈ P a j b → R v ∈ Q a j b)
    (hDD : ∀ v, D (D v) = 0) (hDδ : ∀ v, D (δ v) = δ (D v)) (hDX : ∀ v, D (X v) = X (D v))
    (hδX : ∀ v, δ (X v) = X (δ v)) (hTX : ∀ v, X (T v) = T (X v))
    (hXF : ∀ v, F (X v) = X (F v)) (hFδ : ∀ v, F (δ v) = δ (F v) + (2 : k) • X v)
    (hTδ : ∀ v, T (δ v) = δ (T v) - (2 : k) • v) (hTD : ∀ v, T (D v) = D (T v) - L v)
    (hex : Function.Exact δ R) (hδi : Function.Injective δ) (hRs : Function.Surjective R)
    (hRD : ∀ v, R (D v) = D' (R v)) (hRX : ∀ v, R (X v) = X' (R v))
    (hRF : ∀ v, R (F v + T (X v)) = F' (R v)) (hRL : ∀ v, R (L v) = L' (R v))
    (hE : ∀ z : W × W, E z = (D' z.1, X' z.1 - D' z.2))
    (hG : ∀ z : W × W, G z = (F' z.1 + L' z.2, F' z.2))
    (hEQ : ∀ a j b v, v ∈ (Q (a - 1) j (b + 1)).prod (Q (a + 1) j b) →
      E v ∈ (Q (a - 1) j (b + 1 + 1)).prod (Q (a + 1) j (b + 1)))
    (hcD : Commute D F)
    (hLef : IsLefschetz (OperatorHomology.act F hcD) (OperatorHomology.piece D P) γ)
    (hc : Commute E G) :
    IsLefschetz (OperatorHomology.act G hc)
      (OperatorHomology.piece E fun a j b => (Q (a - 1) j (b + 1)).prod (Q (a + 1) j b))
      (γ - 1) := by
  have hDF : ∀ v, D (F v) = F (D v) := fun v => LinearMap.congr_fun hcD.eq v
  -- the Koszul complex
  let φ₀ : C →ₗ[k] (C × C) × C := LinearMap.prod (LinearMap.prod X (-δ)) 0
  let φ₁ : C × C →ₗ[k] C := LinearMap.coprod δ X
  let DN := coneEnd (D.prodMap D) φ₁ (-D)
  let DK := coneEnd D φ₀ (-DN)
  let ΨM := coneEnd F ((2 : k) • LinearMap.id) F
  let ΨN := coneEnd ΨM 0 F
  let Ψ := coneEnd F 0 ΨN
  have hc₁ : D ∘ₗ φ₁ = φ₁ ∘ₗ D.prodMap D := LinearMap.ext fun v => by simp [φ₁, hDδ, hDX]
  have hc₀ : DN ∘ₗ φ₀ = φ₀ ∘ₗ D := LinearMap.ext fun v => by
    simp [φ₀, φ₁, DN, coneEnd_apply, hDδ, hDX, hδX]
  have hcM : Commute (D.prodMap D) ΨM := LinearMap.ext fun v => by
    simp [ΨM, coneEnd_apply, hDF]
  have hcN : Commute DN ΨN := LinearMap.ext fun v => by
    simp [DN, ΨN, ΨM, φ₁, coneEnd_apply, hDF, hXF, hFδ]
    module
  have hcK : Commute DK Ψ := LinearMap.ext fun v => by
    simp [DK, Ψ, φ₀, φ₁, coneEnd_apply, hDF, DN, ΨN, ΨM, hXF, hFδ]
    refine ⟨?_, ?_⟩ <;> module
  have hDK : DK * DK = 0 := LinearMap.ext fun v => by
    simp [DK, DN, φ₀, φ₁, coneEnd_apply, hDD, hDδ, hDX, hδX]
    abel
  -- its pieces
  let P₀ : ℤ → ℤ → ℤ → Submodule k C := fun a j b => P (a + 1) (j + 0) (b + -1)
  let W₀ : ℤ → ℤ → ℤ → Submodule k C := fun a j b => P (a + 1) (j + 0) (b + 0)
  let M := fun a j b => (P₀ (a + 2) j (b - 1)).prod (P₀ (a - 2) j (b + 1))
  let N := fun a j b => (M a j (b + 1)).prod (W₀ a j b)
  let K := fun a j b => (P₀ a j (b + 1)).prod (N a j b)
  let E₀ := fun a j b => (Q (a - 1) j (b + 1)).prod (Q (a + 1) j b)
  have hP₀ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P₀ p.1 p.2.1 p.2.2 :=
    Internal.isInternal_comp_equiv _ hP (Equiv.addRight ((1, 0, -1) : ℤ × ℤ × ℤ))
  have hW₀ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => W₀ p.1 p.2.1 p.2.2 :=
    Internal.isInternal_comp_equiv _ hP (Equiv.addRight ((1, 0, 0) : ℤ × ℤ × ℤ))
  have hM : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => M p.1 p.2.1 p.2.2 := by
    simpa [M, sub_eq_add_neg] using Internal.isInternal_prod _ _
      (Internal.isInternal_comp_equiv _ hP₀ (Equiv.addRight ((2, 0, -1) : ℤ × ℤ × ℤ)))
      (Internal.isInternal_comp_equiv _ hP₀ (Equiv.addRight ((-2, 0, 1) : ℤ × ℤ × ℤ)))
  have hN : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => N p.1 p.2.1 p.2.2 := by
    simpa [N] using Internal.isInternal_prod _ _
      (Internal.isInternal_comp_equiv _ hM (Equiv.addRight ((0, 0, 1) : ℤ × ℤ × ℤ))) hW₀
  have hK : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => K p.1 p.2.1 p.2.2 := by
    simpa [K] using Internal.isInternal_prod _ _
      (Internal.isInternal_comp_equiv _ hP₀ (Equiv.addRight ((0, 0, 1) : ℤ × ℤ × ℤ))) hN
  have hE₀ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => E₀ p.1 p.2.1 p.2.2 := by
    simpa [E₀, sub_eq_add_neg] using Internal.isInternal_prod _ _
      (Internal.isInternal_comp_equiv _ hQ (Equiv.addRight ((-1, 0, 1) : ℤ × ℤ × ℤ)))
      (Internal.isInternal_comp_equiv _ hQ (Equiv.addRight ((1, 0, 0) : ℤ × ℤ × ℤ)))
  have hDP₀ : ∀ a j b v, v ∈ P₀ a j b → D v ∈ P₀ a j (b + 1) := fun a j b v hv => by
    simpa [P₀, add_right_comm] using hDP _ _ _ v hv
  have hDW : ∀ a j b v, v ∈ W₀ a j b → D v ∈ W₀ a j (b + 1) := fun a j b v hv => by
    simpa [W₀, add_right_comm] using hDP _ _ _ v hv
  have hFP₀ : ∀ a j b v, v ∈ P₀ a j b → F v ∈ P₀ (a + 4) j (b - 2) := fun a j b v hv => by
    simpa [P₀, add_right_comm, sub_eq_add_neg] using hFP _ _ _ v hv
  have hFW : ∀ a j b v, v ∈ W₀ a j b → F v ∈ W₀ (a + 4) j (b - 2) := fun a j b v hv => by
    simpa [W₀, add_right_comm] using hFP _ _ _ v hv
  have hDM : ∀ a j b v, v ∈ M a j b → D.prodMap D v ∈ M a j (b + 1) := fun a j b v hv =>
    ⟨by simpa [add_sub_right_comm] using hDP₀ _ _ _ v.1 hv.1, hDP₀ _ _ _ v.2 hv.2⟩
  have hFM : ∀ a j b v, v ∈ M a j b → ΨM v ∈ M (a + 4) j (b - 2) := fun a j b v hv => by
    refine ⟨?_, add_mem (Submodule.smul_mem _ _ ?_) ?_⟩
    · simpa [ΨM, coneEnd_apply, add_right_comm, sub_right_comm] using hFP₀ _ _ _ v.1 hv.1
    · simpa [show a + 4 - 2 = a + 2 by ring, show b - 2 + 1 = b - 1 by ring] using hv.1
    · rw [show a + 4 - 2 = a - 2 + 4 by ring, show b - 2 + 1 = b + 1 - 2 by ring]
      exact hFP₀ _ _ _ v.2 hv.2
  have hφ₁ : ∀ a j b v, v ∈ M a j b → φ₁ v ∈ W₀ a j b := fun a j b v hv => by
    refine add_mem ?_ ?_
    · have := hδP _ _ _ v.1 hv.1
      rwa [show a + 2 + 1 - 2 = a + 1 by ring, show b - 1 + -1 + 2 = b + 0 by ring] at this
    · have := hXP _ _ _ v.2 hv.2
      rwa [show a - 2 + 1 + 2 = a + 1 by ring, show b + 1 + -1 = b + 0 by ring] at this
  have hφ₀ : ∀ a j b v, v ∈ P₀ a j b → φ₀ v ∈ N a j b := fun a j b v hv => by
    refine ⟨⟨?_, neg_mem ?_⟩, zero_mem _⟩
    · have := hXP _ _ _ v hv
      rw [show a + 1 + 2 = a + 2 + 1 by ring, show b + -1 = b + 1 - 1 + -1 by ring] at this
      exact this
    · have := hδP _ _ _ v hv
      rw [show a + 1 - 2 = a - 2 + 1 by ring, show b + -1 + 2 = b + 1 + 1 + -1 by ring] at this
      exact this
  have hDN : ∀ a j b v, v ∈ N a j b → DN v ∈ N a j (b + 1) :=
    OperatorHomology.coneEnd_mem_prod hDM hDW hφ₁
  have hFN : ∀ a j b v, v ∈ N a j b → ΨN v ∈ N (a + 4) j (b - 2) := fun a j b v hv => by
    refine ⟨?_, add_mem (zero_mem _) (hFW _ _ _ v.2 hv.2)⟩
    have := hFM _ _ _ v.1 hv.1
    rwa [show b + 1 - 2 = b - 2 + 1 by ring] at this
  -- its Lefschetz property
  have hLV := hLef.shift 1 0 (-1)
  have hLW := hLef.shift 1 0 0
  rw [show γ - 1 - 2 * 0 = γ - 1 by ring] at hLV hLW
  have hLM := OperatorHomology.isLefschetz_doublet (P := P₀) hLV two_ne_zero hFP₀ hcM
  have hLN := (isLefschetz_cone (P := M) (Q := W₀) (H := 0) hM hW₀ hDM hDW hφ₁ hFM hFW
    (fun _ _ _ _ _ => zero_mem _) hc₁ hcM hcD hcN _).1 hLM hLW
  have hLK := (isLefschetz_cone (P := P₀) (Q := N) (H := 0) hP₀ hN hDP₀ hDN hφ₀ hFP₀ hFN
    (fun _ _ _ _ _ => zero_mem _) hc₀ hcD hcN hcK _).1 hLV hLN
  -- the homotopy
  let FT := F + T * X
  let Φ : Module.End k (C × ((C × C) × C)) := LinearMap.prod
    (FT ∘ₗ LinearMap.fst k _ _ + L ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.fst k _ _ ∘ₗ
      LinearMap.snd k _ _)
    (LinearMap.prod
      (LinearMap.prod (FT ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.fst k _ _)
        (FT ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.fst k _ _ + L ∘ₗ LinearMap.snd k _ _))
      (FT ∘ₗ LinearMap.snd k _ _) ∘ₗ LinearMap.snd k _ _)
  let H : Module.End k (C × ((C × C) × C)) :=
    LinearMap.prod (T ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _)
      (LinearMap.prod (LinearMap.prod 0 (-(T ∘ₗ LinearMap.snd k _ _))) 0 ∘ₗ LinearMap.snd k _ _)
  have hH : Φ - Ψ = DK * H + H * DK := LinearMap.ext fun v => by
    simp [Φ, FT, Ψ, ΨN, ΨM, H, DK, DN, φ₀, φ₁, coneEnd_apply, hTX, hTD, hTδ]
    refine ⟨?_, ?_⟩ <;> module
  have hcΦ : Commute DK Φ := by
    have h : Commute DK (DK * H + H * DK) := by
      rw [commute_iff_eq, mul_add, add_mul, ← mul_assoc, hDK, mul_assoc H, hDK, zero_mul,
        mul_zero, zero_add, add_zero, mul_assoc]
    simpa [← hH] using h.add_right hcK
  rw [← OperatorHomology.act_eq_of_homotopy hcΦ hcK H H hH] at hLK
  -- the projection
  refine OperatorHomology.isLefschetz_of_neg hc ?_
  let π : C × ((C × C) × C) →ₗ[k] W × W :=
    (R ∘ₗ LinearMap.snd k C C).prodMap R ∘ₗ LinearMap.snd k _ _
  have hπ : (-E) ∘ₗ π = π ∘ₗ DK := LinearMap.ext fun v => by
    simp [π, DK, DN, φ₀, φ₁, coneEnd_apply, hE, hRD, hRX, hex.apply_apply_eq_zero]
    abel
  have hb : Function.Bijective (OperatorHomology.map π hπ) := by
    refine OperatorHomology.bijective_map_of_acyclic hπ ?_ hDK ?_
    · intro z
      obtain ⟨a, ha⟩ := hRs z.1
      obtain ⟨b, hb⟩ := hRs z.2
      exact ⟨(0, ((0, a), b)), Prod.ext ha hb⟩
    · rintro ⟨a', ⟨b', a⟩, b⟩ hv hDv
      obtain ⟨hva, hvb⟩ := Prod.mk_eq_zero.mp hv
      obtain ⟨α, rfl⟩ := (hex a).mp hva
      obtain ⟨β, rfl⟩ := (hex b).mp hvb
      refine ⟨(-α, ((-β, 0), 0)), by simp [π], ?_⟩
      simp [DK, DN, φ₀, φ₁, coneEnd_apply] at hDv
      obtain ⟨-, ⟨-, h₁⟩, h₂⟩ := hDv
      have ha' : D (-α) = a' := hδi (by
        simp only [map_neg, ← hDδ]
        linear_combination (norm := module) h₁)
      have hb' : X (-α) - D (-β) = b' := hδi (by
        simp only [map_neg, map_sub, hδX, ← hDδ]
        linear_combination (norm := module) h₂)
      simp [DK, DN, φ₀, φ₁, coneEnd_apply, ← ha', ← hb', sub_eq_add_neg, add_comm]
  refine (OperatorHomology.isLefschetz_iff_of_bijective hK hE₀
    (OperatorHomology.coneEnd_mem_prod hDP₀ hDN hφ₀) (fun a j b v hv => neg_mem (hEQ a j b v hv))
    ?_ hπ hb hcΦ hc.neg_left ?_).mp hLK
  · intro a j b v hv
    obtain ⟨-, ⟨-, ha⟩, hb'⟩ := hv
    refine ⟨?_, ?_⟩
    · have := hRP _ _ _ _ ha
      simp only [add_zero] at this
      rwa [show a - 2 + 1 = a - 1 by ring, show b + 1 + 1 + -1 = b + 1 by ring] at this
    · simpa [W₀, π] using hRP _ _ _ _ hb'
  · exact LinearMap.ext fun v => by simp [π, Φ, FT, hG, ← hRF, ← hRL]

end Soergel
