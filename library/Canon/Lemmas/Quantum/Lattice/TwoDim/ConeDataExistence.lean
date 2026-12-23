/-
Cone data for invariant states prepared by cuttable automorphisms.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.PreparedState
import Canon.Lemmas.Quantum.Lattice.TwoDim.UpperStrips
import Canon.Lemmas.VonNeumann.SpatialNormal

/-!
# Existence of cone data

A cuttable automorphism composed with a product representation, in which a symmetry is
implemented, has cone data in every cone.

## Main results

* `Quantum.Lattice.IsCuttable.exists_coneData`.
-/

open scoped InnerProductSpace

universe u

namespace Quantum.Lattice

/-- Each strip lies inside or outside the upper regions. -/
theorem coneStrip_subset_or_disjoint_upper {s : ℝ} (hs : 0 < s) (i : Fin 4 ⊕ Fin 4) :
    let B := coneBlocks hs
    ∀ S ∈ [B.T, B.T ∩ B.L, B.T ∩ B.R, B.top],
      (coneStrip s (i.map id Sum.inl) ⊆ S ∨ Disjoint (coneStrip s (i.map id Sum.inl)) S) ∧
      (coneStrip s (i.map id Sum.inl) ⊆ Sᶜ ∨ Disjoint (coneStrip s (i.map id Sum.inl)) Sᶜ) := by
  intro B S hS
  have key : ∀ p ∈ coneStrip s (i.map id Sum.inl), ∀ q ∈ coneStrip s (i.map id Sum.inl),
      p ∈ S → q ∈ S := fun p hp q hq => by
    obtain ⟨h1, h2, h2', h3, h4⟩ := coneStrip_agree hs hp hq
    have hr := fun p => (mem_halves p).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;>
      simp only [B, coneBlocks, ConeBlocks.top, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union,
        hr, h1, h3, h4] <;>
      tauto
  exact ⟨subset_or_disjoint_of_forall key,
    subset_or_disjoint_of_forall fun p hp q hq h hq' => h (key q hq p hp hq')⟩

/-- The two upper strips at the inner cut are infinite. -/
theorem infinite_upperStrips {s : ℝ} (hs : 0 < s) :
    ((coneBlocks hs).T ∩ (coneBlocks hs).L).Infinite ∧
      ((coneBlocks hs).T ∩ (coneBlocks hs).R).Infinite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  -- the point of abscissa `±(N + k + 1)` just below the upper boundary of the strip
  let y : ℕ → ℤ := fun k => ⌊3 * s / 4 * (N + k + 1 : ℕ)⌋
  have hy : ∀ k, s / 4 * (N + k + 1 : ℕ) < y k ∧ (y k : ℝ) ≤ 3 * s / 4 * (N + k + 1 : ℕ) := by
    intro k
    refine ⟨?_, Int.floor_le _⟩
    have h1 := Int.sub_one_lt_floor (3 * s / 4 * ((N + k + 1 : ℕ) : ℝ))
    have h2 : 2 < s * ((N + k + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hs] at hN
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    show _ < ((⌊_⌋ : ℤ) : ℝ)
    linarith
  have hy0 : ∀ k, (0 : ℝ) ≤ y k := fun k =>
    le_trans (by positivity) (hy k).1.le
  refine ⟨Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![-((N + k + 1 : ℕ) : ℤ), y k])
      (fun a b h => by simpa using congrFun h 0) fun k => ?_,
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![((N + k + 1 : ℕ) : ℤ), y k])
      (fun a b h => by simpa using congrFun h 0) fun k => ?_⟩
  · have h := hy k
    have h0 := hy0 k
    refine ⟨⟨show (0 : ℤ) ≤ y k by exact_mod_cast h0, fun hc => ?_⟩, ?_,
      show (-((N + k + 1 : ℕ) : ℤ)) < 0 by omega⟩
    · simp only [mem_slopeCone, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
        Int.cast_natCast, abs_neg, Nat.abs_cast, abs_of_nonneg h0] at hc
      linarith
    · simp only [mem_slopeCone, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
        Int.cast_natCast, abs_neg, Nat.abs_cast, abs_of_nonneg h0]
      exact h.2
  · have h := hy k
    have h0 := hy0 k
    refine ⟨⟨show (0 : ℤ) ≤ y k by exact_mod_cast h0, fun hc => ?_⟩, ?_,
      show (0 : ℤ) ≤ ((N + k + 1 : ℕ) : ℤ) by omega⟩
    · simp only [mem_slopeCone, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_natCast, Nat.abs_cast, abs_of_nonneg h0] at hc
      linarith
    · simp only [mem_slopeCone, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_natCast, Nat.abs_cast, abs_of_nonneg h0]
      exact h.2

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ}

/-- **Cone data exist in every cone.** -/
theorem IsCuttable.exists_coneData {α : A ≃⋆ₐ[ℂ] A} (hα : IsCuttable hι α) (hn : 2 ≤ n)
    {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π₀.IsIrreducibleRep) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hprod : ∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ)
    {β βU : G → A ≃⋆ₐ[ℂ] A} (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : hι.IsOnSiteAction U upperHalf βU)
    (hinv : ∀ g, ∃ w, (π₀.comp (α : A →⋆ₐ[ℂ] A)).IsImplementer (β g) w)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ηL ηR W, IsConeData hι (π₀.comp (α : A →⋆ₐ[ℂ] A)) (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf)
      hU.toMonoidHom ηL ηR W := by
  classical
  obtain ⟨y, σ, τ, hp, rfl⟩ := hα θ hθ
  obtain ⟨e, he⟩ := exists_conj_eq π₀ y (σ * τ)
  obtain ⟨τL, τR, hs⟩ := hp.exists_isSplitting
  set B := coneBlocks hp.pos
  set π' := π₀.comp (σ : A →⋆ₐ[ℂ] A)
  have hπ' : π'.IsIrreducibleRep := ⟨hπ.1, fun T hT hinv' => hπ.2 T hT fun b x hx => by
    have h := hinv' (σ.symm b) x hx
    change π₀ (σ (σ.symm b)) x ∈ T at h
    rwa [StarAlgEquiv.apply_symm_apply] at h⟩
  obtain ⟨βL, hβL, -⟩ := hι.existsUnique_isOnSiteAction U (B.U ∩ B.CL)
  obtain ⟨βR, hβR, -⟩ := hι.existsUnique_isOnSiteAction U (B.U ∩ B.CR)
  -- on each upper region the prepared representation has a product vector
  have hI : ∀ S ∈ [B.T, B.T ∩ B.L, B.T ∩ B.R, B.top],
      (π'.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI ∧
      (π'.comp (hι.regionAlgebra Sᶜ).subtype).generatedVonNeumannAlgebra.IsTypeI := by
    intro S hS
    have hb : σ ∈ hι.blockPreserving S ∧ σ ∈ hι.blockPreserving Sᶜ :=
      ⟨hp.strips_mem_blockPreserving fun i => (coneStrip_subset_or_disjoint_upper hp.pos i S hS).1,
        hp.strips_mem_blockPreserving fun i =>
          (coneStrip_subset_or_disjoint_upper hp.pos i S hS).2⟩
    have hv : ∀ {S' : Set (Fin 2 → ℤ)}, σ ∈ hι.blockPreserving S' →
        σ ∈ hι.blockPreserving S'ᶜ →
        ∀ a ∈ hι.regionAlgebra S', ∀ b ∈ hι.regionAlgebra S'ᶜ,
        ⟪Ω, π' (b * a) Ω⟫_ℂ = ⟪Ω, π' b Ω⟫_ℂ * ⟪Ω, π' a Ω⟫_ℂ := fun {S'} h1 h2 a ha b hb => by
      show ⟪Ω, π₀ (σ (b * a)) Ω⟫_ℂ = ⟪Ω, π₀ (σ b) Ω⟫_ℂ * ⟪Ω, π₀ (σ a) Ω⟫_ℂ
      rw [map_mul σ]
      exact hprod S'ᶜ _ (h2 b hb).1 _ (by rw [compl_compl]; exact (h1 a ha).1)
    exact ⟨hι.isTypeI_of_product_vector hπ' hΩ (hv hb.1 hb.2),
      hι.isTypeI_of_product_vector hπ' hΩ (hv hb.2 (by rw [compl_compl]; exact hb.1))⟩
  have main : ∀ g, ∃ ηL ∈ hι.supportedAut B.KL, ∃ ηR ∈ hι.supportedAut B.KR, ∃ w,
      (π'.comp (τ : A →⋆ₐ[ℂ] A)).IsImplementer (βU g * (ηL * ηR)⁻¹) w := by
    intro g
    obtain ⟨w, hw⟩ := hinv g
    obtain ⟨w', -, hw'⟩ := hw.exists_map_eq he
    have hu : π'.IsImplementer (τ * β g * τ⁻¹) w' :=
      StarAlgHom.IsImplementer.of_comp (τ := τ) (by
        rw [show τ⁻¹ * (τ * β g * τ⁻¹) * τ = β g by group]
        exact hw')
    obtain ⟨v, hv, hvprod⟩ := ConeBlocks.exists_product_vector hs hU hβL hβR hβ hprod hΩ g hu
    have ho := ConeBlocks.outerPart_mem hs hU hβL hβR g
    set o := ConeBlocks.outerPart τ τL τR βU βL βR g
    set π₁ := π'.comp (o : A →⋆ₐ[ℂ] A)
    have hπ₁ : π₁.IsIrreducibleRep := ⟨hπ.1, fun T hT hinv' => hπ'.2 T hT fun b x hx => by
      have h := hinv' (o.symm b) x hx
      change π' (o (o.symm b)) x ∈ T at h
      rwa [StarAlgEquiv.apply_symm_apply] at h⟩
    obtain ⟨θL, hθL, θR, hθR, hqe⟩ : ∃ θL ∈ hι.supportedAut (B.T ∩ B.L),
        ∃ θR ∈ hι.supportedAut (B.T ∩ B.R),
        π₁.IsQuasiEquivalent (π'.comp ((θL * θR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) := by
      have hLR : Disjoint (B.T ∩ B.L) (B.T ∩ B.R) :=
        B.disjoint.mono Set.inter_subset_right Set.inter_subset_right
      have hLC : Disjoint (B.T ∩ B.L) B.top :=
        Set.disjoint_left.2 fun x hx hx' => hx'.2 (Or.inl hx.2)
      have hRC : Disjoint (B.T ∩ B.R) B.top :=
        Set.disjoint_left.2 fun x hx hx' => hx'.2 (Or.inr hx.2)
      have hT : B.T ∩ B.L ∪ B.T ∩ B.R ∪ B.top = B.T := by
        ext x
        simp only [ConeBlocks.top, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      have houter : B.outer ⊆ B.T := B.outer_subset
      refine hι.exists_supportedAut_isQuasiEquivalent (π := π₁) (π₀ := π') hn hπ₁ hπ' hLR hLC hRC
        (infinite_upperStrips hp.pos).1 (infinite_upperStrips hp.pos).2 (hI _ (by simp)).1
        (hI _ (by simp)).1 (hI _ (by simp)).1 ?_ ?_ hv
        (fun a ha b hb c hc => (hvprod a ha b hb c hc).1)
        (w := Ω) fun c hc => (hvprod 1 (one_mem _) 1 (one_mem _) c hc).2
      · rw [hT]
        exact (hI _ (by simp)).2
      · have heq : π₁.comp (hι.regionAlgebra (B.T ∩ B.L ∪ B.T ∩ B.R ∪ B.top)ᶜ).subtype =
            π'.comp (hι.regionAlgebra (B.T ∩ B.L ∪ B.T ∩ B.R ∪ B.top)ᶜ).subtype :=
          StarAlgHom.ext fun a => congrArg π' (hι.apply_eq_self_of_disjoint ho
            (disjoint_compl_right.mono_left (hT.symm ▸ houter)) a.2)
        rw [heq]
        exact ⟨StarAlgEquiv.refl _ _, fun _ _ h => h⟩
    have hπ₂ : (π'.comp ((θL * θR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)).IsIrreducibleRep :=
      ⟨hπ.1, fun T hT hinv' => hπ'.2 T hT fun b x hx => by
        have h := hinv' ((θL * θR).symm b) x hx
        change π' ((θL * θR) ((θL * θR).symm b)) x ∈ T at h
        rwa [StarAlgEquiv.apply_symm_apply] at h⟩
    obtain ⟨F, hF⟩ := hπ₁.exists_starAlgEquiv hπ₂ hqe
    obtain ⟨z, hz⟩ := F.exists_unitary_apply_eq_conj
    have hy : π'.IsImplementer (o * (θL * θR)⁻¹) z⁻¹ := fun a => by
      have h1 : F (π₁ ((θL * θR).symm a)) = π' a := by
        rw [hF]
        exact congrArg π' ((θL * θR).apply_symm_apply a)
      rw [hz] at h1
      show π₁ ((θL * θR).symm a) = _
      rw [← h1, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
      simp only [← mul_assoc, Unitary.star_mul_self_of_mem z.2, one_mul]
      rw [mul_assoc, Unitary.star_mul_self_of_mem z.2, mul_one]
    obtain ⟨ηL, hηL, ηR, hηR, h⟩ := ConeBlocks.exists_coneData hs hU hβL hβR hθL hθR g hy
    exact ⟨ηL, hηL, ηR, hηR, _, h⟩
  choose ηL hηL ηR hηR W hW using main
  have hD : IsConeData hι (π₀.comp ((σ * τ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
      (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf) hU.toMonoidHom ηL ηR W :=
    ⟨hηL, hηR, hU.mem_regionPreserving, hW⟩
  exact ⟨ηL, ηR, _, hD.map he⟩

end Quantum.Lattice
