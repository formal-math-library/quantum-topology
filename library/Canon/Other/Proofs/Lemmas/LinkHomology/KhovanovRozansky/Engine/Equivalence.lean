import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy

/-!
# Homotopy equivalences relative to the outside

They reverse, take non-zero rational factors, compose and stay equivalences over a larger disc.
-/

noncomputable section

/-- Composites of partial bijections are monotone in both arguments. -/
lemma PEquiv.trans_le_trans {α β γ : Type*} {f f' : α ≃. β} {g g' : β ≃. γ} (hf : f ≤ f')
    (hg : g ≤ g') : f.trans g ≤ f'.trans g' := by
  intro a c h
  obtain ⟨b, hb, hc⟩ := (PEquiv.mem_trans _ _ _ _).1 h
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨b, hf a b hb, hg b c hc⟩

/-- Inverting partial bijections is monotone. -/
lemma PEquiv.symm_le_symm {α β : Type*} {f f' : α ≃. β} (hf : f ≤ f') : f.symm ≤ f'.symm :=
  fun b a h => (PEquiv.mem_iff_mem _).2 (hf a b ((PEquiv.mem_iff_mem _).1 h))

/-- Going there and back by a composite is going there and back by its first part. -/
lemma PEquiv.trans_trans_symm_le {α β γ : Type*} (f : α ≃. β) (g : β ≃. γ) :
    (f.trans g).trans (f.trans g).symm ≤ f.trans f.symm := by
  intro a a' h
  obtain ⟨c, hc, hc'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
  obtain ⟨b, hb, hbc⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
  obtain rfl := PEquiv.inj _ hc ((PEquiv.mem_iff_mem _).1 hc')
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨b, hb, (PEquiv.mem_iff_mem _).2 hb⟩

/-- Going there and back by a composite, with the way back split. -/
lemma PEquiv.trans_trans_symm_eq {α β γ : Type*} (f : α ≃. β) (g : β ≃. γ) :
    (f.trans g).trans (f.trans g).symm = (f.trans (g.trans g.symm)).trans f.symm := by
  rw [PEquiv.symm_trans_rev, PEquiv.trans_assoc, PEquiv.trans_assoc, PEquiv.trans_assoc]

namespace Canon.LinkHomology.KhovanovRozansky

namespace DiagramMatching

variable {D D' D'' : LinkDiagram} {L : DiagramMatching D D'} {L' : DiagramMatching D' D''}
  {n : ℕ} {p p' : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}

/-- The error of a composite of a map and a candidate inverse from those of its two factors. -/
private lemma comp_sub_id_add {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (a : V →ₗ[ℚ] U) (b : W →ₗ[ℚ] V) (c : V →ₗ[ℚ] W)
    (d : U →ₗ[ℚ] V) :
    a ∘ₗ (b ∘ₗ c - LinearMap.id) ∘ₗ d + (a ∘ₗ d - LinearMap.id) =
      (a ∘ₗ b) ∘ₗ (c ∘ₗ d) - LinearMap.id := by
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
    sub_add_sub_cancel]

/-- An equivalence has one back. -/
lemma IsHomotopyEquivalence.exists_symm (hf : L.IsHomotopyEquivalence n p f) :
    ∃ g, L.symm.IsHomotopyEquivalence n p g ∧
      L.source.IsNullHomotopic n 0 0 (g ∘ₗ f - LinearMap.id) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  exact ⟨g, ⟨hg, f, hf, hfg, hgf⟩, hgf⟩

/-- A non-zero rational multiple of an equivalence is one. -/
lemma IsHomotopyEquivalence.smul {a : ℚ} (ha : a ≠ 0) (hf : L.IsHomotopyEquivalence n p f) :
    L.IsHomotopyEquivalence n p (a • f) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  refine ⟨hf.smul a, a⁻¹ • g, hg.smul _, ?_, ?_⟩
  · let g₀ : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := g
    have e : (a⁻¹ • g₀) ∘ₗ (a • f) = g₀ ∘ₗ f := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    exact e.symm ▸ hgf
  · let g₀ : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := g
    have e : (a • f) ∘ₗ (a⁻¹ • g₀) = f ∘ₗ g₀ := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    exact e.symm ▸ hfg

/-- A chain map that differs from an equivalence by a null map is one. -/
lemma IsHomotopyEquivalence.of_sub_isNullHomotopic {f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsHomotopyEquivalence n p f) (hf' : L.IsChainMap n p 0 f')
    (h : L.IsNullHomotopic n p 0 (f' - f)) : L.IsHomotopyEquivalence n p f' := by
  obtain ⟨-, g, hg, hgf, hfg⟩ := hf
  let g₀ : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := g
  refine ⟨hf', g, hg, ?_, ?_⟩
  · have t := hg.comp_isNullHomotopic (L := L) (L' := L.symm) rfl h
    rw [(by decide : ∀ x : ZMod 2, x + x = 0), add_zero] at t
    have t' : L.source.IsNullHomotopic n 0 0 (g₀ ∘ₗ (f' - f)) := t
    have e : g₀ ∘ₗ f - LinearMap.id + g₀ ∘ₗ (f' - f) = g₀ ∘ₗ f' - LinearMap.id := by
      rw [LinearMap.comp_sub]
      module
    exact e ▸ hgf.add t'
  · have t := h.comp (L := L.symm) (L' := L) rfl hg
    rw [(by decide : ∀ x : ZMod 2, x + x = 0), add_zero] at t
    have t' : L.symm.source.IsNullHomotopic n 0 0 ((f' - f) ∘ₗ g₀) := t
    have e : f ∘ₗ g₀ - LinearMap.id + (f' - f) ∘ₗ g₀ = f' ∘ₗ g₀ - LinearMap.id := by
      rw [LinearMap.sub_comp]
      module
    exact e ▸ hfg.add t'

/-- An equivalence is one over a larger disc. -/
lemma IsHomotopyEquivalence.restrict {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
    {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
    {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
    (hf : L.IsHomotopyEquivalence n p f) (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs) :
    (L.restrict σ τ α hσ hslot harc).IsHomotopyEquivalence n p f := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  let M := L.restrict σ τ α hσ hslot harc
  refine ⟨hf.restrict hτ hα, g,
    hg.restrict (L := L.symm) (hσ := PEquiv.symm_le_symm hσ) (hslot := M.symm.slot_eq)
      (harc := M.symm.arc_eq) (PEquiv.symm_le_symm hτ) (PEquiv.symm_le_symm hα),
    hgf.restrict (L := L.source) (hσ := PEquiv.trans_le_trans hσ (PEquiv.symm_le_symm hσ))
      (hslot := M.source.slot_eq) (harc := M.source.arc_eq)
      (PEquiv.trans_le_trans hτ (PEquiv.symm_le_symm hτ))
      (PEquiv.trans_le_trans hα (PEquiv.symm_le_symm hα)),
    hfg.restrict (L := L.symm.source) (hσ := PEquiv.trans_le_trans (PEquiv.symm_le_symm hσ) hσ)
      (hslot := M.symm.source.slot_eq) (harc := M.symm.source.arc_eq)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hτ) hτ)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hα) hα)⟩

/-- Equivalences compose. -/
lemma IsHomotopyEquivalence.comp (e : L.marking' = L'.marking)
    (hg : L'.IsHomotopyEquivalence n p' g) (hf : L.IsHomotopyEquivalence n p f) :
    (L.trans L' e).IsHomotopyEquivalence n (p + p') (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨hf, f', hf', hf'f, hff'⟩ := hf
  obtain ⟨hg, g', hg', hg'g, hgg'⟩ := hg
  refine ⟨by have t := hg.comp e hf; rwa [add_zero] at t, ?_⟩
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  let R : DiagramMatching D' D'' := ⟨L.marking', ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩
  let φ' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := f'
  let ψ : L.marking'.Chain →ₗ[ℚ] LinkMarking.Chain ν' := g
  let ψ' : LinkMarking.Chain ν' →ₗ[ℚ] L.marking'.Chain := g'
  refine ⟨φ' ∘ₗ ψ', ?_, ?_, ?_⟩
  · have t := hf'.comp (L := R.symm) (L' := L.symm) rfl hg'
    rw [add_comm p' p, add_zero] at t
    exact t
  · have t := hf'.comp_isNullHomotopic (L := L.trans R.source rfl) (L' := L.symm) rfl
      (hg'g.comp (L := L) rfl hf)
    rw [add_zero p, add_zero (0 : ℤ), add_zero (0 : ℤ),
      (by decide : ∀ x : ZMod 2, x + x = 0)] at t
    let M := L.trans R rfl
    have t₁ := t.restrict (L := (L.trans R.source rfl).trans L.symm rfl)
      (hσ := (PEquiv.trans_trans_symm_eq _ _).le) (hslot := M.source.slot_eq)
      (harc := M.source.arc_eq)
      (PEquiv.trans_trans_symm_eq _ _).le (PEquiv.trans_trans_symm_eq _ _).le
    have t₂ := hf'f.restrict (L := L.source) (hσ := PEquiv.trans_trans_symm_le _ _)
      (hslot := M.source.slot_eq) (harc := M.source.arc_eq)
      (PEquiv.trans_trans_symm_le _ _) (PEquiv.trans_trans_symm_le _ _)
    have u₁ : M.source.IsNullHomotopic n 0 0 (φ' ∘ₗ (ψ' ∘ₗ ψ - LinearMap.id) ∘ₗ f) := t₁
    have u₂ : M.source.IsNullHomotopic n 0 0 (φ' ∘ₗ f - LinearMap.id) := t₂
    exact Eq.mp (congrArg (M.source.IsNullHomotopic n 0 0) (comp_sub_id_add φ' ψ' ψ f))
      (u₁.add u₂)
  · have t := hg.comp_isNullHomotopic (L := R.symm.trans L.symm.source rfl) (L' := R) rfl
      (hff'.comp (L := R.symm) rfl hg')
    rw [add_zero p', add_zero (0 : ℤ), add_zero (0 : ℤ),
      (by decide : ∀ x : ZMod 2, x + x = 0)] at t
    let M := L.trans R rfl
    have e₁ : ∀ {α β γ : Type} (f : α ≃. β) (g : β ≃. γ),
        (f.trans g).symm.trans (f.trans g) ≤ (g.symm.trans (f.symm.trans f)).trans g := by
      intro α β γ f g
      rw [PEquiv.symm_trans_rev, PEquiv.trans_assoc, PEquiv.trans_assoc, PEquiv.trans_assoc]
    have e₂ : ∀ {α β γ : Type} (f : α ≃. β) (g : β ≃. γ),
        (f.trans g).symm.trans (f.trans g) ≤ g.symm.trans g := by
      intro α β γ f g
      simpa only [PEquiv.symm_trans_rev, PEquiv.symm_symm] using
        PEquiv.trans_trans_symm_le g.symm f.symm
    have t₁ := t.restrict (L := (R.symm.trans L.symm.source rfl).trans R rfl)
      (hσ := e₁ _ _) (hslot := M.symm.source.slot_eq)
      (harc := M.symm.source.arc_eq) (e₁ _ _) (e₁ _ _)
    have t₂ := hgg'.restrict (L := R.symm.source) (hσ := e₂ _ _) (hslot := M.symm.source.slot_eq)
      (harc := M.symm.source.arc_eq) (e₂ _ _) (e₂ _ _)
    have u₁ : M.symm.source.IsNullHomotopic n 0 0 (ψ ∘ₗ (f ∘ₗ φ' - LinearMap.id) ∘ₗ ψ') := t₁
    have u₂ : M.symm.source.IsNullHomotopic n 0 0 (ψ ∘ₗ ψ' - LinearMap.id) := t₂
    exact Eq.mp (congrArg (M.symm.source.IsNullHomotopic n 0 0) (comp_sub_id_add ψ f φ' ψ'))
      (u₁.add u₂)

/-- If an equivalence after a map is null, so is the map, where all of its outside is outside for
the equivalence too. -/
lemma IsNullHomotopic.of_equivalence_comp {q : ℤ} (e : L.marking' = L'.marking)
    (hσ : ∀ c c', c' ∈ L.crossings c → L'.crossings c' ≠ none)
    (hτ : ∀ m m', m' ∈ L.marks m → (e ▸ L'.marks) m' ≠ none)
    (hα : ∀ j j', j' ∈ L.arcs j → (e ▸ L'.arcs) j' ≠ none)
    (hg : L'.IsHomotopyEquivalence n p' g) (hf : L.IsChainMap n p q f)
    (h : (L.trans L' e).IsNullHomotopic n (p + p') q (g ∘ₗ LinkMarking.castChain e ∘ₗ f)) :
    L.IsNullHomotopic n p q f := by
  obtain ⟨-, g', hg', hg'g, -⟩ := hg
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  let R : DiagramMatching D' D'' := ⟨L.marking', ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩
  let ψ : L.marking'.Chain →ₗ[ℚ] LinkMarking.Chain ν' := g
  let ψ' : LinkMarking.Chain ν' →ₗ[ℚ] L.marking'.Chain := g'
  have hle : ∀ {α β γ : Type} (u : α ≃. β) (v : β ≃. γ), (∀ x y, y ∈ u x → v y ≠ none) →
      u ≤ u.trans (v.trans v.symm) := by
    intro α β γ u v huv x y hxy
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (huv x y hxy)
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨y, hxy, (PEquiv.mem_trans _ _ _ _).2
      ⟨z, hz, (PEquiv.mem_iff_mem _).2 hz⟩⟩
  have t₁ := hg'.comp_isNullHomotopic (L := L.trans R rfl) (L' := R.symm) rfl h
  rw [show p + p' + p' = p by rw [add_assoc, (by decide : ∀ x : ZMod 2, x + x = 0), add_zero],
    add_zero] at t₁
  have t₂ := hg'g.comp (L := L) rfl hf
  rw [add_zero, add_zero] at t₂
  have u₁ := t₁.restrict (L := (L.trans R rfl).trans R.symm rfl)
    (hσ := (hle L.crossings σ hσ).trans (PEquiv.trans_assoc _ _ _).ge) (hslot := L.slot_eq)
    (harc := L.arc_eq) ((hle L.marks τ hτ).trans (PEquiv.trans_assoc _ _ _).ge)
    ((hle L.arcs α hα).trans (PEquiv.trans_assoc _ _ _).ge)
  have u₂ := t₂.restrict (L := L.trans R.source rfl) (hσ := hle L.crossings σ hσ)
    (hslot := L.slot_eq) (harc := L.arc_eq) (hle L.marks τ hτ) (hle L.arcs α hα)
  have v₁ : L.IsNullHomotopic n p q (ψ' ∘ₗ ψ ∘ₗ f) := u₁
  have v₂ : L.IsNullHomotopic n p q ((ψ' ∘ₗ ψ - LinearMap.id) ∘ₗ f) := u₂
  have heq : ψ' ∘ₗ ψ ∘ₗ f - (ψ' ∘ₗ ψ - LinearMap.id) ∘ₗ f = f :=
    LinearMap.ext fun v => sub_sub_cancel (ψ' (ψ (f v))) (f v)
  exact Eq.mp (congrArg (L.IsNullHomotopic n p q) heq) (v₁.sub v₂)

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
