import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap

/-!
# Composition of replacements and of maps linear over the outside

Two replacements with one marking in the middle compose: outside the composite is what is outside
both. Maps linear over the outside compose, adding their degrees, and stay linear when some of the
outside is counted as inside, that is over a larger disc.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' D'' : LinkDiagram}

/-- Chains of equal markings, identified. -/
def LinkMarking.castChain {μ ν : LinkMarking D} (h : μ = ν) : μ.Chain →ₗ[ℚ] ν.Chain :=
  h ▸ LinearMap.id

@[simp] lemma LinkMarking.castChain_rfl (μ : LinkMarking D) :
    LinkMarking.castChain (rfl : μ = μ) = LinearMap.id :=
  rfl

/-- Signs of parities multiply. -/
lemma neg_one_pow_val_add (p p' : ZMod 2) :
    (-1 : ℚ) ^ (p + p').val = (-1) ^ p'.val * (-1) ^ p.val := by
  rw [← pow_add]
  have h : ∀ p p' : ZMod 2, ((p + p').val : ℕ) % 2 = (p'.val + p.val) % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, h p p', ← neg_one_pow_eq_pow_mod_two]

namespace DiagramMatching

/-- Two replacements with one marking in the middle, one after the other. -/
def trans (L : DiagramMatching D D') (L' : DiagramMatching D' D'')
    (h : L.marking' = L'.marking) : DiagramMatching D D'' where
  marking := L.marking
  marking' := L'.marking'
  circleMarks_pos := L.circleMarks_pos
  circleMarks_pos' := L'.circleMarks_pos'
  crossings := L.crossings.trans L'.crossings
  marks := L.marks.trans (h ▸ L'.marks)
  arcs := L.arcs.trans (h ▸ L'.arcs)
  isPositive_eq c c'' hc := by
    obtain ⟨c', hc', hc''⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    exact (L'.isPositive_eq c' c'' hc'').trans (L.isPositive_eq c c' hc')
  slot_eq c c'' hc k := by
    obtain ⟨ν, ν', p, p', σ, τ, α, hs, hslot, harc⟩ := L'
    obtain rfl : L.marking' = ν := h
    obtain ⟨c', hc', hc''⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain ⟨m, m', hm, e, e'⟩ := L.slot_eq c c' hc' k
    obtain ⟨l, l', hl, f, f'⟩ := hslot c' c'' hc'' k
    obtain rfl : m' = l := MvPolynomial.X_injective (e'.symm.trans f)
    exact ⟨m, l', (PEquiv.mem_trans _ _ _ _).2 ⟨m', hm, hl⟩, e, f'⟩
  arc_eq j j'' hj := by
    obtain ⟨ν, ν', p, p', σ, τ, α, hs, hslot, harc⟩ := L'
    obtain rfl : L.marking' = ν := h
    obtain ⟨j', hj', hj''⟩ := (PEquiv.mem_trans _ _ _ _).1 hj
    obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq j j' hj'
    obtain ⟨a, a', b, b', ha, hb, f, f'⟩ := harc j' j'' hj''
    have hab := e'.symm.trans f
    obtain rfl : m' = a := MvPolynomial.X_injective (congrArg Prod.fst hab)
    obtain rfl : l' = b := MvPolynomial.X_injective (congrArg Prod.snd hab)
    exact ⟨m, a', l, b', (PEquiv.mem_trans _ _ _ _).2 ⟨m', hm, ha⟩,
      (PEquiv.mem_trans _ _ _ _).2 ⟨l', hl, hb⟩, e, f'⟩

/-- The same two diagrams with less outside, that is with a larger disc. -/
def restrict (L : DiagramMatching D D') (σ : Fin D.numCrossings ≃. Fin D'.numCrossings)
    (τ : L.marking.InternalMark ≃. L.marking'.InternalMark)
    (α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length) (hσ : σ ≤ L.crossings)
    (hslot : ∀ c c', c' ∈ σ c → ∀ k : Fin 4, ∃ m m', m' ∈ τ m ∧
      L.marking.slotVariable (c, k) = MvPolynomial.X m ∧
      L.marking'.slotVariable (c', k) = MvPolynomial.X m')
    (harc : ∀ j j', j' ∈ α j → ∃ m m' l l', m' ∈ τ m ∧ l' ∈ τ l ∧
      L.marking.arcs.get j = (MvPolynomial.X m, MvPolynomial.X l) ∧
      L.marking'.arcs.get j' = (MvPolynomial.X m', MvPolynomial.X l')) :
    DiagramMatching D D' where
  marking := L.marking
  marking' := L.marking'
  circleMarks_pos := L.circleMarks_pos
  circleMarks_pos' := L.circleMarks_pos'
  crossings := σ
  marks := τ
  arcs := α
  isPositive_eq c c' h := L.isPositive_eq c c' (hσ c c' h)
  slot_eq := hslot
  arc_eq := harc

variable {L : DiagramMatching D D'} {L' : DiagramMatching D' D''} {n : ℕ}

/-- A map linear over an outside is linear over each smaller one. -/
lemma IsOutsideLinear.restrict {p h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p h f) {σ τ α hσ hslot harc} (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs) :
    (L.restrict σ τ α hσ hslot harc).IsOutsideLinear p h f := by
  refine ⟨fun m m' hm => hf.1 m m' (hτ m m' hm), fun r r' hr => hf.2.1 r r' ?_,
    fun c c' hc => hf.2.2 c c' (hσ c c' hc)⟩
  rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
  · exact .inl ⟨c, c', t, hσ c c' hc, rfl, rfl⟩
  · exact .inr ⟨j, j', hα j j' hj, rfl, rfl⟩

/-- The composite of maps linear over the outside is linear over it. -/
lemma IsOutsideLinear.comp (e : L.marking' = L'.marking) {p p' h h' : ZMod 2}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}
    (hg : L'.IsOutsideLinear p' h' g) (hf : L.IsOutsideLinear p h f) :
    (L.trans L' e).IsOutsideLinear (p + p') (h + h') (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  have step : ∀ {u : L.marking.Chain →ₗ[ℚ] L.marking.Chain}
      {w : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain}
      {u' : LinkMarking.Chain ν' →ₗ[ℚ] LinkMarking.Chain ν'} (x y : ZMod 2),
      f ∘ₗ u = (-1 : ℚ) ^ x.val • w ∘ₗ f → g ∘ₗ w = (-1 : ℚ) ^ y.val • u' ∘ₗ g →
      (g ∘ₗ f) ∘ₗ u = (-1 : ℚ) ^ (x + y).val • u' ∘ₗ (g ∘ₗ f) := by
    intro u w u' x y h₁ h₂
    refine LinearMap.ext fun v => ?_
    show g (f (u v)) = (-1 : ℚ) ^ (x + y).val • u' (g (f v))
    have e₁ : f (u v) = (-1 : ℚ) ^ x.val • w (f v) := LinearMap.congr_fun h₁ v
    have e₂ : g (w (f v)) = (-1 : ℚ) ^ y.val • u' (g (f v)) := LinearMap.congr_fun h₂ (f v)
    rw [e₁, map_smul, e₂, smul_smul, neg_one_pow_val_add, mul_comm]
  refine ⟨fun m m' hm (v : L.marking.Chain) => ?_, fun r r' hr => ?_, fun c c' hc => ?_⟩
  · obtain ⟨l, hl, hl'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
    show g (f ((MvPolynomial.X m : L.marking.Ring) • v)) = _
    rw [hf.1 m l hl v]
    exact hg.1 l m' hl' (f v)
  · rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
      obtain ⟨a₁, a₂⟩ := hf.2.1 _ _ (.inl ⟨c, d, t, hd, rfl, rfl⟩)
      obtain ⟨b₁, b₂⟩ := hg.2.1 _ _ (.inl ⟨d, c', t, hd', rfl, rfl⟩)
      exact ⟨step p p' a₁ b₁, step p p' a₂ b₂⟩
    · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hj
      obtain ⟨a₁, a₂⟩ := hf.2.1 _ _ (.inr ⟨j, d, hd, rfl, rfl⟩)
      obtain ⟨b₁, b₂⟩ := hg.2.1 _ _ (.inr ⟨d, j', hd', rfl, rfl⟩)
      exact ⟨step p p' a₁ b₁, step p p' a₂ b₂⟩
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain ⟨a₁, a₂⟩ := hf.2.2 _ _ hd
    obtain ⟨b₁, b₂⟩ := hg.2.2 _ _ hd'
    exact ⟨step h h' a₁ b₁, step h h' a₂ b₂⟩

/-- Degrees add under composition. -/
lemma IsHomogeneous.comp (e : L.marking' = L'.marking) {p p' : ZMod 2} {h h' q q' : ℤ}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}
    (hg : L'.IsHomogeneous n p' h' q' g) (hf : L.IsHomogeneous n p h q f) :
    (L.trans L' e).IsHomogeneous n (p + p') (h + h') (q + q')
      (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  intro p₀ i j v hv
  have := hg _ _ _ (hf p₀ i j hv)
  rwa [add_assoc, add_assoc, add_assoc] at this

/-- A rational multiple of a map linear over the outside is linear over it. -/
lemma IsOutsideLinear.smul {a b : ZMod 2} (r : ℚ) {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hg : L.IsOutsideLinear a b g) : L.IsOutsideLinear a b (r • g) := by
  obtain ⟨g₁, g₂, g₃⟩ := hg
  refine ⟨fun m m' hm v => ?_, fun i i' hi => ?_, fun d d' hd => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, g₁ m m' hm v, smul_comm]
  · rw [LinearMap.smul_comp, LinearMap.smul_comp, (g₂ i i' hi).1, (g₂ i i' hi).2,
      LinearMap.comp_smul, LinearMap.comp_smul, smul_comm r, smul_comm r]
    exact ⟨rfl, rfl⟩
  · rw [LinearMap.smul_comp, LinearMap.smul_comp, (g₃ d d' hd).1, (g₃ d d' hd).2,
      LinearMap.comp_smul, LinearMap.comp_smul, smul_comm r, smul_comm r]
    exact ⟨rfl, rfl⟩

/-- A sum of maps linear over the outside is linear over it. -/
lemma IsOutsideLinear.add {p h : ZMod 2} {f g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p h f) (hg : L.IsOutsideLinear p h g) :
    L.IsOutsideLinear p h (f + g) := by
  have step : ∀ {u : L.marking.Chain →ₗ[ℚ] L.marking.Chain}
      {w : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain} (s : ℚ),
      f ∘ₗ u = s • w ∘ₗ f → g ∘ₗ u = s • w ∘ₗ g → (f + g) ∘ₗ u = s • w ∘ₗ (f + g) :=
    fun s h₁ h₂ => by rw [LinearMap.add_comp, h₁, h₂, LinearMap.comp_add, smul_add]
  refine ⟨fun m m' hm v => ?_, fun r r' hr => ?_, fun c c' hc => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, hf.1 m m' hm v, hg.1 m m' hm v, smul_add]
  · exact ⟨step _ (hf.2.1 r r' hr).1 (hg.2.1 r r' hr).1,
      step _ (hf.2.1 r r' hr).2 (hg.2.1 r r' hr).2⟩
  · exact ⟨step _ (hf.2.2 c c' hc).1 (hg.2.2 c c' hc).1,
      step _ (hf.2.2 c c' hc).2 (hg.2.2 c c' hc).2⟩

/-- A rational multiple of a homogeneous map is homogeneous of the same degrees. -/
lemma IsHomogeneous.smul {a : ZMod 2} {h q : ℤ} (r : ℚ)
    {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hg : L.IsHomogeneous n a h q g) :
    L.IsHomogeneous n a h q (r • g) := by
  intro p₀ i j v hv s S e b hne
  refine hg p₀ i j hv s S e b fun h0 => hne ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_smul, h0, smul_zero]

/-- The sum of maps of one degree has that degree. -/
lemma IsHomogeneous.add {p : ZMod 2} {h q : ℤ} {f g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsHomogeneous n p h q f) (hg : L.IsHomogeneous n p h q g) :
    L.IsHomogeneous n p h q (f + g) := by
  intro p₀ i j v hv s S a b hne
  by_cases h₁ : ((f v s S).coeff a).coeff b = 0
  · refine hg p₀ i j hv s S a b fun h₂ => hne ?_
    rw [LinearMap.add_apply, Pi.add_apply, Pi.add_apply, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, h₁, h₂, add_zero]
  · exact hf p₀ i j hv s S a b h₁

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
