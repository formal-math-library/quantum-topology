import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedSaddles
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight

/-!
# A flow whose side below is a given side

A side in a closed manifold and the outside are diffeomorphic to the closed sides below middle
surfaces of two flows by maps that keep the collars near the frontier. Then the manifold has a flow
with one source and one sink, with as many saddles of index one as the first, whose middle surface
has the given side below it, the collar as its level zero and, as feet of its saddles, the curves
which the two identifications carry to the feet of the saddles of the two flows.

## Main results

* `IsSideCollar.exists_middleSurface`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The collar of a middle surface is in the closed side below exactly at times not positive. -/
theorem HeegaardFlow.MiddleSurface.collar_mem_closure_lowSide_iff {M : ClosedOrientedManifold 3}
    {H : HeegaardFlow M} (m : H.MiddleSurface) (q : m.surface.carrier) (t : ℝ) :
    m.collar (q, t) ∈ closure m.lowSide ↔ t ≤ 0 := by
  rw [← not_iff_not, ← mem_compl_iff, m.closure_lowSide.2, not_le]
  refine ⟨?_, fun ht => .inr ⟨(q, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  rintro (h | ⟨⟨q', t'⟩, ⟨-, ht'⟩, e⟩)
  · exact absurd (Or.inr h) (m.range_eq ▸ mem_range_self (q, t) :
      m.collar (q, t) ∈ (H.lowGraph ∪ H.highGraph)ᶜ)
  · have e' : t' = t := congrArg Prod.snd (m.injective e)
    exact e' ▸ ht'

namespace IsSideCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {N M₁ M₂ : ClosedOrientedManifold 3} {C : F × ℝ → N.carrier} {U : Set N.carrier}
  {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The closure of the outside is the complement of the side. -/
theorem closure_compl_closure (h : IsSideCollar C U) : closure (closure U)ᶜ = Uᶜ := by
  refine Subset.antisymm (closure_minimal (compl_subset_compl.2 subset_closure)
    h.isOpen.isClosed_compl) fun x hx => ?_
  by_cases hc : x ∈ closure U
  · obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ : x ∈ C '' (univ ×ˢ {0}) := by
      rw [← h.frontier_eq, h.isOpen.frontier_eq]
      exact ⟨hc, hx⟩
    refine frontier_subset_closure ?_
    rw [h.turn.frontier_eq]
    exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, by simp⟩
  · exact subset_closure hc

omit [IsManifold (𝓡 2) ∞ F] in
/-- The closed side and the outside with the frontier identified with the closed sides below two
middle surfaces, the lower part of the first flow is embedded: by the first identification on the
closed side below and, at times beyond a negative one, by the second one read backwards. -/
theorem exists_embedding_lowPart (h : IsSideCollar C U) (m₁ : H₁.MiddleSurface)
    (m₂ : H₂.MiddleSurface) (α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₁.surface.carrier)
    (β : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier)
    {Ψ₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M₁.carrier ∞}
    {Ψ₂ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M₂.carrier ∞}
    (hs₁ : closure U ⊆ Ψ₁.source) (hi₁ : Ψ₁ '' closure U = closure m₁.lowSide)
    (hs₂ : Uᶜ ⊆ Ψ₂.source) (hi₂ : Ψ₂ '' Uᶜ = closure m₂.lowSide) {δ : ℝ} (hδ : 0 < δ)
    (hg₁ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₁.source ∧ Ψ₁ (C (p, t)) = m₁.collar (α p, t))
    (hg₂ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₂.source ∧ Ψ₂ (C (p, t)) = m₂.collar (β p, -t)) :
    ∃ j : H₁.lowPart → N.carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j ∧ Injective j ∧
      (∀ a, a.1 ∈ closure m₁.lowSide → j a = Ψ₁.symm a.1) ∧
      ∀ q t, -δ < t →
        j (m₁.collarLow (q, t)) = Ψ₂.symm (m₂.collar (β (α.symm q), -t)) := by
  classical
  have := m₁.connectedSpace
  set j : H₁.lowPart → N.carrier := fun a =>
    if a.1 ∈ closure m₁.lowSide then Ψ₁.symm a.1
    else Ψ₂.symm (m₂.collar (β (α.symm (invFun m₁.collar a.1).1), -(invFun m₁.collar a.1).2))
    with hj
  have hlow : ∀ a : H₁.lowPart, a.1 ∈ closure m₁.lowSide → j a = Ψ₁.symm a.1 := fun a ha =>
    if_pos ha
  have hmem₁ : ∀ x ∈ closure m₁.lowSide,
      x ∈ Ψ₁.target ∧ Ψ₁.symm x ∈ closure U ∧ Ψ₁ (Ψ₁.symm x) = x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hi₁.symm ▸ hx
    refine ⟨Ψ₁.map_source (hs₁ hy), ?_, Ψ₁.right_inv (Ψ₁.map_source (hs₁ hy))⟩
    rw [show Ψ₁.symm (Ψ₁ y) = y from Ψ₁.left_inv (hs₁ hy)]
    exact hy
  have hmem₂ : ∀ x ∈ closure m₂.lowSide,
      x ∈ Ψ₂.target ∧ Ψ₂.symm x ∈ Uᶜ ∧ Ψ₂ (Ψ₂.symm x) = x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hi₂.symm ▸ hx
    refine ⟨Ψ₂.map_source (hs₂ hy), ?_, Ψ₂.right_inv (Ψ₂.map_source (hs₂ hy))⟩
    rw [show Ψ₂.symm (Ψ₂ y) = y from Ψ₂.left_inv (hs₂ hy)]
    exact hy
  have htarget : ∀ q t, -δ < t → m₂.collar (β (α.symm q), -t) ∈ Ψ₂.target := fun q t ht => by
    rcases le_or_gt 0 t with h0 | h0
    · exact (hmem₂ _ ((m₂.collar_mem_closure_lowSide_iff _ _).2 (neg_nonpos.2 h0))).1
    · obtain ⟨hs, he⟩ := hg₂ (α.symm q) t (abs_lt.2 ⟨ht, h0.trans hδ⟩)
      exact he ▸ Ψ₂.map_source hs
  have hcol : ∀ q t, -δ < t →
      j (m₁.collarLow (q, t)) = Ψ₂.symm (m₂.collar (β (α.symm q), -t)) := fun q t ht => by
    by_cases hc : (m₁.collarLow (q, t)).1 ∈ closure m₁.lowSide
    · have h0 := (m₁.collar_mem_closure_lowSide_iff q t).1 hc
      have ha : |t| < δ := abs_lt.2 ⟨ht, h0.trans_lt hδ⟩
      obtain ⟨hsA, heA⟩ := hg₁ (α.symm q) t ha
      obtain ⟨hsB, heB⟩ := hg₂ (α.symm q) t ha
      rw [hlow _ hc, ← heB, show Ψ₂.symm (Ψ₂ (C (α.symm q, t))) = _ from Ψ₂.left_inv hsB]
      rw [show (m₁.collarLow (q, t)).1 = Ψ₁ (C (α.symm q, t)) by
        rw [heA, α.apply_symm_apply]; rfl]
      exact Ψ₁.left_inv hsA
    · rw [hj]
      simp only [if_neg hc]
      rw [show invFun m₁.collar (m₁.collarLow (q, t)).1 = (q, t) from
        leftInverse_invFun m₁.injective (q, t)]
  -- a point off the closed side below goes outside
  have hout : ∀ a : H₁.lowPart, a.1 ∉ closure m₁.lowSide → ∃ q t, 0 < t ∧
      a = m₁.collarLow (q, t) ∧ j a ∉ closure U := fun a ha => by
    rcases m₁.mem_lowGraph_or_exists_collarLow a with hl | ⟨⟨q, t⟩, rfl⟩
    · exact absurd (subset_closure (show a.1 ∈ m₁.lowSide from Or.inl hl)) ha
    have ht : 0 < t := not_le.1 fun h0 => ha ((m₁.collar_mem_closure_lowSide_iff q t).2 h0)
    refine ⟨q, t, ht, rfl, fun hU => ?_⟩
    rw [hcol q t (by linarith)] at hU
    obtain ⟨-, hc, he⟩ := hmem₂ _ ((m₂.collar_mem_closure_lowSide_iff (β (α.symm q)) (-t)).2
      (neg_nonpos.2 ht.le))
    obtain ⟨⟨p, s⟩, ⟨-, rfl : s = 0⟩, hp⟩ :
        Ψ₂.symm (m₂.collar (β (α.symm q), -t)) ∈ C '' (univ ×ˢ {0}) := by
      rw [← h.frontier_eq, h.isOpen.frontier_eq]
      exact ⟨hU, hc⟩
    rw [← hp, (hg₂ p 0 (by simpa using hδ)).2] at he
    have := congrArg Prod.snd (m₂.injective he)
    simp only at this
    linarith
  refine ⟨j, fun a => ?_, fun a b hab => ?_, hlow, hcol⟩
  · by_cases ha : a.1 ∈ m₁.lowSide
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := Ψ₁.symm ∘ Subtype.val)
        ((H₁.lowPart.isLocalDiffeomorph_val a).comp _ _
          (Ψ₁.symm.isLocalDiffeomorphAt _ _ _ (hx := (hmem₁ _ (subset_closure ha)).1))) ?_
      filter_upwards [(m₁.isOpen_lowSide.preimage continuous_subtype_val).mem_nhds ha] with b hb
      exact hlow b (subset_closure hb)
    · obtain ⟨⟨q, t⟩, rfl⟩ := (m₁.mem_lowGraph_or_exists_collarLow a).resolve_left
        fun hl => ha (Or.inl hl)
      have ht : 0 ≤ t := not_lt.1 fun h0 => ha (Or.inr ⟨(q, t), ⟨mem_univ _, h0⟩, rfl⟩)
      set P := (α.symm.trans β).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
      refine (m₁.isLocalDiffeomorph_collarLow (q, t)).of_comp_right ?_
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := Ψ₂.symm ∘ m₂.collar ∘ P)
        (((P.isLocalDiffeomorph _).comp (K := 𝓡 3) (P := M₂.carrier)
          (m₂.isLocalDiffeomorph _)).comp _ _
            (Ψ₂.symm.isLocalDiffeomorphAt _ _ _ (hx := htarget q t (by linarith)))) ?_
      filter_upwards [(continuous_snd.tendsto (q, t)).eventually
        (eventually_gt_nhds (show -δ < t by linarith))] with z hz
      exact hcol z.1 z.2 hz
  · by_cases ha : a.1 ∈ closure m₁.lowSide <;> by_cases hb : b.1 ∈ closure m₁.lowSide
    · rw [hlow a ha, hlow b hb] at hab
      exact Subtype.ext ((hmem₁ _ ha).2.2.symm.trans ((congrArg Ψ₁ hab).trans (hmem₁ _ hb).2.2))
    · obtain ⟨-, -, -, -, hn⟩ := hout b hb
      exact absurd (hab ▸ hlow a ha ▸ (hmem₁ _ ha).2.1) hn
    · obtain ⟨-, -, -, -, hn⟩ := hout a ha
      exact absurd (hab.symm ▸ hlow b hb ▸ (hmem₁ _ hb).2.1) hn
    · obtain ⟨q, t, ht, rfl, -⟩ := hout a ha
      obtain ⟨q', t', ht', rfl, -⟩ := hout b hb
      rw [hcol q t (by linarith), hcol q' t' (by linarith)] at hab
      have h1 := (hmem₂ _ ((m₂.collar_mem_closure_lowSide_iff (β (α.symm q)) (-t)).2
        (neg_nonpos.2 ht.le))).2.2
      have h2 := (hmem₂ _ ((m₂.collar_mem_closure_lowSide_iff (β (α.symm q')) (-t')).2
        (neg_nonpos.2 ht'.le))).2.2
      have e := m₂.injective (h1.symm.trans ((congrArg Ψ₂ hab).trans h2))
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain rfl : q = q' := α.symm.injective (β.injective e1)
      obtain rfl : t = t' := neg_inj.1 e2
      rfl

/-- A side and its outside identified with the closed sides below two middle surfaces, keeping the
collars near the frontier: the side is below a middle surface, whose level zero is that of the
collar and the feet of whose saddles correspond to those of the two surfaces. -/
theorem exists_middleSurface [ConnectedSpace F] (h : IsSideCollar C U)
    (o : ManifoldOrientation (𝓡 2) F)
    (hC : IsOrientationPreserving (o.prod ManifoldOrientation.real) N.orientation C)
    (m₁ : H₁.MiddleSurface) (m₂ : H₂.MiddleSurface)
    (α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₁.surface.carrier)
    (hα : IsOrientationPreserving o m₁.surface.orientation α)
    (β : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier)
    {Ψ₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M₁.carrier ∞}
    {Ψ₂ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M₂.carrier ∞}
    (hs₁ : closure U ⊆ Ψ₁.source) (hi₁ : Ψ₁ '' closure U = closure m₁.lowSide)
    (hs₂ : Uᶜ ⊆ Ψ₂.source) (hi₂ : Ψ₂ '' Uᶜ = closure m₂.lowSide) {δ : ℝ} (hδ : 0 < δ)
    (hg₁ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₁.source ∧ Ψ₁ (C (p, t)) = m₁.collar (α p, t))
    (hg₂ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₂.source ∧ Ψ₂ (C (p, t)) = m₂.collar (β p, -t)) :
    ∃ (H : HeegaardFlow N) (m : H.MiddleSurface) (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier),
      (H.zeros 1).card = (H₁.zeros 1).card ∧ m.lowSide = U ∧
      IsOrientationPreserving o m.surface.orientation f ∧
      (∀ p, m.collar (f p, 0) = C (p, 0)) ∧
      (∀ {g : ℕ} (σ : Fin g ≃ H₁.zeros 1), ∃ τ : Fin g ≃ H.zeros 1,
        ∀ i, m.comingFrom (τ i).1 = f '' (α ⁻¹' m₁.comingFrom (σ i).1)) ∧
      ∀ {g : ℕ} (σ : Fin g ≃ H₂.zeros 1), ∃ τ : Fin g ≃ H.reverse.zeros 1,
        ∀ i, m.reverse.comingFrom (τ i).1 = f '' (β ⁻¹' m₂.comingFrom (σ i).1) := by
  have := m₁.connectedSpace
  obtain ⟨jA, hA, hAi, hAlow, hAcol⟩ :=
    h.exists_embedding_lowPart m₁ m₂ α β hs₁ hi₁ hs₂ hi₂ hδ hg₁ hg₂
  obtain ⟨jB, hB, hBi, hBlow, hBcol⟩ := h.turn.exists_embedding_lowPart m₂ m₁ β α
    (Ψ₁ := Ψ₂) (Ψ₂ := Ψ₁) (by rwa [h.closure_compl_closure]) (by rwa [h.closure_compl_closure])
    (by rwa [compl_compl]) (by rwa [compl_compl]) hδ
    (fun p t ht => by simpa using hg₂ p (-t) (by rwa [abs_neg]))
    (fun p t ht => by simpa using hg₁ p (-t) (by rwa [abs_neg]))
  set ψ := α.symm.trans β
  have hlink : ∀ q t, jA (m₁.collarLow (q, t)) = jB (m₂.collarLow (ψ q, -t)) := fun q t => by
    rcases le_total t 0 with ht | ht
    · rw [hAlow _ ((m₁.collar_mem_closure_lowSide_iff q t).2 ht), hBcol _ _ (by linarith),
        neg_neg]
      exact congrArg Ψ₁.symm (by simp [ψ, HeegaardFlow.MiddleSurface.collarLow])
    · rw [hAcol q t (by linarith),
        hBlow _ ((m₂.collar_mem_closure_lowSide_iff (ψ q) (-t)).2 (neg_nonpos.2 ht))]
      rfl
  have hlevel : ∀ x ∈ closure U, x ∈ Uᶜ → ∃ p, C (p, 0) = x := fun x hx hx' => by
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ : x ∈ C '' (univ ×ˢ {0}) := by
      rw [← h.frontier_eq, h.isOpen.frontier_eq]
      exact ⟨hx, hx'⟩
    exact ⟨p, hp⟩
  have hgraph : ∀ a : H₁.lowPart, a.1 ∈ H₁.lowGraph → jA a ∈ U := fun a ha => by
    have hcl : a.1 ∈ closure m₁.lowSide := subset_closure (Or.inl ha)
    obtain ⟨y, hy, hay⟩ := hi₁.symm ▸ hcl
    rw [hAlow a hcl, ← hay, show Ψ₁.symm (Ψ₁ y) = y from Ψ₁.left_inv (hs₁ hy)]
    by_contra hyU
    obtain ⟨p, rfl⟩ := hlevel y hy hyU
    rw [(hg₁ p 0 (by simpa using hδ)).2] at hay
    exact m₁.collarLow_notMem_lowGraph (α p, 0) (show m₁.collar (α p, 0) ∈ _ from hay ▸ ha)
  have hgraph' : ∀ b : H₂.lowPart, b.1 ∈ H₂.lowGraph → jB b ∈ (closure U)ᶜ := fun b hb => by
    have hcl : b.1 ∈ closure m₂.lowSide := subset_closure (Or.inl hb)
    obtain ⟨y, hy, hby⟩ := hi₂.symm ▸ hcl
    rw [hBlow b hcl, ← hby, show Ψ₂.symm (Ψ₂ y) = y from Ψ₂.left_inv (hs₂ hy)]
    intro hyU
    obtain ⟨p, rfl⟩ := hlevel y hyU hy
    rw [(hg₂ p 0 (by simpa using hδ)).2] at hby
    exact m₂.collarLow_notMem_lowGraph (β p, -0) (show m₂.collar (β p, -0) ∈ _ from hby ▸ hb)
  have hcover : range jA ∪ range jB = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ closure U
    · refine .inl ⟨⟨Ψ₁ x, ?_⟩, ?_⟩
      · refine H₁.mem_lowPart_iff.2 fun hh => ?_
        have : Ψ₁ x ∈ closure m₁.lowSide := hi₁.subset (mem_image_of_mem Ψ₁ hx)
        rw [← not_not (a := Ψ₁ x ∈ closure m₁.lowSide), ← mem_compl_iff, m₁.closure_lowSide.2]
          at this
        exact this (Or.inl hh)
      · have h' : Ψ₁ x ∈ closure m₁.lowSide := hi₁.subset (mem_image_of_mem Ψ₁ hx)
        rw [hAlow _ h']
        exact Ψ₁.left_inv (hs₁ hx)
    · have hx' : x ∈ Uᶜ := fun hU => hx (subset_closure hU)
      refine .inr ⟨⟨Ψ₂ x, ?_⟩, ?_⟩
      · refine H₂.mem_lowPart_iff.2 fun hh => ?_
        have : Ψ₂ x ∈ closure m₂.lowSide := hi₂.subset (mem_image_of_mem Ψ₂ hx')
        rw [← not_not (a := Ψ₂ x ∈ closure m₂.lowSide), ← mem_compl_iff, m₂.closure_lowSide.2]
          at this
        exact this (Or.inl hh)
      · have h' : Ψ₂ x ∈ closure m₂.lowSide := hi₂.subset (mem_image_of_mem Ψ₂ hx')
        rw [hBlow _ h']
        exact Ψ₂.left_inv (hs₂ hx')
  have hiff : ∀ a b, jA a = jB b ↔
      ∃ p t, a = m₁.collarLow (p, t) ∧ b = m₂.collarLow (ψ p, -t) := fun a b => by
    refine ⟨fun e => ?_, fun ⟨p, t, ha, hb⟩ => ha ▸ hb ▸ hlink p t⟩
    rcases m₁.mem_lowGraph_or_exists_collarLow a with ha | ⟨⟨q, t⟩, rfl⟩
    · exfalso
      rcases m₂.mem_lowGraph_or_exists_collarLow b with hb | ⟨⟨q, t⟩, rfl⟩
      · exact hgraph' b hb (e ▸ subset_closure (hgraph a ha))
      · have h' := hlink (ψ.symm q) (-t)
        rw [ψ.apply_symm_apply, neg_neg, ← e] at h'
        exact m₁.collarLow_notMem_lowGraph _ ((hAi h') ▸ ha)
    · exact ⟨q, t, rfl, hBi (e.symm.trans (hlink q t))⟩
  have hor : IsOrientationPreserving (m₁.surface.orientation.prod ManifoldOrientation.real)
      N.orientation (jA ∘ m₁.collarLow) := fun z => by
    have hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (jA ∘ m₁.collarLow) := fun y =>
      (m₁.isLocalDiffeomorph_collarLow y).comp (K := 𝓡 3) (P := N.carrier) (hA _)
    refine PreservesOrientationAt.of_isPreconnected (s := univ)
      (x := (Classical.arbitrary m₁.surface.carrier, (0 : ℝ))) isPreconnected_univ
      (fun y _ => (hl y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hl y) (n := ∞) (by simp)) (mem_univ _) ?_ (mem_univ z)
    set P := α.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
    refine PreservesOrientationAt.congr (f := C ∘ P)
      (PreservesOrientationAt.comp (g := C) (hC _)
        (IsOrientationPreserving.prodMap (IsOrientationPreserving.symm_diffeomorph hα)
          (fun t => preservesOrientationAt_id t)
          (α.symm.mdifferentiable (by simp)) mdifferentiable_id _)
        (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
        (P.mdifferentiable (by simp) _)) ?_
    filter_upwards [(continuous_snd.tendsto _).eventually
      (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)] with y hy
    obtain ⟨hs, he⟩ := hg₂ (α.symm y.1) y.2 (abs_lt.2 hy)
    rw [comp_apply, hAcol y.1 y.2 hy.1, ← he]
    exact Ψ₂.left_inv hs
  obtain ⟨H, m, e, he, hcol, hcard, hz1, hz2, hlow⟩ :=
    m₁.exists_middleSurface_collar_of_glued m₂ ψ hA hB hAi hBi hcover hiff hor
  -- the collar seen from the second flow
  have hcol' : ∀ q t, m.reverse.collar (e (ψ.symm q), t) = jB (m₂.collarLow (q, t)) := fun q t => by
    rw [m.reverse_collar, hcol, hlink, ψ.apply_symm_apply, neg_neg]
  refine ⟨H, m, α.trans e, hcard, hlow.trans ?_,
    he.comp hα (e.mdifferentiable (by simp)) (α.mdifferentiable (by simp)), fun p => ?_,
    fun σ => ?_, fun σ => ?_⟩
  rotate_left
  · obtain ⟨hs, hp⟩ := hg₁ p 0 (by simpa using hδ)
    rw [α.coe_trans, comp_apply, hcol, hAlow _ ((m₁.collar_mem_closure_lowSide_iff _ 0).2 le_rfl),
      show (m₁.collarLow (α p, 0)).1 = Ψ₁ (C (p, 0)) from hp.symm]
    exact Ψ₁.left_inv hs
  · obtain ⟨τ, hτ⟩ := exists_saddleNumbering σ hAi hz1
    refine ⟨τ, fun i => ?_⟩
    obtain ⟨x, hx, hjx⟩ := hτ i
    rw [← hjx, m₁.comingFrom_eq_image m hA hAi e.bijective hcol, hx, α.coe_trans, image_comp]
    exact congrArg (⇑e '' ·) (image_preimage_eq _ α.surjective).symm
  · obtain ⟨τ, hτ⟩ := exists_saddleNumbering σ hBi (Z := H.reverse.zeros 1) fun x => by
      rw [show H.reverse.zeros 1 = H.zeros 2 from H.toLinearZeroFlow.reverse_zeros (by norm_num)]
      exact hz2 x
    refine ⟨τ, fun i => ?_⟩
    obtain ⟨x, hx, hjx⟩ := hτ i
    rw [← hjx, m₂.comingFrom_eq_image m.reverse hB hBi
      (f := fun q => e (ψ.symm q)) (e.bijective.comp ψ.symm.bijective) hcol', hx]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨β.symm q, by simpa using hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨β p, hp, congrArg (e ∘ α) (β.symm_apply_apply p)⟩
  ext x
  constructor
  · rintro ⟨a, ha | ⟨⟨q, t⟩, ⟨-, ht : t < 0⟩, hq⟩, rfl⟩
    · exact hgraph a ha
    · obtain rfl : a = m₁.collarLow (q, t) := Subtype.ext hq.symm
      rw [hAlow _ (subset_closure (Or.inr ⟨(q, t), ⟨mem_univ _, ht⟩, rfl⟩))]
      obtain ⟨y, hy, hay⟩ := hi₁.symm ▸ (m₁.collar_mem_closure_lowSide_iff q t).2 ht.le
      rw [show (m₁.collarLow (q, t)).1 = Ψ₁ y from hay.symm,
        show Ψ₁.symm (Ψ₁ y) = y from Ψ₁.left_inv (hs₁ hy)]
      by_contra hyU
      obtain ⟨p, rfl⟩ := hlevel y hy hyU
      rw [(hg₁ p 0 (by simpa using hδ)).2] at hay
      exact ht.ne (congrArg Prod.snd (m₁.injective hay)).symm
  · intro hx
    have hmem : Ψ₁ x ∈ closure m₁.lowSide := hi₁ ▸ mem_image_of_mem Ψ₁ (subset_closure hx)
    have hlow' : Ψ₁ x ∈ m₁.lowSide := by
      by_contra hn
      obtain ⟨⟨q, t⟩, ⟨-, rfl : t = 0⟩, hq⟩ : Ψ₁ x ∈ m₁.collar '' (univ ×ˢ {0}) := by
        rw [← m₁.closure_lowSide.1, m₁.isOpen_lowSide.frontier_eq]
        exact ⟨hmem, hn⟩
      obtain ⟨hs, he⟩ := hg₁ (α.symm q) 0 (by simpa using hδ)
      rw [α.apply_symm_apply, hq] at he
      exact lt_irrefl (0 : ℝ) ((h.mem_iff (α.symm q) 0).1
        ((Ψ₁.injOn hs (hs₁ (subset_closure hx)) he).symm ▸ hx))
    refine ⟨⟨Ψ₁ x, H₁.mem_lowPart_iff.2 ?_⟩, hlow', ?_⟩
    · intro hh
      have h' : Ψ₁ x ∈ m₁.highSide := Or.inl hh
      rw [← m₁.closure_lowSide.2] at h'
      exact h' hmem
    · rw [hAlow _ hmem]
      exact Ψ₁.left_inv (hs₁ (subset_closure hx))

end IsSideCollar

end Canon
