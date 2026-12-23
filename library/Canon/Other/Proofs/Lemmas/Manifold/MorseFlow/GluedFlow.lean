import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Conjugate
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquiv
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides

/-!
# A flow on a manifold glued from two lower parts

The lower parts of two flows with one source and one sink, glued along their collars with the time
turned round, carry a flow with one source and one sink: the first flow on one part and the second
one backwards on the other. The surface of the first is a middle surface of it, with the same side
below.

## Main definitions

* `HeegaardFlow.IsFlowEmbedding H j Φ`: the lower part of `H` lies in a manifold with `Φ` as flow.

## Main results

* `HeegaardFlow.MiddleSurface.exists_middleSurface_collar_of_glued`: with its collar and zeros;
* `HeegaardFlow.MiddleSurface.exists_middleSurface_of_glued`.
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

/-- A local diffeomorphism carrying one field to another carries linear zeros to linear zeros. -/
theorem IsLinearZero.map {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {X : M → EuclideanSpace ℝ (Fin n)} {Y : N → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}
    (hX : IsLinearZero X p i) {e : M → N} {U : Set M} (hU : IsOpen U) (hp : p ∈ U)
    (he : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e p)
    (hXY : ∀ x ∈ U, Y (e x) = differential (𝓡 n) (𝓡 n) e x (X x)) :
    IsLinearZero Y (e p) i := by
  obtain ⟨hi, χ, hat, hpχ, h0, hlin⟩ := hX
  obtain ⟨Ψ, hpΨ, heq⟩ := he
  set φ := (Ψ.toOpenPartialHomeomorph.restrOpen U hU).symm.trans χ
  have hsrc : ∀ y ∈ φ.source, ∃ x ∈ Ψ.source, x ∈ U ∧ x ∈ χ.source ∧ e x = y ∧ φ y = χ x :=
    fun y hy => by
      obtain ⟨hyΨ, hyχ⟩ := hy
      have h1 := (Ψ.toOpenPartialHomeomorph.restrOpen U hU).map_target hyΨ
      exact ⟨_, h1.1, h1.2, hyχ, (heq h1.1).trans
        ((Ψ.toOpenPartialHomeomorph.restrOpen U hU).right_inv hyΨ), rfl⟩
  have hsub : φ.source ⊆ Ψ.target := fun y hy => by
    obtain ⟨x, hx, -, -, rfl, -⟩ := hsrc y hy
    exact (heq hx).symm ▸ Ψ.map_source hx
  have hfwd : ∀ x ∈ Ψ.source, Ψ.symm (e x) = x := fun x hx => by
    rw [heq hx]; exact Ψ.left_inv hx
  have hmem : ∀ x ∈ Ψ.source, x ∈ U → x ∈ χ.source → e x ∈ φ.source := fun x hx hxU hxχ => by
    refine ⟨?_, ?_⟩
    · rw [heq hx]
      exact (Ψ.toOpenPartialHomeomorph.restrOpen U hU).map_source ⟨hx, hxU⟩
    · change Ψ.symm (e x) ∈ χ.source
      rwa [hfwd x hx]
  refine ⟨hi, φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hmem p hpΨ hp hpχ, ?_, fun y hy l => ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hat).comp
      (Ψ.symm.contMDiffOn.mono hsub) fun y hy => hy.2
  · exact Ψ.contMDiffOn.comp ((contMDiffOn_symm_of_mem_maximalAtlas hat).mono fun y hy => hy.1)
      fun y hy => (hy.2 : _).1
  · change χ (Ψ.symm (e p)) = 0
    rw [hfwd p hpΨ, h0]
  · obtain ⟨x, hx, hxU, hxχ, rfl, hval⟩ := hsrc y hy
    have hev : φ ∘ e =ᶠ[𝓝 x] χ := by
      filter_upwards [Ψ.open_source.mem_nhds hx] with z hz
      exact congrArg χ (hfwd z hz)
    have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (e x) :=
      (((contMDiffOn_of_mem_maximalAtlas hat).comp (Ψ.symm.contMDiffOn.mono hsub)
        fun y hy => hy.2).contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Ψ, hx, heq⟩ (by simp))
    have hd : differential (𝓡 n) (𝓡 n) χ x =
        (differential (𝓡 n) (𝓡 n) φ (e x)).comp (differential (𝓡 n) (𝓡 n) e x) :=
      (hev.mfderiv_eq.symm).trans (mfderiv_comp x hφ hde)
    rw [hXY x hxU, hval, ← hlin x hxχ l, hd]
    rfl

namespace HeegaardFlow

variable {M N : ClosedOrientedManifold 3}

/-- The flow on the lower part. -/
def lowFlow (H : HeegaardFlow M) (t : ℝ) (a : H.lowPart) : H.lowPart :=
  ⟨H.flow t a, (H.flow_mem_lowPart_iff t).2 a.2⟩

/-- The flow on the lower part is smooth. -/
theorem contMDiff_lowFlow (H : HeegaardFlow M) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × H.lowPart => H.lowFlow q.1 q.2 :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    (H.isFlow.contMDiff.comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))

/-- A point of the lower part is on the lower graph or in the collar. -/
theorem MiddleSurface.mem_lowGraph_or_exists_collarLow {H : HeegaardFlow M}
    (m : H.MiddleSurface) (a : H.lowPart) :
    a.1 ∈ H.lowGraph ∨ ∃ z, m.collarLow z = a := by
  by_cases h : a.1 ∈ H.lowGraph
  · exact .inl h
  obtain ⟨z, hz⟩ : a.1 ∈ range m.collar := by
    rw [m.range_eq]
    exact fun h' => h'.elim h (H.mem_lowPart_iff.1 a.2)
  exact .inr ⟨z, Subtype.ext hz⟩

/-- A point of the collar is off the lower graph. -/
theorem MiddleSurface.collarLow_notMem_lowGraph {H : HeegaardFlow M} (m : H.MiddleSurface)
    (z : m.surface.carrier × ℝ) : (m.collarLow z).1 ∉ H.lowGraph := fun h =>
  (m.range_eq ▸ mem_range_self z : m.collar z ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inl h)

/-- The map embeds the lower part and carries the flow to `Φ`. -/
structure IsFlowEmbedding (H : HeegaardFlow M) (j : H.lowPart → N.carrier)
    (Φ : ℝ → N.carrier → N.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j
  injective : Injective j
  semiconj : ∀ t a, Φ t (j a) = j (H.lowFlow t a)

namespace IsFlowEmbedding

variable {H : HeegaardFlow M} {j : H.lowPart → N.carrier} {Φ : ℝ → N.carrier → N.carrier}

/-- The embedding is open. -/
theorem isOpenEmbedding (h : H.IsFlowEmbedding j Φ) : Topology.IsOpenEmbedding j :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective h.isLocalDiffeomorph.isLocalHomeomorph h.injective

/-- The flow is smooth at the points of the image. -/
theorem contMDiffAt (h : H.IsFlowEmbedding j Φ) (t : ℝ) (a : H.lowPart) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N.carrier => Φ q.1 q.2) (t, j a) := by
  have hd := h.isLocalDiffeomorph a
  have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × N.carrier => hd.localInverse q.2) (t, j a) :=
    ContMDiffAt.comp (f := Prod.snd) (t, j a) (hd.contmdiffOn_localInverse.contMDiffAt
      (hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source)) contMDiffAt_snd
  refine (((h.isLocalDiffeomorph.contMDiff.comp H.contMDiff_lowFlow).contMDiffAt).comp (t, j a)
    (contMDiffAt_fst.prodMk h2)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (t, j a)).eventually
    hd.localInverse_eventuallyEq_right] with q hq
  change Φ q.1 q.2 = j (H.lowFlow q.1 (hd.localInverse q.2))
  rw [← h.semiconj, show j (hd.localInverse q.2) = q.2 from hq]

/-- Orbits in the image converge as they do in the lower part. -/
theorem tendsto_iff (h : H.IsFlowEmbedding j Φ) {a q : H.lowPart} {l : Filter ℝ} :
    Tendsto (fun t => Φ t (j a)) l (𝓝 (j q)) ↔
      Tendsto (fun t => H.flow t a) l (𝓝 q.1) := by
  simp only [h.semiconj]
  exact h.isOpenEmbedding.toIsInducing.tendsto_nhds_iff.symm.trans tendsto_subtype_rng

/-- An orbit coming near the image is in it. -/
theorem mem_range_of_tendsto (h : H.IsFlowEmbedding j Φ) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {y : N.carrier} {q : H.lowPart} {l : Filter ℝ}
    [l.NeBot] (hl : Tendsto (fun t => Φ t y) l (𝓝 (j q))) : ∃ a, j a = y := by
  obtain ⟨t, a, ha⟩ := (hl.eventually (h.isOpenEmbedding.isOpen_range.mem_nhds
    (mem_range_self q))).exists
  refine ⟨H.lowFlow (-t) a, ?_⟩
  rw [← h.semiconj, ha, ← hadd, neg_add_cancel, h0]

/-- Near a point of the lower part the embedding is read as a map of the manifold, which carries
the field to a field with flow `Φ`. -/
theorem field_apply (h : H.IsFlowEmbedding j Φ) {Y : N.carrier → EuclideanSpace ℝ (Fin 3)}
    (hY : IsFlowOf Φ Y) (a : H.lowPart) :
    ∃ e : M.carrier → N.carrier, e a = j a ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e a ∧
      ∀ x ∈ H.lowPart, Y (e x) = differential (𝓡 3) (𝓡 3) e x (H.field x) := by
  set e : M.carrier → N.carrier :=
    extend (Subtype.val : H.lowPart → M.carrier) j fun _ => j a
  have he : ∀ b : H.lowPart, e b = j b := fun b => Subtype.val_injective.extend_apply j _ b
  have hl : ∀ b : H.lowPart, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e b := fun b => by
    refine (H.lowPart.isLocalDiffeomorph_val b).of_comp_right ?_
    convert h.isLocalDiffeomorph b using 1
    exact funext he
  refine ⟨e, he a, hl a, fun x hx => ?_⟩
  lift x to H.lowPart using hx
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => e (H.flow t x)) 0
      ((differential (𝓡 3) (𝓡 3) e x).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (H.field (H.flow 0 x)))) := by
    have h3 : HasMFDerivAt (𝓡 3) (𝓡 3) e (H.flow 0 x) (differential (𝓡 3) (𝓡 3) e x) := by
      rw [H.isFlow.map_zero]
      exact ((hl x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact HasMFDerivAt.comp (0 : ℝ) h3 (H.isFlow.isIntegralCurve x.1 0)
  have h2 := hY.isIntegralCurve (e x) 0
  have hcongr : (fun t => Φ t (e x)) = fun t => e (H.flow t x) := funext fun t => by
    rw [he, h.semiconj, ← he]; rfl
  rw [hcongr] at h2
  have e1 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
  simp only [H.isFlow.map_zero] at e1
  have e2 : (1 : ℝ) • Y (e x) = differential (𝓡 3) (𝓡 3) e x ((1 : ℝ) • H.field x) := e1
  simpa using e2

/-- The image of a linear zero is a linear zero. -/
theorem isLinearZero (h : H.IsFlowEmbedding j Φ) {Y : N.carrier → EuclideanSpace ℝ (Fin 3)}
    (hY : IsFlowOf Φ Y) {a : H.lowPart} {i : ℕ} (ha : a.1 ∈ H.zeros i) :
    IsLinearZero Y (j a) i := by
  obtain ⟨e, hea, hel, hY'⟩ := h.field_apply hY a
  exact hea ▸ (H.isLinearZero i _ ha).map H.lowPart.isOpen a.2 hel hY'

/-- The zeros in the image come from the source and the saddles of index one. -/
theorem mem_zeros (h : H.IsFlowEmbedding j Φ) {Y : N.carrier → EuclideanSpace ℝ (Fin 3)}
    (hY : IsFlowOf Φ Y) {a : H.lowPart} (ha : Y (j a) = 0) :
    a.1 ∈ H.zeros 0 ∨ a.1 ∈ H.zeros 1 := by
  obtain ⟨e, hea, hel, hY'⟩ := h.field_apply hY a
  have h0 : H.field a = 0 := by
    refine (bijective_differential hel (n := ∞) (by simp)).1 ?_
    rw [map_zero, ← hY' a a.2, hea, ha]
  obtain ⟨i, hi⟩ := H.exists_mem_zeros a h0
  have hfix : Tendsto (fun t => H.flow t a.1) atBot (𝓝 a.1) := by
    simpa only [H.flow_zero_eq hi] using tendsto_const_nhds
  rcases H.exists_tendsto_atBot_of_mem_lowPart a.2 with h' | ⟨q, hq, h'⟩
  · exact .inl (H.mem_zeros_zero_iff.2 (tendsto_nhds_unique hfix h'))
  · exact .inr (tendsto_nhds_unique hfix h' ▸ hq)

/-- Every orbit in the image comes from a zero in it. -/
theorem exists_tendsto_atBot (h : H.IsFlowEmbedding j Φ) (a : H.lowPart) :
    ∃ q : H.lowPart, (q.1 ∈ H.zeros 0 ∨ q.1 ∈ H.zeros 1) ∧
      Tendsto (fun t => Φ t (j a)) atBot (𝓝 (j q)) := by
  rcases H.exists_tendsto_atBot_of_mem_lowPart a.2 with h' | ⟨q, hq, h'⟩
  · exact ⟨⟨H.source, H.source_mem_lowPart⟩, .inl (H.mem_zeros_zero_iff.2 rfl), h.tendsto_iff.2 h'⟩
  · refine ⟨⟨q, H.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, ?_⟩)⟩, .inr hq, h.tendsto_iff.2 h'⟩
    simpa only [H.flow_zero_eq hq] using tendsto_const_nhds

/-- Every orbit in the image of the lower graph goes to a zero in it. -/
theorem exists_tendsto_atTop (h : H.IsFlowEmbedding j Φ) {a : H.lowPart}
    (ha : a.1 ∈ H.lowGraph) :
    ∃ q : H.lowPart, (q.1 ∈ H.zeros 0 ∨ q.1 ∈ H.zeros 1) ∧
      Tendsto (fun t => Φ t (j a)) atTop (𝓝 (j q)) := by
  rcases ha with ha | ⟨q, hq, h'⟩
  · refine ⟨a, .inl ha, h.tendsto_iff.2 ?_⟩
    simpa only [H.flow_zero_eq (Finset.mem_coe.1 ha)] using tendsto_const_nhds
  · refine ⟨⟨q, H.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, ?_⟩)⟩, .inr hq, h.tendsto_iff.2 h'⟩
    simpa only [H.flow_zero_eq hq] using tendsto_const_nhds

/-- A branch into the image of a saddle comes from that of the source. -/
theorem exists_tendsto_source (h : H.IsFlowEmbedding j Φ) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {q : H.lowPart} (hq : q.1 ∈ H.zeros 1)
    {x : N.carrier} (hx : x ≠ j q) (hlim : Tendsto (fun t => Φ t x) atTop (𝓝 (j q))) :
    ∃ p : H.lowPart, p.1 ∈ H.zeros 0 ∧ Tendsto (fun t => Φ t x) atBot (𝓝 (j p)) := by
  obtain ⟨a, rfl⟩ := h.mem_range_of_tendsto h0 hadd hlim
  obtain ⟨p, hp, h'⟩ := H.hasBranchesToExtrema.1 a q hq
    (fun e => hx (congrArg j (Subtype.ext e))) (h.tendsto_iff.1 hlim)
  exact ⟨⟨p, H.mem_lowPart_of_mem_lowGraph (.inl hp)⟩, hp, h.tendsto_iff.2 h'⟩

/-- The branches into the images of the saddles, with that of the source, are the image of the
lower graph. -/
theorem mem_image_lowGraph_iff (h : H.IsFlowEmbedding j Φ) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {x : N.carrier} :
    ((∃ a : H.lowPart, a.1 ∈ H.zeros 0 ∧ j a = x) ∨
      ∃ q : H.lowPart, q.1 ∈ H.zeros 1 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 (j q))) ↔
    ∃ a : H.lowPart, a.1 ∈ H.lowGraph ∧ j a = x := by
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨q, hq, hlim⟩)
    · exact ⟨a, .inl ha, rfl⟩
    · obtain ⟨a, rfl⟩ := h.mem_range_of_tendsto h0 hadd hlim
      exact ⟨a, .inr ⟨q, hq, h.tendsto_iff.1 hlim⟩, rfl⟩
  · rintro ⟨a, ha | ⟨q, hq, h'⟩, rfl⟩
    · exact .inl ⟨a, ha, rfl⟩
    · refine .inr ⟨⟨q, H.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, ?_⟩)⟩, hq, h.tendsto_iff.2 h'⟩
      simpa only [H.flow_zero_eq hq] using tendsto_const_nhds

end IsFlowEmbedding

namespace MiddleSurface

variable {M₁ M₂ : ClosedOrientedManifold 3} {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}

/-- A manifold covered by two lower parts meeting along the collars, the times turned round, has a
flow with one source and one sink whose middle surface has the surface, collar and lower side of
the first and whose saddles are those of the two parts. -/
theorem exists_middleSurface_collar_of_glued (m₁ : H₁.MiddleSurface) (m₂ : H₂.MiddleSurface)
    (ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier) {jA : H₁.lowPart → N.carrier}
    {jB : H₂.lowPart → N.carrier} (hA : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jA)
    (hB : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jB) (hAi : Injective jA) (hBi : Injective jB)
    (hcover : range jA ∪ range jB = univ)
    (hiff : ∀ a b, jA a = jB b ↔
      ∃ p t, a = m₁.collarLow (p, t) ∧ b = m₂.collarLow (ψ p, -t))
    (hor : IsOrientationPreserving (m₁.surface.orientation.prod ManifoldOrientation.real)
      N.orientation (jA ∘ m₁.collarLow)) :
    ∃ (H : HeegaardFlow N) (m : H.MiddleSurface)
      (e : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier),
      IsOrientationPreserving m₁.surface.orientation m.surface.orientation e ∧
      (∀ p t, m.collar (e p, t) = jA (m₁.collarLow (p, t))) ∧
      (H.zeros 1).card = (H₁.zeros 1).card ∧
      (∀ x, x ∈ H.zeros 1 ↔ ∃ a : H₁.lowPart, a.1 ∈ H₁.zeros 1 ∧ jA a = x) ∧
      (∀ x, x ∈ H.zeros 2 ↔ ∃ b : H₂.lowPart, b.1 ∈ H₂.zeros 1 ∧ jB b = x) ∧
      m.lowSide = jA '' (Subtype.val ⁻¹' m₁.lowSide) := by
  classical
  -- the flow
  set Φ : ℝ → N.carrier → N.carrier := fun t y =>
    if h : ∃ a, jA a = y then jA (H₁.lowFlow t h.choose)
    else if h' : ∃ b, jB b = y then jB (H₂.lowFlow (-t) h'.choose) else y with hΦ
  have eA : H₁.IsFlowEmbedding jA Φ := by
    refine ⟨hA, hAi, fun t a => ?_⟩
    have h : ∃ a', jA a' = jA a := ⟨a, rfl⟩
    simp only [hΦ, dif_pos h, hAi h.choose_spec]
  have eB : H₂.IsFlowEmbedding jB (fun t => Φ (-t)) := by
    refine ⟨hB, hBi, fun t b => ?_⟩
    by_cases h : ∃ a, jA a = jB b
    · obtain ⟨a, ha⟩ := h
      obtain ⟨p, s, rfl, rfl⟩ := (hiff a b).1 ha
      rw [← ha, eA.semiconj]
      refine (hiff _ _).2 ⟨p, -t + s, Subtype.ext (m₁.flow_collar p s (-t)), Subtype.ext ?_⟩
      exact (m₂.flow_collar (ψ p) (-s) t).trans (by rw [neg_add, neg_neg]; rfl)
    · have h' : ∃ b', jB b' = jB b := ⟨b, rfl⟩
      simp only [hΦ, dif_neg h, dif_pos h', hBi h'.choose_spec, neg_neg]
  have hB' : ∀ t b, Φ t (jB b) = jB (H₂.lowFlow (-t) b) := fun t b => by
    simpa using eB.semiconj (-t) b
  have hcases : ∀ y, (∃ a, jA a = y) ∨ ∃ b, jB b = y := fun y =>
    (eq_univ_iff_forall.1 hcover) y
  have h0 : ∀ x, Φ 0 x = x := fun x => by
    rcases hcases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [eA.semiconj]
      exact congrArg jA (Subtype.ext (H₁.isFlow.map_zero a.1))
    · rw [hB', neg_zero]
      exact congrArg jB (Subtype.ext (H₂.isFlow.map_zero b.1))
  have hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x) := fun s t x => by
    rcases hcases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [eA.semiconj]
      exact congrArg jA (Subtype.ext (H₁.isFlow.map_add s t a.1))
    · simp only [hB', neg_add]
      exact congrArg jB (Subtype.ext (H₂.isFlow.map_add (-s) (-t) b.1))
  have hsmooth : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × N.carrier => Φ q.1 q.2 := by
    rintro ⟨t, y⟩
    rcases hcases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact eA.contMDiffAt t a
    · have h := eB.contMDiffAt (-t) b
      have hn : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
          (fun q : ℝ × N.carrier => (-q.1, q.2)) (t, jB b) :=
        (contMDiffAt_fst.neg).prodMk contMDiffAt_snd
      simpa [comp_def] using h.comp (t, jB b) hn
  set Y := GraphSplitting.velocity (n := 3) Φ
  have hY : IsFlowOf Φ Y := GraphSplitting.isFlowOf_velocity hsmooth h0 hadd
  have hY' : IsFlowOf (fun t => Φ (-t)) fun x => -Y x := hY.reverse
  have h0' : ∀ x, Φ (-0) x = x := fun x => by rw [neg_zero, h0]
  have hadd' : ∀ s t x, Φ (-(s + t)) x = Φ (-s) (Φ (-t) x) := fun s t x => by
    rw [neg_add, hadd]
  -- the zeros
  set Z : ℕ → Finset N.carrier := fun i =>
    if i ≤ 1 then ((H₁.zeros i).subtype (· ∈ H₁.lowPart)).image jA
    else if i ≤ 3 then ((H₂.zeros (3 - i)).subtype (· ∈ H₂.lowPart)).image jB else ∅ with hZ
  have hZA : ∀ i ≤ 1, ∀ y, y ∈ Z i ↔ ∃ a : H₁.lowPart, a.1 ∈ H₁.zeros i ∧ jA a = y :=
    fun i hi y => by simp [hZ, hi]
  have hZB : ∀ i, 2 ≤ i → i ≤ 3 → ∀ y, y ∈ Z i ↔
      ∃ b : H₂.lowPart, b.1 ∈ H₂.zeros (3 - i) ∧ jB b = y := fun i hi hi' y => by
    simp [hZ, hi', show ¬i ≤ 1 by omega]
  have hvanA : ∀ a : H₁.lowPart, (a.1 ∈ H₁.zeros 0 ∨ a.1 ∈ H₁.zeros 1) → Y (jA a) = 0 := by
    intro a ha
    obtain ⟨e, hea, -, he⟩ := eA.field_apply hY a
    rw [← hea, he a a.2, ha.elim LinearZeroFlow.field_eq_zero LinearZeroFlow.field_eq_zero,
      map_zero]
  have hvanB : ∀ b : H₂.lowPart, (b.1 ∈ H₂.zeros 0 ∨ b.1 ∈ H₂.zeros 1) → Y (jB b) = 0 := by
    intro b hb
    obtain ⟨e, heb, -, he⟩ := eB.field_apply hY' b
    have h := he b b.2
    rw [heb, hb.elim LinearZeroFlow.field_eq_zero LinearZeroFlow.field_eq_zero, map_zero] at h
    exact neg_eq_zero.1 h
  have hcardA : ∀ i ≤ 1, (Z i).card = (H₁.zeros i).card := fun i hi => by
    simp only [hZ, if_pos hi, Finset.card_image_of_injective _ hAi, Finset.card_subtype]
    refine congrArg Finset.card (Finset.filter_true_of_mem fun x hx => ?_)
    refine H₁.mem_lowPart_of_mem_lowGraph ?_
    interval_cases i
    · exact .inl hx
    · exact .inr ⟨x, hx, by simpa only [H₁.flow_zero_eq hx] using tendsto_const_nhds⟩
  have hcard3 : (Z 3).card = 1 := by
    simp only [hZ, show ¬(3 : ℕ) ≤ 1 by omega, le_refl, if_false, if_true, Nat.sub_self,
      Finset.card_image_of_injective _ hBi, Finset.card_subtype]
    refine Eq.trans ?_ H₂.card_zeros_zero
    exact congrArg Finset.card (Finset.filter_true_of_mem fun x hx =>
      H₂.mem_lowPart_of_mem_lowGraph (.inl hx))
  let L : LinearZeroFlow N :=
    { field := Y
      flow := Φ
      zeros := Z
      isFlow := hY
      contMDiff_field := GraphSplitting.contMDiff_velocity hsmooth h0
      isLinearZero := fun i y hy => by
        rcases le_or_gt i 1 with hi | hi
        · obtain ⟨a, ha, rfl⟩ := (hZA i hi y).1 hy
          exact eA.isLinearZero hY ha
        rcases le_or_gt i 3 with hi' | hi'
        · obtain ⟨b, hb, rfl⟩ := (hZB i hi hi' y).1 hy
          have h := (eB.isLinearZero hY' hb).neg
          rw [show 3 - (3 - i) = i by omega] at h
          simpa using h
        · simp [hZ, show ¬i ≤ 1 by omega, show ¬i ≤ 3 by omega] at hy
      exists_mem_zeros := fun y hy => by
        rcases hcases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rcases eA.mem_zeros hY hy with h | h
          exacts [⟨0, (hZA 0 zero_le_one _).2 ⟨a, h, rfl⟩⟩, ⟨1, (hZA 1 le_rfl _).2 ⟨a, h, rfl⟩⟩]
        · rcases eB.mem_zeros hY' (show -Y (jB b) = 0 by rw [hy, neg_zero]) with h | h
          exacts [⟨3, (hZB 3 (by omega) le_rfl _).2 ⟨b, h, rfl⟩⟩,
            ⟨2, (hZB 2 le_rfl (by omega) _).2 ⟨b, h, rfl⟩⟩]
      exists_tendsto_atBot := fun y => by
        by_cases h : ∃ a, jA a = y
        · obtain ⟨a, rfl⟩ := h
          obtain ⟨q, hq, hl⟩ := eA.exists_tendsto_atBot a
          exact ⟨_, hvanA q hq, hl⟩
        · obtain ⟨b, rfl⟩ := (hcases y).resolve_left h
          have hb : b.1 ∈ H₂.lowGraph := by
            refine (m₂.mem_lowGraph_or_exists_collarLow b).resolve_right ?_
            rintro ⟨⟨p, t⟩, rfl⟩
            exact h ⟨_, (hiff _ _).2 ⟨ψ.symm p, -t, rfl, by rw [ψ.apply_symm_apply, neg_neg]⟩⟩
          obtain ⟨q, hq, hl⟩ := eB.exists_tendsto_atTop hb
          exact ⟨_, hvanB q hq, by simpa [comp_def] using hl.comp tendsto_neg_atBot_atTop⟩
      exists_tendsto_atTop := fun y => by
        by_cases h : ∃ b, jB b = y
        · obtain ⟨b, rfl⟩ := h
          obtain ⟨q, hq, hl⟩ := eB.exists_tendsto_atBot b
          exact ⟨_, hvanB q hq, by simpa [comp_def] using hl.comp tendsto_neg_atTop_atBot⟩
        · obtain ⟨a, rfl⟩ := (hcases y).resolve_right h
          have ha : a.1 ∈ H₁.lowGraph := by
            refine (m₁.mem_lowGraph_or_exists_collarLow a).resolve_right ?_
            rintro ⟨⟨p, t⟩, rfl⟩
            exact h ⟨_, ((hiff _ _).2 ⟨p, t, rfl, rfl⟩).symm⟩
          obtain ⟨q, hq, hl⟩ := eA.exists_tendsto_atTop ha
          exact ⟨_, hvanA q hq, hl⟩ }
  have hbr : L.HasBranchesToExtrema := by
    refine ⟨fun x y hy hxy hl => ?_, fun x y hy hxy hl => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := (hZA 1 le_rfl y).1 hy
      obtain ⟨p, hp, h⟩ := eA.exists_tendsto_source h0 hadd hq hxy hl
      exact ⟨_, (hZA 0 zero_le_one _).2 ⟨p, hp, rfl⟩, h⟩
    · obtain ⟨q, hq, rfl⟩ := (hZB 2 le_rfl (by omega) y).1 hy
      obtain ⟨p, hp, h⟩ := eB.exists_tendsto_source h0' hadd' hq hxy
        (by simpa [comp_def] using hl.comp tendsto_neg_atTop_atBot)
      exact ⟨_, (hZB 3 (by omega) le_rfl _).2 ⟨p, hp, rfl⟩,
        by simpa [comp_def] using h.comp tendsto_neg_atTop_atBot⟩
  have hlow : ∀ x, x ∈ L.lowGraph ↔ ∃ a : H₁.lowPart, a.1 ∈ H₁.lowGraph ∧ jA a = x := fun x => by
    rw [← eA.mem_image_lowGraph_iff h0 hadd]
    refine or_congr (hZA 0 zero_le_one x) ⟨?_, ?_⟩
    · rintro ⟨y, hy, hl⟩
      obtain ⟨q, hq, rfl⟩ := (hZA 1 le_rfl y).1 hy
      exact ⟨q, hq, hl⟩
    · rintro ⟨q, hq, hl⟩
      exact ⟨_, (hZA 1 le_rfl _).2 ⟨q, hq, rfl⟩, hl⟩
  have hhigh : ∀ x, x ∈ L.highGraph ↔ ∃ b : H₂.lowPart, b.1 ∈ H₂.lowGraph ∧ jB b = x :=
    fun x => by
    rw [← eB.mem_image_lowGraph_iff h0' hadd']
    refine or_congr (hZB 3 (by omega) le_rfl x) ⟨?_, ?_⟩
    · rintro ⟨y, hy, hl⟩
      obtain ⟨q, hq, rfl⟩ := (hZB 2 le_rfl (by omega) y).1 hy
      exact ⟨q, hq, by simpa [comp_def] using hl.comp tendsto_neg_atTop_atBot⟩
    · rintro ⟨q, hq, hl⟩
      exact ⟨_, (hZB 2 le_rfl (by omega) _).2 ⟨q, hq, rfl⟩,
        by simpa [comp_def] using hl.comp tendsto_neg_atBot_atTop⟩
  let H : HeegaardFlow N :=
    { L with
      hasBranchesToExtrema := hbr
      card_zeros_zero := (hcardA 0 zero_le_one).trans H₁.card_zeros_zero
      card_zeros_three := hcard3 }
  let m : H.MiddleSurface :=
    { surface := m₁.surface
      collar := jA ∘ m₁.collarLow
      connectedSpace := m₁.connectedSpace
      isLocalDiffeomorph := fun z =>
        (m₁.isLocalDiffeomorph_collarLow z).comp (K := 𝓡 3) (P := N.carrier) (hA _)
      injective := hAi.comp m₁.injective_collarLow
      range_eq := by
        ext x
        change x ∈ range (jA ∘ m₁.collarLow) ↔ x ∈ (L.lowGraph ∪ L.highGraph)ᶜ
        simp only [mem_compl_iff, mem_union, hlow, hhigh, not_or]
        constructor
        · rintro ⟨z, rfl⟩
          refine ⟨fun ⟨a, ha, e⟩ => m₁.collarLow_notMem_lowGraph z (hAi e ▸ ha),
            fun ⟨b, hb, e⟩ => ?_⟩
          obtain ⟨p, t, -, rfl⟩ := (hiff _ b).1 e.symm
          exact m₂.collarLow_notMem_lowGraph _ hb
        · rintro ⟨hl, hh⟩
          rcases hcases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · obtain ⟨z, rfl⟩ := (m₁.mem_lowGraph_or_exists_collarLow a).resolve_left
              fun h => hl ⟨a, h, rfl⟩
            exact mem_range_self z
          · obtain ⟨⟨p, t⟩, rfl⟩ := (m₂.mem_lowGraph_or_exists_collarLow b).resolve_left
              fun h => hh ⟨b, h, rfl⟩
            exact ⟨(ψ.symm p, -t), (hiff _ _).2
              ⟨ψ.symm p, -t, rfl, by rw [ψ.apply_symm_apply, neg_neg]⟩⟩
      flow_collar := fun p s t => by
        change Φ t (jA (m₁.collarLow (p, s))) = jA (m₁.collarLow (p, t + s))
        rw [eA.semiconj]
        exact congrArg jA (Subtype.ext (m₁.flow_collar p s t))
      preservesOrientation := fun z => hor z }
  refine ⟨H, m, Diffeomorph.refl (𝓡 2) m₁.surface.carrier ∞,
    fun x => isOrientationPreserving_id m₁.surface.orientation x, fun p t => rfl, hcardA 1 le_rfl,
    hZA 1 le_rfl, hZB 2 le_rfl (by omega), ?_⟩
  ext x
  change x ∈ L.lowGraph ∪ (jA ∘ m₁.collarLow) '' (univ ×ˢ Iio 0) ↔ _
  simp only [mem_union, hlow, mem_image, mem_preimage, comp_apply]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨a, .inl ha, rfl⟩
    · exact ⟨_, .inr ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨a, ha | ⟨z, hz, e⟩, rfl⟩
    · exact .inl ⟨a, ha, rfl⟩
    · exact .inr ⟨z, hz, congrArg jA (Subtype.ext e)⟩

/-- A manifold covered by two lower parts meeting along the collars, the times turned round, has a
flow with one source and one sink whose middle surface has the lower side of the first. -/
theorem exists_middleSurface_of_glued (m₁ : H₁.MiddleSurface) (m₂ : H₂.MiddleSurface)
    (ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier) {jA : H₁.lowPart → N.carrier}
    {jB : H₂.lowPart → N.carrier} (hA : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jA)
    (hB : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jB) (hAi : Injective jA) (hBi : Injective jB)
    (hcover : range jA ∪ range jB = univ)
    (hiff : ∀ a b, jA a = jB b ↔
      ∃ p t, a = m₁.collarLow (p, t) ∧ b = m₂.collarLow (ψ p, -t))
    (hor : IsOrientationPreserving (m₁.surface.orientation.prod ManifoldOrientation.real)
      N.orientation (jA ∘ m₁.collarLow)) :
    ∃ (H : HeegaardFlow N) (m : H.MiddleSurface), (H.zeros 1).card = (H₁.zeros 1).card ∧
      m.lowSide = jA '' (Subtype.val ⁻¹' m₁.lowSide) := by
  obtain ⟨H, m, -, -, -, hc, -, -, hl⟩ :=
    m₁.exists_middleSurface_collar_of_glued m₂ ψ hA hB hAi hBi hcover hiff hor
  exact ⟨H, m, hc, hl⟩

end MiddleSurface

end HeegaardFlow

end Canon
