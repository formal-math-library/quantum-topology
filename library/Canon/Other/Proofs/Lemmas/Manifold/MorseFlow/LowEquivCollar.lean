import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquiv
import Canon.Other.Proofs.Lemmas.Manifold.ShearOrientation

/-!
# The surface map of an identification of lower parts

An identification of lower parts commuting with the flows carries lower graph to lower graph, so
in the collars of middle surfaces it is `(p, t) ↦ (ψ p, t + δ p)` for a diffeomorphism `ψ` of the
surfaces, which preserves their orientations, and a smooth function `δ`.

## Main results

* `HeegaardFlow.LowEquiv.exists_collar`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.LowEquiv

variable {M₁ M₂ : ClosedOrientedManifold 3} {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}
  (e : LowEquiv H₁ H₂)

/-- An identification of lower parts is continuous at the points of the lower part. -/
theorem continuousAt {x : M₁.carrier} (hx : x ∈ H₁.lowPart) : ContinuousAt e.toFun x :=
  e.continuousOn.continuousAt (H₁.lowPart.isOpen.mem_nhds hx)

/-- An identification of lower parts carries saddles of index one to such saddles. -/
theorem apply_mem_zeros_one {q : M₁.carrier} (hq : q ∈ H₁.zeros 1) : e.toFun q ∈ H₂.zeros 1 := by
  have hlow : q ∈ H₁.lowPart := H₁.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, by
    simp only [H₁.flow_zero_eq hq]; exact tendsto_const_nhds⟩)
  set x := e.toFun q
  have hx : x ∈ H₂.lowPart := e.mapsTo hlow
  have hfix : ∀ t, H₂.flow t x = x := fun t => by rw [← e.map_flow q hlow, H₁.flow_zero_eq hq]
  obtain ⟨p, hp, hlim⟩ := H₂.exists_tendsto_atTop x
  obtain rfl : p = x := tendsto_nhds_unique hlim (by simp only [hfix]; exact tendsto_const_nhds)
  obtain ⟨i, hi⟩ := H₂.exists_mem_zeros _ hp
  have h3 := (H₂.isLinearZero i _ hi).1
  have hne : e.toFun q ≠ H₂.source := fun h => H₁.ne_source_of_mem_zeros_one hq (by
    rw [← e.leftInvOn hlow, h, ← e.map_source, e.leftInvOn H₁.source_mem_lowPart])
  interval_cases i
  · exact absurd (H₂.mem_zeros_zero_iff.1 hi) hne
  · exact hi
  · exact absurd (.inr ⟨_, hi, by simp only [hfix]; exact tendsto_const_nhds⟩)
      (H₂.mem_lowPart_iff.1 hx)
  · exact absurd (.inl hi) (H₂.mem_lowPart_iff.1 hx)

/-- An identification of lower parts carries the lower graph into the lower graph. -/
theorem apply_mem_lowGraph {x : M₁.carrier} (hx : x ∈ H₁.lowGraph) :
    e.toFun x ∈ H₂.lowGraph := by
  rcases hx with hx | ⟨q, hq, hlim⟩
  · rw [H₁.mem_zeros_zero_iff.1 hx, e.map_source]
    exact .inl (H₂.mem_zeros_zero_iff.2 rfl)
  · have hx' : x ∈ H₁.lowPart := H₁.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, hlim⟩)
    have hq' : q ∈ H₁.lowPart := H₁.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, by
      simp only [H₁.flow_zero_eq hq]; exact tendsto_const_nhds⟩)
    exact .inr ⟨_, e.apply_mem_zeros_one hq,
      ((e.continuousAt hq').tendsto.comp hlim).congr fun t => e.map_flow x hx' t⟩

/-- An identification of lower parts carries the collar into the collar. -/
theorem apply_collar_mem_range (m₁ : H₁.MiddleSurface) (m₂ : H₂.MiddleSurface)
    (z : m₁.surface.carrier × ℝ) : e.toFun (m₁.collar z) ∈ range m₂.collar := by
  have hz := m₁.collar_mem_lowPart z
  rw [m₂.range_eq, mem_compl_iff, mem_union, not_or]
  refine ⟨fun h => ?_, H₂.mem_lowPart_iff.1 (e.mapsTo hz)⟩
  have h' := e.symm.apply_mem_lowGraph h
  have h1 : m₁.collar z ∈ (H₁.lowGraph ∪ H₁.highGraph)ᶜ := m₁.range_eq ▸ mem_range_self z
  exact h1 (.inl ((e.leftInvOn hz) ▸ h'))

/-- In collars an identification of lower parts is `(p, t) ↦ (ψ p, t + δ p)`. -/
theorem exists_collar (m₁ : H₁.MiddleSurface) (m₂ : H₂.MiddleSurface) :
    ∃ (ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier) (δ : m₁.surface.carrier → ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ ∧
      IsOrientationPreserving m₁.surface.orientation m₂.surface.orientation ψ ∧
      ∀ p t, e.toFun (m₁.collar (p, t)) = m₂.collar (ψ p, t + δ p) := by
  have := m₁.connectedSpace
  have := m₂.connectedSpace
  set C₁ := m₁.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m₁.injective
  set C₂ := m₂.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m₂.injective
  set K : m₁.surface.carrier → m₂.surface.carrier × ℝ :=
    fun p => Function.invFun m₂.collar (e.toFun (m₁.collar (p, 0)))
  set K' : m₂.surface.carrier → m₁.surface.carrier × ℝ :=
    fun p => Function.invFun m₁.collar (e.invFun (m₂.collar (p, 0)))
  have hK : ∀ p, m₂.collar (K p) = e.toFun (m₁.collar (p, 0)) := fun p =>
    Function.invFun_eq (e.apply_collar_mem_range m₁ m₂ (p, 0))
  have hK' : ∀ p, m₁.collar (K' p) = e.invFun (m₂.collar (p, 0)) := fun p =>
    Function.invFun_eq (e.symm.apply_collar_mem_range m₂ m₁ (p, 0))
  have hsrc : ∀ z, m₁.collar z ≠ H₁.source := fun z h =>
    (m₁.range_eq ▸ mem_range_self z : m₁.collar z ∈ (H₁.lowGraph ∪ H₁.highGraph)ᶜ)
      (.inl (h ▸ .inl (H₁.mem_zeros_zero_iff.2 rfl)))
  have hsrc' : ∀ z, m₂.collar z ≠ H₂.source := fun z h =>
    (m₂.range_eq ▸ mem_range_self z : m₂.collar z ∈ (H₂.lowGraph ∪ H₂.highGraph)ᶜ)
      (.inl (h ▸ .inl (H₂.mem_zeros_zero_iff.2 rfl)))
  have hKs : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ K := fun p =>
    (C₂.contMDiffOn_invFun.contMDiffAt (C₂.open_target.mem_nhds
      (e.apply_collar_mem_range m₁ m₂ (p, 0)))).comp p
      (((e.isLocalDiffeomorphAt _ (m₁.collar_mem_lowPart _) (hsrc _)).contMDiffAt).comp p
        ((m₁.isLocalDiffeomorph.contMDiff.comp
          (contMDiff_id.prodMk contMDiff_const)).contMDiffAt))
  have hKs' : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ K' := fun p =>
    (C₁.contMDiffOn_invFun.contMDiffAt (C₁.open_target.mem_nhds
      (e.symm.apply_collar_mem_range m₂ m₁ (p, 0)))).comp p
      (((e.isLocalDiffeomorphAt_inv _ (m₂.collar_mem_lowPart _) (hsrc' _)).contMDiffAt).comp p
        ((m₂.isLocalDiffeomorph.contMDiff.comp
          (contMDiff_id.prodMk contMDiff_const)).contMDiffAt))
  have hcoll : ∀ p t, e.toFun (m₁.collar (p, t)) = m₂.collar ((K p).1, t + (K p).2) := fun p t => by
    have : m₁.collar (p, t) = H₁.flow t (m₁.collar (p, 0)) := by rw [m₁.flow_collar, add_zero]
    rw [this, e.map_flow _ (m₁.collar_mem_lowPart _), ← hK, m₂.flow_collar]
  have hcoll' : ∀ p t, e.invFun (m₂.collar (p, t)) = m₁.collar ((K' p).1, t + (K' p).2) :=
    fun p t => by
    have : m₂.collar (p, t) = H₂.flow t (m₂.collar (p, 0)) := by rw [m₂.flow_collar, add_zero]
    rw [this]
    exact (e.symm.map_flow _ (m₂.collar_mem_lowPart _) t).trans (by
      change H₁.flow t (e.invFun (m₂.collar (p, 0))) = _
      rw [← hK', m₁.flow_collar])
  let ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier :=
    { toFun := fun p => (K p).1
      invFun := fun p => (K' p).1
      left_inv := fun p => by
        have h := hcoll' (K p).1 (0 + (K p).2)
        rw [← hcoll p 0, e.leftInvOn (m₁.collar_mem_lowPart _)] at h
        exact (congrArg Prod.fst (m₁.injective h)).symm
      right_inv := fun p => by
        have h := hcoll (K' p).1 (0 + (K' p).2)
        rw [← hcoll' p 0, e.rightInvOn (m₂.collar_mem_lowPart _)] at h
        exact (congrArg Prod.fst (m₂.injective h)).symm
      contMDiff_toFun := contMDiff_fst.comp hKs
      contMDiff_invFun := contMDiff_fst.comp hKs' }
  have hδ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun p => (K p).2 := contMDiff_snd.comp hKs
  refine ⟨ψ, fun p => (K p).2, hδ, fun p => ?_, hcoll⟩
  set w : m₁.surface.carrier × ℝ → ℝ := fun y => y.2 + (K y.1).2
  have hw : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ w := contMDiff_snd.add (hδ.comp contMDiff_fst)
  have hspeed : (differential ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) w (p, 0) (0, 1) : ℝ) = 1 := by
    have h : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) w (p, 0) _ :=
      ((hasMFDerivAt_snd (p, (0 : ℝ))).add
        (HasMFDerivAt.comp (g := fun p => (K p).2) (f := Prod.fst) (p, (0 : ℝ))
          (hδ.mdifferentiable (by simp) p).hasMFDerivAt (hasMFDerivAt_fst (p, (0 : ℝ)))))
    rw [differential, h.mfderiv]
    change (1 : ℝ) + (differential (𝓡 2) 𝓘(ℝ) (fun p => (K p).2) p 0 : ℝ) = 1
    simp
  refine (preservesOrientationAt_shear_iff (z := (p, (0 : ℝ))) (ψ := ψ) (w := w)
    (ψ.mdifferentiable (by simp) _)
    (bijective_differential (ψ.isLocalDiffeomorph p) (by simp))
    (hw.mdifferentiable (by simp) _) (by rw [hspeed]; exact one_pos)).1 ?_
  have hcomp : m₂.collar ∘ (fun y => (ψ y.1, w y)) = e.toFun ∘ m₁.collar :=
    funext fun y => (hcoll y.1 y.2).symm
  refine (show PreservesOrientationAt (m₂.surface.orientation.prod ManifoldOrientation.real)
    M₂.orientation m₂.collar (ψ p, w (p, 0)) from m₂.preservesOrientation _).of_comp_left
    (g := m₂.collar) (f := fun y => (ψ y.1, w y)) (x := (p, (0 : ℝ))) ?_
    (m₂.isLocalDiffeomorph.mdifferentiable (by simp) _)
    (((ψ.contMDiff.comp contMDiff_fst).prodMk hw).mdifferentiable (by simp) _)
  rw [hcomp]
  exact (e.preservesOrientationAt _ (m₁.collar_mem_lowPart _) (hsrc _)).comp
    (m₁.preservesOrientation (p, 0))
    ((e.isLocalDiffeomorphAt _ (m₁.collar_mem_lowPart _) (hsrc _)).mdifferentiableAt (by simp))
    (m₁.isLocalDiffeomorph.mdifferentiable (by simp) _)

end Canon.HeegaardFlow.LowEquiv
