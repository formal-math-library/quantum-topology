import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique

/-!
# From surgery on a sublink to surgery on the link

Off the images of the other components, the result of surgery on a sublink maps into the result of
surgery on the whole link along the same tubes.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_map_sublink`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.Link.IsSurgeryGluing

variable {K L : Link} {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin K.numComponents → ℝ × ℂ → M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : ManifoldOrientation (𝓡 3) N} {ψ' : SphereThree → N}
  {σ' : Fin L.numComponents → ℝ × ℂ → N}

/-- Along a sublink with the same tubes the result of surgery on it maps to that of surgery on
the whole link, smoothly, injectively and preserving orientations off the images of the other
components. -/
theorem exists_map_sublink [T2Space M] (g : K.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o' τ' ψ' σ') (ε : Fin K.numComponents → Fin L.numComponents)
    (hε : Injective ε) (hτ : ∀ i, τ' (ε i) = τ i) :
    ∃ (φ : M → N) (U : Set M), U = (ψ '' (L.sphereImage \ K.sphereImage))ᶜ ∧ IsOpen U ∧
      (∀ q ∉ L.sphereImage, φ (ψ q) = ψ' q) ∧ (∀ i p, φ (σ i p) = σ' (ε i) p) ∧ InjOn φ U ∧
      ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ PreservesOrientationAt o o' φ x := by
  have hKL : K.sphereImage ⊆ L.sphereImage := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨_, mem_iUnion.2 ⟨ε i, t, by rw [← g'.tubes.core, hτ, g.tubes.core]⟩, rfl⟩
  -- the images of the other components are closed
  have hcomp : IsCompact (L.sphereImage \ K.sphereImage) := by
    have e : L.sphereImage \ K.sphereImage =
        ⋃ j ∈ (range ε)ᶜ, toSphereThree '' range (L.curve j) := by
      ext q
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hK⟩
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
        refine mem_iUnion₂.2 ⟨j, ?_, _, ⟨t, rfl⟩, rfl⟩
        rintro ⟨i, rfl⟩
        exact hK ⟨_, mem_iUnion.2 ⟨i, t, by rw [← g.tubes.core, ← hτ, g'.tubes.core]⟩, rfl⟩
      · intro hq
        obtain ⟨j, hj, _, ⟨t, rfl⟩, rfl⟩ := mem_iUnion₂.1 hq
        refine ⟨⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩, fun ⟨y, hy, e⟩ => hj ?_⟩
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
        rw [← g.tubes.core, ← hτ, g'.tubes.core] at e
        exact ⟨i, (L.eq_imp _ _ _ _ (toSphereThree_injective e)).1⟩
    rw [e]
    exact (toFinite _).isCompact_biUnion fun j _ =>
      IsCompact.image (by
        rw [← (L.periodic j).image_Icc zero_lt_one 0]
        exact isCompact_Icc.image (L.smooth j).continuous) continuous_toSphereThree
  set U : Set M := (ψ '' (L.sphereImage \ K.sphereImage))ᶜ with hU
  have hUo : IsOpen U := ((hcomp.image_of_continuousOn fun q hq =>
    (g.exterior_localDiffeomorph q hq.2).contMDiffAt.continuousAt.continuousWithinAt).isClosed
      ).isOpen_compl
  -- a punctured solid torus comes from the exterior of both
  have hext : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 →
      ∃ q ∉ L.sphereImage, σ i p = ψ q ∧ σ' (ε i) p = ψ' q := fun i p hp => by
    obtain ⟨r, b, hr, hb⟩ := exists_polar hp
    set u := Complex.arg b / (2 * Real.pi)
    have hpu : p = (p.1, (r : ℂ) * unitPoint u) := Prod.ext rfl (by rw [unitPoint_arg, hb])
    refine ⟨toSphereThree (τ i (u, r * unitPoint p.1)), fun hm => ?_, ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := hm
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
      rw [← g'.tubes.core j s, ← hτ] at e
      have h0 := (g'.tubes.eq_imp _ _ _ _ (toSphereThree_injective e)).2.1
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _) h0.symm
    · rw [← g.gluing i p.1 u r hr, ← hpu]
    · rw [← hτ, ← g'.gluing (ε i) p.1 u r hr, ← hpu]
  -- the map
  have hx : ∀ x : M, ∃ y : N, (∀ q ∉ L.sphereImage, ψ q = x → y = ψ' q) ∧
      ∀ i p, σ i p = x → y = σ' (ε i) p := fun x => by
    rcases g.cover x with ⟨q₀, hq₀, rfl⟩ | ⟨i₀, t₀, rfl⟩
    · refine ⟨ψ' q₀, fun q hq e => by
        rw [g.exterior_injective (fun h => hq (hKL h)) hq₀ e], fun i p e => ?_⟩
      have hp : p.2 ≠ 0 := fun h0 => g.core_notMem i p.1
        ⟨q₀, hq₀, by rw [← e, ← h0]⟩
      obtain ⟨q, hq, hσ, hσ'⟩ := hext i p hp
      rw [hσ', g.exterior_injective (fun h => hq (hKL h)) hq₀ (hσ.symm.trans e)]
    · refine ⟨σ' (ε i₀) (t₀, 0),
        fun q hq e => (g.core_notMem i₀ t₀ ⟨q, fun h => hq (hKL h), e⟩).elim, fun i p e => ?_⟩
      by_cases hp : p.2 = 0
      · obtain ⟨s, z⟩ := p
        obtain rfl : z = 0 := hp
        obtain ⟨rfl, k, hk⟩ := g.core_eq_imp _ _ _ _ e
        have hper : Function.Periodic (fun s => σ' (ε i) (s, (0 : ℂ))) 1 := fun s =>
          g'.solid_periodic (ε i) s 0
        rw [hk, ← mul_one (k : ℝ)]
        exact hper.int_mul k s
      · obtain ⟨q, hq, hσ, -⟩ := hext i p hp
        exact (g.core_notMem i₀ t₀ ⟨q, fun h => hq (hKL h), hσ.symm.trans e⟩).elim
  choose φ hφ hφ' using hx
  have hψ : ∀ q ∉ L.sphereImage, φ (ψ q) = ψ' q := fun q hq => hφ _ q hq rfl
  have hσ : ∀ i p, φ (σ i p) = σ' (ε i) p := fun i p => hφ' _ i p rfl
  have hmem : ∀ x ∈ U, (∃ q ∉ L.sphereImage, ψ q = x) ∨ ∃ i t, σ i (t, 0) = x := fun x hxU => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | h
    · exact .inl ⟨q, fun hqL => hxU ⟨q, ⟨hqL, hq⟩, rfl⟩, rfl⟩
    · exact .inr h
  have hinj : InjOn φ U := fun x hx y hy e => by
    rcases hmem x hx with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩ <;>
      rcases hmem y hy with ⟨q', hq', rfl⟩ | ⟨i', t', rfl⟩
    · rw [hψ q hq, hψ q' hq'] at e
      rw [g'.exterior_injective hq hq' e]
    · rw [hψ q hq, hσ] at e
      exact (g'.core_notMem _ t' ⟨q, hq, e⟩).elim
    · rw [hψ q' hq', hσ] at e
      exact (g'.core_notMem _ t ⟨q', hq', e.symm⟩).elim
    · rw [hσ, hσ] at e
      obtain ⟨hii, k, rfl⟩ := g'.core_eq_imp _ _ _ _ e
      obtain rfl := hε hii
      have hper : Function.Periodic (fun s => σ i (s, (0 : ℂ))) 1 := fun s =>
        g.solid_periodic i s 0
      exact ((mul_one (k : ℝ)) ▸ hper.int_mul k t).symm
  have hgood : ∀ q ∉ L.sphereImage, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (ψ q) ∧
      PreservesOrientationAt o o' φ (ψ q) := fun q hq => by
    have hqK : q ∉ K.sphereImage := fun h => hq (hKL h)
    have hl := g.exterior_localDiffeomorph q hqK
    have hi : hl.localInverse (ψ q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (ψ q) := by
      refine ((g'.exterior_localDiffeomorph q hq).contMDiffAt.comp_of_eq
        hl.localInverse_contMDiffAt hi).congr_of_eventuallyEq ?_
      have hm : ∀ᶠ y in 𝓝 (ψ q), hl.localInverse y ∉ L.sphereImage :=
        (hl.localInverse_contMDiffAt.continuousAt.eventually
          (by rw [hi]; exact L.isClosed_sphereImage.isOpen_compl.mem_nhds hq))
      filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
        with y hy hys
      exact (congrArg φ (hl.localInverse_right_inv hys)).symm.trans (hψ _ hy)
    refine ⟨hs, (g.preservesOrientationAt_exterior hqK K.isClosed_sphereImage).of_comp_right
      ((g'.preservesOrientationAt_exterior hq L.isClosed_sphereImage).congr ?_)
      (hs.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))⟩
    filter_upwards [L.isClosed_sphereImage.isOpen_compl.mem_nhds hq] with y hy
    exact hψ y hy
  refine ⟨φ, U, rfl, hUo, hψ, hσ, hinj, fun x hx => ?_⟩
  rcases hmem x hx with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · exact hgood q hq
  have hl := g.solid_localDiffeomorph i (t, 0)
  have hl' := g'.solid_localDiffeomorph (ε i) (t, 0)
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (σ i (t, 0)) := by
    refine (hl'.contMDiffAt.comp_of_eq hl.localInverse_contMDiffAt
      (hl.localInverse_left_inv hl.localInverse_mem_target)).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hys
    exact (congrArg φ (hl.localInverse_right_inv hys)).symm.trans (hσ i _)
  refine ⟨hs, PreservesOrientationAt.of_frequently (hs.of_le (by simp)) ?_ ?_⟩
  · have hd := differential_comp (f := σ i) (g := φ) (hs.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
    rw [show φ ∘ σ i = σ' (ε i) from funext (hσ i)] at hd
    exact (Bijective.of_comp_iff _ (bijective_differential hl (by simp))).1
      (show Bijective (_ ∘ _) from by
        rw [← ContinuousLinearMap.coe_comp, ← hd]
        exact bijective_differential hl' (by simp))
  · have hne : ∃ᶠ p in 𝓝 (t, (0 : ℂ)), p.2 ≠ 0 :=
      mem_closure_iff_frequently.1 ((dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd _)
    refine hl.contMDiffAt.continuousAt.tendsto.frequently (hne.mono fun p hp => ?_)
    obtain ⟨q, hq, e, -⟩ := hext i p hp
    exact e ▸ (hgood q hq).2

end Canon.Link.IsSurgeryGluing

end
