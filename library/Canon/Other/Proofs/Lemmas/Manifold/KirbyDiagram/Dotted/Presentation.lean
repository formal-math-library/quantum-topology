import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.SectionOrientation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# A level crossed by the orbits of a surgery

If the orbits of a flow surgery are exactly those meeting a regular level, each of them crosses it
once, and so the level is the surgered manifold, the gluing maps being the crossings; when the
section bounds a positive ball the level carries the orientation of a slice.

## Main results

* `Canon.FlowHandle.IsFlowSurgery.exists_isSurgeryGluing`
-/

noncomputable section

open Set Filter Function Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

namespace FlowHandle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {c : ℝ} {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {κ : SphereThree → M} {s : Fin L.numComponents → ℝ × ℂ → M}

/-- No critical value is a level filled by the orbits of a surgery. -/
theorem IsFlowSurgery.ne_level (h : IsFlowSurgery φ L τ κ s) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) (hlevel : f ⁻¹' {c} ⊆ surgeryOrbits φ L κ s) (p : M)
    (hp : IsCriticalPoint (𝓡 4) f p) : f p ≠ c := fun hpc => by
  obtain ⟨z, hz, t, rfl⟩ := hlevel (show p ∈ f ⁻¹' {c} from hpc)
  have hfix : ∀ u, φ u z = z := fun u => by
    have hzt : z = φ t z := by
      have := hX.flow_eq_self hφ hp (t := -t)
      rwa [hφ.neg_apply] at this
    rw [hzt, hX.flow_eq_self hφ hp]
  rcases hz with ⟨q, hq, rfl⟩ | hz
  · have := h.exterior_injective (x₁ := (1, q)) (x₂ := (0, q)) ⟨trivial, hq⟩ ⟨trivial, hq⟩
      (show φ 1 (κ q) = φ 0 (κ q) by rw [hfix, hfix])
    exact one_ne_zero (congrArg Prod.fst this)
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    exact one_ne_zero (h.core_eq_imp i i u u 1 (hfix 1)).1

/-- A regular level met once by exactly the orbits of a flow surgery is the surgered manifold by
the crossings, oriented as a slice of the field when the section bounds a positive ball. -/
theorem IsFlowSurgery.exists_isSurgeryGluing (h : IsFlowSurgery φ L τ κ s)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hreach : surgeryOrbits φ L κ s ⊆ levelReach f φ c)
    (hlevel : f ⁻¹' {c} ⊆ surgeryOrbits φ L κ s) {o : ManifoldOrientation (𝓡 4) M}
    {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
    {Ψ : EuclideanSpace ℝ (Fin 4) → M} (hball : IsFlowBall φ Z B Ψ κ) (hZ : Z ⊆ L.sphereImage)
    (hpos : ∀ x ∈ B, PreservesOrientationAt (standardOrientation 4) o Ψ x)
    {N : ClosedOrientedManifold 3} {ι : N.carrier → M}
    (hN : IsFlowSlice o X N.orientation ι) (he : Topology.IsEmbedding ι)
    (hr : range ι = f ⁻¹' {c}) :
    ∃ ψ σ, L.IsSurgeryGluing N.orientation τ ψ σ ∧
      (∀ q ∉ L.sphereImage, ∃ t, φ t (κ q) = ι (ψ q)) ∧
      ∀ i u, ∃ t, φ t (s i (u, 0)) = ι (σ i (u, 0)) := by
  have hP : IsLevelParametrisation f X φ c ι :=
    { isGradientLike := hX
      isFlow := hφ
      contMDiff_height := hf
      ne_level := h.ne_level hX hφ hlevel
      contMDiff := hN.contMDiff
      injective := he.injective
      injective_differential := fun y => (injective_iff_map_eq_zero _).2 fun w hw =>
        hN.eq_zero_of_differential_eq (r := 0) (by rw [zero_smul]; exact hw)
      range_eq := hr }
  have hextOrb : ∀ q ∉ L.sphereImage, κ q ∈ levelReach f φ c := fun q hq =>
    hreach ⟨κ q, .inl (mem_image_of_mem κ hq), 0, hφ.map_zero _⟩
  have : Nonempty N.carrier := by
    obtain ⟨t, ht⟩ := hextOrb _ L.northPole_notMem_sphereImage
    obtain ⟨y, -⟩ := (hr ▸ ht : φ t (κ SphereThree.northPole) ∈ range ι)
    exact ⟨y⟩
  have htube : ∀ i t u (r : ℝ), 0 < r →
      toSphereThree (τ i (u, r * unitPoint t)) ∉ L.sphereImage := fun i t u r hr0 => by
    rintro ⟨y, hy, e⟩
    rw [toSphereThree_injective e] at hy
    exact h.tubes.apply_notMem_image u
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Circle.coe_ne_zero _)) hy
  have hsolOrb : ∀ i p, s i p ∈ levelReach f φ c := fun i p => by
    obtain ⟨t, z⟩ := p
    by_cases hz : z = 0
    · subst hz
      exact hreach ⟨s i (t, 0), .inr (mem_iUnion.2 ⟨i, mem_range_self t⟩), 0, hφ.map_zero _⟩
    · obtain ⟨r, u, hr0, rfl⟩ := exists_eq_mul_unitPoint hz
      obtain ⟨a, ha⟩ := h.gluing i t u r hr0
      rw [ha, hφ.flow_mem_levelReach_iff]
      exact hextOrb _ (htube i t u r hr0)
  set ψ : SphereThree → N.carrier := fun q => levelCrossing f φ c ι (κ q)
  set σ : Fin L.numComponents → ℝ × ℂ → N.carrier := fun i p =>
    levelCrossing f φ c ι (s i p)
  have hcross : ∀ {x}, x ∈ levelReach f φ c →
      φ (levelTime f φ c x) x = ι (levelCrossing f φ c ι x) := fun {x} hx =>
    (invFun_eq (hr ▸ apply_levelTime hx : φ (levelTime f φ c x) x ∈ range ι)).symm
  have hψ : ∀ q ∉ L.sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q := fun q hq =>
    hP.isLocalDiffeomorphAt_levelCrossing_comp (h.exterior_localDiffeomorph q hq 0)
      (hextOrb q hq)
  refine ⟨ψ, σ, ⟨h.tubes, hψ, fun q hq q' hq' e => ?_, fun x hx => ?_, fun i p => ?_,
      fun i t z => by simp only [σ, h.solid_periodic], fun i t u r hr0 => ?_,
      fun i j u v e => ?_, fun i t hm => ?_, fun y => ?_⟩,
    fun q hq => ⟨_, hcross (hextOrb q hq)⟩, fun i u => ⟨_, hcross (hsolOrb i _)⟩⟩
  · obtain ⟨t, ht⟩ := hP.exists_flow_eq (hextOrb q hq) (hextOrb q' hq') e
    exact congrArg Prod.snd (h.exterior_injective (x₁ := (t, q)) (x₂ := (0, q'))
      ⟨trivial, hq⟩ ⟨trivial, hq'⟩ (ht.trans (hφ.map_zero _).symm))
  · -- the section read off the link is a slice, and so is its crossing with the level
    let U : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨L.imageᶜ, L.isCompact_image.isClosed.isOpen_compl⟩
    have hU : ∀ z ∈ U, toSphereThree z ∉ L.sphereImage := by
      rintro z hz ⟨y, hy, e⟩
      exact hz (toSphereThree_injective e ▸ hy)
    have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        fun z : U => levelTime f φ c (κ (toSphereThree z)) := fun z => by
      have hγ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun w => κ (toSphereThree w))
          (z : EuclideanSpace ℝ (Fin 3)) :=
        (hball.contMDiffAt_section hφ.map_zero fun hz => hU z z.2 (hZ hz)).comp _
          contMDiff_toSphereThree.contMDiffAt
      exact ContMDiffAt.comp (g := levelTime f φ c) z
        ((hX.contMDiffOn_levelTime hφ hf hP.ne_level).contMDiffAt
          ((hX.isOpen_levelReach hφ hf hP.ne_level).mem_nhds (hextOrb _ (hU z z.2))))
        (hγ.comp z contMDiff_subtype_val.contMDiffAt :
          ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun w : U => κ (toSphereThree w)) z)
    have hs := (hball.isFlowSlice_section hφ hpos U fun z hz hm => hU z hz (hZ hm)).retime
      hX.1 hφ hT
    set g : U → N.carrier := (fun z => ψ (toSphereThree z)) ∘ Subtype.val with hg
    have hs' : IsFlowSlice o X ((standardOrientation 3).restrict U) (ι ∘ g) := by
      have e : ι ∘ g = fun z : U =>
          φ (levelTime f φ c (κ (toSphereThree z))) (κ (toSphereThree z)) :=
        funext fun z => (hcross (hextOrb _ (hU z z.2))).symm
      rw [e]
      exact hs
    set z : U := ⟨x, hx⟩
    have hH : MDifferentiableAt (𝓡 3) (𝓡 3) (fun w => ψ (toSphereThree w)) (z : _) :=
      (((hψ _ (hU x hx)).contMDiffAt.comp x contMDiff_toSphereThree.contMDiffAt)).mdifferentiableAt
        (by simp)
    have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → _) z :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) z
    exact isPositiveFrame_differential_single (PreservesOrientationAt.of_comp_right
      ((standardOrientation 3).isOrientationPreserving_restrict U z)
      (hN.preservesOrientationAt_lift (hH.comp z hval) hs').2 hH hval)
  · refine hP.isLocalDiffeomorphAt_levelCrossing_comp ?_ (hsolOrb i p)
    -- the product of the models is the model of the product
    let e : (ℝ × ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℝ × ℂ)⟯ (ℝ × ℝ × ℂ) :=
      { toEquiv := Equiv.refl _
        contMDiff_toFun := contMDiff_fst.prodMk_space contMDiff_snd
        contMDiff_invFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff }
    exact (e.isLocalDiffeomorph (0, p)).comp (K := 𝓡 4) (P := M)
      (h.solid_localDiffeomorph i (0, p))
  · obtain ⟨a, ha⟩ := h.gluing i t u r hr0
    simp only [σ, ψ, ha]
    exact hP.levelCrossing_flow_of_mem (hextOrb _ (htube i t u r hr0)) a
  · obtain ⟨a, ha⟩ := hP.exists_flow_eq (hsolOrb i _) (hsolOrb j _) e
    exact (h.core_eq_imp i j u v a ha).2
  · obtain ⟨q, hq, e⟩ := hm
    obtain ⟨a, ha⟩ := hP.exists_flow_eq (hsolOrb i _) (hextOrb q hq) e.symm
    exact h.core_notMem i t a ⟨q, hq, ha.symm⟩
  · obtain ⟨z, hz, t, ht⟩ := hlevel (hr ▸ mem_range_self y : ι y ∈ f ⁻¹' {c})
    have hy : ∀ {w}, w ∈ levelReach f φ c → φ t w = ι y → levelCrossing f φ c ι w = y :=
      fun {w} hw e => by
        rw [← hP.levelCrossing_flow_of_mem hw t, e, ← hφ.map_zero (ι y),
          hP.levelCrossing_flow]
    rcases hz with ⟨q, hq, rfl⟩ | hz
    · exact .inl ⟨q, hq, hy (hextOrb q hq) ht⟩
    · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
      exact .inr ⟨i, u, hy (hsolOrb i _) ht⟩

end FlowHandle

end Canon

end
