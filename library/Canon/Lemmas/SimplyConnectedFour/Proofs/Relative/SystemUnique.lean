import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement

/-!
# A surgery is determined by its circles

Simultaneous surgeries of one bordism on the same tubes about circles have targets related by a
positive diffeomorphism which fixes the ends and carries the spheres of one to those of the
other.  A diffeomorphism of the source which fixes the ends moves a surgery.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.comp_source`: moving the source.
* `SimplyConnectedFour.IsSurgerySystem.exists_diffeomorph_target`: uniqueness.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (CircleModel SphereModel exists_circleVector_eq)
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {A B : BordismB.ClosedOrientedManifold 3} {n : ℕ} {X W W' : BordismB A B}
  {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → W.carrier}
  {K : X.carrier → W.carrier}

/-- A surgery moved by a positive diffeomorphism of the source which fixes the ends. -/
theorem IsSurgerySystem.comp_source (h : IsSurgerySystem X W U G K)
    (φ : X.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X.carrier) (hφ : X.orientation.Preserves X.orientation φ)
    (hin : ∀ a, φ (X.inEnd a) = X.inEnd a) (hout : ∀ b, φ (X.outEnd b) = X.outEnd b) :
    IsSurgerySystem X W (fun i => φ.symm ∘ U i) G (K ∘ φ) := by
  have hcores : circleCores (fun i => φ.symm ∘ U i) = φ ⁻¹' circleCores U := by
    rw [circleCores_comp]
    exact φ.symm.toEquiv.image_eq_preimage_symm _
  have hoff : ∀ x, x ∉ circleCores (fun i => φ.symm ∘ U i) → φ x ∉ circleCores U := fun x hx => by
    rwa [hcores] at hx
  exact
  { circleTube := fun i => (h.circleTube i).comp (fun p => φ.symm.isLocalDiffeomorph _)
      (fun p => hφ.diffeomorph_symm _) φ.symm.injective.injOn
    sphereTube := h.sphereTube
    disjoint_circles := fun i j hij => by
      show Disjoint (range (φ.symm ∘ U i)) (range (φ.symm ∘ U j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective φ.symm.injective (h.disjoint_circles hij)
    disjoint_spheres := h.disjoint_spheres
    isLocalDiffeomorphAt := fun x hx =>
      IsLocalDiffeomorphAt.comp _ _ (φ.isLocalDiffeomorph x)
        (h.isLocalDiffeomorphAt _ (hoff x hx))
    preservesAt := fun x hx => Manifold.Orientation.PreservesAt.comp (h.preservesAt _ (hoff x hx))
      (hφ x) ((h.isLocalDiffeomorphAt _ (hoff x hx)).contMDiffAt.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))
    injOn := fun x hx y hy hxy => φ.injective (h.injOn (hoff x hx) (hoff y hy) hxy)
    image_eq := by
      rw [image_comp, hcores, ← preimage_compl, image_preimage_eq (f := ⇑φ) _ φ.surjective, h.image_eq]
    map_tube := fun i a ha θ => by
      show K (φ (φ.symm (U i (a, θ)))) = _
      rw [φ.apply_symm_apply, h.map_tube i a ha θ]
    map_inEnd := fun a => by rw [comp_apply, hin, h.map_inEnd]
    map_outEnd := fun b => by rw [comp_apply, hout, h.map_outEnd] }

/-- Two surgeries on the same tubes give a map of the targets which carries spheres to spheres. -/
theorem IsSurgerySystem.exists_targetMap {G' : Fin n → SphereModel → W'.carrier}
    {K' : X.carrier → W'.carrier} (h : IsSurgerySystem X W U G K)
    (h' : IsSurgerySystem X W' U G' K') :
    ∃ f : W.carrier → W'.carrier, (∀ x ∉ circleCores U, f (K x) = K' x) ∧
      ∀ i q, f (G i q) = G' i q := by
  have hex : ∀ y, ∃ w, (∀ i q, G i q = y → w = G' i q) ∧
      ∀ x ∉ circleCores U, K x = y → w = K' x := by
    intro y
    by_cases hy : y ∈ ⋃ i, range (G i)
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hy
      refine ⟨G' i q, fun j q' he => ?_, fun x hx hxq => ?_⟩
      · by_cases hji : j = i
        · subst hji
          rw [(h.sphereTube j).injective he]
        · exact absurd ⟨q', he⟩
            (disjoint_right.1 (h.disjoint_spheres hji) (mem_range_self q))
      have hq : q.2 ≠ 0 := fun hq => h.apply_notMem hx
        (hxq ▸ mem_iUnion.2 ⟨i, q.1, congrArg (G i) (Prod.ext rfl hq.symm)⟩)
      obtain ⟨s, v⟩ := q
      obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)])
      have ha : ‖v‖ • (s : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        simpa using ⟨hq, ne_zero_of_mem_unit_sphere s⟩
      have hv : (Schoenflies.sphereRetraction 2 (‖v‖ • (s : EuclideanSpace ℝ (Fin 3))),
          ‖‖v‖ • (s : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ) = ((s, v) : SphereModel) := by
        refine Prod.ext ?_ ?_
        · exact (retraction_smul (norm_pos_iff.2 hq) (ne_zero_of_mem_unit_sphere s)).trans
            (retraction_coe s)
        · show ‖‖v‖ • (s : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ = v
          rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, hθ, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
      have hxT : x = U i (‖v‖ • (s : EuclideanSpace ℝ (Fin 3)), θ) := h.injOn hx
        (h.notMem_circleCores i (p := (_, θ)) ha)
        (hxq.trans ((congrArg (G i) hv).symm.trans (h.map_tube i _ ha θ).symm))
      rw [hxT, h'.map_tube i _ ha θ, hv]
    · have hc : y ∉ sphereCores G := fun hc => by
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
        exact hy (mem_iUnion.2 ⟨i, _, hs⟩)
      obtain ⟨x, hx, rfl⟩ : y ∈ K '' (circleCores U)ᶜ := by rwa [h.image_eq]
      exact ⟨K' x, fun i q hq => absurd (mem_iUnion.2 ⟨i, show K x ∈ range (G i) from ⟨q, hq⟩⟩) hy,
        fun w hw hwx => by rw [h.injOn hw hx hwx]⟩
  choose f hf₁ hf₂ using hex
  exact ⟨f, fun x hx => hf₂ _ x hx rfl, fun i q => hf₁ _ i q rfl⟩

/-- **A surgery is determined by its circles**: surgeries on the same tubes have targets related
by a positive diffeomorphism fixing the ends which carries spheres to spheres. -/
theorem IsSurgerySystem.exists_diffeomorph_target {G' : Fin n → SphereModel → W'.carrier}
    {K' : X.carrier → W'.carrier} (h : IsSurgerySystem X W U G K)
    (h' : IsSurgerySystem X W' U G' K') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier, W.orientation.Preserves W'.orientation ψ ∧
      (∀ a, ψ (W.inEnd a) = W'.inEnd a) ∧ (∀ b, ψ (W.outEnd b) = W'.outEnd b) ∧
      (∀ i q, ψ (G i q) = G' i q) ∧ ∀ x ∉ circleCores U, ψ (K x) = K' x := by
  obtain ⟨f, hf, hfG⟩ := h.exists_targetMap h'
  obtain ⟨g, hg, hgG⟩ := h'.exists_targetMap h
  have hgf : ∀ y, g (f y) = y := fun y => by
    by_cases hy : y ∈ sphereCores G
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      rw [hfG, hgG]
    · obtain ⟨x, hx, rfl⟩ : y ∈ K '' (circleCores U)ᶜ := by rwa [h.image_eq]
      rw [hf x hx, hg x hx]
  have hfg : ∀ y, f (g y) = y := fun y => by
    by_cases hy : y ∈ sphereCores G'
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      rw [hgG, hfG]
    · obtain ⟨x, hx, rfl⟩ : y ∈ K' '' (circleCores U)ᶜ := by rwa [h'.image_eq]
      rw [hg x hx, hf x hx]
  have hclosed := isClosed_circleCores_of_forall h.circleTube
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y ∧
      W.orientation.PreservesAt W'.orientation f y := by
    intro y
    by_cases hy : y ∈ sphereCores G
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      have hev : f ∘ G i = G' i := funext (hfG i)
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right
        ((h.sphereTube i).isLocalDiffeomorph (s, 0))
        (show IsLocalDiffeomorphAt _ (𝓡∂ 4) ∞ (f ∘ G i) (s, 0) by
          rw [hev]; exact (h'.sphereTube i).isLocalDiffeomorph _)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right ((h.sphereTube i).preserves _)
        (by rw [hev]; exact (h'.sphereTube i).preserves _)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        (((h.sphereTube i).isLocalDiffeomorph (s, 0)).contMDiffAt.mdifferentiableAt (by simp))⟩
    · obtain ⟨x, hx, rfl⟩ : y ∈ K '' (circleCores U)ᶜ := by rwa [h.image_eq]
      have hev : f ∘ K =ᶠ[𝓝 x] K' :=
        eventually_of_mem (hclosed.isOpen_compl.mem_nhds hx) fun w hw => hf w hw
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt x hx)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h'.isLocalDiffeomorphAt x hx)
          hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt x hx)
        ((h'.preservesAt x hx).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f := fun y => (hloc y).1
  refine ⟨hl.diffeomorphOfBijective ⟨LeftInverse.injective hgf, RightInverse.surjective hfg⟩,
    fun y => (hloc y).2, fun a => ?_, fun b => ?_, hfG, hf⟩
  · show f (W.inEnd a) = _
    rw [← h.map_inEnd a, hf _ (h.notMem_circleCores_of_boundary
      (BordismB.inEnd_mem_boundary X a)), h'.map_inEnd]
  · show f (W.outEnd b) = _
    rw [← h.map_outEnd b, hf _ (h.notMem_circleCores_of_boundary
      (BordismB.outEnd_mem_boundary X b)), h'.map_outEnd]

/-- Tubes agreeing near their cores may be thinned to agree. -/
theorem thinCircle_eq_of_eqOn {α : Type*} {T T' : CircleModel → α} {ε r : ℝ} (hr : 0 < r)
    (hrε : r ≤ ε) (h : ∀ p : CircleModel, ‖p.1‖ ≤ ε → T p = T' p) :
    HandleCalculus.Wall.thinCircle r T = HandleCalculus.Wall.thinCircle r T' :=
  funext fun p => h _ ((HandleCalculus.Wall.norm_squash_lt hr p.1).le.trans hrε)

end SimplyConnectedFour
