import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Uniqueness of the result of surgery

Two surgery gluings along the same tubes give orientation-preservingly diffeomorphic manifolds, by
the map which is the identity on the exterior and on the new solid tori; an orientation-preserving
diffeomorphism carries a gluing to a gluing.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : ManifoldOrientation (𝓡 3) N} {ψ' : SphereThree → N}
  {σ' : Fin L.numComponents → ℝ × ℂ → N}

namespace IsSurgeryGluing

/-- A punctured solid torus point comes from one point of the exterior in every gluing. -/
theorem exists_exterior (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o' τ ψ' σ') (i : Fin L.numComponents) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ∃ q ∉ L.sphereImage, σ i p = ψ q ∧ σ' i p = ψ' q := by
  obtain ⟨r, b, hr, hb⟩ := exists_polar hp
  set u := Complex.arg b / (2 * Real.pi)
  have hpu : p = (p.1, (r : ℂ) * unitPoint u) := Prod.ext rfl (by rw [unitPoint_arg, hb])
  refine ⟨toSphereThree (τ i (u, r * unitPoint p.1)), fun hm => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := hm
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    rw [← g.tubes.core j s] at e
    have h0 := (g.tubes.eq_imp _ _ _ _ (toSphereThree_injective e)).2.1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _) h0.symm
  · rw [← g.gluing i p.1 u r hr, ← hpu]
  · rw [← g'.gluing i p.1 u r hr, ← hpu]

/-- The map between two results of surgery along the same tubes. -/
theorem exists_map (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o' τ ψ' σ') : ∃ φ : M → N,
      (∀ q ∉ L.sphereImage, φ (ψ q) = ψ' q) ∧ ∀ i p, φ (σ i p) = σ' i p := by
  have hx : ∀ x : M, ∃ y : N, (∀ q ∉ L.sphereImage, ψ q = x → y = ψ' q) ∧
      ∀ i p, σ i p = x → y = σ' i p := fun x => by
    rcases g.cover x with ⟨q₀, hq₀, rfl⟩ | ⟨i₀, t₀, rfl⟩
    · refine ⟨ψ' q₀, fun q hq e => by rw [g.exterior_injective hq hq₀ e], fun i p e => ?_⟩
      have hp : p.2 ≠ 0 := fun h0 => g.core_notMem i p.1
        ⟨q₀, hq₀, by rw [← e, ← h0]⟩
      obtain ⟨q, hq, hσ, hσ'⟩ := exists_exterior g g' i hp
      rw [hσ', g.exterior_injective hq hq₀ (hσ.symm.trans e)]
    · refine ⟨σ' i₀ (t₀, 0), fun q hq e => (g.core_notMem i₀ t₀ ⟨q, hq, e⟩).elim,
        fun i p e => ?_⟩
      by_cases hp : p.2 = 0
      · obtain ⟨s, z⟩ := p
        obtain rfl : z = 0 := hp
        obtain ⟨rfl, k, hk⟩ := g.core_eq_imp _ _ _ _ e
        have hper : Function.Periodic (fun s => σ' i (s, (0 : ℂ))) 1 := fun s =>
          g'.solid_periodic i s 0
        rw [hk, ← mul_one (k : ℝ)]
        exact hper.int_mul k s
      · obtain ⟨q, hq, hσ, -⟩ := exists_exterior g g' i hp
        exact (g.core_notMem i₀ t₀ ⟨q, hq, hσ.symm.trans e⟩).elim
  choose φ hφ hφ' using hx
  exact ⟨φ, fun q hq => hφ _ q hq rfl, fun i p => hφ' _ i p rfl⟩

/-- The map between two results of surgery along the same tubes is smooth. -/
theorem contMDiff_map (g : L.IsSurgeryGluing o τ ψ σ) (g' : L.IsSurgeryGluing o' τ ψ' σ')
    {φ : M → N} (hψ : ∀ q ∉ L.sphereImage, φ (ψ q) = ψ' q) (hσ : ∀ i p, φ (σ i p) = σ' i p) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x => by
  rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · have hl := g.exterior_localDiffeomorph q hq
    have hi : hl.localInverse (ψ q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
    refine ((g'.exterior_localDiffeomorph q hq).contMDiffAt.comp_of_eq
      hl.localInverse_contMDiffAt hi).congr_of_eventuallyEq ?_
    have hm : ∀ᶠ y in 𝓝 (ψ q), hl.localInverse y ∉ L.sphereImage :=
      (hl.localInverse_contMDiffAt.continuousAt.eventually
        (by rw [hi]; exact L.isClosed_sphereImage.isOpen_compl.mem_nhds hq))
    filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
      with y hy hys
    exact (congrArg φ (hl.localInverse_right_inv hys)).symm.trans (hψ _ hy)
  · have hl := g.solid_localDiffeomorph i (t, 0)
    refine ((g'.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp_of_eq
      hl.localInverse_contMDiffAt
      (hl.localInverse_left_inv hl.localInverse_mem_target)).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hys
    exact (congrArg φ (hl.localInverse_right_inv hys)).symm.trans (hσ i _)

/-- The images of the points of `ℝ³` off the link are dense. -/
theorem dense_image (g : L.IsSurgeryGluing o τ ψ σ) :
    Dense (ψ ∘ toSphereThree '' L.imageᶜ) := by
  have hext : ∀ q ∉ L.sphereImage, ψ q ∈ closure (ψ ∘ toSphereThree '' L.imageᶜ) := fun q hq => by
    rw [image_comp]
    refine mem_closure_image
      (g.exterior_localDiffeomorph q hq).contMDiffAt.continuousAt ?_
    have hd : Dense (toSphereThree '' univ) := by
      intro q
      by_cases hq : q = SphereThree.northPole
      · exact hq ▸ mem_closure_of_tendsto tendsto_toSphereThree_cocompact
          (.of_forall fun x => ⟨x, mem_univ x, rfl⟩)
      · exact subset_closure ⟨_, mem_univ _, toSphereThree_ofSphereThree hq⟩
    have := hd.open_subset_closure_inter L.isClosed_sphereImage.isOpen_compl hq
    refine closure_mono ?_ this
    rintro _ ⟨hy, x, -, rfl⟩
    exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
  intro x
  rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · exact hext q hq
  · have hm : (t, (0 : ℂ)) ∈ closure {p : ℝ × ℂ | p.2 ≠ 0} :=
      (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd _
    refine closure_minimal ?_ isClosed_closure
      (mem_closure_image (g.solid_localDiffeomorph i _).contMDiffAt.continuousAt hm)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hσ, -⟩ := exists_exterior g g i hp
    exact hσ ▸ hext q hq

/-- A gluing preserves the orientations off the link. -/
theorem preservesOrientationAt (g : L.IsSurgeryGluing o τ ψ σ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ L.image) :
    PreservesOrientationAt (standardOrientation 3) o (ψ ∘ toSphereThree) x := by
  have hq : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hx (toSphereThree_injective e ▸ hy)
  have hb : Bijective (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x) := by
    rw [differential_comp ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp))
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp))]
    exact (bijective_differential (g.exterior_localDiffeomorph _ hq) (by simp)).comp
      (preservesOrientationAt_toSphereThree x).bijective
  exact (preservesOrientationAt_or_neg hb).resolve_right fun hn =>
    IsPositiveFrame.not_neg (g.exterior_oriented x hx) (isPositiveFrame_differential_single hn)

/-- Two surgery gluings along the same tubes give orientation-preservingly diffeomorphic
manifolds, by a diffeomorphism respecting the exteriors and the new solid tori. -/
theorem exists_diffeomorph (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o' τ ψ' σ') : ∃ φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N,
      IsOrientationPreserving o o' φ ∧ (∀ q ∉ L.sphereImage, φ (ψ q) = ψ' q) ∧
        ∀ i p, φ (σ i p) = σ' i p := by
  obtain ⟨f, hf, hf'⟩ := exists_map g g'
  obtain ⟨k, hk, hk'⟩ := exists_map g' g
  have hkf : ∀ x, k (f x) = x := fun x => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · rw [hf q hq, hk q hq]
    · rw [hf', hk']
  have hfk : ∀ y, f (k y) = y := fun y => by
    rcases g'.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · rw [hk q hq, hf q hq]
    · rw [hk', hf']
  let φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := f, invFun := k, left_inv := hkf, right_inv := hfk
      contMDiff_toFun := contMDiff_map g g' hf hf'
      contMDiff_invFun := contMDiff_map g' g hk hk' }
  refine ⟨φ, isOrientationPreserving_of_dense (dense_image g) (φ.contMDiff.of_le (by simp))
    (fun y => bijective_differential (φ.isLocalDiffeomorph y) (by simp)) ?_, hf, hf'⟩
  rintro _ ⟨x, hx, rfl⟩
  have hq : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hx (toSphereThree_injective e ▸ hy)
  refine (g.preservesOrientationAt hx).of_comp_right
    ((g'.preservesOrientationAt hx).congr ?_) (φ.mdifferentiable (by simp) _)
    (((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp x
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
  filter_upwards [continuous_toSphereThree.continuousAt.eventually
    (L.isClosed_sphereImage.isOpen_compl.mem_nhds hq)] with y hy
  exact hf _ hy

/-- An orientation-preserving diffeomorphism carries a surgery gluing to a surgery gluing. -/
theorem comp_diffeomorph (g : L.IsSurgeryGluing o τ ψ σ) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hφ : IsOrientationPreserving o o' φ) :
    L.IsSurgeryGluing o' τ (φ ∘ ψ) fun i => φ ∘ σ i where
  tubes := g.tubes
  exterior_localDiffeomorph q hq :=
    (g.exterior_localDiffeomorph q hq).comp (hg := φ.isLocalDiffeomorph _)
  exterior_injective := φ.injective.comp_injOn g.exterior_injective
  exterior_oriented x hx := by
    have hq : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
      hx (toSphereThree_injective e ▸ hy)
    have h := PreservesOrientationAt.comp (g := φ) (hφ _) (g.preservesOrientationAt hx)
      (φ.mdifferentiable (by simp) _)
      (((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp x
        ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
    exact isPositiveFrame_differential_single h
  solid_localDiffeomorph i p := (g.solid_localDiffeomorph i p).comp (hg := φ.isLocalDiffeomorph _)
  solid_periodic i t z := congrArg φ (g.solid_periodic i t z)
  gluing i t u r hr := congrArg φ (g.gluing i t u r hr)
  core_eq_imp i j s t e := g.core_eq_imp i j s t (φ.injective e)
  core_notMem i t := fun ⟨q, hq, e⟩ => g.core_notMem i t ⟨q, hq, φ.injective e⟩
  cover y := by
    rcases g.cover (φ.symm y) with ⟨q, hq, e⟩ | ⟨i, t, e⟩
    · exact .inl ⟨q, hq, (congrArg φ e).trans (φ.apply_symm_apply y)⟩
    · exact .inr ⟨i, t, (congrArg φ e).trans (φ.apply_symm_apply y)⟩

end IsSurgeryGluing

end Canon.Link

end
