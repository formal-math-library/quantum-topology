import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation

/-!
# Surgery on a framed link in two steps

Surgery on a framed link may be done first on a sublink: the rest of the link is carried into the
first result by the gluing, and surgery on it there gives the result of surgery on the whole.
-/

noncomputable section

open Topology Module Set Filter
open scoped Manifold ContDiff

namespace Canon

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {o : ManifoldOrientation (𝓡 3) M}
  {o₁ : ManifoldOrientation (𝓡 3) N} {o₂ : ManifoldOrientation (𝓡 3) N'}
  {ι κ μ : Type*}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem coreCircle_subset_range (τ : Circle × ℂ → M) : coreCircle τ ⊆ range τ := by
  rintro _ ⟨z, rfl⟩
  exact mem_range_self _

/-- The exchange of the two circles is an involution off the core. -/
theorem exchangeCircles_exchangeCircles {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    exchangeCircles (exchangeCircles p) = p := by
  obtain ⟨z, x⟩ := p
  simp [exchangeCircles, Complex.arg_real_mul _ (norm_pos_iff.2 hp), Circle.exp_arg,
    Circle.coe_exp, Circle.norm_coe, Complex.norm_mul_exp_arg_mul_I]

theorem exchangeCircles_snd_ne_zero {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    (exchangeCircles p).2 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)) (Circle.coe_ne_zero _)

/-- An oriented tube inside an open set is carried to an oriented tube by a map which is
injective on the set and an orientation-preserving local diffeomorphism there. -/
theorem IsOrientedTube.comp_of_subset {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold J ∞ Y] {o : ManifoldOrientation I X} {o₁ : ManifoldOrientation J Y}
    {K : Set X} {τ : Circle × ℂ → X}
    (hτ : IsOrientedTube o K τ) {U : Set X} {ψ : X → Y} (hU : range τ ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt I J ∞ ψ p)
    (ho : ∀ p ∈ U, PreservesOrientationAt o o₁ ψ p) :
    IsOrientedTube o₁ (coreCircle (ψ ∘ τ)) (ψ ∘ τ) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (ψ ∘ τ) := fun p =>
    (hτ.isLocalDiffeomorph p).comp _ _ (hψ _ (hU (mem_range_self p)))
  refine ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous (fun p q h =>
    hτ.isOpenEmbedding.injective (hinj (hU (mem_range_self p)) (hU (mem_range_self q)) h))
    hl.isOpenMap, hl, rfl, fun v => ⟨finrank_euclideanSpace_fin, ?_⟩⟩
  have hd : MDifferentiableAt (𝓡 3) I (τ ∘ solidTorusCoord) v := by
    have e : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
    rw [e]
    exact (((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))).comp _
      ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
        |>.differentiableAt.mdifferentiableAt)
  exact isPositiveFrame_differential_single (f := (ψ ∘ τ) ∘ solidTorusCoord)
    ((ho _ (hU (mem_range_self (solidTorusCoord v)))).comp (f := τ ∘ solidTorusCoord)
      (hτ.preservesOrientationAt_coord v)
      ((hψ _ (hU (mem_range_self (solidTorusCoord v)))).mdifferentiableAt (by simp)) hd)

namespace IsFramedSurgeryGluing

section

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {X Y : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {oX : ManifoldOrientation I X} {oY : ManifoldOrientation J Y} {τ : ι → Circle × ℂ → X}
  {σ : ι → Circle × ℂ → Y} {ψ : X → Y}

theorem notMem_core (h : IsFramedSurgeryGluing oX oY τ σ ψ) (i j : ι) {q : Circle × ℂ}
    (hq : q.2 ≠ 0) : τ i q ∉ coreCircle (τ j) := by
  by_cases hij : i = j
  · exact hij ▸ (h.link.tube i).notMem hq
  · exact fun hm =>
      disjoint_left.1 (h.link.disjoint hij) (mem_range_self q) (coreCircle_subset_range _ hm)

/-- A point of a new solid torus off its core is the image of a point of the old one. -/
theorem newTube_eq (h : IsFramedSurgeryGluing oX oY τ σ ψ) (i : ι) {q : Circle × ℂ}
    (hq : q.2 ≠ 0) : σ i q = ψ (τ i (exchangeCircles q)) := by
  rw [h.gluing i (exchangeCircles q).1 _ (exchangeCircles_snd_ne_zero hq), Prod.mk.eta,
    exchangeCircles_exchangeCircles hq]

end

variable {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

theorem map_notMem_core (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {p : M}
    (hp : p ∈ (⋃ i, coreCircle (τ i))ᶜ) (i : ι) : ψ p ∉ coreCircle (σ i) := fun hm =>
  h.image_compl.subset (mem_image_of_mem ψ hp) (mem_iUnion.2 ⟨i, hm⟩)

theorem newTube_eq_core (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {i j : ι} {z w : Circle}
    (e : σ i (z, 0) = σ j (w, 0)) : i = j ∧ z = w := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, congrArg Prod.fst ((h.newTube_isOpenEmbedding i).injective e)⟩
  · exact absurd ⟨w, e.symm⟩ (disjoint_left.1 (h.newTube_disjoint hij) ⟨z, rfl⟩)

/-- A gluing map preserves orientations off the link. -/
theorem preservesOrientationAt (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {p : M}
    (hp : p ∈ (⋃ i, coreCircle (τ i))ᶜ) : PreservesOrientationAt o o₁ ψ p :=
  h.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)

variable [T2Space M]

theorem isOpen_compl_core (h : IsFramedSurgeryGluing o o₁ τ σ ψ) :
    IsOpen (⋃ i, coreCircle (τ i))ᶜ :=
  have := h.link.finite
  (isCompact_iUnion fun i => isCompact_range ((h.link.tube i).isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- A gluing map is a local diffeomorphism off the link. -/
theorem isLocalDiffeomorphAt (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {p : M}
    (hp : p ∈ (⋃ i, coreCircle (τ i))ᶜ) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p :=
  have : Nonempty M := ⟨p⟩
  isLocalDiffeomorphAt_of_injOn h.isOpen_compl_core h.contMDiffOn h.injOn
    (fun _ hy => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (h.preservesOrientationAt hy)) hp

omit [T2Space M]

/-- Surgery is unchanged by renumbering the components. -/
theorem reindex (h : IsFramedSurgeryGluing o o₁ τ σ ψ) (e : κ ≃ ι) :
    IsFramedSurgeryGluing o o₁ (τ ∘ e) (σ ∘ e) ψ where
  link := ⟨fun i => h.link.tube (e i), fun _ _ hij => h.link.disjoint (e.injective.ne hij),
    have := h.link.finite; Finite.of_equiv ι e.symm⟩
  newTube_isOpenEmbedding i := h.newTube_isOpenEmbedding (e i)
  newTube_isLocalDiffeomorph i := h.newTube_isLocalDiffeomorph (e i)
  newTube_disjoint _ _ hij := h.newTube_disjoint (e.injective.ne hij)
  contMDiffOn := by simpa [e.surjective.iUnion_comp fun i => coreCircle (τ i)] using h.contMDiffOn
  injOn := by simpa [e.surjective.iUnion_comp fun i => coreCircle (τ i)] using h.injOn
  image_compl := by
    simpa [e.surjective.iUnion_comp fun i => coreCircle (τ i),
      e.surjective.iUnion_comp fun i => coreCircle (σ i)] using h.image_compl
  orientation p hp := h.orientation p (e.surjective.forall.2 hp)
  gluing i := h.gluing (e i)

end IsFramedSurgeryGluing

theorem IsFramedSurgery.reindex {τ : ι → Circle × ℂ → M} (h : IsFramedSurgery o o₁ τ)
    (e : κ ≃ ι) : IsFramedSurgery o o₁ (τ ∘ e) :=
  have ⟨σ, ψ, h⟩ := h
  ⟨σ ∘ e, ψ, h.reindex e⟩

namespace IsFramedSurgeryGluing

variable [T2Space M] {τ : κ → Circle × ℂ → M} {τ' : μ → Circle × ℂ → M}
  {σ : κ → Circle × ℂ → N} {ψ : M → N} {σ₂ : κ ⊕ μ → Circle × ℂ → N'} {ψ₂ : M → N'}

omit [T2Space M] in
/-- The other components miss the cores of the components of a sublink. -/
theorem range_subset_compl (h₂ : IsFramedSurgeryGluing o o₂ (Sum.elim τ τ') σ₂ ψ₂) (b : μ) :
    range (τ' b) ⊆ (⋃ a, coreCircle (τ a))ᶜ := by
  intro p hp hm
  obtain ⟨a, ha⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (h₂.link.disjoint (i := .inr b) (j := .inl a) Sum.inr_ne_inl) hp
    (coreCircle_subset_range _ ha)

/-- The components left by surgery on a sublink are the tubes of a framed link in its result. -/
theorem isFramedLinkTubes_image (h₁ : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (h₂ : IsFramedSurgeryGluing o o₂ (Sum.elim τ τ') σ₂ ψ₂) :
    IsFramedLinkTubes o₁ fun b => ψ ∘ τ' b where
  tube b := (h₂.link.tube (.inr b)).comp_of_subset (range_subset_compl h₂ b) h₁.injOn
    (fun _ hp => h₁.isLocalDiffeomorphAt hp) fun _ hp => h₁.preservesOrientationAt hp
  disjoint b c hbc := by
    simp only [range_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    rw [h₁.injOn (range_subset_compl h₂ c hq) (range_subset_compl h₂ b hp) e] at hq
    exact disjoint_left.1 (h₂.link.disjoint (i := .inr b) (j := .inr c)
      (Sum.inr_injective.ne hbc)) hp hq
  finite :=
    have := h₂.link.finite
    Finite.of_injective Sum.inr (Sum.inr_injective (α := κ))

/-- If surgery on a framed link and on a sublink give `N'` and `N`, then some map of `N` to `N'`
turns the gluing map of the sublink into that of the link and is a gluing of surgery on the rest. -/
theorem exists_sublink_map (h₁ : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (h₂ : IsFramedSurgeryGluing o o₂ (Sum.elim τ τ') σ₂ ψ₂) :
    ∃ φ : N → N', IsFramedSurgeryGluing o₁ o₂ (fun b => ψ ∘ τ' b) (σ₂ ∘ Sum.inr) φ ∧
      ∀ p ∈ (⋃ c, coreCircle (Sum.elim τ τ' c))ᶜ, φ (ψ p) = ψ₂ p := by
  set U : Set M := (⋃ a, coreCircle (τ a))ᶜ
  set V : Set M := (⋃ c, coreCircle (Sum.elim τ τ' c))ᶜ
  set W : Set N := (⋃ b, coreCircle (ψ ∘ τ' b))ᶜ
  have hVU : V ⊆ U := compl_subset_compl.2 (iUnion_subset fun a =>
    subset_iUnion_of_subset (Sum.inl a) subset_rfl)
  have hVW : ∀ p ∈ V, ψ p ∈ W := fun p hp hm => by
    obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
    exact hp (mem_iUnion.2 ⟨.inr b, z,
      h₁.injOn (range_subset_compl h₂ b (mem_range_self _)) (hVU hp) hz⟩)
  have hσW : ∀ a q, σ a q ∈ W := fun a q hm => by
    obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
    by_cases hq : q.2 = 0
    · refine h₁.map_notMem_core (range_subset_compl h₂ b (mem_range_self (z, 0))) a ⟨q.1, ?_⟩
      show σ a (q.1, 0) = ψ _
      rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq.symm]
      exact hz.symm
    · rw [h₁.newTube_eq a hq] at hz
      have e := h₁.injOn (range_subset_compl h₂ b (mem_range_self _))
        (fun hm => by
          obtain ⟨a', ha'⟩ := mem_iUnion.1 hm
          exact h₁.notMem_core a a' (exchangeCircles_snd_ne_zero hq) ha') hz
      exact h₂.notMem_core (.inl a) (.inr b) (exchangeCircles_snd_ne_zero hq) ⟨z, e⟩
  have hcases : ∀ y ∈ W, (∃ p ∈ V, ψ p = y) ∨ ∃ a z, σ a (z, 0) = y := fun y hy => by
    by_cases hc : y ∈ ⋃ a, coreCircle (σ a)
    · obtain ⟨a, z, hz⟩ := mem_iUnion.1 hc
      exact .inr ⟨a, z, hz⟩
    · obtain ⟨p, hp, rfl⟩ := h₁.image_compl.superset hc
      refine .inl ⟨p, fun hm => ?_, rfl⟩
      obtain ⟨a | b, hc⟩ := mem_iUnion.1 hm
      · exact hp (mem_iUnion.2 ⟨a, hc⟩)
      · obtain ⟨z, rfl⟩ := hc
        exact hy (mem_iUnion.2 ⟨b, z, rfl⟩)
  have hφ : ∀ y : N, ∃ y' : N', (∀ p ∈ V, ψ p = y → y' = ψ₂ p) ∧
      ∀ a z, σ a (z, 0) = y → y' = σ₂ (.inl a) (z, 0) := fun y => by
    have : Nonempty N' := by
      obtain hι | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (κ ⊕ μ)
      · have hy : y ∈ (⋃ a, coreCircle (σ a))ᶜ := fun hm => by
          obtain ⟨a, -⟩ := mem_iUnion.1 hm; exact hι.elim (.inl a)
        obtain ⟨p, -⟩ := h₁.image_compl.ge hy
        exact ⟨ψ₂ p⟩
      · exact ⟨σ₂ c (1, 0)⟩
    by_cases hc : ∃ a z, σ a (z, 0) = y
    · obtain ⟨a, z, rfl⟩ := hc
      refine ⟨σ₂ (.inl a) (z, 0), fun p hp e =>
        (h₁.map_notMem_core (hVU hp) a ⟨z, e.symm⟩).elim, fun a' z' e => ?_⟩
      obtain ⟨rfl, rfl⟩ := h₁.newTube_eq_core e
      rfl
    · by_cases hp : ∃ p ∈ V, ψ p = y
      · obtain ⟨p, hp, rfl⟩ := hp
        exact ⟨ψ₂ p, fun q hq e => by rw [h₁.injOn (hVU hq) (hVU hp) e],
          fun a z e => (hc ⟨a, z, e⟩).elim⟩
      · exact ⟨Classical.arbitrary N', fun p hp' e => (hp ⟨p, hp', e⟩).elim,
          fun a z e => (hc ⟨a, z, e⟩).elim⟩
  choose φ hφψ hφcore using hφ
  have hψ : ∀ p ∈ V, φ (ψ p) = ψ₂ p := fun p hp => hφψ _ p hp rfl
  have hV : ∀ a {q : Circle × ℂ}, q.2 ≠ 0 → τ a (exchangeCircles q) ∈ V := fun a q hq hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact h₂.notMem_core (.inl a) c (exchangeCircles_snd_ne_zero hq) hc
  have hσ : ∀ a q, φ (σ a q) = σ₂ (.inl a) q := fun a q => by
    by_cases hq : q.2 = 0
    · obtain ⟨z, x⟩ := q
      obtain rfl : x = 0 := hq
      exact hφcore _ a z rfl
    · rw [h₁.newTube_eq a hq, hψ _ (hV a hq), h₂.newTube_eq (.inl a) hq, Sum.elim_inl]
  have hdiff : ∀ y ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ y := fun y hy => by
    rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩
    · refine (h₁.isLocalDiffeomorphAt (hVU hp)).of_comp_right
        ((h₂.isLocalDiffeomorphAt hp).congr_of_eventuallyEq ?_)
      filter_upwards [h₂.isOpen_compl_core.mem_nhds hp] with q hq using hψ q hq
    · refine (h₁.newTube_isLocalDiffeomorph a (z, 0)).of_comp_right ?_
      rw [show φ ∘ σ a = σ₂ (.inl a) from funext (hσ a)]
      exact h₂.newTube_isLocalDiffeomorph (.inl a) (z, 0)
  have hpres : ∀ p ∈ V, PreservesOrientationAt o₁ o₂ φ (ψ p) := fun p hp =>
    (h₁.preservesOrientationAt (hVU hp)).of_comp_right
      ((h₂.preservesOrientationAt hp).congr (by
        filter_upwards [h₂.isOpen_compl_core.mem_nhds hp] with q hq using hψ q hq))
      ((hdiff _ (hVW p hp)).mdifferentiableAt (by simp))
      ((h₁.isLocalDiffeomorphAt (hVU hp)).mdifferentiableAt (by simp))
  refine ⟨φ,
    { link := isFramedLinkTubes_image h₁ h₂
      newTube_isOpenEmbedding := fun b => h₂.newTube_isOpenEmbedding (.inr b)
      newTube_isLocalDiffeomorph := fun b => h₂.newTube_isLocalDiffeomorph (.inr b)
      newTube_disjoint := fun b c hbc => h₂.newTube_disjoint (Sum.inr_injective.ne hbc)
      contMDiffOn := fun y hy => (hdiff y hy).contMDiffAt.contMDiffWithinAt
      injOn := ?_
      image_compl := ?_
      orientation := ?_
      gluing := ?_ }, hψ⟩
  · intro y hy y' hy' e
    rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩ <;>
      rcases hcases y' hy' with ⟨p', hp', rfl⟩ | ⟨a', z', rfl⟩
    · rw [hψ p hp, hψ p' hp'] at e
      rw [h₂.injOn hp hp' e]
    · rw [hψ p hp, hσ] at e
      exact (h₂.map_notMem_core hp (.inl a') ⟨z', e.symm⟩).elim
    · rw [hψ p' hp', hσ] at e
      exact (h₂.map_notMem_core hp' (.inl a) ⟨z, e⟩).elim
    · rw [hσ, hσ] at e
      obtain ⟨h, rfl⟩ := h₂.newTube_eq_core e
      rw [Sum.inl_injective h]
  · ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ hm
      obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
      rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z', rfl⟩
      · rw [hψ p hp] at hz
        exact h₂.map_notMem_core hp (.inr b) ⟨z, hz⟩
      · rw [hσ] at hz
        exact Sum.inr_ne_inl (h₂.newTube_eq_core hz).1
    · intro hw
      by_cases hc : w ∈ ⋃ a, coreCircle (σ₂ (.inl a))
      · obtain ⟨a, z, rfl⟩ := mem_iUnion.1 hc
        exact ⟨σ a (z, 0), hσW a _, hσ a _⟩
      · have hw' : w ∈ (⋃ c, coreCircle (σ₂ c))ᶜ := fun hm => by
          obtain ⟨a | b, hc'⟩ := mem_iUnion.1 hm
          · exact hc (mem_iUnion.2 ⟨a, hc'⟩)
          · exact hw (mem_iUnion.2 ⟨b, hc'⟩)
        obtain ⟨p, hp, rfl⟩ := h₂.image_compl.ge hw'
        exact ⟨ψ p, hVW p hp, hψ p hp⟩
  · intro y hy
    have hy' : y ∈ W := fun hm => by obtain ⟨b, hb⟩ := mem_iUnion.1 hm; exact hy b hb
    show PreservesOrientationAt o₁ o₂ φ y
    rcases hcases y hy' with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩
    · exact hpres p hp
    · refine PreservesOrientationAt.of_frequently ((hdiff _ hy').contMDiffAt.of_le (by simp))
        (bijective_differential (hdiff _ hy') (by simp)) ?_
      have hcl : (z, (0 : ℂ)) ∈ closure {q : Circle × ℂ | q.2 ≠ 0} :=
        (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd _
      refine (h₁.newTube_isOpenEmbedding a).continuous.continuousAt.tendsto.frequently ?_
      refine (mem_closure_iff_frequently.1 hcl).mono fun q hq => ?_
      rw [h₁.newTube_eq a hq]
      exact hpres _ (hV a hq)
  · intro b z x hx
    rw [Function.comp_apply, Function.comp_apply, hψ _ fun hm => ?_]
    · exact h₂.gluing (.inr b) z x hx
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact h₂.notMem_core (.inr b) c hx hc

/-- If surgery on a framed link and on a sublink give `N'` and `N`, then `N'` is the result of
surgery in `N` on the rest of the link, carried there by the gluing map of the sublink. -/
theorem sublink (h₁ : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (h₂ : IsFramedSurgeryGluing o o₂ (Sum.elim τ τ') σ₂ ψ₂) :
    ∃ φ : N → N', IsFramedSurgeryGluing o₁ o₂ (fun b => ψ ∘ τ' b) (σ₂ ∘ Sum.inr) φ :=
  (exists_sublink_map h₁ h₂).imp fun _ h => h.1

end IsFramedSurgeryGluing

end Canon
