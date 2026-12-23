import Canon.Other.Proofs.Lemmas.Manifold.OpenPush
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology

/-!
# Surgery on a framed link keeps connectedness

Off finitely many cores a manifold is dense, and near a core every locally constant function of
the complement is constant. So surgery on a framed link neither joins nor separates components.

## Main results

* `Canon.IsFramedSurgeryGluing.preconnectedSpace_iff`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

section Tubes

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] {e : ι → Circle × ℂ → X}

/-- Finitely many cores of open tubes have dense complement. -/
theorem dense_compl_iUnion_coreCircle [Finite ι] (he : ∀ i, IsOpenEmbedding (e i)) :
    Dense (⋃ i, coreCircle (e i))ᶜ := by
  have := Fintype.ofFinite ι
  classical
  suffices ∀ s : Finset ι, Dense (⋂ i ∈ s, (coreCircle (e i))ᶜ) by
    simpa [compl_iUnion] using this Finset.univ
  intro s
  have hc : ∀ i, IsClosed (coreCircle (e i)) := fun i =>
    (isCompact_range ((he i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih => ?_
  rw [Finset.set_biInter_insert]
  refine Dense.inter_of_isOpen_left ?_ ih (hc i).isOpen_compl
  refine interior_eq_empty_iff_dense_compl.1 (eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨z, rfl⟩ := interior_subset hx
  have hO : IsOpen (e i ⁻¹' interior (coreCircle (e i))) :=
    isOpen_interior.preimage (he i).continuous
  have h0 : Dense ((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)) :=
    dense_univ.prod (dense_compl_singleton 0)
  obtain ⟨p, hp, -, hp0⟩ := h0.inter_open_nonempty _ hO ⟨(z, 0), hx⟩
  obtain ⟨w, hw⟩ := interior_subset hp
  exact hp0 (by simpa using congrArg Prod.snd ((he i).injective hw).symm)

/-- In a preconnected space with finitely many open tubes, a function that is locally constant
off the cores and constant near each core is constant off the cores. -/
theorem eq_of_constant_near_cores [Finite ι] [PreconnectedSpace X]
    (he : ∀ i, IsOpenEmbedding (e i)) {v : X → Bool}
    (hv : ∀ b, IsOpen ((⋃ i, coreCircle (e i))ᶜ ∩ v ⁻¹' {b}))
    (hc : ∀ i, ∃ b, ∀ p : Circle × ℂ, p.2 ≠ 0 → v (e i p) = b) {x y : X}
    (hx : x ∈ (⋃ i, coreCircle (e i))ᶜ) (hy : y ∈ (⋃ i, coreCircle (e i))ᶜ) : v x = v y := by
  set U := (⋃ i, coreCircle (e i))ᶜ
  let A : Bool → Set X := fun b => ⋃₀ {V | IsOpen V ∧ ∀ q ∈ V ∩ U, v q = b}
  have hA : ∀ b, IsOpen (A b) := fun b => isOpen_sUnion fun V hV => hV.1
  have hmem : ∀ q ∈ U, q ∈ A (v q) := fun q hq =>
    ⟨_, ⟨hv (v q), fun r hr => hr.1.2⟩, hq, rfl⟩
  have hcov : univ ⊆ A true ∪ A false := fun q _ => by
    by_cases hq : q ∈ U
    · cases h : v q
      · exact .inr (h ▸ hmem q hq)
      · exact .inl (h ▸ hmem q hq)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (not_not.1 hq)
      obtain ⟨b, hb⟩ := hc i
      have : e i (z, 0) ∈ A b := by
        refine ⟨range (e i), ⟨(he i).isOpen_range, ?_⟩, mem_range_self _⟩
        rintro _ ⟨⟨p, rfl⟩, hp⟩
        refine hb p fun h0 => hp (mem_iUnion.2 ⟨i, p.1, ?_⟩)
        simp [← h0]
      cases b
      · exact .inr this
      · exact .inl this
  have hdisj : ∀ q, q ∈ A true → q ∉ A false := fun q ⟨V, ⟨hV, hVb⟩, hqV⟩ ⟨W, ⟨hW, hWb⟩, hqW⟩ => by
    obtain ⟨r, hr, hrU⟩ := (dense_compl_iUnion_coreCircle he).inter_open_nonempty _
      (hV.inter hW) ⟨q, hqV, hqW⟩
    simpa [hVb r ⟨hr.1, hrU⟩] using hWb r ⟨hr.2, hrU⟩
  by_contra hne
  have key : ∀ q r, q ∈ U → r ∈ U → v q = true → v r = false → False := fun q r hq hr h h' => by
    obtain ⟨s, -, hs, hs'⟩ := isPreconnected_univ (A true) (A false) (hA _) (hA _) hcov
      ⟨q, trivial, h ▸ hmem q hq⟩ ⟨r, trivial, h' ▸ hmem r hr⟩
    exact hdisj s hs hs'
  cases hvx : v x <;> cases hvy : v y
  · exact hne (hvx.trans hvy.symm)
  · exact key y x hy hx hvy hvx
  · exact key x y hx hy hvx hvy
  · exact hne (hvx.trans hvy.symm)

/-- A continuous function to `Bool` is constant on a tube without its core. -/
theorem apply_tube_eq_of_ne_zero {Y : Type*} [TopologicalSpace Y] (f : Circle × ℂ → Y)
    (hf : Continuous f) {g : Y → Bool} (hg : Continuous g) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    g (f p) = g (f (1, 1)) :=
  isPathConnected_puncturedTube.isConnected.isPreconnected.constant (hg.comp hf).continuousOn
    ⟨trivial, hp⟩ ⟨trivial, by simp⟩

end Tubes

section Models

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H H' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ E H}
  {J' : ModelWithCorners ℝ F H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M} {o' : ManifoldOrientation J' N}
  {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- Surgery on a framed link in a preconnected manifold, with or without boundary, gives a
preconnected manifold. -/
theorem IsFramedSurgeryGluing.preconnectedSpace [T2Space M] [T2Space N] [PreconnectedSpace M]
    (h : IsFramedSurgeryGluing o o' τ σ ψ) : PreconnectedSpace N := by
  have := h.link.finite
  have hτ : ∀ i, IsOpenEmbedding (τ i) := fun i => (h.link.tube i).isOpenEmbedding
  have hσ := h.newTube_isOpenEmbedding
  set U := (⋃ i, coreCircle (τ i))ᶜ
  set W := (⋃ i, coreCircle (σ i))ᶜ
  have hUo : IsOpen U := (isCompact_iUnion fun i => isCompact_range
    ((hτ i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hex0 : ∀ p : Circle × ℂ, p.2 ≠ 0 → (exchangeCircles p).2 ≠ 0 := fun p hp => by
    simp [exchangeCircles, hp]
  refine ⟨isPreconnected_of_forall_constant fun g hg x _ y _ => ?_⟩
  rw [continuousOn_univ] at hg
  have hv : ∀ b, IsOpen (U ∩ (g ∘ ψ) ⁻¹' {b}) := fun b =>
    (hg.comp_continuousOn h.contMDiffOn.continuousOn).isOpen_inter_preimage
      hUo (isOpen_discrete _)
  have hc : ∀ i, ∃ b, ∀ p : Circle × ℂ, p.2 ≠ 0 → (g ∘ ψ) (τ i p) = b := fun i =>
    ⟨g (σ i (1, 1)), fun p hp => by
      rw [comp_apply, h.gluing i p.1 p.2 hp]
      exact apply_tube_eq_of_ne_zero _ (hσ i).continuous hg (hex0 p hp)⟩
  have hkey : ∀ x ∈ W, ∀ y ∈ W, g x = g y := by
    rw [show W = ψ '' U from h.image_compl.symm]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact eq_of_constant_near_cores hτ hv hc hp hq
  obtain ⟨w, hw⟩ := (dense_compl_iUnion_coreCircle hσ).nonempty_iff.2 ⟨x⟩
  have heq : ∀ q, g q = g w := congrFun <| hg.ext_on
    (dense_compl_iUnion_coreCircle hσ) continuous_const fun q hq => hkey q hq w hw
  rw [heq x, heq y]

/-- Surgery on a framed link in a connected manifold gives a connected manifold. -/
theorem IsFramedSurgeryGluing.connectedSpace [T2Space M] [T2Space N] [ConnectedSpace M]
    (h : IsFramedSurgeryGluing o o' τ σ ψ) : ConnectedSpace N := by
  have := h.link.finite
  have := h.preconnectedSpace
  obtain ⟨x, hx⟩ := (dense_compl_iUnion_coreCircle
    fun i => (h.link.tube i).isOpenEmbedding).nonempty
  exact ⟨⟨ψ x⟩⟩

end Models

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- Surgery on a framed link in a manifold gives a preconnected manifold exactly when that
manifold is one. -/
theorem IsFramedSurgeryGluing.preconnectedSpace_iff [T2Space M] [T2Space N]
    (h : IsFramedSurgeryGluing o o' τ σ ψ) : PreconnectedSpace M ↔ PreconnectedSpace N := by
  have := h.link.finite
  have hτ : ∀ i, IsOpenEmbedding (τ i) := fun i => (h.link.tube i).isOpenEmbedding
  have hσ := h.newTube_isOpenEmbedding
  set U := (⋃ i, coreCircle (τ i))ᶜ
  set W := (⋃ i, coreCircle (σ i))ᶜ
  have hψ : IsOpenEmbedding (U.domRestrict ψ) := h.isOpenPush.isOpenEmbedding
  have hU : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → τ i p ∈ U := by
    intro i p hp hm
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i j with rfl | hij
    · exact hp (congrArg Prod.snd ((hτ i).injective hz)).symm
    · exact Set.disjoint_left.1 (h.link.disjoint hij) (mem_range_self p) ⟨(z, 0), hz⟩
  have hex : ∀ p : Circle × ℂ, p.2 ≠ 0 → exchangeCircles (exchangeCircles p) = p := by
    rintro ⟨z, x⟩ hx
    simp [exchangeCircles, Complex.arg_real_mul _ (norm_pos_iff.2 hx), Circle.exp_arg,
      Circle.coe_exp, Circle.norm_coe, Complex.norm_mul_exp_arg_mul_I]
  have hex0 : ∀ p : Circle × ℂ, p.2 ≠ 0 → (exchangeCircles p).2 ≠ 0 := fun p hp => by
    simp [exchangeCircles, hp]
  constructor <;> intro hpre
  · exact h.preconnectedSpace
  · refine ⟨isPreconnected_of_forall_constant fun g hg x _ y _ => ?_⟩
    rw [continuousOn_univ] at hg
    have : Nonempty M := ⟨x⟩
    let v : N → Bool := fun q => g (invFunOn ψ U q)
    have hvψ : ∀ p ∈ U, v (ψ p) = g p := fun p hp => congrArg g (h.injOn.leftInvOn_invFunOn hp)
    have hv : ∀ b, IsOpen (W ∩ v ⁻¹' {b}) := fun b => by
      have e : W ∩ v ⁻¹' {b} = U.domRestrict ψ '' (Subtype.val ⁻¹' (g ⁻¹' {b})) := by
        ext q
        constructor
        · rintro ⟨hq, hb⟩
          obtain ⟨p, hp, rfl⟩ := (Set.ext_iff.1 h.image_compl q).2 hq
          exact ⟨⟨p, hp⟩, by simpa [hvψ p hp] using hb, rfl⟩
        · rintro ⟨⟨p, hp⟩, hb, rfl⟩
          exact ⟨(Set.ext_iff.1 h.image_compl _).1 (mem_image_of_mem ψ hp), by
            simpa [Set.domRestrict_apply, hvψ p hp] using hb⟩
      rw [e]
      exact hψ.isOpenMap _ (((isOpen_discrete _).preimage hg).preimage continuous_subtype_val)
    have hc : ∀ i, ∃ b, ∀ p : Circle × ℂ, p.2 ≠ 0 → v (σ i p) = b := fun i =>
      ⟨g (τ i (1, 1)), fun p hp => by
        have := h.gluing i (exchangeCircles p).1 _ (hex0 p hp)
        rw [Prod.mk.eta, hex p hp] at this
        rw [← this, hvψ _ (hU i _ (hex0 p hp))]
        exact apply_tube_eq_of_ne_zero _ (hτ i).continuous hg (hex0 p hp)⟩
    have hkey : ∀ p ∈ U, ∀ q ∈ U, g p = g q := fun p hp q hq => by
      rw [← hvψ p hp, ← hvψ q hq]
      exact eq_of_constant_near_cores hσ hv hc
        ((Set.ext_iff.1 h.image_compl _).1 (mem_image_of_mem ψ hp))
        ((Set.ext_iff.1 h.image_compl _).1 (mem_image_of_mem ψ hq))
    obtain ⟨w, hw⟩ := (dense_compl_iUnion_coreCircle hτ).nonempty_iff.2 ⟨x⟩
    have heq : ∀ q, g q = g w := congrFun <| hg.ext_on
      (dense_compl_iUnion_coreCircle hτ) continuous_const fun q hq => hkey q hq w hw
    rw [heq x, heq y]

end Canon
