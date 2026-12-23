import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# A surgery in space carried into a disc of a manifold

A surgery which gives the manifold back by a map with compact support in an open set of interior
points is carried by an embedding of that set, as an oriented disc in space, to such a surgery
in a manifold with any model, so also in one with boundary.

## Main results

* `Canon.exists_gluing_of_injOn`
* `Canon.IsOrientedDisc.exists_gluing`
-/

noncomputable section

open Set Topology Function Filter
open scoped Manifold ContDiff

namespace Canon

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {κ : Type*} {τ σ : κ → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {B : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → M}

namespace IsFramedSurgeryGluing

variable {H₀ : Type*} [TopologicalSpace H₀]
  {J₀ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H₀} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H₀ X] [IsManifold J₀ ∞ X] {o₀ : ManifoldOrientation J₀ X}
  {τ σ : κ → Circle × ℂ → X} {φ : X → X} {B : Set X}

/-- The support of a gluing map of a manifold to itself is invariant off the cores. -/
theorem mem_support (h : IsFramedSurgeryGluing o₀ o₀ τ σ φ)
    (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) {p : X} (hp : p ∈ B)
    (hcore : ∀ k, p ∉ coreCircle (τ k)) : φ p ∈ B := by
  by_contra hn
  have hU : ∀ {q}, (∀ k, q ∉ coreCircle (τ k)) → q ∈ (⋃ k, coreCircle (τ k))ᶜ := fun hq hm => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm; exact hq k hk
  have e : φ p = p := h.injOn (hU fun k hk => hn (hτ k (coreCircle_subset_range _ hk))) (hU hcore)
    (hfix _ hn)
  exact hn (e.symm ▸ hp)

end IsFramedSurgeryGluing

open Classical in
/-- An embedding of an open set of interior points carries a surgery which gives the manifold
back, by a map which is the identity off a compact part of the set, to such a surgery in the
manifold embedded into. -/
theorem exists_gluing_of_injOn {H₀ : Type*} [TopologicalSpace H₀]
    {J₀ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H₀} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H₀ X] [IsManifold J₀ ∞ X] [T2Space X] {o₀ : ManifoldOrientation J₀ X}
    {τ σ : κ → Circle × ℂ → X} {φ : X → X} {B U : Set X} {g : X → M} (hU : IsOpen U)
    (hUi : ∀ p ∈ U, J₀.IsInteriorPoint p) (hBU : B ⊆ U) (hinj : InjOn g U)
    (hld : ∀ p ∈ U, IsLocalDiffeomorphAt J₀ J ∞ g p)
    (ho : ∀ p ∈ U, PreservesOrientationAt o₀ o g p) (h : IsFramedSurgeryGluing o₀ o₀ τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ ψ : M → M, IsFramedSurgeryGluing o o (fun k => g ∘ τ k) (fun k => g ∘ σ k) ψ ∧
      (∀ p ∈ U, ψ (g p) = g (φ p)) ∧ ∀ x ∉ g '' B, ψ x = x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty κ := ⟨fun k => hX.false (τ k (1, 0))⟩
    refine ⟨id, ⟨⟨isEmptyElim, fun k => isEmptyElim k, inferInstance⟩, isEmptyElim, isEmptyElim,
      fun k => isEmptyElim k, contMDiffOn_id, injOn_id _, by simp,
      fun p _ => isOrientationPreserving_id o p, isEmptyElim, fun _ _ _ => map_id.ge⟩,
      fun p _ => isEmptyElim p, fun _ _ => rfl⟩
  let ψ : M → M := fun x => if x ∈ g '' B then g (φ (invFunOn g U x)) else x
  have hψg : ∀ p ∈ U, ψ (g p) = g (φ p) := fun p hp => by
    by_cases hpB : p ∈ B
    · simp only [ψ, mem_image_of_mem g hpB, if_true, hinj.leftInvOn_invFunOn hp]
    · simp only [ψ, show ¬g p ∈ g '' B from fun ⟨q, hq, e⟩ => hpB (hinj (hBU hq) hp e ▸ hq),
        if_false, hfix p hpB]
  have hψout : ∀ x ∉ g '' B, ψ x = x := fun x hx => if_neg hx
  have hτU : ∀ k, range (τ k) ⊆ U := fun k => (hτ k).trans hBU
  have hσ : ∀ k, coreCircle (σ k) ⊆ B := fun k y hy => by
    by_contra hn
    have hy' : y ∈ (⋃ k, coreCircle (τ k))ᶜ := fun hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm; exact hn (hτ j (coreCircle_subset_range _ hj))
    exact (h.image_compl.subset (mem_image_of_mem φ hy')) (mem_iUnion.2 ⟨k, (hfix y hn).symm ▸ hy⟩)
  have hcτ : ∀ k, coreCircle (g ∘ τ k) = g '' coreCircle (τ k) := fun k =>
    range_comp g fun z : Circle => τ k (z, 0)
  have hcσ : ∀ k, coreCircle (g ∘ σ k) = g '' coreCircle (σ k) := fun k =>
    range_comp g fun z : Circle => σ k (z, 0)
  have hσU : ∀ k, range (σ k) ⊆ U := fun k => range_subset_iff.2 fun q => by
    by_cases hq : q.2 = 0
    · exact hBU (hσ k ⟨q.1, congrArg (σ k) (Prod.ext rfl hq.symm)⟩)
    · rw [h.newTube_eq k hq]
      exact hBU (IsFramedSurgeryGluing.mem_support h hτ hfix (hτ k (mem_range_self _))
        fun j => h.notMem_core k j (exchangeCircles_snd_ne_zero hq))
  have hmaps : ∀ p ∈ U, p ∈ (⋃ k, coreCircle (τ k))ᶜ → φ p ∈ U := fun p hp hc => by
    by_cases hpB : p ∈ B
    · exact hBU (IsFramedSurgeryGluing.mem_support h hτ hfix hpB fun k hk =>
        hc (mem_iUnion.2 ⟨k, hk⟩))
    · rwa [hfix p hpB]
  have hcopen : IsOpen (⋃ k, coreCircle (τ k))ᶜ :=
    have := h.link.finite
    (isCompact_iUnion fun k => isCompact_range ((h.link.tube k).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hUc : ∀ p ∈ U, g p ∈ (⋃ k, coreCircle (g ∘ τ k))ᶜ ↔ p ∈ (⋃ k, coreCircle (τ k))ᶜ :=
    fun p hp => by
      simp [hcτ, hinj.mem_image_iff ((coreCircle_subset_range _).trans (hτU _)) hp]
  have hφ : ∀ p ∈ U, p ∈ (⋃ k, coreCircle (τ k))ᶜ → IsLocalDiffeomorphAt J₀ J₀ ∞ φ p :=
    fun p hp hc => isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (hUi p hp)
      (hUi _ (hmaps p hp hc)) (hcopen.mem_nhds hc) h.contMDiffOn
      (PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 3))
        (h.orientation p fun k hk => hc (mem_iUnion.2 ⟨k, hk⟩)))
  have hclosed : IsClosed (g '' B) :=
    (hB.image_of_continuousOn fun p hp =>
      (hld p (hBU hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hloc : ∀ x ∈ (⋃ k, coreCircle (g ∘ τ k))ᶜ, IsLocalDiffeomorphAt J J ∞ ψ x ∧
      PreservesOrientationAt o o ψ x := fun x hx => by
    by_cases hx' : x ∈ g '' U
    · obtain ⟨p, hpU, rfl⟩ := hx'
      have hp := (hUc p hpU).1 hx
      have he : ψ ∘ g =ᶠ[𝓝 p] g ∘ φ := by
        filter_upwards [hU.mem_nhds hpU] with q hq using hψg q hq
      have hl := hld _ (hmaps p hpU hp)
      have h1 : IsLocalDiffeomorphAt J J ∞ ψ (g p) := by
        refine (hld p hpU).of_comp_right ?_
        exact ((hφ p hpU hp).comp _ _ hl).congr_of_eventuallyEq he
      refine ⟨h1, (ho p hpU).of_comp_right ?_
        (h1.mdifferentiableAt (by simp)) ((hld p hpU).mdifferentiableAt (by simp))⟩
      exact ((ho _ (hmaps p hpU hp)).comp
        (h.orientation p fun k hk => hp (mem_iUnion.2 ⟨k, hk⟩))
        (hl.mdifferentiableAt (by simp))
        ((hφ p hpU hp).mdifferentiableAt (by simp))).congr he
    · have he : ψ =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds fun hm => hx' (image_mono hBU hm)]
          with y hy using hψout y hy
      exact ⟨((Diffeomorph.refl J M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq he,
        (preservesOrientationAt_id x).congr he⟩
  refine ⟨ψ,
    { link :=
        { tube := fun k => (h.link.tube k).comp_of_range_subset (hτU k) hinj hld
            ho
          disjoint := fun i j hij => by
            simp only [range_comp]
            exact (h.link.disjoint hij).image hinj (hτU i) (hτU j)
          finite := h.link.finite }
      newTube_isOpenEmbedding := fun k => IsLocalHomeomorph.isOpenEmbedding_of_injective
        (IsLocalDiffeomorph.isLocalHomeomorph (J := J) (n := ∞) fun q =>
          (h.newTube_isLocalDiffeomorph k q).comp _ _ (hld _ (hσU k (mem_range_self q))))
        fun p q e => (h.newTube_isOpenEmbedding k).injective
          (hinj (hσU k (mem_range_self p)) (hσU k (mem_range_self q)) e)
      newTube_isLocalDiffeomorph := fun k q =>
        (h.newTube_isLocalDiffeomorph k q).comp _ _ (hld _ (hσU k (mem_range_self q)))
      newTube_disjoint := fun i j hij => by
        simp only [hcσ]
        exact (h.newTube_disjoint hij).image hinj ((hσ i).trans hBU) ((hσ j).trans hBU)
      contMDiffOn := fun x hx => (hloc x hx).1.contMDiffAt.contMDiffWithinAt
      injOn := ?_
      image_compl := ?_
      orientation := fun x hx => (hloc x fun hm => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hm; exact hx k hk).2
      gluing := fun k z x hx => by
        simp [hψg _ (hτU k (mem_range_self _)), h.gluing k z x hx]
      nhds_le_map := fun p hp _ => by
        obtain ⟨Φ, hm, hΦ⟩ := (hloc p fun hm => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 hm; exact hp k hk).1
        rw [hΦ hm]
        refine (Φ.toOpenPartialHomeomorph.map_nhds_eq hm).ge.trans (Filter.map_congr ?_).le
        filter_upwards [Φ.open_source.mem_nhds hm] with y hy using (hΦ hy).symm },
    hψg, hψout⟩
  · intro x hx y hy e
    have hout : ∀ z, z ∉ g '' U → ψ z = z := fun z hz => hψout z fun hm => hz (image_mono hBU hm)
    by_cases hx' : x ∈ g '' U <;> by_cases hy' : y ∈ g '' U
    · obtain ⟨p, hp, rfl⟩ := hx'
      obtain ⟨q, hq, rfl⟩ := hy'
      rw [hψg p hp, hψg q hq] at e
      have hp' := (hUc p hp).1 hx
      have hq' := (hUc q hq).1 hy
      rw [h.injOn hp' hq' (hinj (hmaps p hp hp') (hmaps q hq hq') e)]
    · obtain ⟨p, hp, rfl⟩ := hx'
      rw [hψg p hp, hout y hy'] at e
      exact absurd ⟨_, hmaps p hp ((hUc p hp).1 hx), e⟩ hy'
    · obtain ⟨q, hq, rfl⟩ := hy'
      rw [hψg q hq, hout x hx'] at e
      exact absurd ⟨_, hmaps q hq ((hUc q hq).1 hy), e.symm⟩ hx'
    · rwa [hout x hx', hout y hy'] at e
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ hm
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      rw [hcσ] at hk
      obtain ⟨r, hr, e⟩ := hk
      by_cases hx' : x ∈ g '' U
      · obtain ⟨p, hp, rfl⟩ := hx'
        rw [hψg p hp] at e
        have hp' := (hUc p hp).1 hx
        exact h.image_compl.subset (mem_image_of_mem φ hp')
          (mem_iUnion.2 ⟨k, hinj (hBU (hσ k hr)) (hmaps p hp hp') e ▸ hr⟩)
      · rw [hψout x fun hm => hx' (image_mono hBU hm)] at e
        exact hx' ⟨r, hBU (hσ k hr), e⟩
    · by_cases hy' : y ∈ g '' U
      · obtain ⟨r, hrU, rfl⟩ := hy'
        obtain ⟨p, hp, rfl⟩ := h.image_compl.superset (show r ∈ (⋃ k, coreCircle (σ k))ᶜ from
          fun hm => hy (by
            obtain ⟨k, hk⟩ := mem_iUnion.1 hm
            exact mem_iUnion.2 ⟨k, (hcσ k).symm ▸ mem_image_of_mem g hk⟩))
        have hpU : p ∈ U := by
          by_contra hn
          exact hn (hfix p (fun hm => hn (hBU hm)) ▸ hrU)
        exact ⟨g p, (hUc p hpU).2 hp, hψg p hpU⟩
      · refine ⟨y, fun hm => ?_, hψout y fun hm => hy' (image_mono hBU hm)⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        rw [hcτ] at hk
        exact hy' (image_mono ((coreCircle_subset_range _).trans (hτU k)) hk)

/-- A disc carries a surgery in space which gives space back, by a map which is the identity off
a compact set, to such a surgery in the manifold. -/
theorem IsOrientedDisc.exists_gluing (hg : IsOrientedDisc o g)
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ ψ : M → M, IsFramedSurgeryGluing o o (fun k => g ∘ τ k) (fun k => g ∘ σ k) ψ ∧
      (∀ p, ψ (g p) = g (φ p)) ∧ ∀ x ∉ g '' B, ψ x = x := by
  obtain ⟨ψ, h', hψg, hout⟩ := exists_gluing_of_injOn isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (subset_univ _)
    hg.isOpenEmbedding.injective.injOn (fun p _ => hg.isLocalDiffeomorph p)
    (fun p _ => hg.preservesOrientationAt p) h hB hτ hfix
  exact ⟨ψ, h', fun p => hψg p (mem_univ p), hout⟩

end Canon
