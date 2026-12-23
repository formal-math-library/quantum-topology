/-
The plane model of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.Alexander
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.Jordan.DiscNormal

/-!
# The plane model of a sweep

A sweep of a marked surface with room is carried by the parametrisation of the room to the closed
unit disc of the plane: the lens becomes the closed Jordan domain of two arcs that touch the unit
circle exactly in their common end points, crossings stay crossings, and a homeomorphism of the
closed unit disc that fixes the unit circle comes back as a homeomorphism of the surface that
moves only points in the interior of the room, hence moves every set by an ambient isotopy.

## Main results

* `MarkedSurface.IsDisk.inside_image`: a closed disc of the plane is the closed Jordan domain of
  its boundary circle.
* `MarkedSurface.CrossesAt.image_of_param`: a crossing in the interior of a parametrised disc is
  a crossing in the plane.
* `MarkedSurface.IsDisk.exists_homeomorph_of_param`: a homeomorphism of the closed unit disc that
  fixes the unit circle, carried to a disc and extended by the identity.
* `MarkedSurface.IsSweep.exists_plane_model`: the plane model of a sweep whose lens the rest of
  the diagram meets in finitely many strands.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **A closed disc of the plane is the closed Jordan domain of its boundary circle**, also when
it is seen through a map `ψ` to the plane that is continuous and injective on the disc: the image
of the interior of the disc is the inside of the image of the boundary circle. -/
theorem IsDisk.inside_image {B Γ : Set S} (hB : IsDisk B Γ) {ψ : S → ℂ}
    (hψc : ContinuousOn ψ B) (hψi : InjOn ψ B) : Jordan.inside (ψ '' Γ) = ψ '' (B \ Γ) := by
  obtain ⟨φ, ψ', hφc, -, hψφ, -, -, hφB, hφΓ, -⟩ := hB.exists_param
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hmaps : MapsTo φ (closedBall 0 1) B := fun z hz => hφB ▸ mem_image_of_mem φ hz
  have h1 := Jordan.inside_image_sphere (hψc.comp hφc hmaps) (hψi.comp hφi hmaps)
  rw [image_comp, image_comp, hφΓ] at h1
  rw [h1, ← hφB, ← hφΓ, ← hφi.image_sdiff_subset sphere_subset_closedBall,
    closedBall_sdiff_sphere]

/-- The image of a closed disc under a map to the plane that is continuous and injective on it
is the closed Jordan domain of the image of the boundary circle. -/
theorem IsDisk.cell_image {B Γ : Set S} (hB : IsDisk B Γ) {ψ : S → ℂ}
    (hψc : ContinuousOn ψ B) (hψi : InjOn ψ B) : Jordan.cell (ψ '' Γ) = ψ '' B := by
  rw [Jordan.cell, hB.inside_image hψc hψi, ← image_union,
    sdiff_union_of_subset hB.circle_subset_disc]

/-- **A crossing in the interior of a parametrised disc is a crossing in the plane.**  Let `φ`
parametrise the disc `D` with boundary circle `C`, with inverse `ψ`, the interior of `D` being
open.  If `K` and `A` cross at a point `x` of the interior of `D`, the images under `ψ` of their
parts in `D` cross at `ψ x`. -/
theorem CrossesAt.image_of_param {D C : Set S} (hDo : IsOpen (D \ C)) {φ : ℂ → S} {ψ : S → ℂ}
    (hφc : ContinuousOn φ (closedBall 0 1)) (hψc : ContinuousOn ψ D)
    (hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z) (hφψ : ∀ x ∈ D, φ (ψ x) = x)
    (hψmem : ∀ x ∈ D, ψ x ∈ closedBall (0 : ℂ) 1) (hφC : φ '' sphere 0 1 = C)
    {K A : Set S} {x : S} (h : CrossesAt K A x) (hx : x ∈ D \ C) :
    CrossesAt (ψ '' (K ∩ D)) (ψ '' (A ∩ D)) (ψ x) := by
  obtain ⟨e, hxe, hx0, hKe, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hKe hAe
  have hball : ∀ y ∈ D \ C, ψ y ∈ ball (0 : ℂ) 1 := by
    intro y hy
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hψmem y hy.1))
      fun h1 => hy.2 ?_)
    rw [← hφC]
    exact ⟨ψ y, mem_sphere_zero_iff_norm.2 h1, hφψ y hy.1⟩
  have hWo : IsOpen (e.source ∩ (D \ C)) := e.open_source.inter hDo
  have hVo : IsOpen (ball (0 : ℂ) 1 ∩ φ ⁻¹' (e.source ∩ (D \ C))) :=
    (hφc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hWo
  let Φ : OpenPartialHomeomorph ℂ S :=
    { toFun := φ
      invFun := ψ
      source := ball (0 : ℂ) 1 ∩ φ ⁻¹' (e.source ∩ (D \ C))
      target := e.source ∩ (D \ C)
      map_source' := fun z hz => hz.2
      map_target' := fun y hy => ⟨hball y hy.2, by rw [mem_preimage, hφψ y hy.2.1]; exact hy⟩
      left_inv' := fun z hz => hψφ z (ball_subset_closedBall hz.1)
      right_inv' := fun y hy => hφψ y hy.2.1
      open_source := hVo
      open_target := hWo
      continuousOn_toFun := hφc.mono fun z hz => ball_subset_closedBall hz.1
      continuousOn_invFun := hψc.mono fun y hy => hy.2.1 }
  have hsrc : ∀ z ∈ (Φ.trans e).source, z ∈ closedBall (0 : ℂ) 1 ∧ φ z ∈ e.source ∧ φ z ∈ D :=
    fun z hz => ⟨ball_subset_closedBall hz.1.1, hz.1.2.1, hz.1.2.2.1⟩
  have hmem : ∀ (T : Set S), ∀ z ∈ (Φ.trans e).source, (z ∈ ψ '' (T ∩ D) ↔ φ z ∈ T) := by
    intro T z hz
    obtain ⟨hzc, -, hzD⟩ := hsrc z hz
    constructor
    · rintro ⟨y, ⟨hyT, hyD⟩, rfl⟩
      rwa [hφψ y hyD]
    · intro hT
      exact ⟨φ z, ⟨hT, hzD⟩, hψφ z hzc⟩
  refine ⟨Φ.trans e, ⟨⟨hball x hx, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_preimage, hφψ x hx.1]
    exact ⟨hxe, hx⟩
  · show φ (ψ x) ∈ e.source
    rw [hφψ x hx.1]
    exact hxe
  · show e (φ (ψ x)) = 0
    rw [hφψ x hx.1]
    exact hx0
  · rw [image_inter_source_eq_iff]
    intro z hz
    exact (hmem K z hz).trans (hKe (φ z) (hsrc z hz).2.1)
  · rw [image_inter_source_eq_iff]
    intro z hz
    exact (hmem A z hz).trans (hAe (φ z) (hsrc z hz).2.1)

variable [T2Space S]

/-- A self-map of the closed unit disc that fixes the unit circle, carried to a parametrised
disc with open interior and extended by the identity, is continuous. -/
private theorem continuous_extend_of_param {D C : Set S} (hDo : IsOpen (D \ C)) {φ : ℂ → S}
    {ψ : S → ℂ}
    (hφc : ContinuousOn φ (closedBall 0 1)) (hψc : ContinuousOn ψ D)
    (hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z)
    (hψmem : ∀ x ∈ D, ψ x ∈ closedBall (0 : ℂ) 1) (hφD : φ '' closedBall 0 1 = D)
    (hφC : φ '' sphere 0 1 = C) {G : ℂ → ℂ} (hGc : ContinuousOn G (closedBall 0 1))
    (hGm : MapsTo G (closedBall 0 1) (closedBall 0 1)) (hGS : ∀ z ∈ sphere (0 : ℂ) 1, G z = z)
    {g : S → S} (hgD : ∀ x ∈ D, g x = φ (G (ψ x))) (hg : ∀ x, x ∉ D → g x = x) :
    Continuous g ∧ ∀ x, x ∉ D \ C → g x = x := by
  have hDc : IsClosed D :=
    (hφD ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφc).isClosed
  have hfix : ∀ x, x ∉ D \ C → g x = x := by
    intro x hx
    by_cases hxD : x ∈ D
    · have hxC : x ∈ C := by
        by_contra hxC
        exact hx ⟨hxD, hxC⟩
      rw [← hφC] at hxC
      obtain ⟨z, hz, rfl⟩ := hxC
      rw [hgD _ hxD, hψφ z (sphere_subset_closedBall hz), hGS z hz]
    · exact hg x hxD
  refine ⟨?_, hfix⟩
  have h1 : ContinuousOn g D :=
    (hφc.comp (hGc.comp hψc hψmem) fun x hx => hGm (hψmem x hx)).congr hgD
  have h2 : ContinuousOn g (D \ C)ᶜ := continuousOn_id.congr fun x hx => hfix x hx
  have hcover : D ∪ (D \ C)ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_sdiff, mem_univ, iff_true]
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr fun h => hxD h.1
  rw [← continuousOn_univ, ← hcover]
  exact h1.union_of_isClosed h2 hDc hDo.isClosed_compl

/-- **A homeomorphism of the closed unit disc that fixes the unit circle, carried to a disc.**
Let `φ` parametrise the disc `D` with boundary circle `C` and open interior, with inverse `ψ`,
and let `G` be continuous and injective on the closed unit disc, map it onto itself and fix the
unit circle pointwise.  Then a homeomorphism of `S` is `φ ∘ G ∘ ψ` on `D` and moves only points
of the interior of `D`. -/
theorem IsDisk.exists_homeomorph_of_param {D C : Set S} (hDo : IsOpen (D \ C)) {φ : ℂ → S}
    {ψ : S → ℂ} (hφc : ContinuousOn φ (closedBall 0 1)) (hψc : ContinuousOn ψ D)
    (hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z) (hφψ : ∀ x ∈ D, φ (ψ x) = x)
    (hψmem : ∀ x ∈ D, ψ x ∈ closedBall (0 : ℂ) 1) (hφD : φ '' closedBall 0 1 = D)
    (hφC : φ '' sphere 0 1 = C) {G : ℂ → ℂ} (hGc : ContinuousOn G (closedBall 0 1))
    (hGi : InjOn G (closedBall 0 1)) (hGim : G '' closedBall 0 1 = closedBall 0 1)
    (hGS : ∀ z ∈ sphere (0 : ℂ) 1, G z = z) :
    ∃ g : S ≃ₜ S, (∀ x ∈ D, g x = φ (G (ψ x))) ∧ ∀ x, x ∉ D \ C → g x = x := by
  classical
  have hGm : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hGim ▸ mem_image_of_mem G hz
  -- the inverse of `G` on the closed unit disc
  set G' : ℂ → ℂ := Function.invFunOn G (closedBall 0 1) with hG'
  have hG'c : ContinuousOn G' (closedBall 0 1) := by
    have h := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hGc hGi
    rwa [hGim] at h
  have hG'mem : ∀ z ∈ closedBall (0 : ℂ) 1, G' z ∈ closedBall (0 : ℂ) 1 ∧ G (G' z) = z := by
    intro z hz
    rw [← hGim] at hz
    exact Function.invFunOn_pos hz
  have hG'm : MapsTo G' (closedBall 0 1) (closedBall 0 1) := fun z hz => (hG'mem z hz).1
  have hG'G : ∀ z ∈ closedBall (0 : ℂ) 1, G' (G z) = z := fun z hz =>
    hGi (hG'mem _ (hGm hz)).1 hz (hG'mem _ (hGm hz)).2
  have hG'S : ∀ z ∈ sphere (0 : ℂ) 1, G' z = z := by
    intro z hz
    have h := hG'G z (sphere_subset_closedBall hz)
    rwa [hGS z hz] at h
  have hφm : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ D := fun z hz => hφD ▸ mem_image_of_mem φ hz
  set g : S → S := fun x => if x ∈ D then φ (G (ψ x)) else x with hg
  set g' : S → S := fun x => if x ∈ D then φ (G' (ψ x)) else x with hg'
  have hgD : ∀ x ∈ D, g x = φ (G (ψ x)) := fun x hx => if_pos hx
  have hg'D : ∀ x ∈ D, g' x = φ (G' (ψ x)) := fun x hx => if_pos hx
  have hgn : ∀ x, x ∉ D → g x = x := fun x hx => if_neg hx
  have hg'n : ∀ x, x ∉ D → g' x = x := fun x hx => if_neg hx
  obtain ⟨hgc, hgfix⟩ :=
    continuous_extend_of_param hDo hφc hψc hψφ hψmem hφD hφC hGc hGm hGS hgD hgn
  obtain ⟨hg'c, -⟩ :=
    continuous_extend_of_param hDo hφc hψc hψφ hψmem hφD hφC hG'c hG'm hG'S hg'D hg'n
  refine ⟨⟨⟨g, g', fun x => ?_, fun x => ?_⟩, hgc, hg'c⟩, hgD, hgfix⟩
  · by_cases hx : x ∈ D
    · have h1 := hGm (hψmem x hx)
      rw [hgD x hx, hg'D _ (hφm _ h1), hψφ _ h1, hG'G _ (hψmem x hx), hφψ x hx]
    · rw [hgn x hx, hg'n x hx]
  · by_cases hx : x ∈ D
    · have h1 := hG'm (hψmem x hx)
      rw [hg'D x hx, hgD _ (hφm _ h1), hψφ _ h1, (hG'mem _ (hψmem x hx)).2, hφψ x hx]
    · rw [hg'n x hx, hgn x hx]

variable {M : Set S}

/-- **The plane model of a sweep.**  Let the rest `K₀` of the diagram of a sweep with room meet
the lens in the pairwise disjoint arcs `σ i` from `α` to `β` (and possibly in the corners).  Then
there are, in the closed unit disc of the plane, a closed set `K`, two arcs `α'`, `β'` that touch
the unit circle exactly in their common end points, and pairwise disjoint arcs `σ' i` of `K` from
`α'` to `β'` across the Jordan domain of `α' ∪ β'`, which are all of `K` in the closed domain
(except possibly the corners) and at whose ends `K` crosses `α' ∪ β'`, such that: if a
homeomorphism of the closed unit disc that fixes the unit circle pointwise maps `K ∪ α'` onto
`K ∪ β'`, then `K₀ ∪ α` and `K₀ ∪ β` are ambient isotopic. -/
theorem IsSweep.exists_plane_model {D C B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (hD : IsRoom M D C B (α ∪ β) {a, b})
    {n : ℕ} {σ : Fin n → Set S} {u v : Fin n → S}
    (hσ : ∀ i, Jordan.IsArc (σ i) (u i) (v i)) (hσK : ∀ i, σ i ⊆ K₀ ∩ B)
    (hσΓ : ∀ i, σ i ∩ (α ∪ β) = {u i, v i}) (hu : ∀ i, u i ∈ α \ {a, b})
    (hv : ∀ i, v i ∈ β \ {a, b}) (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hKB : K₀ ∩ B ⊆ (⋃ i, σ i) ∪ {a, b}) :
    ∃ (K α' β' : Set ℂ) (a' b' : ℂ) (σ' : Fin n → Set ℂ) (u' v' : Fin n → ℂ),
      IsClosed K ∧ K ⊆ closedBall 0 1 ∧ Jordan.IsArc α' a' b' ∧ Jordan.IsArc β' a' b' ∧
      α' ∩ β' = {a', b'} ∧ α' ⊆ closedBall 0 1 ∧ β' ⊆ closedBall 0 1 ∧
      α' ∩ sphere 0 1 = {a', b'} ∧ β' ∩ sphere 0 1 = {a', b'} ∧
      (∀ i, Jordan.IsArc (σ' i) (u' i) (v' i)) ∧ (∀ i, σ' i ⊆ K) ∧
      (∀ i, σ' i ⊆ Jordan.inside (α' ∪ β') ∪ {u' i, v' i}) ∧
      (∀ i, u' i ∈ α' \ {a', b'}) ∧ (∀ i, v' i ∈ β' \ {a', b'}) ∧
      (∀ i j, i ≠ j → Disjoint (σ' i) (σ' j)) ∧
      K ∩ Jordan.cell (α' ∪ β') ⊆ (⋃ i, σ' i) ∪ {a', b'} ∧
      (∀ i, CrossesAt K (α' ∪ β') (u' i)) ∧ (∀ i, CrossesAt K (α' ∪ β') (v' i)) ∧
      ∀ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) → InjOn G (closedBall 0 1) →
        G '' closedBall 0 1 = closedBall 0 1 → (∀ z ∈ sphere (0 : ℂ) 1, G z = z) →
        G '' (K ∪ α') = K ∪ β' → AmbientIsotopic M (K₀ ∪ α) (K₀ ∪ β) := by
  obtain ⟨φ, ψ, hφc, hψc, hψφ, hφψ, hψmem, hφD, hφC, -⟩ := hD.disk.exists_param
  have hψi : InjOn ψ D := LeftInvOn.injOn hφψ
  have hBD : B ⊆ D := hD.subset
  have hΓB : α ∪ β ⊆ B := h.disk.circle_subset_disc
  have hΓD : α ∪ β ⊆ D := hΓB.trans hBD
  have hαD : α ⊆ D := subset_union_left.trans hΓD
  have hβD : β ⊆ D := subset_union_right.trans hΓD
  have haα : a ∈ α := h.left.left_mem
  have hbα : b ∈ α := h.left.right_mem
  have haβ : a ∈ β := h.right.left_mem
  have hbβ : b ∈ β := h.right.right_mem
  -- the boundary circle of the room
  have hCiff : ∀ x ∈ D, (x ∈ C ↔ ψ x ∈ sphere (0 : ℂ) 1) := by
    intro x hx
    constructor
    · intro hxC
      rw [← hφC] at hxC
      obtain ⟨z, hz, rfl⟩ := hxC
      rwa [hψφ z (sphere_subset_closedBall hz)]
    · intro hz
      rw [← hφC]
      exact ⟨ψ x, hz, hφψ x hx⟩
  have hcorner : ∀ x ∈ α ∪ β, (x ∈ C ↔ x = a ∨ x = b) := by
    intro x hx
    constructor
    · intro hxC
      have h1 : x ∈ ({a, b} : Set S) := hD.boundary ▸ (⟨hx, hxC⟩ : x ∈ (α ∪ β) ∩ C)
      exact h1
    · intro hxab
      have h1 : x ∈ (α ∪ β) ∩ C := hD.boundary ▸ hxab
      exact h1.2
  have hsph : ∀ A : Set S, A ⊆ α ∪ β → a ∈ A → b ∈ A → ψ '' A ∩ sphere 0 1 = {ψ a, ψ b} := by
    intro A hA haA hbA
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      rcases (hcorner x (hA hx)).1 ((hCiff x (hΓD (hA hx))).2 hz) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem ψ haA,
          (hCiff a (hΓD (hA haA))).1 ((hcorner a (hA haA)).2 (Or.inl rfl))⟩
      · exact ⟨mem_image_of_mem ψ hbA,
          (hCiff b (hΓD (hA hbA))).1 ((hcorner b (hA hbA)).2 (Or.inr rfl))⟩
  have hDcomp : IsCompact D := hφD ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφc
  -- the lens in the plane
  have hψcB : ContinuousOn ψ B := hψc.mono hBD
  have hψiB : InjOn ψ B := hψi.mono hBD
  have hinside : Jordan.inside (ψ '' α ∪ ψ '' β) = ψ '' (B \ (α ∪ β)) := by
    rw [← image_union]
    exact h.disk.inside_image hψcB hψiB
  have hcell : Jordan.cell (ψ '' α ∪ ψ '' β) = ψ '' B := by
    rw [← image_union]
    exact h.disk.cell_image hψcB hψiB
  have hσD : ∀ i, σ i ⊆ D := fun i => (hσK i).trans (inter_subset_right.trans hBD)
  have hne : ∀ A : Set S, A ⊆ α ∪ β → ∀ x ∈ A \ {a, b}, ψ x ∈ ψ '' A \ {ψ a, ψ b} := by
    intro A hA x hx
    refine ⟨mem_image_of_mem ψ hx.1, ?_⟩
    rintro (hxa | hxb)
    · exact hx.2 (Or.inl (hψi (hΓD (hA hx.1)) (hΓD (Or.inl haα)) hxa))
    · exact hx.2 (Or.inr (hψi (hΓD (hA hx.1)) (hΓD (Or.inl hbα)) hxb))
  have hcross : ∀ x ∈ K₀ ∩ (α ∪ β), x ≠ a → x ≠ b →
      CrossesAt (ψ '' (K₀ ∩ D)) (ψ '' α ∪ ψ '' β) (ψ x) := by
    intro x hx hxa hxb
    have hxDC : x ∈ D \ C := ⟨hΓD hx.2, fun hxC => by
      rcases (hcorner x hx.2).1 hxC with h1 | h1
      · exact hxa h1
      · exact hxb h1⟩
    have h1 := (h.crosses x hx hxa hxb).image_of_param hD.isOpen hφc hψc hψφ hφψ hψmem hφC hxDC
    rwa [inter_eq_left.2 hΓD, image_union] at h1
  have hDM : D ∩ M ⊆ C := by
    rintro x ⟨hxD, hxM⟩
    rcases hD.marked ⟨hxD, hxM⟩ with hx | hx
    · rcases h.marked ⟨hx.1, hxM⟩ with rfl | rfl
      · exact absurd (Or.inl haα) hx.2
      · exact absurd (Or.inl hbα) hx.2
    · have h1 : x ∈ (α ∪ β) ∩ C := hD.boundary ▸ hx
      exact h1.2
  refine ⟨ψ '' (K₀ ∩ D), ψ '' α, ψ '' β, ψ a, ψ b, fun i => ψ '' σ i, fun i => ψ (u i),
    fun i => ψ (v i), ?_, ?_, h.left.image (hψc.mono hαD) (hψi.mono hαD),
    h.right.image (hψc.mono hβD) (hψi.mono hβD), ?_, ?_, ?_,
    hsph α subset_union_left haα hbα, hsph β subset_union_right haβ hbβ,
    fun i => (hσ i).image (hψc.mono (hσD i)) (hψi.mono (hσD i)),
    fun i => image_mono fun x hx => ⟨(hσK i hx).1, hσD i hx⟩, ?_,
    fun i => hne α subset_union_left _ (hu i), fun i => hne β subset_union_right _ (hv i),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hDcomp.inter_left h.closed).image_of_continuousOn
      (hψc.mono inter_subset_right)).isClosed
  · rintro _ ⟨x, hx, rfl⟩
    exact hψmem x hx.2
  · rw [← hψi.image_inter hαD hβD, h.inter, image_pair]
  · rintro _ ⟨x, hx, rfl⟩
    exact hψmem x (hαD hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact hψmem x (hβD hx)
  · -- the strands cross the Jordan domain
    rintro i _ ⟨x, hx, rfl⟩
    by_cases hxΓ : x ∈ α ∪ β
    · have h1 : x ∈ ({u i, v i} : Set S) := hσΓ i ▸ (⟨hx, hxΓ⟩ : x ∈ σ i ∩ (α ∪ β))
      rcases h1 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hinside ▸ mem_image_of_mem ψ ⟨(hσK i hx).2, hxΓ⟩)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hψi (hσD j hy) (hσD i hx) hxy] at hy
    exact Set.disjoint_left.1 (hdisj i j hij) hx hy
  · rw [hcell]
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    rw [hψi (hBD hy) hx.2 hxy] at hy
    rcases hKB ⟨hx.1, hy⟩ with h1 | h1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem ψ hi⟩)
    · rcases h1 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · intro i
    exact hcross (u i) ⟨(hσK i (hσ i).left_mem).1, Or.inl (hu i).1⟩
      (fun h1 => (hu i).2 (Or.inl h1)) fun h1 => (hu i).2 (Or.inr h1)
  · intro i
    exact hcross (v i) ⟨(hσK i (hσ i).right_mem).1, Or.inr (hv i).1⟩
      (fun h1 => (hv i).2 (Or.inl h1)) fun h1 => (hv i).2 (Or.inr h1)
  · -- a homeomorphism of the closed unit disc comes back to the surface
    intro G hGc hGi hGim hGS hGK
    obtain ⟨g, hgD, hgfix⟩ := IsDisk.exists_homeomorph_of_param hD.isOpen hφc hψc hψφ hφψ hψmem
      hφD hφC hGc hGi hGim hGS
    have himage : g '' (K₀ ∪ α) = K₀ ∪ β := by
      have hpre : ∀ A : Set S, ∀ x ∈ D, x ∈ K₀ ∪ A → ψ x ∈ ψ '' (K₀ ∩ D) ∪ ψ '' A := by
        intro A x hxD hx
        rcases hx with hx | hx
        · exact Or.inl (mem_image_of_mem ψ ⟨hx, hxD⟩)
        · exact Or.inr (mem_image_of_mem ψ hx)
      have hpost : ∀ A : Set S, A ⊆ D → ∀ z ∈ ψ '' (K₀ ∩ D) ∪ ψ '' A,
          ∃ y ∈ D, y ∈ K₀ ∪ A ∧ ψ y = z := by
        rintro A hA z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨y, hy.2, Or.inl hy.1, rfl⟩
        · exact ⟨y, hA hy, Or.inr hy, rfl⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxD : x ∈ D
        · have h1 : G (ψ x) ∈ ψ '' (K₀ ∩ D) ∪ ψ '' β :=
            hGK ▸ mem_image_of_mem G (hpre α x hxD hx)
          obtain ⟨y, hyD, hy, hyx⟩ := hpost β hβD _ h1
          rw [hgD x hxD, ← hyx, hφψ y hyD]
          exact hy
        · rw [hgfix x fun h1 => hxD h1.1]
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact absurd (hαD hx) hxD
      · intro hy
        by_cases hyD : y ∈ D
        · have h1 : ψ y ∈ G '' (ψ '' (K₀ ∩ D) ∪ ψ '' α) := hGK ▸ hpre β y hyD hy
          obtain ⟨w, hw, hwy⟩ := h1
          obtain ⟨x, hxD, hx, rfl⟩ := hpost α hαD w hw
          exact ⟨x, hx, by rw [hgD x hxD, hwy, hφψ y hyD]⟩
        · refine ⟨y, ?_, hgfix y fun h1 => hyD h1.1⟩
          rcases hy with hy | hy
          · exact Or.inl hy
          · exact absurd (hβD hy) hyD
    rw [← himage]
    exact hD.disk.ambientIsotopic_image hD.isOpen hDM g hgfix (K₀ ∪ α)

end MarkedSurface
