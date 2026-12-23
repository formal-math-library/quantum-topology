/-
A surface capped by a topological disc is the model of the capping.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.Topology.RadialExtension

/-!
# Comparing two cappings

Let a compact surface `S` with boundary be embedded as a closed subset of a surface `S₀` without
boundary, so that the closure of the rest is a disc, and let `κ` be a capping of `S` by one disc in
`X`.  Then a homeomorphism of `X` onto `S₀` carries the one copy of `S` to the other.

Route: invariance of domain shows that the disc meets the image of `S` exactly in its circle and
in the image of the boundary; the correspondence of the two circles is coned over the discs.

## Main results

* `StableMappingClass.exists_homeomorph_of_compl_disc`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {e : S → Y}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- In a surface without boundary a closed copy of a surface meets the closure of the rest in the
image of the boundary. -/
theorem apply_mem_closure_compl_iff (he : IsClosedEmbedding e) (x : S) :
    e x ∈ closure (range e)ᶜ ↔ x ∈ (𝓡∂ 2).boundary S := by
  have hY : Surface.IsPlanarAt (e x) := ⟨chartAt _ (e x), mem_chart_source _ _⟩
  have hplanar : Surface.IsPlanarAt (⟨e x, mem_range_self x⟩ : range e) ↔
      Surface.IsPlanarAt x :=
    Surface.isPlanarAt_homeomorph_iff he.isEmbedding.toHomeomorph (x := x)
  rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, mem_ofPred_eq,
    closure_compl, mem_compl_iff, not_iff_not, mem_interior_iff_mem_nhds]
  refine ⟨fun h => hplanar.1 ?_, fun h =>
    Surface.IsPlanarAt.mem_nhds_of_subtype (mem_range_self x) hY (hplanar.2 h)⟩
  exact Surface.IsPlanarAt.of_mem_interior (mem_interior_iff_mem_nhds.2 h) hY

/-- In a surface without boundary the points of the closure of the rest of a closed copy of a
surface which lie on the circle of that closure are those of the copy. -/
theorem not_isPlanarAt_compl_iff (he : IsClosedEmbedding e) (p : ↥(closure (range e)ᶜ)) :
    ¬ Surface.IsPlanarAt p ↔ (p : Y) ∈ range e := by
  have hY : Surface.IsPlanarAt (p : Y) := ⟨chartAt _ (p : Y), mem_chart_source _ _⟩
  refine ⟨fun h => by_contra fun hp => h ?_, fun h =>
    Surface.not_isPlanarAt_of_mem_closure_compl p.2 hY ?_⟩
  · exact Surface.IsPlanarAt.of_mem_interior
      (interior_maximal subset_closure he.isClosed_range.isOpen_compl hp) hY
  · obtain ⟨x, hx⟩ := h
    have h1 : e x ∈ closure (e '' (𝓡∂ 2).interior S) :=
      image_closure_subset_closure_image he.continuous
        (mem_image_of_mem e ((ModelWithCorners.dense_interior (𝓡∂ 2)) x))
    refine hx ▸ closure_mono ?_ h1
    rintro _ ⟨y, hy, rfl⟩ hm
    have := (apply_mem_closure_compl_iff he y).1 hm
    rw [← (𝓡∂ 2).compl_interior] at this
    exact this hy

variable {X : Type*} [TopologicalSpace X] [T2Space X] [T2Space Y] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- **A surface with a disc glued on is the capped surface**: when the closure of the rest of a
closed copy of `S` in a surface without boundary is a disc, a homeomorphism from the capped
surface carries the one copy of `S` to the other. -/
theorem exists_homeomorph_of_compl_disc (he : IsClosedEmbedding e)
    (hT : Surface.IsOfType ↥(closure (range e)ᶜ) 0 1 0) (κ : QuantumRep.Capping S X 1) :
    ∃ h : X ≃ₜ Y, ∀ x, h (κ.map x) = e x := by
  obtain ⟨ψ⟩ := hT.nonempty_homeomorph_closedBall
  have hsphere : ∀ p : ↥(closure (range e)ᶜ),
      ‖(ψ p : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ (p : Y) ∈ range e := fun p => by
    rw [← not_isPlanarAt_compl_iff he, ← Surface.isPlanarAt_homeomorph_iff ψ (x := p),
      TopManifold.isPlanarAt_closedBall_iff, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.1 (ψ p).2) h⟩
  -- the correspondence of the circles
  have hlift : ∀ θ, e (κ.circleLift 0 θ) ∈ closure (range e)ᶜ := fun θ =>
    (apply_mem_closure_compl_iff he _).2 (κ.circleLift_mem 0 θ)
  let c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ => ⟨(ψ ⟨_, hlift θ⟩ : EuclideanSpace ℝ (Fin 2)),
      mem_sphere_zero_iff_norm.2 ((hsphere _).2 (mem_range_self _))⟩
  have hc : Continuous c := by
    have hl : Continuous (κ.circleLift 0) := by
      rw [κ.isClosedEmbedding_map.isInducing.continuous_iff,
        show κ.map ∘ κ.circleLift 0 = fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          κ.disc 0 θ from funext (κ.map_circleLift 0)]
      exact (κ.contMDiff_disc 0).continuous.comp continuous_subtype_val
    exact ((continuous_subtype_val.comp
      (ψ.continuous.comp ((he.continuous.comp hl).subtype_mk hlift)))).subtype_mk _
  have hcb : Bijective c := by
    refine ⟨fun θ θ' h => ?_, fun z => ?_⟩
    · have h0 : (⟨_, hlift θ⟩ : ↥(closure (range e)ᶜ)) = ⟨_, hlift θ'⟩ :=
        ψ.injective (Subtype.ext (congrArg Subtype.val h :))
      have h1 : κ.circleLift 0 θ = κ.circleLift 0 θ' := he.injective (congrArg Subtype.val h0)
      have h2 := congrArg κ.map h1
      rw [κ.map_circleLift, κ.map_circleLift] at h2
      exact Subtype.ext (κ.injective_disc 0 h2)
    · set p := ψ.symm ⟨z.1, sphere_subset_closedBall z.2⟩ with hp
      obtain ⟨x, hx⟩ := (hsphere p).1 (by simp [hp, mem_sphere_zero_iff_norm.1 z.2])
      have hxb : x ∈ (𝓡∂ 2).boundary S := (apply_mem_closure_compl_iff he x).1 (hx ▸ p.2)
      have hxm : κ.map x ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hxb
      rw [κ.image_boundary, mem_iUnion] at hxm
      obtain ⟨i, w, hw, hwx⟩ := hxm
      obtain rfl := Subsingleton.elim i 0
      have hl : κ.circleLift 0 ⟨w, hw⟩ = x :=
        κ.injective_map ((κ.map_circleLift 0 _).trans hwx)
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change (ψ ⟨e (κ.circleLift 0 ⟨w, hw⟩), _⟩ : EuclideanSpace ℝ (Fin 2)) = z
      rw [show (⟨e (κ.circleLift 0 ⟨w, hw⟩), hlift ⟨w, hw⟩⟩ : ↥(closure (range e)ᶜ)) = p from
        Subtype.ext ((congrArg e hl).trans hx), hp, ψ.apply_symm_apply]
  have hball : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let σ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c hcb) hc
  let Φ := Homeomorph.radialExtensionClosedBall σ
  let G : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Y := fun z => (ψ.symm (Φ z) : Y)
  have hG : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      G ⟨θ.1, sphere_subset_closedBall θ.2⟩ = e (κ.circleLift 0 θ) := fun θ => by
    have h1 : Φ ⟨θ.1, sphere_subset_closedBall θ.2⟩ = ψ ⟨_, hlift θ⟩ :=
      Subtype.ext ((Homeomorph.coe_radialExtensionClosedBall σ _).trans
        (Homeomorph.radialExtension_of_mem_sphere σ θ))
    exact congrArg Subtype.val ((congrArg ψ.symm h1).trans (ψ.symm_apply_apply _))
  have hGnorm : ∀ z, G z ∈ range e → ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun z hz => by
    have h1 := (hsphere _).2 hz
    rw [ψ.apply_symm_apply, Homeomorph.coe_radialExtensionClosedBall,
      Homeomorph.norm_radialExtension] at h1
    exact h1
  have hcross : ∀ x (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      κ.map x = κ.disc 0 z ↔ e x = G z := fun x z => by
    constructor <;> intro h
    · have h1 : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 z.2) (κ.one_le_norm_of_eq h)
      obtain rfl : x = κ.circleLift 0 ⟨z.1, mem_sphere_zero_iff_norm.2 h1⟩ :=
        κ.injective_map (h.trans (κ.map_circleLift 0 ⟨z.1, mem_sphere_zero_iff_norm.2 h1⟩).symm)
      exact (hG ⟨z.1, mem_sphere_zero_iff_norm.2 h1⟩).symm
    · have h1 := hGnorm z ⟨x, h⟩
      have h2 := hG ⟨z.1, mem_sphere_zero_iff_norm.2 h1⟩
      rw [he.injective (h.trans h2)]
      exact κ.map_circleLift 0 _
  -- both surfaces as images of the disjoint union
  let P : S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X :=
    Sum.elim κ.map fun z => κ.disc 0 z
  let Q : S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Y := Sum.elim e G
  have hPs : Surjective P := fun y => by
    rcases κ.exists_eq_map_or_disc y with ⟨x, hx⟩ | ⟨i, z, hz, hzy⟩
    · exact ⟨Sum.inl x, hx⟩
    · obtain rfl := Subsingleton.elim i 0
      exact ⟨Sum.inr ⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hzy⟩
  have hQs : Surjective Q := fun y => by
    by_cases hy : y ∈ range e
    · exact ⟨Sum.inl hy.choose, hy.choose_spec⟩
    · exact ⟨Sum.inr (Φ.symm (ψ ⟨y, subset_closure hy⟩)), by simp [Q, G]⟩
  have hPQ : ∀ a b, P a = P b ↔ Q a = Q b := by
    rintro (x | z) (x' | z')
    · exact ⟨fun h => congrArg e (κ.injective_map h), fun h => congrArg κ.map (he.injective h)⟩
    · exact hcross x z'
    · exact eq_comm.trans ((hcross x' z).trans eq_comm)
    · have hGi : Injective G :=
        Subtype.val_injective.comp (ψ.symm.injective.comp Φ.injective)
      exact ⟨fun h => congrArg G (Subtype.ext (κ.injective_disc 0 h)),
        fun h => congrArg (κ.disc 0 ∘ Subtype.val) (hGi h)⟩
  have hball' : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hPc : Continuous P := κ.contMDiff_map.continuous.sumElim
    ((κ.contMDiff_disc 0).continuous.comp continuous_subtype_val)
  have hQc : Continuous Q := he.continuous.sumElim
    (continuous_subtype_val.comp (ψ.symm.continuous.comp Φ.continuous))
  have : CompactSpace X := ⟨by rw [← hPs.range_eq]; exact isCompact_range hPc⟩
  let F : X → Y := fun y => Q (surjInv hPs y)
  have hFP : ∀ a, F (P a) = Q a := fun a => (hPQ _ _).1 (surjInv_eq hPs (P a))
  have hFc : Continuous F := by
    rw [(hPc.isClosedMap.isQuotientMap hPc hPs).continuous_iff, show F ∘ P = Q from funext hFP]
    exact hQc
  have hFb : Bijective F := by
    refine ⟨fun y y' h => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := hPs y
      obtain ⟨b, rfl⟩ := hPs y'
      rw [hFP, hFP] at h
      exact (hPQ a b).2 h
    · obtain ⟨a, rfl⟩ := hQs z
      exact ⟨P a, hFP a⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc,
    fun x => hFP (Sum.inl x)⟩

end StableMappingClass
