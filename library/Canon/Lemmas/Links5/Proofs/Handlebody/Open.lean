/-
Open handlebodies of framed links with dots: the published notion gives that of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.Handlebody.Straightened

/-!
# Two notions of an embedded open handlebody

`Published5.StandardDiagram.IsOpenHandlebodyEmbedding` exhibits in a space the interior of the
handlebody of a diagram in standard position, the 2-handles being copies of `D² × D²`.  In
`Canon.SpatialFramedLink.IsOpenHandlebodyEmbedding` the framed link lies in space, its dotted
circles have arbitrary spanning discs pushed into the ball, and a 2-handle is a copy of `ℂ × ℂ`
that overlaps the ball in a collar of the tube of its component.  The maps of the first kind become
maps of the second kind when the second factors of the 2-handles are narrowed.

## Main results

* `Links5.exists_isOpenHandlebodyEmbedding`: maps of the first kind give maps of the second kind.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Kirby HandleCalculus.Handlebody Published5

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A thickening contains a copy of the hollowed trace. -/
theorem isHollowCopy_thickening (X : StandardDiagram) (Θ : Thickening X.tube X.component) :
    IsHollowCopy X.attachingMap (range X.centre) X.radius
      (fun x : Trace.hollow X.attachingMap (range X.centre) X.radius => Θ.traceMap x.1)
      Θ.ball Θ.handle where
  isClosedEmbedding := (Θ.exists_closedEmbedding (isHollowData X)).1
  apply_ball p x h := by rw [h]; rfl
  apply_handle j q x h := by rw [h]; rfl
  continuous_attach j := continuous_attachingMap X.tube (X.component j)
  attach_injective i j p q e := by
    obtain ⟨h1, h2⟩ := attachingMap_injective X.tube _ _ p q e
    exact ⟨X.component.injective h1, h2⟩
  attach_mem := (isHollowData X).attachingMap_mem

/-- The interior of the hollow ball is in the open handlebody. -/
theorem ball_mem_openHandlebody (X : StandardDiagram) {p : closedBall (0 : E4) 1}
    (hp : (p : E4) ∈ interior (hollowBall (range X.centre) X.radius)) :
    Trace.ball X.attachingMap p ∈ X.openHandlebody := by
  obtain ⟨Θ⟩ := nonempty_thickening X.tube X.component
  have hp' := (Straightening.interior_hollowBall X.isDotConfiguration.1
    X.isDotConfiguration.2.1).subset hp
  refine ⟨IsHollowCopy.ball_mem_hollow ⟨p, interior_subset hp⟩, fun h => ?_⟩
  rcases (Θ.mem_image_hollowBoundary_iff (isHollowData X)).1 (mem_image_of_mem Θ.traceMap h) with
    ⟨j, q, hq, -, e⟩ | ⟨y, hy, e, -⟩
  · obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle hp'.1.le hq e.symm
    have h3 := collarMap_of_norm_eq_one X.tube (X.component j)
      ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ ⟨q.2, hq.2⟩
    rw [← h2, show q = ((⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ : Circle).1, q.2) from rfl, h3] at hp'
    exact hp'.1.ne (mem_sphere_zero_iff_norm.1 (attachingMap _ _ _).2)
  · obtain rfl := Θ.injOn_ball (mem_ball_of_norm_le_one hy.1.1) (mem_ball_of_norm_le_one hp'.1.le) e
    rcases hy.2 with h | ⟨a, ha, h⟩
    exacts [hp'.1.ne h, (hp'.2 a ha).ne' h]

/-- The points of a 2-handle over the open second disc are in the open handlebody. -/
theorem handle_mem_openHandlebody (X : StandardDiagram) (j : Fin X.numHandles)
    {q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (hq : ‖(q.2 : ℂ)‖ < 1) :
    Trace.handle X.attachingMap j q ∈ X.openHandlebody := by
  obtain ⟨Θ⟩ := nonempty_thickening X.tube X.component
  have hq' : ((q.1 : ℂ), (q.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    ⟨q.1.2, q.2.2⟩
  refine ⟨(isHollowCopy_thickening X Θ).handle_mem_hollow j q, fun h => ?_⟩
  rcases (Θ.mem_image_hollowBoundary_iff (isHollowData X)).1 (mem_image_of_mem Θ.traceMap h) with
    ⟨i, p, hp, hp', e⟩ | ⟨-, -, -, h'⟩
  · obtain ⟨-, rfl⟩ := Θ.handle_eq i j _ (mem_handleBox_of_mem_bidisc hp) _
      (mem_handleBox_of_mem_bidisc hq') e
    exact hq.ne hp'
  · exact h' j _ hq' hq rfl

/-- Open embeddings of a handlebody can be pushed along an open embedding of a space that contains
their images. -/
theorem push_isOpenHandlebodyEmbedding {M W Y : Type*}
    [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace Y] {F : Canon.SpatialFramedLink}
    {S : Finset (Fin F.numComponents)} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : E4 → M}
    {σ : {i // i ∉ S} → ℂ × ℂ → M} (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {j : Y → M}
    (hj : IsEmbedding j) {φ : Y → W} (hφ : IsOpenEmbedding φ)
    {κ : M → W} (hκ : ∀ y, κ (j y) = φ y) (hψ : ψ '' F.toLink.dottedBall S Δ ⊆ range j)
    (hσ : ∀ i, range (σ i) ⊆ range j) :
    F.IsOpenHandlebodyEmbedding S τ Δ (κ ∘ ψ) fun i => κ ∘ σ i := by
  have key : ∀ {X : Type} [TopologicalSpace X] (u : X → M), IsOpenEmbedding u → range u ⊆ range j →
      IsOpenEmbedding (κ ∘ u) := fun u hu hr => by
    choose v hv using fun x => hr (mem_range_self x)
    obtain rfl : j ∘ v = u := funext hv
    have hv' : IsOpenEmbedding v := ⟨hj.of_comp_iff.1 hu.isEmbedding, by
      rw [← preimage_image_eq (range v) hj.injective, ← range_comp]
      exact hu.isOpen_range.preimage hj.continuous⟩
    exact (funext fun x => (hκ (v x)).symm : φ ∘ v = κ ∘ j ∘ v) ▸ hφ.comp hv'
  have hinj : InjOn κ (range j) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    rw [hκ, hκ] at e
    rw [hφ.injective e]
  refine ⟨h.tubes, h.discs, key _ h.isOpenEmbedding_ball ?_, fun i => key _
    (h.isOpenEmbedding_handle i) (hσ i), fun i t z r hr => congrArg κ (h.attach i t z r hr),
    fun i k p q e => h.handle_injective i k p q
      (hinj (hσ i (mem_range_self p)) (hσ k (mem_range_self q)) e), fun i p hp => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hψ (mem_image_of_mem ψ x.2)
  · rintro ⟨x, hx, e⟩
    exact h.core_notMem i p hp ⟨x, hx,
      hinj (hψ (mem_image_of_mem ψ hx)) (hσ i (mem_range_self p)) e⟩

/-- **The published open handlebodies are those of the proofs.**  Let maps exhibit the interior of
the handlebody of a diagram in standard position in a space.  There is a framed link of space with
the same framings and dots, its dotted circles the round circles of the standard position, and
with maps that exhibit the interior of its handlebody: the ball goes to the image of the interior
of the hollow ball, and the part `‖a‖ ≤ 1` of the handle of a component goes by `(a, b)` to the
point `(a, b')` of the given 2-handle, where `b'` runs through the disc of radius `1 / 4` about a
point `z₀`. -/
theorem exists_isOpenHandlebodyEmbedding (X : StandardDiagram) {W : Type*} [TopologicalSpace W]
    {g : E4 → W} {η : Fin X.numHandles → ℂ × ℂ → W} (h : X.IsOpenHandlebodyEmbedding g η) :
    ∃ (F : Canon.SpatialFramedLink) (S : Finset (Fin F.numComponents))
      (e : Fin X.numComponents ≃ Fin F.numComponents)
      (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) (k : {i // i ∉ S} ≃ Fin X.numHandles)
      (z₀ : ℂ) (ψ : E4 → W) (σ : {i // i ∉ S} → ℂ × ℂ → W),
      F.IsOpenHandlebodyEmbedding S τ Δ ψ σ ∧
      (∀ i, e i ∈ S ↔ i ∈ X.dotted) ∧ (∀ i, F.framingNumber (e i) = X.link.framing i) ∧
      (∀ i, e (X.component (k i)) = i) ∧
      (∀ i : X.dotted, range (F.curve (e i)) =
        {y | secondCoord (Canon.toSphereThree y).1 = X.centre i}) ∧
      ‖z₀‖ ≤ 1 / 2 ∧
      ψ '' F.toLink.dottedBall S Δ = g '' interior (hollowBall (range X.centre) X.radius) ∧
      ∀ i a b, ‖a‖ ≤ 1 → σ i (a, b) = η (k i) (a, shiftShrink z₀ b) := by
  obtain ⟨Θ⟩ := nonempty_thickening X.tube X.component
  have hc := isHollowCopy_thickening X Θ
  obtain ⟨F, S, e, τ, Δ, k, z₀, hz, H, hF, hmem, hfr, hk, hcurve⟩ := exists_isStraightened X
  obtain ⟨φ, hφ, hball, hhandle⟩ := h
  have hopen := hF.isOpenHandlebodyEmbedding hc
  let j : X.openHandlebody → Θ.space.carrier := fun x => Θ.traceMap x.1
  have hj : IsEmbedding j :=
    hc.isClosedEmbedding.isEmbedding.comp (IsEmbedding.inclusion sdiff_subset)
  have hjb : ∀ p ∈ interior (hollowBall (range X.centre) X.radius),
      ∃ x, j x = Θ.ball p ∧ φ x = g p := fun p hp => by
    let q : closedBall (0 : E4) 1 := ⟨p, mem_closedBall_zero_iff.2 (interior_subset hp).1⟩
    exact ⟨⟨_, ball_mem_openHandlebody X (p := q) hp⟩, rfl, (hball _ q rfl).symm⟩
  have hjh : ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      ∃ x, j x = Θ.handle i q ∧ φ x = η i q := fun i q hq => by
    let p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
      (⟨q.1, hq.1⟩, ⟨q.2, ball_subset_closedBall hq.2⟩)
    exact ⟨⟨_, handle_mem_openHandlebody X i (q := p) (mem_ball_zero_iff.1 hq.2)⟩, rfl,
      (hhandle _ i p rfl).symm⟩
  obtain ⟨p₀, -⟩ := X.isDotConfiguration.exists_mem_interior_hollowBall
  set κ : Θ.space.carrier → W := Function.extend j φ fun _ => g p₀
  have hκ : ∀ y, κ (j y) = φ y := hj.injective.extend_apply φ _
  have hκb : ∀ p ∈ interior (hollowBall (range X.centre) X.radius), κ (Θ.ball p) = g p :=
    fun p hp => by
      obtain ⟨x, h1, h2⟩ := hjb p hp
      rw [← h1, hκ, h2]
  have hz' : ∀ b, shiftShrink z₀ b ∈ ball (0 : ℂ) 1 := fun b =>
    mem_ball_zero_iff.2 (norm_shiftShrink_lt hz b)
  have hrange : (Θ.ball ∘ H) '' F.toLink.dottedBall S Δ ∪
      (⋃ i, range (extendedHandle (X.attachingMap (k i)) (Θ.ball ∘ H) (Θ.handle (k i)) hz)) ⊆
        range j := by
    refine (hF.image_union_range_eq Θ.ball Θ.handle).trans_subset
      (union_subset ?_ (iUnion_subset fun i => ?_))
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, h1, -⟩ := hjb p hp
      exact ⟨x, h1⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := exists_shiftShrink_eq (mem_ball_iff_norm.1 hq.2)
      obtain ⟨x, h1, -⟩ := hjh i q ⟨hq.1, hw ▸ hz' w⟩
      exact ⟨x, h1⟩
  refine ⟨F, S, e, τ, Δ, k, z₀, _, _, push_isOpenHandlebodyEmbedding hopen hj hφ hκ
    (subset_union_left.trans hrange)
    (fun i => (subset_iUnion _ i).trans (subset_union_right.trans hrange)), hmem, hfr, hk, hcurve,
    hz, ?_, fun i a b ha => ?_⟩
  · rw [image_comp, image_comp, hF.bijOn.image_eq, image_image]
    exact image_congr hκb
  · obtain ⟨x, h1, h2⟩ := hjh (k i) (a, shiftShrink z₀ b) ⟨mem_closedBall_zero_iff.2 ha, hz' b⟩
    rw [← h2, ← hκ, h1]
    exact congrArg κ (if_pos ha)

end Links5

end
